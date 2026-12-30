/-
Copyright (c) 2026. All rights reserved.

# Hot fuel gradients: barrier comparability on backward cylinders (`hotfuelgradv5:cylinders`) and
the hot fuel and compensated fuel gradients (`hotfuelgradv5:theorem`)
-/
import ThermoBlowup.HotFuelGradient

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

section HotFuelCylinders

set_option maxHeartbeats 3000000 in
/-- **Parabolic comparability of the barrier** (`hotfuelgradv5:cylinders`): on a backward window
`[t, s]` on which the cylinder `[x - 4r, x + 4r]` lies in the value domain and the scales are
comparable, `|log F̄(t, y) - log F̄(s, x)| ≤ 4 + J + K_t + C_x`. -/
lemma fuel_compare {ρ J Cst K₀ c₀ Cl C₁ Re Cx Kt : ℝ} (hρ : 2 ≤ ρ) (hJ : 0 ≤ J) (hCst : 0 < Cst)
    (hC₁ : 0 ≤ C₁) (hCxdef : Cx = 2 ^ (ρ - 1) * C₁ + 1 / 2)
    (hKtdef : Kt = 1 + 5 * (2 ^ ρ + 1) + 2 ^ (ρ - 1) * (12 + 2 * C₁))
    {s₀ s₁ : ℝ} {a P δ Ξ aeff e W B Wd Bd : ℝ → ℝ} {w₀ wt w1 : ℝ → ℝ → ℝ}
    (hH : HotFuelChart s₀ s₁ Cl K₀ c₀ C₁ Re a P δ Ξ aeff e W B Wd Bd w₀ wt w1)
    (hb : ∀ t ∈ Icc s₀ s₁, 1 ≤ stripCut K₀ c₀ (P t) ∧ stripCut K₀ c₀ (P t) ≤ 2)
    {s t x y r : ℝ} (hs : s ∈ Icc s₀ s₁) (ht : t ∈ Icc s₀ s) (hx0 : 0 < x) (h8r : 8 * r ≤ x)
    (hr0 : 0 < r) (hy : y ∈ Icc (x - 4 * r) (x + 4 * r))
    (hwin : ∀ τ ∈ Icc t s, stripCut K₀ c₀ (P τ) < x - 4 * r ∧ x + 4 * r < Re * Ξ τ ∧
      a τ ≤ 2 * a s)
    (hP : P t ≤ 2 * P s ∧ P s ≤ 2 * P t) (ha : a t ≤ 2 * a s ∧ a s ≤ 2 * a t)
    (hδ : δ t ≤ 2 * δ s ∧ δ s ≤ 2 * δ t) (hqa : 2 * a s * (s - t) ≤ 1) :
    |log (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y) -
      log (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s x)| ≤ 4 + J + Kt + Cx := by
  have hS := hH.slow
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hCx0 : 0 ≤ Cx := by rw [hCxdef]; positivity
  have hKt0 : 0 ≤ Kt := by rw [hKtdef]; positivity
  have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
  obtain ⟨hat, hPt, hδt, -, -, -, -⟩ := hS.pos t htI
  obtain ⟨has, hPs, hδs, -, -, -, -⟩ := hS.pos s hs
  obtain ⟨hbt1, hbt2⟩ := hb t htI
  obtain ⟨hb0s1, hb0s2⟩ := hb s hs
  obtain ⟨hcuts, houts, -⟩ := hwin s ⟨ht.2, le_rfl⟩
  have hlogF : ∀ τ ∈ Icc s₀ s₁, ∀ z, log (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ τ z) =
      log Cst + log (a τ) + 2 * log (δ τ) - J * log (P τ) +
        (-(hbL ρ W B w₀ τ z) + 1 / 2 * (log (stripCut K₀ c₀ (P τ)) - log z)) := by
    intro τ hτ z
    obtain ⟨ha1, hP1, hδ0, -⟩ := hS.pos τ hτ
    have hPi : 0 < Cst * a τ * δ τ ^ 2 * P τ ^ (-J) := by
      have : 0 < P τ ^ (-J) := Real.rpow_pos_of_pos (by linarith) _
      have : 0 < a τ := by linarith
      positivity
    show log ((Cst * a τ * δ τ ^ 2 * P τ ^ (-J)) *
      exp (-(hbL ρ W B w₀ τ z) + 1 / 2 * (log (stripCut K₀ c₀ (P τ)) - log z))) = _
    rw [Real.log_mul hPi.ne' (exp_pos _).ne', Real.log_exp,
      log_fuelPi hCst (by linarith) hδ0 (by linarith)]
  -- (1) the amplitude `C_*aδ²P^{-J}`
  have hA1 : |log (a t) - log (a s)| ≤ 1 :=
    abs_log_sub_le_one_of_two (by linarith) (by linarith) ha.1 ha.2
  have hA2 : |log (δ t) - log (δ s)| ≤ 1 := abs_log_sub_le_one_of_two hδt hδs hδ.1 hδ.2
  have hA3 : |log (P t) - log (P s)| ≤ 1 :=
    abs_log_sub_le_one_of_two (by linarith) (by linarith) hP.1 hP.2
  -- (2) the time variation of `log E₀` at fixed `y`
  have hy0 : 0 < y := by linarith [hy.1]
  have hσwin : ∀ σ ∈ Icc t s, stripCut K₀ c₀ (P σ) < y ∧ y < Re * Ξ σ ∧ σ ∈ Icc s₀ s₁ := by
    intro σ hσ
    obtain ⟨hc', ho', -⟩ := hwin σ hσ
    exact ⟨by linarith [hy.1], by linarith [hy.2], ⟨ht.1.trans hσ.1, hσ.2.trans hs.2⟩⟩
  have hsub : Icc t s ⊆ Icc s₀ s₁ := fun σ hσ => (hσwin σ hσ).2.2
  have hcont : ContinuousOn (fun σ => hbL ρ W B w₀ σ y) (Icc t s) := by
    have hWc := hH.Wc.mono hsub
    have hBc := hH.Bc.mono hsub
    have hw0 : ContinuousOn (fun σ => w₀ σ y) (Icc t s) := by
      have hmap : MapsTo (fun σ : ℝ => (σ, y)) (Icc t s)
          {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ Re * Ξ p.1} :=
        fun σ hσ => ⟨hsub hσ, (hσwin σ hσ).1.le, (hσwin σ hσ).2.1.le⟩
      exact hH.w₀c.comp (continuous_id.prodMk continuous_const).continuousOn hmap
    have hBne : ∀ σ ∈ Icc t s, ρ * B σ ≠ 0 := fun σ hσ =>
      (mul_pos hρ0 (by linarith [hH.B1 σ (hsub hσ)])).ne'
    have e : (fun σ => hbL ρ W B w₀ σ y) =
        fun σ => W σ + B σ * ((1 + (w₀ σ y - W σ) / (ρ * B σ)) ^ ρ - 1) := by
      funext σ; simp only [hbL, hbH]
    rw [e]
    exact hWc.add (hBc.mul (((continuousOn_const.add ((hw0.sub hWc).div
      (continuousOn_const.mul hBc) hBne)).rpow_const fun _ _ => Or.inr hρ0.le).sub
        continuousOn_const))
  have hderiv : ∀ σ ∈ Ioo t s, ∃ p, HasDerivAt (fun σ => hbL ρ W B w₀ σ y) p σ ∧
      |p| ≤ Kt * (2 * a s) := by
    intro σ hσ
    have hσIoc : σ ∈ Ioc s₀ s₁ := ⟨lt_of_le_of_lt ht.1 hσ.1, hσ.2.le.trans hs.2⟩
    obtain ⟨hσ1, hσ2, hσI⟩ := hσwin σ (Ioo_subset_Icc_self hσ)
    obtain ⟨hw, hr1, hr2, hw1⟩ := hH.px σ hσI y hσ1 hσ2
    obtain ⟨hwt, hE⟩ := hH.pt σ hσIoc y hσ1 hσ2
    obtain ⟨hWd, hBd, hrate, hWb⟩ := hH.WBd σ hσIoc
    obtain ⟨haσ, -, -, -, -, -, haeff⟩ := hS.pos σ hσI
    have haσs := (hwin σ (Ioo_subset_Icc_self hσ)).2.2
    have hB0 : 0 < B σ := by linarith [hH.B1 σ hσI]
    obtain ⟨hHl, hHu⟩ := hbH_range (w₀ := w₀) (W := W) hρ hB0 hr1 hr2
    refine ⟨_, hbL_hasDerivAt_t hρ1 hB0.ne' hWd hBd hwt, ?_⟩
    have hL := hbL_t_bound (H := hbH ρ W B w₀ σ y) (w0W := w₀ σ y - W σ) (wt := wt σ y) hρ
      (by linarith) hWb haeff hrate
      (by linarith) (by linarith) hB0 (abs_le.mpr ⟨hr1, hr2⟩) hE hy0 hw1 hC₁
    rw [← hKtdef] at hL
    exact hL.trans (mul_le_mul_of_nonneg_left haσs hKt0)
  have htime : |hbL ρ W B w₀ s y - hbL ρ W B w₀ t y| ≤ Kt * (2 * a s) * (s - t) :=
    abs_sub_le_of_deriv_le (f := fun σ => hbL ρ W B w₀ σ y) (K := Kt * (2 * a s)) ht.2 hcont hderiv
  have hT : Kt * (2 * a s) * (s - t) ≤ Kt := by
    have := mul_le_mul_of_nonneg_left hqa hKt0
    linarith
  -- (3) the cut
  have hlb : |log (stripCut K₀ c₀ (P t)) - log (stripCut K₀ c₀ (P s))| ≤ 1 := by
    have h1 : 0 ≤ log (stripCut K₀ c₀ (P t)) := Real.log_nonneg hbt1
    have h2 : 0 ≤ log (stripCut K₀ c₀ (P s)) := Real.log_nonneg hb0s1
    have h3 : log (stripCut K₀ c₀ (P t)) ≤ log 2 := Real.log_le_log (by linarith) hbt2
    have h4 : log (stripCut K₀ c₀ (P s)) ≤ log 2 := Real.log_le_log (by linarith) hb0s2
    have := Real.log_two_lt_d9
    rw [abs_le]; constructor <;> linarith
  -- (4) the spatial variation at time `s`
  have hspace : |(-(hbL ρ W B w₀ s y) + 1 / 2 * (log (stripCut K₀ c₀ (P s)) - log y)) -
      (-(hbL ρ W B w₀ s x) + 1 / 2 * (log (stripCut K₀ c₀ (P s)) - log x))| ≤ Cx := by
    have hB0 : 0 < B s := by linarith [hH.B1 s hs]
    have hmem : ∀ z ∈ Icc (x - 4 * r) (x + 4 * r),
        stripCut K₀ c₀ (P s) < z ∧ z < Re * Ξ s ∧ x / 2 ≤ z := fun z hz =>
      ⟨by linarith [hz.1], by linarith [hz.2], by linarith [hz.1]⟩
    have hf : ∀ z ∈ Icc (x - 4 * r) (x + 4 * r), HasDerivWithinAt
        (fun z => -(hbL ρ W B w₀ s z) + 1 / 2 * (log (stripCut K₀ c₀ (P s)) - log z))
        (-(hbH ρ W B w₀ s z ^ (ρ - 1) * w1 s z) - 1 / 2 / z) (Icc (x - 4 * r) (x + 4 * r)) z := by
      intro z hz
      obtain ⟨hz1, hz2, hz3⟩ := hmem z hz
      have hz0 : 0 < z := by linarith
      obtain ⟨hw, -, -, -⟩ := hH.px s hs z hz1 hz2
      have hL := hbL_hasDerivAt_x (W := W) hρ1 hB0.ne' hw
      have h := hL.neg.add (((hasDerivAt_const z (log (stripCut K₀ c₀ (P s)))).sub
        (hasDerivAt_log hz0.ne')).const_mul (1 / 2))
      refine (h.congr_deriv ?_).hasDerivWithinAt
      ring
    have hbound : ∀ z ∈ Icc (x - 4 * r) (x + 4 * r),
        ‖-(hbH ρ W B w₀ s z ^ (ρ - 1) * w1 s z) - 1 / 2 / z‖ ≤ 2 * Cx / x := by
      intro z hz
      obtain ⟨hz1, hz2, hz3⟩ := hmem z hz
      have hz0 : 0 < z := by linarith
      obtain ⟨-, hr1, hr2, hw1⟩ := hH.px s hs z hz1 hz2
      obtain ⟨hHl, hHu⟩ := hbH_range (w₀ := w₀) (W := W) hρ hB0 hr1 hr2
      rw [Real.norm_eq_abs]
      have h := hb_logx_bound hρ (by linarith) (by linarith) hz0 hw1
      rw [← hCxdef] at h
      calc _ ≤ Cx / z := h
        _ ≤ Cx / (x / 2) := div_le_div_of_nonneg_left hCx0 (by positivity) hz3
        _ = 2 * Cx / x := by field_simp
    have hmv := (convex_Icc (x - 4 * r) (x + 4 * r)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hf hbound (show x ∈ Icc (x - 4 * r) (x + 4 * r) from ⟨by linarith, by linarith⟩) hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hyx : |y - x| ≤ 4 * r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    calc _ ≤ 2 * Cx / x * |y - x| := hmv
      _ ≤ 2 * Cx / x * (4 * r) := mul_le_mul_of_nonneg_left hyx (by positivity)
      _ = Cx * (8 * r / x) := by ring
      _ ≤ Cx * 1 := mul_le_mul_of_nonneg_left (by rw [div_le_one hx0]; exact h8r) hCx0
      _ = Cx := mul_one _
  -- the logarithmic comparison
  have hJ3 : |J * (log (P t) - log (P s))| ≤ J := by
    rw [abs_mul, abs_of_nonneg hJ]; exact mul_le_of_le_one_right hJ hA3
  rw [hlogF t htI y, hlogF s hs x]
  have e : (log Cst + log (a t) + 2 * log (δ t) - J * log (P t) +
      (-(hbL ρ W B w₀ t y) + 1 / 2 * (log (stripCut K₀ c₀ (P t)) - log y))) -
      (log Cst + log (a s) + 2 * log (δ s) - J * log (P s) +
      (-(hbL ρ W B w₀ s x) + 1 / 2 * (log (stripCut K₀ c₀ (P s)) - log x))) =
      (log (a t) - log (a s)) + 2 * (log (δ t) - log (δ s)) - J * (log (P t) - log (P s)) +
        (hbL ρ W B w₀ s y - hbL ρ W B w₀ t y) +
        1 / 2 * (log (stripCut K₀ c₀ (P t)) - log (stripCut K₀ c₀ (P s))) +
        ((-(hbL ρ W B w₀ s y) + 1 / 2 * (log (stripCut K₀ c₀ (P s)) - log y)) -
          (-(hbL ρ W B w₀ s x) + 1 / 2 * (log (stripCut K₀ c₀ (P s)) - log x))) := by ring
  rw [e]
  have k1 := abs_le.mp hA1
  have k2 := abs_le.mp hA2
  have k3 := abs_le.mp hJ3
  have k4 := abs_le.mp htime
  have k5 := abs_le.mp hlb
  have k6 := abs_le.mp hspace
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 4000000 in
/-- **Lemma `hotfuelgradv5:cylinders`** (barrier comparability and valid backward cylinders).
For the barrier `F̄ = C_*aδ²P^{-J}E₀^{-1}(b₀/x)^{1/2}` with the cuts `b_j = 1 + (K_j log P - c₀)/P`
(`K₁ > K₀ > 0`) and the radii `0 < R_g < R_e` (`X_e = R_eΞ`, `Ξ = 1/λ`), for large parameters
(`P ≥ P₀a²`):
* `(hotfuelgradv5:logvariation)`: `|∂_x log F̄| ≤ C_x/x` and `|∂_s log F̄| ≤ C_ta` on the value
  domain `b₀ < x < X_e`;
* at each point `b₁(s) ≤ x ≤ R_gΞ(s)`, with `r = c/(P + ax)` (`c = √ν₀/160`), the backward cylinder
  of spatial radius `4r` and time length `r²/2`, truncated at `s₀`, lies in the value domain; on it
  the drift meets the bounds of the local estimate (`r|a_effx| ≤ √ν₀/40`, `r²|a_eff| ≤ 1/40`), the
  scales are comparable, and `F̄(t, y) ≍ F̄(s, x)` within the fixed factor `e^Λ`;
* the cut `b₀` stays in `[1, 2]`. -/
theorem hot_fuel_cylinders {ρ ν₀ J Cst K₀ K₁ c₀ Cl C₁ Rg Re : ℝ} (hρ : 2 ≤ ρ) (hν₀ : 0 < ν₀)
    (hν₀1 : ν₀ ≤ 1) (hJ : 0 ≤ J) (hCst : 0 < Cst) (hK₀ : 0 < K₀) (hK : K₀ < K₁) (hCl : 0 ≤ Cl)
    (hC₁ : 0 ≤ C₁) (hRg : 0 < Rg) (hRe : Rg < Re) :
    ∃ P₀ c Cx Ct Λ : ℝ, 0 < c ∧ c ≤ 1 / 160 ∧ 0 ≤ Λ ∧
      ∀ {s₀ s₁ : ℝ} {a P δ Ξ aeff e W B Wd Bd : ℝ → ℝ} {w₀ wt w1 : ℝ → ℝ → ℝ},
      HotFuelChart s₀ s₁ Cl K₀ c₀ C₁ Re a P δ Ξ aeff e W B Wd Bd w₀ wt w1 →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) < y → y < Re * Ξ t →
        ∃ ℓ, HasDerivAt (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t)
          (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y * ℓ) y ∧ |ℓ| ≤ Cx / y) ∧
      (∀ t ∈ Ioc s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) < y → y < Re * Ξ t →
        ∃ ℓ, HasDerivAt (fun σ => fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ σ y)
          (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y * ℓ) t ∧ |ℓ| ≤ Ct * a t) ∧
      (∀ s ∈ Icc s₀ s₁, ∀ x, stripCut K₁ c₀ (P s) ≤ x → x ≤ Rg * Ξ s →
        ∀ r, r = c / (P s + a s * x) → 0 < r ∧ 8 * r ≤ x ∧ 1 ≤ x ∧
        ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t →
          stripCut K₀ c₀ (P t) < x - 4 * r ∧ x + 4 * r < Re * Ξ t ∧
          r * |aeff t * x| ≤ √ν₀ / 40 ∧ r ^ 2 * |aeff t| ≤ 1 / 40 ∧ P t ≤ 2 * P s ∧
          a t ≤ 2 * a s ∧
          ∀ y ∈ Icc (x - 4 * r) (x + 4 * r),
            fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y ≤
                exp Λ * fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s x ∧
              fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s x ≤
                exp Λ * fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y) ∧
      (∀ t ∈ Icc s₀ s₁, 1 ≤ stripCut K₀ c₀ (P t) ∧ stripCut K₀ c₀ (P t) ≤ 2) := by
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hKK : 0 < K₁ - K₀ := by linarith
  obtain ⟨Cx, hCxdef⟩ : ∃ Cx : ℝ, Cx = 2 ^ (ρ - 1) * C₁ + 1 / 2 := ⟨_, rfl⟩
  have hCx0 : 0 ≤ Cx := by rw [hCxdef]; positivity
  obtain ⟨Kt, hKtdef⟩ : ∃ Kt : ℝ, Kt = 1 + 5 * (2 ^ ρ + 1) + 2 ^ (ρ - 1) * (12 + 2 * C₁) :=
    ⟨_, rfl⟩
  have hKt0 : 0 ≤ Kt := by rw [hKtdef]; positivity
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = √ν₀ / 160 := ⟨_, rfl⟩
  have hsq1 : √ν₀ ≤ 1 := by
    have := Real.sqrt_le_sqrt hν₀1; rwa [Real.sqrt_one] at this
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hc1 : c ≤ 1 / 160 := by rw [hcdef]; linarith
  have hc4 : 4 * c = √ν₀ / 40 := by rw [hcdef]; ring
  obtain ⟨P₀, hP₀def⟩ : ∃ P₀ : ℝ, P₀ = exp (2 / (K₁ - K₀)) + exp (|c₀| / K₀) + 16 * K₀ ^ 2 +
      2 * |c₀| + 2 * Cl * (3 * K₀ + |c₀|) + 2 * Cl + 6 + (4 * Rg + 2 * Re) / (Re - Rg) :=
    ⟨_, rfl⟩
  have hRR : 0 < (4 * Rg + 2 * Re) / (Re - Rg) := div_pos (by linarith) (by linarith)
  refine ⟨P₀, c, Cx, (3 + J) * Cl + Kt + Cl * (K₀ + |c₀|), 4 + J + Kt + Cx, hc0, hc1,
    by positivity, ?_⟩
  intro s₀ s₁ a P δ Ξ aeff e W B Wd Bd w₀ wt w1 hH hbig
  have hS := hH.slow
  -- global consequences of `P ≥ P₀a²`
  have hglob : ∀ t ∈ Icc s₀ s₁, 1 ≤ a t ∧ 1 ≤ P t ∧ 6 * a t ≤ P t ∧ 0 < δ t ∧ 0 < Ξ t ∧
      log (P t) ≤ P t ∧ 2 * Cl * (3 * K₀ + |c₀|) ≤ P t ∧ 2 * Cl ≤ P t ∧
      4 * Rg + 2 * Re < P t * (Re - Rg) ∧
      1 ≤ stripCut K₀ c₀ (P t) ∧ stripCut K₀ c₀ (P t) ≤ 2 ∧
      stripCut K₀ c₀ (P t) + 2 / P t ≤ stripCut K₁ c₀ (P t) := by
    intro t ht
    obtain ⟨ha1, hP1, hδ0, hΞ0, -, -, -⟩ := hS.pos t ht
    have hPb := hbig t ht
    have ha2 : 1 ≤ a t ^ 2 := by nlinarith
    have he1 := exp_pos (2 / (K₁ - K₀))
    have he2 := exp_pos (|c₀| / K₀)
    have hc0' := abs_nonneg c₀
    have hk2 : 0 ≤ 16 * K₀ ^ 2 := by positivity
    have hk3 : 0 ≤ 2 * Cl * (3 * K₀ + |c₀|) := by positivity
    have hP0n : 0 ≤ P₀ := by rw [hP₀def]; positivity
    have hPP : P₀ ≤ P t := le_trans (le_mul_of_one_le_right hP0n ha2) hPb
    rw [hP₀def] at hPP
    have hP0' : 0 < P t := by linarith
    have hlog1 : 2 / (K₁ - K₀) ≤ log (P t) := by
      calc 2 / (K₁ - K₀) = log (exp (2 / (K₁ - K₀))) := (Real.log_exp _).symm
        _ ≤ log (P t) := Real.log_le_log he1 (by linarith)
    have hlog2 : |c₀| / K₀ ≤ log (P t) := by
      calc |c₀| / K₀ = log (exp (|c₀| / K₀)) := (Real.log_exp _).symm
        _ ≤ log (P t) := Real.log_le_log he2 (by linarith)
    have hlogP : log (P t) ≤ P t := by linarith [Real.log_le_sub_one_of_pos hP0']
    have hsq0 : 0 < √(P t) := Real.sqrt_pos.mpr hP0'
    have hsqsq : √(P t) * √(P t) = P t := Real.mul_self_sqrt hP0'.le
    have hlogsq : log (P t) ≤ 2 * √(P t) := by
      have h1 := Real.log_le_sub_one_of_pos hsq0
      rw [Real.log_sqrt hP0'.le] at h1
      linarith
    have hsqK : 4 * K₀ ≤ √(P t) := by
      calc 4 * K₀ = √((4 * K₀) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ √(P t) := Real.sqrt_le_sqrt (by nlinarith)
    have hKlog : K₀ * log (P t) ≤ P t / 2 := by
      calc K₀ * log (P t) ≤ K₀ * (2 * √(P t)) := mul_le_mul_of_nonneg_left hlogsq hK₀.le
        _ ≤ (√(P t) / 4) * (2 * √(P t)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = P t / 2 := by linear_combination (1 / 2) * hsqsq
    have hKlog2 : |c₀| ≤ K₀ * log (P t) := by
      have := mul_le_mul_of_nonneg_left hlog2 hK₀.le
      rwa [mul_div_cancel₀ _ hK₀.ne'] at this
    have hKlog3 : 2 ≤ (K₁ - K₀) * log (P t) := by
      have := mul_le_mul_of_nonneg_left hlog1 hKK.le
      rwa [mul_div_cancel₀ _ hKK.ne'] at this
    refine ⟨ha1, hP1, ?_, hδ0, hΞ0, hlogP, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
    · have : 6 * a t ^ 2 ≤ P t := by
        have h1 : 6 * a t ^ 2 ≤ (exp (2 / (K₁ - K₀)) + exp (|c₀| / K₀) + 16 * K₀ ^ 2 +
            2 * |c₀| + 2 * Cl * (3 * K₀ + |c₀|) + 2 * Cl + 6 + (4 * Rg + 2 * Re) / (Re - Rg)) *
              a t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have hPb' := hPb
        rw [hP₀def] at hPb'
        linarith
      have h2 : a t ≤ a t ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) ha1
      linarith
    · have h1 : (4 * Rg + 2 * Re) / (Re - Rg) < P t := by linarith
      rwa [div_lt_iff₀ (by linarith)] at h1
    · unfold stripCut
      have : 0 ≤ (K₀ * log (P t) - c₀) / P t :=
        div_nonneg (by linarith [le_abs_self c₀]) hP0'.le
      linarith
    · unfold stripCut
      have : (K₀ * log (P t) - c₀) / P t ≤ 1 := by
        rw [div_le_one hP0']; linarith [neg_abs_le c₀]
      linarith
    · unfold stripCut
      have e1 : 1 + (K₀ * log (P t) - c₀) / P t + 2 / P t + ((K₁ - K₀) * log (P t) - 2) / P t =
          1 + (K₁ * log (P t) - c₀) / P t := by field_simp; ring
      have : 0 ≤ ((K₁ - K₀) * log (P t) - 2) / P t := div_nonneg (by linarith) hP0'.le
      linarith
  -- the barrier
  have hPi : ∀ t ∈ Icc s₀ s₁, 0 < Cst * a t * δ t ^ 2 * P t ^ (-J) := fun t ht => by
    obtain ⟨ha1, hP1, -, hδ0, -⟩ := hglob t ht
    have : 0 < P t ^ (-J) := Real.rpow_pos_of_pos (by linarith) _
    have : 0 < a t := by linarith
    positivity
  have hFdef : ∀ t y, fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y =
      (Cst * a t * δ t ^ 2 * P t ^ (-J)) *
        exp (-(hbL ρ W B w₀ t y) + 1 / 2 * (log (stripCut K₀ c₀ (P t)) - log y)) :=
    fun t y => rfl
  have hFpos : ∀ t ∈ Icc s₀ s₁, ∀ y, 0 < fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y :=
    fun t ht y => by rw [hFdef]; exact mul_pos (hPi t ht) (exp_pos _)
  have hlogF : ∀ t ∈ Icc s₀ s₁, ∀ y, log (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y) =
      log Cst + log (a t) + 2 * log (δ t) - J * log (P t) +
        (-(hbL ρ W B w₀ t y) + 1 / 2 * (log (stripCut K₀ c₀ (P t)) - log y)) := by
    intro t ht y
    obtain ⟨ha1, hP1, -, hδ0, -⟩ := hglob t ht
    rw [hFdef, Real.log_mul (hPi t ht).ne' (exp_pos _).ne', Real.log_exp,
      log_fuelPi hCst (by linarith) hδ0 (by linarith)]
  -- `(hotfuelgradv5:logvariation)`, spatial part
  have hlx : ∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) < y → y < Re * Ξ t →
      ∃ ℓ, HasDerivAt (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t)
        (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y * ℓ) y ∧ |ℓ| ≤ Cx / y := by
    intro t ht y hy1 hy2
    obtain ⟨hw, hr1, hr2, hw1⟩ := hH.px t ht y hy1 hy2
    obtain ⟨-, -, -, -, -, -, -, -, -, hb1, -, -⟩ := hglob t ht
    have hB0 : 0 < B t := by linarith [hH.B1 t ht]
    have hy0 : 0 < y := by linarith
    obtain ⟨hHl, hHu⟩ := hbH_range (w₀ := w₀) (W := W) hρ hB0 hr1 hr2
    refine ⟨-(hbH ρ W B w₀ t y ^ (ρ - 1) * w1 t y) - 1 / 2 / y,
      hotBar_hasDerivAt_x hρ1 hB0.ne' hy0 hw, ?_⟩
    rw [hCxdef]
    exact hb_logx_bound hρ (by linarith) (by linarith) hy0 hw1
  -- `(hotfuelgradv5:logvariation)`, temporal part
  have hlt : ∀ t ∈ Ioc s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) < y → y < Re * Ξ t →
      ∃ ℓ, HasDerivAt (fun σ => fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ σ y)
        (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y * ℓ) t ∧
        |ℓ| ≤ ((3 + J) * Cl + Kt + Cl * (K₀ + |c₀|)) * a t := by
    intro t ht y hy1 hy2
    have htI : t ∈ Icc s₀ s₁ := ⟨ht.1.le, ht.2⟩
    obtain ⟨ha1, hP1, -, hδ0, -, hlogP, -, -, -, hb1, -, -⟩ := hglob t htI
    obtain ⟨-, -, -, -, he0, he1, haeff⟩ := hS.pos t htI
    obtain ⟨hw, hr1, hr2, hw1⟩ := hH.px t htI y hy1 hy2
    obtain ⟨hwt, hE⟩ := hH.pt t ht y hy1 hy2
    obtain ⟨hWd, hBd, hrate, hWb⟩ := hH.WBd t ht
    obtain ⟨pa, hpa, hpab⟩ := hS.ad t ht
    obtain ⟨pδ, hpδ, hpδb⟩ := hS.δd t ht
    obtain ⟨pP, hpP, hpPb⟩ := hS.Pd t ht
    have hB0 : 0 < B t := by linarith [hH.B1 t htI]
    have hy0 : 0 < y := by linarith
    have hP0 : 0 < P t := by linarith
    have ha0 : 0 < a t := by linarith
    have hPid : HasDerivAt (fun σ => Cst * a σ * δ σ ^ 2 * P σ ^ (-J))
        ((Cst * a t * δ t ^ 2 * P t ^ (-J)) * (pa / a t + 2 * (pδ / δ t) - J * (pP / P t))) t := by
      have h1 : HasDerivAt (fun σ => Cst * a σ) (Cst * pa) t := hpa.const_mul Cst
      have h2 : HasDerivAt (fun σ => δ σ ^ 2) (2 * δ t * pδ) t := by
        convert hpδ.pow 2 using 1; norm_num
      have h3 : HasDerivAt (fun σ => Cst * a σ * δ σ ^ 2)
          (Cst * pa * δ t ^ 2 + Cst * a t * (2 * δ t * pδ)) t := h1.mul h2
      have h4 : HasDerivAt (fun σ => P σ ^ (-J)) (pP * (-J) * P t ^ (-J - 1)) t :=
        hpP.rpow_const (Or.inl hP0.ne')
      have h5 : HasDerivAt (fun σ => Cst * a σ * δ σ ^ 2 * P σ ^ (-J))
          ((Cst * pa * δ t ^ 2 + Cst * a t * (2 * δ t * pδ)) * P t ^ (-J) +
            Cst * a t * δ t ^ 2 * (pP * (-J) * P t ^ (-J - 1))) t := h3.mul h4
      convert h5 using 1
      rw [show -J - 1 = -J + -1 by ring, Real.rpow_add hP0, Real.rpow_neg_one]
      field_simp
      ring
    have hbd : HasDerivAt (fun σ => stripCut K₀ c₀ (P σ))
        ((K₀ - K₀ * log (P t) + c₀) / P t ^ 2 * pP) t :=
      (hasDerivAt_stripCut (K := K₀) (c₀ := c₀) hP0).comp t hpP
    have hd := hotBar_hasDerivAt_t (kf := 1 / 2) (x := y) hρ1 hB0.ne' (hPi t htI).ne'
      (by linarith) hPid hWd hBd hbd hwt
    refine ⟨_, hd, ?_⟩
    obtain ⟨hHl, hHu⟩ := hbH_range (w₀ := w₀) (W := W) hρ hB0 hr1 hr2
    have hL := hbL_t_bound (H := hbH ρ W B w₀ t y) (w0W := w₀ t y - W t) (wt := wt t y) hρ ha0.le
      hWb haeff hrate
      (by linarith) (by linarith) hB0 (abs_le.mpr ⟨hr1, hr2⟩) hE hy0 hw1 hC₁
    rw [← hKtdef] at hL
    have hπ : |pa / a t + 2 * (pδ / δ t) - J * (pP / P t)| ≤ (3 + J) * Cl := by
      have hCe : Cl * e t ≤ Cl := mul_le_of_le_one_right hCl he1
      have h1 : |pa / a t| ≤ Cl := by
        rw [abs_div, abs_of_pos ha0, div_le_iff₀ ha0]; nlinarith [abs_nonneg pa]
      have h2 : |pδ / δ t| ≤ Cl := by
        rw [abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0]
        exact hpδb.trans (mul_le_mul_of_nonneg_right hCe hδ0.le)
      have h3 : |pP / P t| ≤ Cl := hpPb.trans hCe
      have h4 : |J * (pP / P t)| ≤ J * Cl := by
        rw [abs_mul, abs_of_nonneg hJ]; exact mul_le_mul_of_nonneg_left h3 hJ
      have h5 := abs_sub (pa / a t + 2 * (pδ / δ t)) (J * (pP / P t))
      have h6 := abs_add_le (pa / a t) (2 * (pδ / δ t))
      have h7 : |2 * (pδ / δ t)| ≤ 2 * Cl := by rw [abs_mul, abs_two]; linarith
      linarith
    have hbh : |(K₀ - K₀ * log (P t) + c₀) / P t ^ 2 * pP / stripCut K₀ c₀ (P t)| ≤
        Cl * (2 * K₀ + |c₀|) := by
      have hb0 : 0 < stripCut K₀ c₀ (P t) := by linarith
      rw [abs_div, abs_of_pos hb0, div_le_iff₀ hb0]
      have e1 : (K₀ - K₀ * log (P t) + c₀) / P t ^ 2 * pP =
          pP / P t * ((K₀ - K₀ * log (P t) + c₀) / P t) := by field_simp
      rw [e1, abs_mul]
      have hlog0 : 0 ≤ log (P t) := Real.log_nonneg hP1
      have hn : |(K₀ - K₀ * log (P t) + c₀) / P t| ≤ 2 * K₀ + |c₀| := by
        rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
        have h1 := abs_add_le (K₀ - K₀ * log (P t)) c₀
        have h2 : |K₀ - K₀ * log (P t)| ≤ K₀ + K₀ * log (P t) := by
          rw [abs_le]; constructor <;> nlinarith
        have h3 : K₀ * log (P t) ≤ K₀ * P t := mul_le_mul_of_nonneg_left hlogP hK₀.le
        have h4 : |c₀| ≤ |c₀| * P t := le_mul_of_one_le_right (abs_nonneg _) hP1
        nlinarith
      have hCe : |pP / P t| ≤ Cl := hpPb.trans (mul_le_of_le_one_right hCl he1)
      calc |pP / P t| * |(K₀ - K₀ * log (P t) + c₀) / P t| ≤ Cl * (2 * K₀ + |c₀|) :=
            mul_le_mul hCe hn (abs_nonneg _) hCl
        _ ≤ Cl * (2 * K₀ + |c₀|) * stripCut K₀ c₀ (P t) :=
            le_mul_of_one_le_right (by positivity) hb1
    have eπ : (Cst * a t * δ t ^ 2 * P t ^ (-J)) * (pa / a t + 2 * (pδ / δ t) - J * (pP / P t)) /
        (Cst * a t * δ t ^ 2 * P t ^ (-J)) = pa / a t + 2 * (pδ / δ t) - J * (pP / P t) :=
      mul_div_cancel_left₀ _ (hPi t htI).ne'
    rw [eπ]
    have hc : 0 ≤ |c₀| := abs_nonneg _
    have hCa : Cl * (K₀ + |c₀|) ≤ Cl * (K₀ + |c₀|) * a t := le_mul_of_one_le_right (by positivity) ha1
    have hCb : (3 + J) * Cl ≤ (3 + J) * Cl * a t := le_mul_of_one_le_right (by positivity) ha1
    have hhalf : |1 / 2 * ((K₀ - K₀ * log (P t) + c₀) / P t ^ 2 * pP / stripCut K₀ c₀ (P t))| ≤
        Cl * (K₀ + |c₀|) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith
    calc |pa / a t + 2 * (pδ / δ t) - J * (pP / P t) -
          (Wd t + Bd t * (hbH ρ W B w₀ t y ^ ρ - 1) +
            hbH ρ W B w₀ t y ^ (ρ - 1) * ((wt t y - Wd t) - (w₀ t y - W t) * Bd t / B t)) +
          1 / 2 * ((K₀ - K₀ * log (P t) + c₀) / P t ^ 2 * pP / stripCut K₀ c₀ (P t))|
        ≤ |pa / a t + 2 * (pδ / δ t) - J * (pP / P t)| +
          |Wd t + Bd t * (hbH ρ W B w₀ t y ^ ρ - 1) +
            hbH ρ W B w₀ t y ^ (ρ - 1) * ((wt t y - Wd t) - (w₀ t y - W t) * Bd t / B t)| +
          |1 / 2 * ((K₀ - K₀ * log (P t) + c₀) / P t ^ 2 * pP / stripCut K₀ c₀ (P t))| := by
          have h1 := abs_sub (pa / a t + 2 * (pδ / δ t) - J * (pP / P t))
            (Wd t + Bd t * (hbH ρ W B w₀ t y ^ ρ - 1) +
              hbH ρ W B w₀ t y ^ (ρ - 1) * ((wt t y - Wd t) - (w₀ t y - W t) * Bd t / B t))
          have h2 := abs_add_le (pa / a t + 2 * (pδ / δ t) - J * (pP / P t) -
            (Wd t + Bd t * (hbH ρ W B w₀ t y ^ ρ - 1) +
              hbH ρ W B w₀ t y ^ (ρ - 1) * ((wt t y - Wd t) - (w₀ t y - W t) * Bd t / B t)))
            (1 / 2 * ((K₀ - K₀ * log (P t) + c₀) / P t ^ 2 * pP / stripCut K₀ c₀ (P t)))
          linarith
      _ ≤ (3 + J) * Cl * a t + Kt * a t + Cl * (K₀ + |c₀|) * a t := by linarith
      _ = ((3 + J) * Cl + Kt + Cl * (K₀ + |c₀|)) * a t := by ring
  refine ⟨hlx, hlt, ?_, fun t ht => ⟨(hglob t ht).2.2.2.2.2.2.2.2.2.1,
    (hglob t ht).2.2.2.2.2.2.2.2.2.2.1⟩⟩
  intro s hs x hx1 hx2 r hr
  obtain ⟨has, hPs, h6as, hδs, hΞs, hlogPs, hPcl1, hPcl2, hPout, hb0s1, hb0s2, hgaps⟩ :=
    hglob s hs
  have hPs0 : 0 < P s := by linarith
  have has0 : 0 < a s := by linarith
  have hiP : 0 < 1 / P s := by positivity
  have hx1' : 1 ≤ x := by
    have : 0 < 2 / P s := by positivity
    linarith
  have hx0 : 0 < x := by linarith
  have hax : 0 < a s * x := mul_pos has0 hx0
  have hden : 0 < P s + a s * x := by linarith
  have hr0 : 0 < r := by rw [hr]; exact div_pos hc0 hden
  have hrd : r * P s + r * (a s * x) = c := by
    rw [← mul_add, hr]; field_simp
  have hrP : r * P s ≤ c := by linarith [mul_pos hr0 hax]
  have hrax : r * (a s * x) ≤ c := by linarith [mul_pos hr0 hPs0]
  have hrPc : r ≤ c * (1 / P s) := by
    rw [mul_one_div, le_div_iff₀ hPs0]; exact hrP
  have hcι : c * (1 / P s) ≤ 1 / 160 * (1 / P s) := mul_le_mul_of_nonneg_right hc1 hiP.le
  have hιle : 1 / P s ≤ 1 := by rw [div_le_one hPs0]; exact hPs
  have hr160 : r ≤ 1 / 160 := by nlinarith
  have h8r : 8 * r ≤ x := by linarith
  have hr2 : r ^ 2 ≤ c ^ 2 / P s ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_self_le_mul_self (mul_nonneg hr0.le hPs0.le) hrP
    calc r ^ 2 * P s ^ 2 = (r * P s) * (r * P s) := by ring
      _ ≤ c * c := this
      _ = c ^ 2 := by ring
  refine ⟨hr0, h8r, hx1', ?_⟩
  intro t ht htr
  have hwin : ∀ τ ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ τ →
      P τ ≤ 2 * P s ∧ P s ≤ 2 * P τ ∧ a τ ≤ 2 * a s ∧ a s ≤ 2 * a τ ∧
      δ τ ≤ 2 * δ s ∧ δ s ≤ 2 * δ τ ∧ 2 * a s * (s - τ) ≤ 1 ∧
      stripCut K₀ c₀ (P τ) < x - 4 * r ∧ x + 4 * r < Re * Ξ τ ∧
      r * |aeff τ * x| ≤ √ν₀ / 40 ∧ r ^ 2 * |aeff τ| ≤ 1 / 40 := fun τ hτ hτr =>
    fuel_window hS hCl hK₀ hc0 hc1 hc4 hRg hRe hs has hPs h6as hΞs hlogPs hPcl1 hPcl2 hPout
      (by linarith) hx1' hx2 hr hτ hτr
  obtain ⟨hcP1, hcP2, hat1, hat2, hcδ1, hcδ2, hqa, hcut, hout, hd1, hd2⟩ := hwin t ht htr
  refine ⟨hcut, hout, hd1, hd2, hcP1, hat1, ?_⟩
  intro y hy
  have hw' : ∀ τ ∈ Icc t s, stripCut K₀ c₀ (P τ) < x - 4 * r ∧ x + 4 * r < Re * Ξ τ ∧
      a τ ≤ 2 * a s := fun τ hτ => by
    obtain ⟨-, -, h1, -, -, -, -, h2, h3, -, -⟩ :=
      hwin τ ⟨ht.1.trans hτ.1, hτ.2⟩ (le_trans htr hτ.1)
    exact ⟨h2, h3, h1⟩
  have hsum := fuel_compare hρ hJ hCst hC₁ hCxdef hKtdef hH
    (fun t ht => ⟨(hglob t ht).2.2.2.2.2.2.2.2.2.1, (hglob t ht).2.2.2.2.2.2.2.2.2.2.1⟩)
    hs ht hx0 h8r hr0 hy hw' ⟨hcP1, hcP2⟩ ⟨hat1, hat2⟩ ⟨hcδ1, hcδ2⟩ hqa
  have hsum' := abs_le.mp hsum
  have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
  exact ⟨le_exp_mul_of_log_sub_le (hFpos t htI y) (hFpos s hs x) (by linarith),
    le_exp_mul_of_log_sub_le (hFpos s hs x) (hFpos t htI y) (by linarith)⟩

end HotFuelCylinders

end ThermoBlowup
