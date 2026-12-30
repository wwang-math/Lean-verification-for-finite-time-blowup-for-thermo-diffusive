/-
Copyright (c) 2026. All rights reserved.

# Corollary `hotfuelv5:reaction` as stated

Under Theorem `hotfuelv5:theorem` (the hypotheses of `hot_fuel_comparison`, with the barrier
prefactor `Π = C_*aδ²P_b^{-J}`, `0 ≤ δ ≤ 1`, the reference lower bound `E ≥ c_hP_b²x^{-2}`, the
scalar range `-B ≤ y_h ≤ B` on the closed interval and `b_h ≤ 2`, all supplied for the constructed
family by Lemma `hotfuelv5:profile`): `E₀𝓕 ≤ C_*aδ²P_b^{-J}(b_h/x)^{1/2}`,
`𝓕 ≤ (2C_*a/c_h)δ²P_b^{-J-2}x^{3/2}`, and at a physically nonnegative point with `v ≤ 2δ`,
`Ee^{v + Q_B(y_h + v)}𝓕 ≤ C_*e^{2·3^{ρ-1}}aδ²P_b^{-J}(b_h/x)^{1/2}`.
-/
import ThermoBlowup.HotBarrier
import ThermoBlowup.HotFuelReaction
import ThermoBlowup.HotFuelGradient

open Real Set

namespace ThermoBlowup

/-- `lawRem ρ = Q_B` for an integer exponent. -/
lemma lawRem_eq_QBf (ρ : ℕ) (B z : ℝ) : lawRem ρ B z = QBf (ρ : ℝ) B z := by
  unfold lawRem QBf
  rw [rpow_natCast]

/-- The bounded crossing factor: `(1 + (y + 2δ)/(ρB))^{ρ-1} ≤ 3^{ρ-1}` and
`2δ(·)^{ρ-1} ≤ 2·3^{ρ-1}` for `-B ≤ y ≤ B`, `0 ≤ δ ≤ 1 ≤ B`, `ρ ≥ 2`. -/
lemma crossing_factor_le {ρ : ℕ} (hρ : 2 ≤ ρ) {B y δ : ℝ} (hB : 1 ≤ B) (hy1 : -B ≤ y)
    (hy2 : y ≤ B) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    2 * δ * (1 + (y + 2 * δ) / (ρ * B)) ^ (ρ - 1) ≤ 2 * 3 ^ (ρ - 1) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hB0 : 0 < B := by linarith
  have hρB : 0 < (ρ : ℝ) * B := by positivity
  have h0 : 0 ≤ 1 + (y + 2 * δ) / (ρ * B) := by
    have : -1 / 2 ≤ (y + 2 * δ) / (ρ * B) := by
      rw [div_le_div_iff₀ (by norm_num) hρB]; nlinarith
    linarith
  have h3 : 1 + (y + 2 * δ) / (ρ * B) ≤ 3 := by
    have : (y + 2 * δ) / (ρ * B) ≤ 2 := by
      rw [div_le_iff₀ hρB]; nlinarith
    linarith
  have hp : (1 + (y + 2 * δ) / (ρ * B)) ^ (ρ - 1) ≤ 3 ^ (ρ - 1) := pow_le_pow_left₀ h0 h3 _
  have hp0 : 0 ≤ (1 + (y + 2 * δ) / (ρ * B)) ^ (ρ - 1) := pow_nonneg h0 _
  calc 2 * δ * (1 + (y + 2 * δ) / (ρ * B)) ^ (ρ - 1) ≤ 2 * 1 * 3 ^ (ρ - 1) :=
        mul_le_mul (by linarith) hp hp0 (by norm_num)
    _ = 2 * 3 ^ (ρ - 1) := by ring

set_option maxHeartbeats 4000000 in
/-- **Corollary `hotfuelv5:reaction`, as stated** (see the module docstring). -/
theorem hotfuelv5_reaction_stated {ρ : ℕ} {ν C₁ C₂ Cy CW CPi Cβ Re Cs J ch : ℝ} (hρ : 2 ≤ ρ)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCy : 0 ≤ Cy) (hCW : 0 ≤ CW)
    (hCPi : 0 ≤ CPi) (hCβ : 0 ≤ Cβ) (hRe : 0 < Re) (hCs : 0 ≤ Cs) (hch : 0 < ch) :
    ∃ η a₀ KB : ℝ, 0 < η ∧ 0 ≤ a₀ ∧ ∀ {s₀ s₁ : ℝ} {a Pi W B bh lam aeff ε CFβ Pid Wd Bd bhd δ P : ℝ → ℝ}
      {w₀ wt w1 w2 F Ab : ℝ → ℝ → ℝ},
      ContinuousOn Pi (Icc s₀ s₁) → ContinuousOn W (Icc s₀ s₁) → ContinuousOn B (Icc s₀ s₁) →
      ContinuousOn bh (Icc s₀ s₁) → ContinuousOn lam (Icc s₀ s₁) →
      ContinuousOn aeff (Icc s₀ s₁) →
      (∀ t ∈ Ioc s₀ s₁, HasDerivAt Pi (Pid t) t ∧ HasDerivAt W (Wd t) t ∧
        HasDerivAt B (Bd t) t ∧ HasDerivAt bh (bhd t) t ∧ Bd t = Wd t + 2 * aeff t) →
      (∀ t ∈ Icc s₀ s₁, a₀ ≤ a t ∧ 0 < Pi t ∧ 1 ≤ B t ∧ 1 ≤ bh t ∧ 0 < lam t ∧
        lam t ^ 2 = exp (W t - B t) ∧ ε t ≤ 1) →
      (∀ t ∈ Ioc s₀ s₁, |Pid t / Pi t| ≤ η * a t ∧ |bhd t / bh t| ≤ η * a t ∧
        |Wd t| ≤ η * a t ∧ |aeff t - a t| ≤ η * a t ∧ ε t ≤ η * a t) →
      ContinuousOn (Function.uncurry w₀)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ bh p.1 ≤ p.2 ∧ p.2 ≤ Re / lam p.1} →
      (∀ t ∈ Ioc s₀ s₁, ∀ x, bh t < x → x < Re / lam t →
        HasDerivAt (fun σ => w₀ σ x) (wt t x) t ∧ HasDerivAt (w₀ t) (w1 t x) x ∧
        HasDerivAt (w1 t) (w2 t x) x ∧ -B t ≤ w₀ t x - W t ∧ w₀ t x - W t ≤ B t ∧
        |w1 t x| ≤ C₁ / x ∧ |w2 t x| ≤ C₂ / x ^ 2 ∧
        |wt t x + aeff t * (x * w1 t x + 2)| ≤ η * a t) →
      (∀ t ∈ Icc s₀ s₁, -B t ≤ w₀ t (Re / lam t) - W t ∧
        w₀ t (Re / lam t) - W t ≤ -B t + Cy * a t ∧ Cy * a t ≤ B t ∧ |W t| ≤ CW * a t ∧
        -(CPi * a t) ≤ log (Pi t) ∧ 0 < CFβ t ∧ log (CFβ t) ≤ Cβ * a t ∧ KB * a t ≤ B t) →
      ContinuousOn (Function.uncurry F)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ bh p.1 ≤ p.2 ∧ p.2 ≤ Re / lam p.1} →
      (∀ t ∈ Ioc s₀ s₁, ∀ x, bh t < x → x < Re / lam t →
        DifferentiableAt ℝ (fun s => F s x) t ∧ DifferentiableAt ℝ (F t) x ∧
        DifferentiableAt ℝ (deriv (F t)) x ∧
        deriv (fun s => F s x) t = ν * deriv (deriv (F t)) x - aeff t * x * deriv (F t) x +
          (ε t - Ab t x) * F t x ∧ 0 ≤ Ab t x) →
      (∀ t ∈ Icc s₀ s₁, ∀ x, bh t ≤ x → x ≤ Re / lam t → 0 ≤ F t x ∧ F t x ≤ CFβ t) →
      (∀ t ∈ Icc s₀ s₁, F t (bh t) ≤ hotBar (ρ : ℝ) (1 / 2) Pi W B bh w₀ t (bh t)) →
      (∀ x, bh s₀ ≤ x → x ≤ Re / lam s₀ → F s₀ x ≤ hotBar (ρ : ℝ) (1 / 2) Pi W B bh w₀ s₀ x) →
            (∀ t ∈ Icc s₀ s₁, Pi t = Cs * a t * δ t ^ 2 * P t ^ (-J) ∧ 0 ≤ δ t ∧ δ t ≤ 1 ∧
        0 < P t ∧ bh t ≤ 2) →
      (∀ t ∈ Icc s₀ s₁, ∀ x, bh t ≤ x → x ≤ Re / lam t →
        ch * P t ^ 2 * x⁻¹ ^ 2 ≤ exp (w₀ t x) ∧ -B t ≤ w₀ t x - W t ∧ w₀ t x - W t ≤ B t) →
      ∀ t ∈ Icc s₀ s₁, ∀ x, bh t ≤ x → x ≤ Re / lam t →
        0 ≤ F t x ∧
        exp (hbL (ρ : ℝ) W B w₀ t x) * F t x ≤
          Cs * a t * δ t ^ 2 * P t ^ (-J) * (bh t / x) ^ ((1 : ℝ) / 2) ∧
        F t x ≤ 2 * Cs * a t / ch * δ t ^ 2 * P t ^ (-J - 2) * x ^ ((3 : ℝ) / 2) ∧
        ∀ v, v ≤ 2 * δ t → 0 ≤ 1 + (w₀ t x - W t + v) / (ρ * B t) →
          exp (w₀ t x) * exp (v + lawRem ρ (B t) (w₀ t x - W t + v)) * F t x ≤
            Cs * exp (2 * 3 ^ (ρ - 1)) * a t * δ t ^ 2 * P t ^ (-J) *
              (bh t / x) ^ ((1 : ℝ) / 2) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  obtain ⟨η, a₀, KB, hη, hthm⟩ := hot_fuel_comparison hρ2 hν0 hν1 hC₁ hC₂ hCy hCW hCPi hCβ hRe
  refine ⟨η, max a₀ 0, KB, hη, le_max_right _ _, ?_⟩
  intro s₀ s₁ a Pi W B bh lam aeff ε CFβ Pid Wd Bd bhd δ P w₀ wt w1 w2 F Ab hPic hWc hBc hbhc
    hlamc haeffc hder hpos hoa hw₀c hprof hasym hFc hFpde hFcap hinner hinit hextra hprofile
    t ht x hx1 hx2
  have hpos' : ∀ t ∈ Icc s₀ s₁, a₀ ≤ a t ∧ 0 < Pi t ∧ 1 ≤ B t ∧ 1 ≤ bh t ∧ 0 < lam t ∧
      lam t ^ 2 = exp (W t - B t) ∧ ε t ≤ 1 := fun t ht => by
    obtain ⟨h1, h2⟩ := hpos t ht
    exact ⟨le_trans (le_max_left _ _) h1, h2⟩
  obtain ⟨hF0, hFbar⟩ := hthm hPic hWc hBc hbhc hlamc haeffc hder hpos' hoa hw₀c hprof hasym hFc
    hFpde hFcap hinner hinit t ht x hx1 hx2
  obtain ⟨ha0, -, hB1, hbh1, -, -, -⟩ := hpos t ht
  have ha : 0 ≤ a t := le_trans (le_max_right _ _) ha0
  obtain ⟨hPi, hδ0, hδ1, hP0, hbh2⟩ := hextra t ht
  obtain ⟨hElow, hy1, hy2⟩ := hprofile t ht x hx1 hx2
  have hbh0 : 0 < bh t := by linarith
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B t := by linarith
  -- `E₀ = e^{w₀}e^{Q_B(y_h)} ≥ E ≥ c_hP²x⁻²`
  have hQ0 : 0 ≤ QBf (ρ : ℝ) (B t) (w₀ t x - W t) :=
    QBf_nonneg (by linarith) hB0 (by nlinarith)
  have hE₀ : exp (hbL (ρ : ℝ) W B w₀ t x) = exp (w₀ t x) * exp (QBf (ρ : ℝ) (B t) (w₀ t x - W t)) := by
    rw [hbL_eq_QBf, exp_add]
  have hE₀low : ch * P t ^ 2 * x⁻¹ ^ 2 ≤ exp (hbL (ρ : ℝ) W B w₀ t x) := by
    rw [hE₀]
    have : 1 ≤ exp (QBf (ρ : ℝ) (B t) (w₀ t x - W t)) := one_le_exp hQ0
    nlinarith [exp_pos (w₀ t x)]
  have hFbar' : F t x ≤ Cs * a t * δ t ^ 2 * P t ^ (-J) * (exp (hbL (ρ : ℝ) W B w₀ t x))⁻¹ *
      (bh t / x) ^ ((1 : ℝ) / 2) := by
    rw [hotBar_eq hx0 hbh0, hPi] at hFbar
    exact hFbar
  obtain ⟨h1, h2⟩ := hot_fuel_reaction hCs ha hP0 hbh0 hbh2 hx1 (exp_pos _) hch hFbar' hE₀low
  refine ⟨hF0, h1, h2, fun v hv hphys => ?_⟩
  -- the crossing estimate
  have hH : 0 ≤ 1 + (w₀ t x - W t) / (ρ * B t) := by
    have hρB : 0 < (ρ : ℝ) * B t := by positivity
    have : -1 / 2 ≤ (w₀ t x - W t) / (ρ * B t) := by
      rw [div_le_div_iff₀ (by norm_num) hρB]; nlinarith
    linarith
  have hE0F : exp (w₀ t x) * exp (lawRem ρ (B t) (w₀ t x - W t)) * F t x ≤
      Cs * a t * δ t ^ 2 * P t ^ (-J) * (bh t / x) ^ ((1 : ℝ) / 2) := by
    rw [lawRem_eq_QBf, ← hE₀]; exact h1
  have hcr := crossing_reaction (by omega : 1 ≤ ρ) hB0 hδ0 hH hphys hv (exp_pos _).le hF0 hE0F
  have hfac := crossing_factor_le hρ hB1 hy1 hy2 hδ0 hδ1
  have hX : 0 ≤ Cs * a t * δ t ^ 2 * P t ^ (-J) * (bh t / x) ^ ((1 : ℝ) / 2) := by positivity
  have he : exp (2 * δ t * (1 + (w₀ t x - W t + 2 * δ t) / (ρ * B t)) ^ (ρ - 1)) ≤
      exp (2 * 3 ^ (ρ - 1)) := exp_le_exp.mpr hfac
  calc exp (w₀ t x) * exp (v + lawRem ρ (B t) (w₀ t x - W t + v)) * F t x
      ≤ exp (2 * δ t * (1 + (w₀ t x - W t + 2 * δ t) / (ρ * B t)) ^ (ρ - 1)) *
          (Cs * a t * δ t ^ 2 * P t ^ (-J) * (bh t / x) ^ ((1 : ℝ) / 2)) := hcr
    _ ≤ exp (2 * 3 ^ (ρ - 1)) * (Cs * a t * δ t ^ 2 * P t ^ (-J) * (bh t / x) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right he hX
    _ = Cs * exp (2 * 3 ^ (ρ - 1)) * a t * δ t ^ 2 * P t ^ (-J) * (bh t / x) ^ ((1 : ℝ) / 2) := by
        ring

end ThermoBlowup
