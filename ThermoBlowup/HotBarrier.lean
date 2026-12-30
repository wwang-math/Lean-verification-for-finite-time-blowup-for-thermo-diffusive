/-
Copyright (c) 2026. All rights reserved.

# The hot fuel barrier as a function (`hotfuelv5:material`, `hotfuelv5:theorem`)

The barrier `F̄ = ΠE₀⁻¹(b_h/x)^{k_f}`, `log E₀ = 𝒲_h + B(H^ρ - 1)`, `H = 1 + (w₀ - 𝒲_h)/(ρB)`,
written as `F̄ = Π exp(-log E₀ + k_f(log b_h - log x))`. Its spatial derivatives are
`F̄_x = F̄ℓ_x`, `F̄_xx = F̄(ℓ_xx + ℓ_x²)` with `ℓ_x = -H^{ρ-1}w₀' - k_f/x`,
`ℓ_xx = k_f/x² - H^{ρ-1}w₀'' - (ρ - 1)(ρB)⁻¹H^{ρ-2}(w₀')²`, and its time derivative at fixed `x`
is `F̄_s = F̄(Π_s/Π - ∂_s log E₀ + k_f(b_h)_s/b_h)`. With the chart rate `B_s = (𝒲_h)_s + 2a_eff`,
`∂_s log E₀ + a_effx∂_x log E₀ = (𝒲_h)_s + B_s{(ρ - 1)(1 - H)H^{ρ-1} - 1} + H^{ρ-1}ℰ_h`,
`ℰ_h = w₀_s + a_eff(xw₀' + 2)` (equation `hotfuelv5:materialidentity`).
-/
import ThermoBlowup.HotSupersolution
import ThermoBlowup.FimiDensity
import ThermoBlowup.ParabolicComparison

open Real Set Filter Topology

namespace ThermoBlowup

section HotBarrier

/-- The hot ratio `H = 1 + (w₀ - 𝒲_h)/(ρB)`. -/
noncomputable def hbH (ρ : ℝ) (W B : ℝ → ℝ) (w₀ : ℝ → ℝ → ℝ) (s x : ℝ) : ℝ :=
  1 + (w₀ s x - W s) / (ρ * B s)

/-- `log E₀ = 𝒲_h + B(H^ρ - 1)`. -/
noncomputable def hbL (ρ : ℝ) (W B : ℝ → ℝ) (w₀ : ℝ → ℝ → ℝ) (s x : ℝ) : ℝ :=
  W s + B s * (hbH ρ W B w₀ s x ^ ρ - 1)

/-- The hot fuel barrier `F̄ = Π exp(-log E₀ + k_f(log b_h - log x))`. -/
noncomputable def hotBar (ρ kf : ℝ) (Pi W B bh : ℝ → ℝ) (w₀ : ℝ → ℝ → ℝ) (s x : ℝ) : ℝ :=
  Pi s * exp (-(hbL ρ W B w₀ s x) + kf * (log (bh s) - log x))

/-- The barrier is `ΠE₀⁻¹(b_h/x)^{k_f}`. -/
lemma hotBar_eq {ρ kf : ℝ} {Pi W B bh : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ} {s x : ℝ} (hx : 0 < x)
    (hbh : 0 < bh s) :
    hotBar ρ kf Pi W B bh w₀ s x = Pi s * (exp (hbL ρ W B w₀ s x))⁻¹ * (bh s / x) ^ kf := by
  unfold hotBar
  rw [exp_add, exp_neg, Real.rpow_def_of_pos (div_pos hbh hx), Real.log_div hbh.ne' hx.ne']
  ring_nf

lemma hotBar_pos {ρ kf : ℝ} {Pi W B bh : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ} {s x : ℝ} (hPi : 0 < Pi s) :
    0 < hotBar ρ kf Pi W B bh w₀ s x := mul_pos hPi (exp_pos _)

lemma hbH_hasDerivAt_x {ρ : ℝ} {W B : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ} {s x w1 : ℝ}
    (hw : HasDerivAt (w₀ s) w1 x) :
    HasDerivAt (fun y => hbH ρ W B w₀ s y) (w1 / (ρ * B s)) x := by
  have h : HasDerivAt (fun y => 1 + (w₀ s y - W s) / (ρ * B s)) (w1 / (ρ * B s)) x :=
    ((hw.sub_const (W s)).div_const (ρ * B s)).const_add 1
  exact h

lemma hbL_hasDerivAt_x {ρ : ℝ} {W B : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ} {s x w1 : ℝ} (hρ : 1 ≤ ρ)
    (hB : B s ≠ 0) (hw : HasDerivAt (w₀ s) w1 x) :
    HasDerivAt (fun y => hbL ρ W B w₀ s y) (hbH ρ W B w₀ s x ^ (ρ - 1) * w1) x := by
  have hρ0 : ρ ≠ 0 := by positivity
  have hH := hbH_hasDerivAt_x (ρ := ρ) (W := W) (B := B) hw
  have hp : HasDerivAt (fun y => hbH ρ W B w₀ s y ^ ρ)
      (w1 / (ρ * B s) * ρ * hbH ρ W B w₀ s x ^ (ρ - 1)) x := hH.rpow_const (Or.inr hρ)
  have hL : HasDerivAt (fun y => W s + B s * (hbH ρ W B w₀ s y ^ ρ - 1))
      (B s * (w1 / (ρ * B s) * ρ * hbH ρ W B w₀ s x ^ (ρ - 1))) x :=
    ((hp.sub_const 1).const_mul (B s)).const_add (W s)
  show HasDerivAt (fun y => W s + B s * (hbH ρ W B w₀ s y ^ ρ - 1)) _ x
  convert hL using 1
  field_simp

/-- The spatial derivative of the barrier: `F̄_x = F̄ℓ_x`, `ℓ_x = -H^{ρ-1}w₀' - k_f/x`. -/
lemma hotBar_hasDerivAt_x {ρ kf : ℝ} {Pi W B bh : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ} {s x w1 : ℝ}
    (hρ : 1 ≤ ρ) (hB : B s ≠ 0) (hx : 0 < x) (hw : HasDerivAt (w₀ s) w1 x) :
    HasDerivAt (fun y => hotBar ρ kf Pi W B bh w₀ s y)
      (hotBar ρ kf Pi W B bh w₀ s x * (-(hbH ρ W B w₀ s x ^ (ρ - 1) * w1) - kf / x)) x := by
  have hL := hbL_hasDerivAt_x (W := W) hρ hB hw
  have hlog : HasDerivAt (fun y => log y) x⁻¹ x := hasDerivAt_log hx.ne'
  have hg : HasDerivAt (fun y => -(hbL ρ W B w₀ s y) + kf * (log (bh s) - log y))
      (-(hbH ρ W B w₀ s x ^ (ρ - 1) * w1) + kf * (0 - x⁻¹)) x :=
    hL.neg.add (((hasDerivAt_const x (log (bh s))).sub hlog).const_mul kf)
  have he : HasDerivAt (fun y => Pi s * exp (-(hbL ρ W B w₀ s y) + kf * (log (bh s) - log y)))
      (Pi s * (exp (-(hbL ρ W B w₀ s x) + kf * (log (bh s) - log x)) *
        (-(hbH ρ W B w₀ s x ^ (ρ - 1) * w1) + kf * (0 - x⁻¹)))) x := hg.exp.const_mul (Pi s)
  show HasDerivAt (fun y => Pi s * exp (-(hbL ρ W B w₀ s y) + kf * (log (bh s) - log y))) _ x
  convert he using 1
  unfold hotBar
  ring

/-- The second spatial derivative of the barrier: `F̄_xx = F̄(ℓ_xx + ℓ_x²)`. -/
lemma hotBar_hasDerivAt_xx {ρ kf : ℝ} {Pi W B bh : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ} {w1 : ℝ → ℝ}
    {s x w2 : ℝ} (hρ : 2 ≤ ρ) (hB : B s ≠ 0) (hx : 0 < x) (hH : 0 < hbH ρ W B w₀ s x)
    (hw : ∀ᶠ y in 𝓝 x, HasDerivAt (w₀ s) (w1 y) y) (hw2 : HasDerivAt w1 w2 x) :
    HasDerivAt (deriv fun y => hotBar ρ kf Pi W B bh w₀ s y)
      (hotBar ρ kf Pi W B bh w₀ s x *
        ((-(hbH ρ W B w₀ s x ^ (ρ - 1) * w1 x) - kf / x) ^ 2 +
          (kf / x ^ 2 - hbH ρ W B w₀ s x ^ (ρ - 1) * w2 -
            (ρ - 1) / (ρ * B s) * hbH ρ W B w₀ s x ^ (ρ - 2) * w1 x ^ 2))) x := by
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : ρ ≠ 0 := by positivity
  have hpos : ∀ᶠ y in 𝓝 x, 0 < y := lt_mem_nhds hx
  have hev : (deriv fun y => hotBar ρ kf Pi W B bh w₀ s y) =ᶠ[𝓝 x]
      fun y => hotBar ρ kf Pi W B bh w₀ s y * (-(hbH ρ W B w₀ s y ^ (ρ - 1) * w1 y) - kf / y) := by
    filter_upwards [hw, hpos] with y hy hy0
    exact (hotBar_hasDerivAt_x hρ1 hB hy0 hy).deriv
  have hw1 : HasDerivAt (w₀ s) (w1 x) x := hw.self_of_nhds
  have hF := hotBar_hasDerivAt_x (kf := kf) (Pi := Pi) (W := W) (bh := bh) hρ1 hB hx hw1
  have hHx := hbH_hasDerivAt_x (ρ := ρ) (W := W) (B := B) hw1
  have hHp : HasDerivAt (fun y => hbH ρ W B w₀ s y ^ (ρ - 1))
      (w1 x / (ρ * B s) * (ρ - 1) * hbH ρ W B w₀ s x ^ (ρ - 1 - 1)) x :=
    hHx.rpow_const (Or.inl hH.ne')
  have hinv : HasDerivAt (fun y => kf / y) (-(kf / x ^ 2)) x := by
    have := (hasDerivAt_inv hx.ne').const_mul kf
    convert this using 1
    · funext y; rw [div_eq_mul_inv]
    · ring
  have hℓ : HasDerivAt (fun y => -(hbH ρ W B w₀ s y ^ (ρ - 1) * w1 y) - kf / y)
      (-(w1 x / (ρ * B s) * (ρ - 1) * hbH ρ W B w₀ s x ^ (ρ - 1 - 1) * w1 x +
        hbH ρ W B w₀ s x ^ (ρ - 1) * w2) - -(kf / x ^ 2)) x :=
    (hHp.mul hw2).neg.sub hinv
  have hprod := hF.mul hℓ
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show ρ - 1 - 1 = ρ - 2 by ring]
  ring

/-- The time derivative of the barrier at fixed `x`. -/
lemma hotBar_hasDerivAt_t {ρ kf : ℝ} {Pi W B bh : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ}
    {s x Pid Wd Bd bhd wt : ℝ} (hρ : 1 ≤ ρ) (hB : B s ≠ 0) (hPi : Pi s ≠ 0) (hbh : 0 < bh s)
    (hPid : HasDerivAt Pi Pid s) (hWd : HasDerivAt W Wd s) (hBd : HasDerivAt B Bd s)
    (hbhd : HasDerivAt bh bhd s) (hwt : HasDerivAt (fun σ => w₀ σ x) wt s) :
    HasDerivAt (fun σ => hotBar ρ kf Pi W B bh w₀ σ x)
      (hotBar ρ kf Pi W B bh w₀ s x * (Pid / Pi s -
        (Wd + Bd * (hbH ρ W B w₀ s x ^ ρ - 1) +
          hbH ρ W B w₀ s x ^ (ρ - 1) * ((wt - Wd) - (w₀ s x - W s) * Bd / B s)) +
        kf * (bhd / bh s))) s := by
  have hρ0 : ρ ≠ 0 := by positivity
  have hden : HasDerivAt (fun σ => ρ * B σ) (ρ * Bd) s := hBd.const_mul ρ
  have hH : HasDerivAt (fun σ => hbH ρ W B w₀ σ x)
      (((wt - Wd) * (ρ * B s) - (w₀ s x - W s) * (ρ * Bd)) / (ρ * B s) ^ 2) s := by
    have h : HasDerivAt (fun σ => 1 + (w₀ σ x - W σ) / (ρ * B σ))
        (((wt - Wd) * (ρ * B s) - (w₀ s x - W s) * (ρ * Bd)) / (ρ * B s) ^ 2) s :=
      ((hwt.sub hWd).div hden (mul_ne_zero hρ0 hB)).const_add 1
    exact h
  have hp : HasDerivAt (fun σ => hbH ρ W B w₀ σ x ^ ρ)
      (((wt - Wd) * (ρ * B s) - (w₀ s x - W s) * (ρ * Bd)) / (ρ * B s) ^ 2 * ρ *
        hbH ρ W B w₀ s x ^ (ρ - 1)) s := hH.rpow_const (Or.inr hρ)
  have hL : HasDerivAt (fun σ => hbL ρ W B w₀ σ x)
      (Wd + (Bd * (hbH ρ W B w₀ s x ^ ρ - 1) + B s *
        (((wt - Wd) * (ρ * B s) - (w₀ s x - W s) * (ρ * Bd)) / (ρ * B s) ^ 2 * ρ *
          hbH ρ W B w₀ s x ^ (ρ - 1)))) s := by
    have h : HasDerivAt (fun σ => W σ + B σ * (hbH ρ W B w₀ σ x ^ ρ - 1))
        (Wd + (Bd * (hbH ρ W B w₀ s x ^ ρ - 1) + B s *
          (((wt - Wd) * (ρ * B s) - (w₀ s x - W s) * (ρ * Bd)) / (ρ * B s) ^ 2 * ρ *
            hbH ρ W B w₀ s x ^ (ρ - 1)))) s := hWd.add (hBd.mul (hp.sub_const 1))
    exact h
  have hg : HasDerivAt (fun σ => -(hbL ρ W B w₀ σ x) + kf * (log (bh σ) - log x))
      (-(Wd + (Bd * (hbH ρ W B w₀ s x ^ ρ - 1) + B s *
        (((wt - Wd) * (ρ * B s) - (w₀ s x - W s) * (ρ * Bd)) / (ρ * B s) ^ 2 * ρ *
          hbH ρ W B w₀ s x ^ (ρ - 1)))) + kf * (bhd / bh s - 0)) s :=
    hL.neg.add (((hbhd.log hbh.ne').sub (hasDerivAt_const s (log x))).const_mul kf)
  have he : HasDerivAt (fun σ => Pi σ * exp (-(hbL ρ W B w₀ σ x) + kf * (log (bh σ) - log x)))
      (Pid * exp (-(hbL ρ W B w₀ s x) + kf * (log (bh s) - log x)) +
        Pi s * (exp (-(hbL ρ W B w₀ s x) + kf * (log (bh s) - log x)) *
          (-(Wd + (Bd * (hbH ρ W B w₀ s x ^ ρ - 1) + B s *
            (((wt - Wd) * (ρ * B s) - (w₀ s x - W s) * (ρ * Bd)) / (ρ * B s) ^ 2 * ρ *
              hbH ρ W B w₀ s x ^ (ρ - 1)))) + kf * (bhd / bh s - 0)))) s :=
    hPid.mul hg.exp
  show HasDerivAt (fun σ => Pi σ * exp (-(hbL ρ W B w₀ σ x) + kf * (log (bh σ) - log x))) _ s
  convert he using 1
  unfold hotBar
  field_simp
  ring

/-- **Equation `hotfuelv5:materialidentity`** in partial derivatives: with `w₀ - 𝒲_h = ρB(H - 1)`,
`H^ρ = HQ` (`Q = H^{ρ-1}`) and the chart rate `B_s = (𝒲_h)_s + 2a_eff`,
`∂_s log E₀ + a_effx∂_x log E₀ = (𝒲_h)_s + B_s{(ρ - 1)(1 - H)Q - 1} + Q(w₀_s + a_eff(xw₀' + 2))`. -/
lemma hb_material {ρ B W w₀ H Q Wd Bd wt aeff x w1 : ℝ} (hB : B ≠ 0)
    (hy : w₀ - W = ρ * B * (H - 1)) (hHρ : H ^ ρ = H * Q) (hrate : Bd = Wd + 2 * aeff) :
    Wd + Bd * (H ^ ρ - 1) + Q * ((wt - Wd) - (w₀ - W) * Bd / B) + aeff * x * (Q * w1) =
      Wd + Bd * ((ρ - 1) * (1 - H) * Q - 1) + Q * (wt + aeff * (x * w1 + 2)) := by
  rw [hHρ, hy, hrate]
  field_simp
  ring

set_option maxHeartbeats 800000 in
/-- **The strict supersolution bracket**: with `k_f = 1/2` and the `o(a)` quantities at most `ηa`,
`η(8 + 2^{ρ-1}) ≤ 1/8`, `|ℓ_xx + ℓ_x²| ≤ C_ℓ ≤ a/8`, the bracket
`Π_s/Π + k_f(b_h)_s/b_h - 𝓜 log E₀ - k_fa_eff - ν(ℓ_xx + ℓ_x²) - ε` is at least `a/4`. -/
lemma hb_bracket {ρ a η ν ε aeff πd bd Wd Bd H Q E Lxx2 Cl : ℝ} (hρ : 2 ≤ ρ) (ha : 0 ≤ a)
    (hη : 0 ≤ η) (hπ : |πd| ≤ η * a) (hbd : |bd| ≤ η * a) (hW : |Wd| ≤ η * a)
    (haeff : |aeff - a| ≤ η * a) (hE : |E| ≤ η * a) (hε : ε ≤ η * a) (hH : 0 ≤ H)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2 ^ (ρ - 1)) (hQH : Q = H ^ (ρ - 1)) (hrate : Bd = Wd + 2 * aeff)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hL : |Lxx2| ≤ Cl) (hηs : η * (8 + 2 ^ (ρ - 1)) ≤ 1 / 8)
    (hCl : 8 * Cl ≤ a) :
    a / 4 ≤ πd + 1 / 2 * bd - (Wd + Bd * ((ρ - 1) * (1 - H) * Q - 1) + Q * E) -
      1 / 2 * aeff - ν * Lxx2 - ε := by
  have hρ1 : 1 < ρ := by linarith
  have hk := k_rho_bound hρ1 hH
  rw [← hQH] at hk
  have hk2 : (1 - 1 / ρ) ^ ρ ≤ 1 / 2 := by
    have h1 := k_rho_lt hρ1
    have h2 : Real.exp (-1) < 1 / 2 := by
      have h3 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-1)]
    linarith
  set k := (1 - 1 / ρ) ^ ρ with hkdef
  have hηa : 0 ≤ η * a := mul_nonneg hη ha
  have hη2 : η * 2 ^ (ρ - 1) ≤ 1 / 8 := by
    have : 0 ≤ η * 8 := by positivity
    nlinarith
  have hη1 : η ≤ 1 / 64 := by
    have : 0 ≤ η * 2 ^ (ρ - 1) := mul_nonneg hη (by positivity)
    nlinarith
  have hW' := abs_le.mp hW
  have ha' := abs_le.mp haeff
  have hBd : (2 - 3 * η) * a ≤ Bd := by rw [hrate]; nlinarith
  have hBd0 : 0 ≤ Bd := le_trans (mul_nonneg (by linarith) ha) hBd
  -- `-B_s(Q_ρ - 1) ≥ (2 - 3η)a(1 - k)`
  have h1 : Bd * (1 - k) ≤ Bd * (1 - (ρ - 1) * (1 - H) * Q) :=
    mul_le_mul_of_nonneg_left (by linarith) hBd0
  have h2 : (2 - 3 * η) * a * (1 - k) ≤ Bd * (1 - k) :=
    mul_le_mul_of_nonneg_right hBd (by linarith)
  have hk0 : 0 ≤ k := Real.rpow_nonneg (by
    have : 1 / ρ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith) _
  have h3 : a ≤ (2 - 3 * η) * a * (1 - k) + 3 * η * a := by
    nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - 2 * k), mul_nonneg (mul_nonneg hη ha) hk0]
  have hQE : |Q * E| ≤ 2 ^ (ρ - 1) * (η * a) := by
    rw [abs_mul, abs_of_nonneg hQ0]
    exact mul_le_mul hQ hE (abs_nonneg _) (by positivity)
  have hνL : |ν * Lxx2| ≤ Cl := by
    rw [abs_mul, abs_of_nonneg hν0]
    calc ν * |Lxx2| ≤ 1 * Cl := mul_le_mul hν1 hL (abs_nonneg _) zero_le_one
      _ = Cl := one_mul _
  have hQE' := abs_le.mp hQE
  have hνL' := abs_le.mp hνL
  have hπ' := abs_le.mp hπ
  have hbd' := abs_le.mp hbd
  have hcomb : η * (8 + 2 ^ (ρ - 1)) * a ≤ 1 / 8 * a := mul_le_mul_of_nonneg_right hηs ha
  have e1 : η * (8 + 2 ^ (ρ - 1)) * a = 8 * (η * a) + 2 ^ (ρ - 1) * (η * a) := by ring
  have e2 : Bd * ((ρ - 1) * (1 - H) * Q - 1) = -(Bd * (1 - (ρ - 1) * (1 - H) * Q)) := by ring
  have e3 : |aeff - a| = |aeff - a| := rfl
  rw [e2]
  linarith

/-- **The outer boundary of the hot fuel comparison** (proof of Theorem `hotfuelv5:theorem`): at
`X_e = R_e/λ`, `λ² = e^{𝒲_h - B}`, if `-B ≤ y_h ≤ -B + C_ya ≤ 0`, `|𝒲_h| ≤ C_Wa`, `log Π ≥ -C_Πa`,
`b_h ≥ 1`, `log(C_Fβ) ≤ C_βa` and `B ≥ K_Ba` with `K_B` large, then `F̄(X_e) ≥ C_Fβ`: indeed
`log F̄(X_e) ≥ {1 - (1 - 1/ρ)^ρ - k_f/2}B - O(a)`. -/
lemma hotBar_outer {ρ Cy CW CPi Cβ Re : ℝ} (hρ : 2 ≤ ρ) (hCy : 0 ≤ Cy) (hCW : 0 ≤ CW)
    (hCPi : 0 ≤ CPi) (hCβ : 0 ≤ Cβ) (hRe : 0 < Re) :
    ∃ KB : ℝ, 0 ≤ KB ∧ ∀ {Pi W B bh lam : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ} {s a CFβ : ℝ},
      1 ≤ a → 0 < Pi s → 0 < lam s → lam s ^ 2 = exp (W s - B s) → 1 ≤ bh s →
      -B s ≤ w₀ s (Re / lam s) - W s → w₀ s (Re / lam s) - W s ≤ -B s + Cy * a →
      Cy * a ≤ B s → |W s| ≤ CW * a → -(CPi * a) ≤ log (Pi s) → 0 < CFβ → log CFβ ≤ Cβ * a →
      KB * a ≤ B s →
      CFβ ≤ hotBar ρ (1 / 2) Pi W B bh w₀ s (Re / lam s) := by
  refine ⟨4 * (CPi + 2 * CW + Cy + Cβ + |log Re| + 1), by positivity, ?_⟩
  intro Pi W B bh lam w₀ s a CFβ ha hPi hlam hchart hbh hy1 hy2 hCyB hW hPi' hCF hCFβ hKB
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : 1 < ρ := by linarith
  have hB0 : 0 < B s := by
    have : 0 ≤ 4 * (CPi + 2 * CW + Cy + Cβ + |log Re| + 1) * a - 4 * a := by
      have := abs_nonneg (log Re); nlinarith
    linarith
  have hρB : 0 < ρ * B s := mul_pos hρ0 hB0
  set Xe := Re / lam s with hXe
  set H := hbH ρ W B w₀ s Xe with hHdef
  have hy0 : 1 - 1 / ρ ≤ H := by
    rw [hHdef]; unfold hbH
    have : -(1 / ρ) ≤ (w₀ s Xe - W s) / (ρ * B s) := by
      rw [le_div_iff₀ hρB]; field_simp; linarith
    linarith
  have hH1 : H ≤ 1 := by
    rw [hHdef]; unfold hbH
    have : (w₀ s Xe - W s) / (ρ * B s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hρB.le
    linarith
  have hyρ : 0 < 1 - 1 / ρ := by rw [sub_pos, div_lt_one hρ0]; exact hρ1
  -- `B(H^ρ - k) ≤ C_ya`
  have hHk : B s * (H ^ ρ - (1 - 1 / ρ) ^ ρ) ≤ Cy * a := by
    have hm := rpow_sub_rpow_le_mul hyρ hy0 hρ1.le
    have hp : H ^ (ρ - 1) ≤ 1 := Real.rpow_le_one (by linarith) hH1 (by linarith)
    have hd : H - (1 - 1 / ρ) = (w₀ s Xe - W s + B s) / (ρ * B s) := by
      rw [hHdef]; unfold hbH; field_simp; ring
    have hd0 : 0 ≤ H - (1 - 1 / ρ) := by linarith
    have h1 : H ^ ρ - (1 - 1 / ρ) ^ ρ ≤ ρ * (H - (1 - 1 / ρ)) := by
      calc H ^ ρ - (1 - 1 / ρ) ^ ρ ≤ ρ * H ^ (ρ - 1) * (H - (1 - 1 / ρ)) := hm
        _ ≤ ρ * 1 * (H - (1 - 1 / ρ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hρ0.le) hd0
        _ = ρ * (H - (1 - 1 / ρ)) := by ring
    have h2 : B s * (ρ * (H - (1 - 1 / ρ))) = w₀ s Xe - W s + B s := by
      rw [hd]; field_simp
    calc B s * (H ^ ρ - (1 - 1 / ρ) ^ ρ) ≤ B s * (ρ * (H - (1 - 1 / ρ))) :=
          mul_le_mul_of_nonneg_left h1 hB0.le
      _ = w₀ s Xe - W s + B s := h2
      _ ≤ Cy * a := by linarith
  have hk2 : (1 - 1 / ρ) ^ ρ ≤ 1 / 2 := by
    have h1 := k_rho_lt hρ1
    have h2 : Real.exp (-1) < 1 / 2 := by
      have h3 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-1)]
    linarith
  -- `log X_e = log R_e + (B - 𝒲_h)/2`
  have hlogXe : log Xe = log Re + (B s - W s) / 2 := by
    have h1 : log (lam s) = (W s - B s) / 2 := by
      have := congrArg log hchart
      rw [Real.log_pow, Real.log_exp] at this
      push_cast at this
      linarith
    rw [hXe, Real.log_div hRe.ne' hlam.ne', h1]; ring
  have hlogbh : 0 ≤ log (bh s) := Real.log_nonneg hbh
  -- the exponent
  have hexp : log CFβ ≤ log (Pi s) + (-(hbL ρ W B w₀ s Xe) + 1 / 2 * (log (bh s) - log Xe)) := by
    unfold hbL
    rw [← hHdef, hlogXe]
    have hW' := abs_le.mp hW
    have hlr := abs_nonneg (log Re)
    have hlr' := neg_abs_le (log Re)
    have e1 : log (Pi s) + (-(W s + B s * (H ^ ρ - 1)) +
        1 / 2 * (log (bh s) - (log Re + (B s - W s) / 2))) =
        log (Pi s) - 3 / 4 * W s - B s * (H ^ ρ - (1 - 1 / ρ) ^ ρ) +
          B s * (3 / 4 - (1 - 1 / ρ) ^ ρ) + 1 / 2 * log (bh s) - 1 / 2 * log Re := by ring
    have e2 : B s * (1 / 4) ≤ B s * (3 / 4 - (1 - 1 / ρ) ^ ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) hB0.le
    have e4 : (CPi + 2 * CW + Cy + Cβ + |log Re| + 1) * a =
        CPi * a + 2 * (CW * a) + Cy * a + Cβ * a + |log Re| * a + a := by ring
    have e5 : |log Re| / 2 ≤ |log Re| * a := by nlinarith
    have e6 : 4 * (CPi + 2 * CW + Cy + Cβ + |log Re| + 1) * a =
        4 * ((CPi + 2 * CW + Cy + Cβ + |log Re| + 1) * a) := by ring
    rw [e1]
    have hCWa : 0 ≤ CW * a := mul_nonneg hCW (by linarith)
    linarith [hW'.1, hW'.2, le_abs_self (log Re)]
  unfold hotBar
  rw [← Real.exp_log hCF, ← Real.exp_log hPi, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hexp

/-- `|ℓ_xx + ℓ_x²| ≤ C_ℓ` from `|w₀'| ≤ C₁/x`, `|w₀''| ≤ C₂/x²`, `0 ≤ H ≤ 2`, `B ≥ 1`, `x ≥ 1`. -/
lemma hb_Lxx2_bound {ρ B H Q x w1 w2 C₁ C₂ : ℝ} (hρ : 2 ≤ ρ) (hB : 1 ≤ B) (hH0 : 0 ≤ H)
    (hH2 : H ≤ 2) (hQ : Q = H ^ (ρ - 1)) (hx : 1 ≤ x) (hw1 : |w1| ≤ C₁ / x)
    (hw2 : |w2| ≤ C₂ / x ^ 2) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    |(-(Q * w1) - 1 / 2 / x) ^ 2 + (1 / 2 / x ^ 2 - Q * w2 -
      (ρ - 1) / (ρ * B) * H ^ (ρ - 2) * w1 ^ 2)| ≤
      (2 ^ (ρ - 1) * C₁ + 1 / 2) ^ 2 + 1 / 2 + 2 ^ (ρ - 1) * C₂ + 2 ^ (ρ - 2) * C₁ ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact Real.rpow_nonneg hH0 _
  have hQ2 : Q ≤ 2 ^ (ρ - 1) := by rw [hQ]; exact Real.rpow_le_rpow hH0 hH2 (by linarith)
  have hH2' : H ^ (ρ - 2) ≤ 2 ^ (ρ - 2) := Real.rpow_le_rpow hH0 hH2 (by linarith)
  have hH20 : 0 ≤ H ^ (ρ - 2) := Real.rpow_nonneg hH0 _
  have hinv : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
  have hinv2 : 1 / x ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hw1' : |w1| ≤ C₁ := hw1.trans (by
    rw [div_le_iff₀ hx0]; nlinarith)
  have hw2' : |w2| ≤ C₂ := hw2.trans (by
    rw [div_le_iff₀ (by positivity)]
    have hx2 : 0 ≤ x ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg hC₂ hx2])
  have hρB : (ρ - 1) / (ρ * B) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hρB0 : 0 ≤ (ρ - 1) / (ρ * B) := div_nonneg (by linarith) (by positivity)
  have hX : |-(Q * w1) - 1 / 2 / x| ≤ 2 ^ (ρ - 1) * C₁ + 1 / 2 := by
    have h1 : |Q * w1| ≤ 2 ^ (ρ - 1) * C₁ := by
      rw [abs_mul, abs_of_nonneg hQ0]; exact mul_le_mul hQ2 hw1' (abs_nonneg _) (by positivity)
    have h2 : |1 / 2 / x| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity), div_div, div_le_iff₀ (by positivity)]; nlinarith
    calc |-(Q * w1) - 1 / 2 / x| ≤ |Q * w1| + |1 / 2 / x| := by
          rw [show -(Q * w1) - 1 / 2 / x = -(Q * w1 + 1 / 2 / x) by ring, abs_neg]
          exact abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  have hX2 : (-(Q * w1) - 1 / 2 / x) ^ 2 ≤ (2 ^ (ρ - 1) * C₁ + 1 / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hX 2
  have hY : |1 / 2 / x ^ 2 - Q * w2 - (ρ - 1) / (ρ * B) * H ^ (ρ - 2) * w1 ^ 2| ≤
      1 / 2 + 2 ^ (ρ - 1) * C₂ + 2 ^ (ρ - 2) * C₁ ^ 2 := by
    have h1 : |1 / 2 / x ^ 2| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity), div_div, div_le_iff₀ (by positivity)]; nlinarith
    have h2 : |Q * w2| ≤ 2 ^ (ρ - 1) * C₂ := by
      rw [abs_mul, abs_of_nonneg hQ0]; exact mul_le_mul hQ2 hw2' (abs_nonneg _) (by positivity)
    have hw1sq : w1 ^ 2 ≤ C₁ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw1' 2
    have h3 : |(ρ - 1) / (ρ * B) * H ^ (ρ - 2) * w1 ^ 2| ≤ 2 ^ (ρ - 2) * C₁ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      calc (ρ - 1) / (ρ * B) * H ^ (ρ - 2) * w1 ^ 2 ≤ 1 * 2 ^ (ρ - 2) * C₁ ^ 2 :=
            mul_le_mul (mul_le_mul hρB hH2' hH20 zero_le_one) hw1sq (sq_nonneg _) (by positivity)
        _ = 2 ^ (ρ - 2) * C₁ ^ 2 := by ring
    calc |1 / 2 / x ^ 2 - Q * w2 - (ρ - 1) / (ρ * B) * H ^ (ρ - 2) * w1 ^ 2|
        ≤ |1 / 2 / x ^ 2| + |Q * w2| + |(ρ - 1) / (ρ * B) * H ^ (ρ - 2) * w1 ^ 2| := by
          have := abs_sub (1 / 2 / x ^ 2 - Q * w2) ((ρ - 1) / (ρ * B) * H ^ (ρ - 2) * w1 ^ 2)
          have := abs_sub (1 / 2 / x ^ 2) (Q * w2)
          linarith
      _ ≤ _ := add_le_add (add_le_add h1 h2) h3
  calc |(-(Q * w1) - 1 / 2 / x) ^ 2 + (1 / 2 / x ^ 2 - Q * w2 -
        (ρ - 1) / (ρ * B) * H ^ (ρ - 2) * w1 ^ 2)|
      ≤ |(-(Q * w1) - 1 / 2 / x) ^ 2| + |1 / 2 / x ^ 2 - Q * w2 -
        (ρ - 1) / (ρ * B) * H ^ (ρ - 2) * w1 ^ 2| := abs_add_le _ _
    _ ≤ (2 ^ (ρ - 1) * C₁ + 1 / 2) ^ 2 + (1 / 2 + 2 ^ (ρ - 1) * C₂ + 2 ^ (ρ - 2) * C₁ ^ 2) :=
        add_le_add (by rw [abs_of_nonneg (sq_nonneg _)]; exact hX2) hY
    _ = _ := by ring

set_option maxHeartbeats 8000000 in
/-- **Theorem `hotfuelv5:theorem`, as stated.** On `[s₀, s₁]`, let the chart functions
`Π = C_*aδ²P_b^{-J}`, `𝒲_h`, `B`, `b_h`, `λ`, `a_eff` be continuous, differentiable on `(s₀, s₁]`
with the chart rate `B_s = (𝒲_h)_s + 2a_eff` and `λ² = e^{𝒲_h - B}`; let the `o(a)` quantities
`Π_s/Π`, `(b_h)_s/b_h`, `(𝒲_h)_s`, `a_eff - a`, `ε`, `ℰ_h = w₀_s + a_eff(xw₀' + 2)` be at most `ηa`
(the explicit forms of the profile and chart bounds), with `|w₀'| ≤ C₁/x`, `|w₀''| ≤ C₂/x²`, the
scalar range `-B ≤ w₀ - 𝒲_h ≤ B`, `B, b_h ≥ 1`, `ε ≤ 1`; and let the hot comparison at
`X_e = R_e/λ` give `-B ≤ y_h(X_e) ≤ -B + C_ya`, with `|𝒲_h| ≤ C_Wa`, `log Π ≥ -C_Πa`,
`log(C_Fβ) ≤ C_βa` and `B ≥ K_Ba` (`B/a → ∞`). For a nonnegative classical solution of the raw fuel
equation `𝓕_s = ν𝓕_xx - a_effx𝓕_x + (ε - 𝒜)𝓕` (`𝒜 ≥ 0`) on `b_h ≤ x ≤ X_e` with the physical
fuel cap `0 ≤ 𝓕 ≤ C_Fβ`, the inner data `𝓕(s, b_h) ≤ F̄(s, b_h)` and the initial data
`𝓕(s₀) ≤ F̄(s₀)`: `0 ≤ 𝓕 ≤ F̄` on `b_h ≤ x ≤ X_e`, uniformly in the length of the time interval
(`a ≥ a₀`). The outer boundary is dominated by the fuel cap (`hotBar_outer`); no outer data is
assumed. -/
theorem hot_fuel_comparison {ρ ν C₁ C₂ Cy CW CPi Cβ Re : ℝ} (hρ : 2 ≤ ρ) (hν0 : 0 < ν)
    (hν1 : ν ≤ 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCy : 0 ≤ Cy) (hCW : 0 ≤ CW) (hCPi : 0 ≤ CPi)
    (hCβ : 0 ≤ Cβ) (hRe : 0 < Re) :
    ∃ η a₀ KB : ℝ, 0 < η ∧ ∀ {s₀ s₁ : ℝ} {a Pi W B bh lam aeff ε CFβ Pid Wd Bd bhd : ℝ → ℝ}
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
      (∀ t ∈ Icc s₀ s₁, F t (bh t) ≤ hotBar ρ (1 / 2) Pi W B bh w₀ t (bh t)) →
      (∀ x, bh s₀ ≤ x → x ≤ Re / lam s₀ → F s₀ x ≤ hotBar ρ (1 / 2) Pi W B bh w₀ s₀ x) →
      ∀ t ∈ Icc s₀ s₁, ∀ x, bh t ≤ x → x ≤ Re / lam t →
        0 ≤ F t x ∧ F t x ≤ hotBar ρ (1 / 2) Pi W B bh w₀ t x := by
  obtain ⟨KB, hKB, hout⟩ := hotBar_outer hρ hCy hCW hCPi hCβ hRe
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have h2ρ : 0 < (2 : ℝ) ^ (ρ - 1) := by positivity
  obtain ⟨Cl, hCldef⟩ : ∃ Cl : ℝ, Cl = (2 ^ (ρ - 1) * C₁ + 1 / 2) ^ 2 + 1 / 2 +
      2 ^ (ρ - 1) * C₂ + 2 ^ (ρ - 2) * C₁ ^ 2 := ⟨_, rfl⟩
  have hCl0 : 0 ≤ Cl := by rw [hCldef]; positivity
  refine ⟨1 / (8 * (8 + 2 ^ (ρ - 1))), 8 * Cl + 1, KB, by positivity, ?_⟩
  intro s₀ s₁ a Pi W B bh lam aeff ε CFβ Pid Wd Bd bhd w₀ wt w1 w2 F Ab hPic hWc hBc hbhc hlamc
    haeffc hder hpos hoa hw₀c hprof hasym hFc hFpde hFcap hinner hinit
  rcases lt_or_ge s₁ s₀ with h01 | h01
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.mpr h01)
  -- the clamped endpoints
  set cl : ℝ → ℝ := fun t => max s₀ (min t s₁) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclI : ∀ t, cl t ∈ Icc s₀ s₁ := fun t =>
    ⟨le_max_left _ _, max_le h01 (min_le_right _ _)⟩
  have hclid : ∀ t ∈ Icc s₀ s₁, cl t = t := fun t ht => by
    simp only [hcl, min_eq_left ht.2, max_eq_right ht.1]
  have hℓc : Continuous fun t => bh (cl t) := hbhc.comp_continuous hclc hclI
  have hlamcl : Continuous fun t => lam (cl t) := hlamc.comp_continuous hclc hclI
  have hrc : Continuous fun t => Re / lam (cl t) :=
    continuous_const.div hlamcl fun t => (hpos (cl t) (hclI t)).2.2.2.2.1.ne'
  have hℓeq : ∀ t ∈ Icc s₀ s₁, bh (cl t) = bh t := fun t ht => by rw [hclid t ht]
  have hreq : ∀ t ∈ Icc s₀ s₁, Re / lam (cl t) = Re / lam t := fun t ht => by rw [hclid t ht]
  have hIoc : ∀ t ∈ Ioc s₀ s₁, t ∈ Icc s₀ s₁ := fun t ht => ⟨ht.1.le, ht.2⟩
  have hreg : {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ bh (cl p.1) ≤ p.2 ∧ p.2 ≤ Re / lam (cl p.1)} =
      {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ bh p.1 ≤ p.2 ∧ p.2 ≤ Re / lam p.1} := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, hℓeq p.1 h1 ▸ h2, hreq p.1 h1 ▸ h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, (hℓeq p.1 h1).symm ▸ h2, (hreq p.1 h1).symm ▸ h3⟩
  -- the drift is bounded on the region
  have hbnd : ∃ M, ∀ t ∈ Icc s₀ s₁, |aeff t| * (Re / lam t) ≤ M := by
    have hcont : ContinuousOn (fun t => |aeff t| * (Re / lam t)) (Icc s₀ s₁) :=
      haeffc.abs.mul (continuousOn_const.div hlamc fun t ht => (hpos t ht).2.2.2.2.1.ne')
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨M, fun t ht => ?_⟩
    have h := hM t ht
    rw [Real.norm_eq_abs] at h
    exact le_trans (le_abs_self _) h
  obtain ⟨Mb, hMb⟩ := hbnd
  have hbB : ∀ t ∈ Ioc s₀ s₁, ∀ x, bh (cl t) < x → x < Re / lam (cl t) → |aeff t * x| ≤ Mb := by
    intro t ht x hx1 hx2
    rw [hℓeq t (hIoc t ht)] at hx1
    rw [hreq t (hIoc t ht)] at hx2
    have hx0 : 0 ≤ x := by linarith [(hpos t (hIoc t ht)).2.2.2.1]
    rw [abs_mul, abs_of_nonneg hx0]
    exact le_trans (mul_le_mul_of_nonneg_left hx2.le (abs_nonneg _)) (hMb t (hIoc t ht))
  -- continuity of the barrier on the region
  have hBarc : ContinuousOn (Function.uncurry fun t x => hotBar ρ (1 / 2) Pi W B bh w₀ t x)
      {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ bh (cl p.1) ≤ p.2 ∧ p.2 ≤ Re / lam (cl p.1)} := by
    rw [hreg]
    set S := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ bh p.1 ≤ p.2 ∧ p.2 ≤ Re / lam p.1} with hS
    have hS1 : ∀ p ∈ S, p.1 ∈ Icc s₀ s₁ := fun p hp => hp.1
    have hc1 : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc s₀ s₁) → ContinuousOn (fun p : ℝ × ℝ => g p.1) S :=
      fun hg => hg.comp continuous_fst.continuousOn hS1
    have hBne : ∀ p ∈ S, ρ * B p.1 ≠ 0 := fun p hp =>
      (mul_pos hρ0 (by linarith [(hpos p.1 hp.1).2.2.1])).ne'
    have hH : ContinuousOn (fun p : ℝ × ℝ => 1 + (w₀ p.1 p.2 - W p.1) / (ρ * B p.1)) S :=
      continuousOn_const.add ((hw₀c.sub (hc1 hWc)).div (continuousOn_const.mul (hc1 hBc)) hBne)
    have hL : ContinuousOn (fun p : ℝ × ℝ =>
        W p.1 + B p.1 * ((1 + (w₀ p.1 p.2 - W p.1) / (ρ * B p.1)) ^ ρ - 1)) S :=
      (hc1 hWc).add ((hc1 hBc).mul ((hH.rpow_const fun _ _ => Or.inr hρ0.le).sub continuousOn_const))
    have hlogbh : ContinuousOn (fun p : ℝ × ℝ => log (bh p.1)) S :=
      (hc1 hbhc).log fun p hp => (by linarith [(hpos p.1 hp.1).2.2.2.1] : (0 : ℝ) < bh p.1).ne'
    have hlogx : ContinuousOn (fun p : ℝ × ℝ => log p.2) S :=
      continuous_snd.continuousOn.log fun p hp =>
        (by linarith [(hpos p.1 hp.1).2.2.2.1, hp.2.1] : (0 : ℝ) < p.2).ne'
    have e : (Function.uncurry fun t x => hotBar ρ (1 / 2) Pi W B bh w₀ t x) = fun p : ℝ × ℝ =>
        Pi p.1 * exp (-(W p.1 + B p.1 * ((1 + (w₀ p.1 p.2 - W p.1) / (ρ * B p.1)) ^ ρ - 1)) +
          1 / 2 * (log (bh p.1) - log p.2)) := by
      funext p; simp only [Function.uncurry, hotBar, hbL, hbH]
    rw [e]
    exact (hc1 hPic).mul ((hL.neg.add (continuousOn_const.mul (hlogbh.sub hlogx))).rexp)
  -- the pointwise derivative data of the barrier in the interior
  have hbar : ∀ t ∈ Ioc s₀ s₁, ∀ x, bh t < x → x < Re / lam t →
      HasDerivAt (fun σ => hotBar ρ (1 / 2) Pi W B bh w₀ σ x)
        (hotBar ρ (1 / 2) Pi W B bh w₀ t x * (Pid t / Pi t -
          (Wd t + Bd t * (hbH ρ W B w₀ t x ^ ρ - 1) +
            hbH ρ W B w₀ t x ^ (ρ - 1) * ((wt t x - Wd t) - (w₀ t x - W t) * Bd t / B t)) +
          1 / 2 * (bhd t / bh t))) t ∧
      HasDerivAt (fun y => hotBar ρ (1 / 2) Pi W B bh w₀ t y)
        (hotBar ρ (1 / 2) Pi W B bh w₀ t x *
          (-(hbH ρ W B w₀ t x ^ (ρ - 1) * w1 t x) - 1 / 2 / x)) x ∧
      HasDerivAt (deriv fun y => hotBar ρ (1 / 2) Pi W B bh w₀ t y)
        (hotBar ρ (1 / 2) Pi W B bh w₀ t x *
          ((-(hbH ρ W B w₀ t x ^ (ρ - 1) * w1 t x) - 1 / 2 / x) ^ 2 +
            (1 / 2 / x ^ 2 - hbH ρ W B w₀ t x ^ (ρ - 1) * w2 t x -
              (ρ - 1) / (ρ * B t) * hbH ρ W B w₀ t x ^ (ρ - 2) * w1 t x ^ 2))) x := by
    intro t ht x hx1 hx2
    obtain ⟨hPid, hWd, hBd, hbhd, -⟩ := hder t ht
    obtain ⟨-, hPi0, hB1, hbh1, -, -, -⟩ := hpos t (hIoc t ht)
    obtain ⟨hwt, hw1, hw2, hy1, -, -, -, -⟩ := hprof t ht x hx1 hx2
    have hB0 : B t ≠ 0 := by positivity
    have hx0 : 0 < x := by linarith
    have hHpos : 0 < hbH ρ W B w₀ t x := by
      unfold hbH
      have : -(1 / ρ) ≤ (w₀ t x - W t) / (ρ * B t) := by
        rw [le_div_iff₀ (by positivity)]; field_simp; linarith
      have : 1 / ρ < 1 := by rw [div_lt_one hρ0]; linarith
      linarith
    have hev : ∀ᶠ y in 𝓝 x, HasDerivAt (w₀ t) (w1 t y) y := by
      filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
      exact (hprof t ht y hy.1 hy.2).2.1
    refine ⟨hotBar_hasDerivAt_t hρ1 hB0 hPi0.ne' (by linarith) hPid hWd hBd hbhd hwt,
      hotBar_hasDerivAt_x hρ1 hB0 hx0 hw1, ?_⟩
    exact hotBar_hasDerivAt_xx (kf := 1 / 2) hρ hB0 hx0 hHpos hev hw2
  -- the comparison principle
  have key := semilinear_comparison_interval (t₀ := s₀) (t₁ := s₁) (L := 1) (D := 1) (B := Mb)
    hℓc hrc (w₁ := F) (w₂ := fun t x => hotBar ρ (1 / 2) Pi W B bh w₀ t x) (d := fun _ _ => ν)
    (b := fun t x => aeff t * x) (f := fun t _ w => ε t * w) (hreg ▸ hFc) hBarc
    (fun t ht x hx1 hx2 => (hFpde t ht x (hℓeq t (hIoc t ht) ▸ hx1)
      (hreq t (hIoc t ht) ▸ hx2)).1)
    (fun t ht x hx1 hx2 => (hbar t ht x (hℓeq t (hIoc t ht) ▸ hx1)
      (hreq t (hIoc t ht) ▸ hx2)).1.differentiableAt)
    (fun t ht x hx1 hx2 => (hFpde t ht x (hℓeq t (hIoc t ht) ▸ hx1)
      (hreq t (hIoc t ht) ▸ hx2)).2.1)
    (fun t ht x hx1 hx2 => (hbar t ht x (hℓeq t (hIoc t ht) ▸ hx1)
      (hreq t (hIoc t ht) ▸ hx2)).2.1.differentiableAt)
    (fun t ht x hx1 hx2 => (hFpde t ht x (hℓeq t (hIoc t ht) ▸ hx1)
      (hreq t (hIoc t ht) ▸ hx2)).2.2.1)
    (fun t ht x hx1 hx2 => (hbar t ht x (hℓeq t (hIoc t ht) ▸ hx1)
      (hreq t (hIoc t ht) ▸ hx2)).2.2.differentiableAt)
    (fun t _ x _ _ => ⟨hν0.le, hν1⟩) hbB ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht x hx1 hx2
    exact ⟨(hFcap t ht x hx1 hx2).1, key t ht x ((hℓeq t ht).symm ▸ hx1) ((hreq t ht).symm ▸ hx2)⟩
  · -- the fuel is a subsolution after dropping the absorption
    intro t ht x hx1 hx2
    rw [hℓeq t (hIoc t ht)] at hx1
    rw [hreq t (hIoc t ht)] at hx2
    obtain ⟨-, -, -, hpde, hAb⟩ := hFpde t ht x hx1 hx2
    have hF0 := (hFcap t (hIoc t ht) x hx1.le hx2.le).1
    have : 0 ≤ Ab t x * F t x := mul_nonneg hAb hF0
    show deriv (fun s => F s x) t - ν * deriv (deriv (F t)) x + aeff t * x * deriv (F t) x ≤
      ε t * F t x
    rw [hpde]; nlinarith
  · -- the barrier is a strict supersolution
    intro t ht x hx1 hx2
    rw [hℓeq t (hIoc t ht)] at hx1
    rw [hreq t (hIoc t ht)] at hx2
    obtain ⟨hd1, hd2, hd3⟩ := hbar t ht x hx1 hx2
    obtain ⟨-, -, -, -, hrate⟩ := hder t ht
    obtain ⟨ha₀, hPi0, hB1, hbh1, -, -, -⟩ := hpos t (hIoc t ht)
    obtain ⟨hπ, hbd, hWd, haeff, hε⟩ := hoa t ht
    obtain ⟨-, -, -, hy1, hy2, hb1, hb2, hE⟩ := hprof t ht x hx1 hx2
    have hx1' : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hB0 : B t ≠ 0 := by positivity
    have hρB : 0 < ρ * B t := by positivity
    set H := hbH ρ W B w₀ t x with hHdef
    have hH0 : 0 < H := by
      rw [hHdef]; unfold hbH
      have : -(1 / ρ) ≤ (w₀ t x - W t) / (ρ * B t) := by
        rw [le_div_iff₀ hρB]; field_simp; linarith
      have : 1 / ρ < 1 := by rw [div_lt_one hρ0]; linarith
      linarith
    have hH2 : H ≤ 2 := by
      rw [hHdef]; unfold hbH
      have : (w₀ t x - W t) / (ρ * B t) ≤ 1 := by
        rw [div_le_one hρB]; nlinarith
      linarith
    set Q := H ^ (ρ - 1) with hQdef
    have hQ0 : 0 ≤ Q := Real.rpow_nonneg hH0.le _
    have hQ2 : Q ≤ 2 ^ (ρ - 1) := Real.rpow_le_rpow hH0.le hH2 (by linarith)
    have hHρ : H ^ ρ = H * Q := by
      rw [hQdef, show ρ = 1 + (ρ - 1) by ring, Real.rpow_add hH0, Real.rpow_one]; ring_nf
    have hy : w₀ t x - W t = ρ * B t * (H - 1) := by
      rw [hHdef]; unfold hbH; field_simp; ring
    have hmat := hb_material (wt := wt t x) (aeff := aeff t) (x := x) (w1 := w1 t x) hB0 hy hHρ hrate
    have hLb := hb_Lxx2_bound hρ hB1 hH0.le hH2 hQdef hx1' hb1 hb2 hC₁ hC₂
    rw [← hCldef] at hLb
    have ha₀' : 8 * Cl ≤ a t := by linarith
    have hηs : (1 : ℝ) / (8 * (8 + 2 ^ (ρ - 1))) * (8 + 2 ^ (ρ - 1)) ≤ 1 / 8 :=
      le_of_eq (by field_simp)
    have ha0 : 0 ≤ a t := by linarith
    have hbr := hb_bracket (ν := ν) hρ ha0 (by positivity) hπ hbd hWd haeff hE hε hH0.le hQ0 hQ2
      hQdef hrate hν0.le hν1 hLb hηs ha₀'
    have hFb := hotBar_pos (ρ := ρ) (kf := 1 / 2) (W := W) (B := B) (bh := bh) (w₀ := w₀)
      (x := x) hPi0
    set Fb := hotBar ρ (1 / 2) Pi W B bh w₀ t x with hFbdef
    show ε t * Fb ≤ deriv (fun s => hotBar ρ (1 / 2) Pi W B bh w₀ s x) t -
      ν * deriv (deriv fun y => hotBar ρ (1 / 2) Pi W B bh w₀ t y) x +
      aeff t * x * deriv (fun y => hotBar ρ (1 / 2) Pi W B bh w₀ t y) x
    rw [hd1.deriv, hd2.deriv, hd3.deriv]
    -- the bracket
    have hxx : aeff t * x * (-(Q * w1 t x) - 1 / 2 / x) = -(aeff t * x * (Q * w1 t x)) -
        1 / 2 * aeff t := by field_simp
    have hbracket : Pid t / Pi t - (Wd t + Bd t * (H ^ ρ - 1) +
          Q * ((wt t x - Wd t) - (w₀ t x - W t) * Bd t / B t)) + 1 / 2 * (bhd t / bh t) -
        ν * ((-(Q * w1 t x) - 1 / 2 / x) ^ 2 + (1 / 2 / x ^ 2 - Q * w2 t x -
          (ρ - 1) / (ρ * B t) * H ^ (ρ - 2) * w1 t x ^ 2)) +
        aeff t * x * (-(Q * w1 t x) - 1 / 2 / x) - ε t =
        Pid t / Pi t + 1 / 2 * (bhd t / bh t) -
          (Wd t + Bd t * ((ρ - 1) * (1 - H) * Q - 1) + Q * (wt t x + aeff t * (x * w1 t x + 2))) -
          1 / 2 * aeff t - ν * ((-(Q * w1 t x) - 1 / 2 / x) ^ 2 + (1 / 2 / x ^ 2 - Q * w2 t x -
            (ρ - 1) / (ρ * B t) * H ^ (ρ - 2) * w1 t x ^ 2)) - ε t := by
      rw [hxx, ← hmat]; ring
    have hpos' : 0 ≤ Pid t / Pi t - (Wd t + Bd t * (H ^ ρ - 1) +
          Q * ((wt t x - Wd t) - (w₀ t x - W t) * Bd t / B t)) + 1 / 2 * (bhd t / bh t) -
        ν * ((-(Q * w1 t x) - 1 / 2 / x) ^ 2 + (1 / 2 / x ^ 2 - Q * w2 t x -
          (ρ - 1) / (ρ * B t) * H ^ (ρ - 2) * w1 t x ^ 2)) +
        aeff t * x * (-(Q * w1 t x) - 1 / 2 / x) - ε t := by
      rw [hbracket]; linarith
    have := mul_nonneg hFb.le hpos'
    nlinarith
  · intro t ht x _ _ hlt
    show ε t * F t x - ε t * hotBar ρ (1 / 2) Pi W B bh w₀ t x ≤
      1 * (F t x - hotBar ρ (1 / 2) Pi W B bh w₀ t x)
    have hε1 := (hpos t (hIoc t ht)).2.2.2.2.2.2
    have hd : 0 ≤ F t x - hotBar ρ (1 / 2) Pi W B bh w₀ t x := by
      have : hotBar ρ (1 / 2) Pi W B bh w₀ t x < F t x := hlt
      linarith
    have := mul_le_mul_of_nonneg_right hε1 hd
    nlinarith
  · intro x hx1 hx2
    rw [hℓeq s₀ ⟨le_rfl, h01⟩] at hx1
    rw [hreq s₀ ⟨le_rfl, h01⟩] at hx2
    exact hinit x hx1 hx2
  · intro t ht _
    show F t (bh (cl t)) ≤ hotBar ρ (1 / 2) Pi W B bh w₀ t (bh (cl t))
    rw [hℓeq t ht]; exact hinner t ht
  · intro t ht hlr
    show F t (Re / lam (cl t)) ≤ hotBar ρ (1 / 2) Pi W B bh w₀ t (Re / lam (cl t))
    rw [hreq t ht]
    rw [hℓeq t ht, hreq t ht] at hlr
    obtain ⟨ha₀, hPi0, hB1, hbh1, hlam0, hchart, -⟩ := hpos t ht
    obtain ⟨hy1, hy2, hCyB, hW, hPi', hCF, hCFβ, hKBa⟩ := hasym t ht
    have hcap := (hFcap t ht (Re / lam t) hlr le_rfl).2
    exact hcap.trans (hout (by linarith) hPi0 hlam0 hchart hbh1 hy1 hy2 hCyB hW hPi' hCF hCFβ hKBa)

end HotBarrier

end ThermoBlowup
