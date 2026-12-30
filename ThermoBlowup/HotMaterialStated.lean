/-
Copyright (c) 2026. All rights reserved.

# Lemma `hotfuelv5:material` as stated

With `k_f = 1/2` and the barrier `F̄ = C_*aδ²P_b^{-J}E₀^{-1}(b_h/x)^{k_f}` (`hotBar`, prefactor `Π`),
on `b_h < x < X_e = R_e/λ`: `F̄` is differentiable in `s` and twice in `x`, and
`(∂_s - ν∂_x² + a_effx∂_x - ε)F̄ ≥ c_ρaF̄` with the fixed `c_ρ = 1/4`, after increasing the initial
threshold `a ≥ a₀`; the chart and profile facts enter in the explicit forms of
`hot_fuel_comparison` (`o(a)` rates at most `ηa`, `B_s = (𝒲_h)_s + 2a_eff`, the scalar range
`-B ≤ y_h ≤ B`, `|w₀'| ≤ C₁/x`, `|w₀''| ≤ C₂/x²`, `|ℰ_h| ≤ ηa`). The estimate is pointwise in
time (independent of the interval length) and involves no exterior perturbation.
-/
import ThermoBlowup.HotBarrier

open Real Set Filter Topology

namespace ThermoBlowup

set_option maxHeartbeats 4000000 in
/-- **Lemma `hotfuelv5:material`, as stated** (see the module docstring). -/
theorem hotfuelv5_material_stated {ρ ν C₁ C₂ : ℝ} (hρ : 2 ≤ ρ) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ η a₀ : ℝ, 0 < η ∧ 0 < a₀ ∧ ∀ {s₀ s₁ Re : ℝ} {a Pi W B bh lam aeff ε Pid Wd Bd bhd : ℝ → ℝ}
      {w₀ wt w1 w2 : ℝ → ℝ → ℝ},
      (∀ t ∈ Ioc s₀ s₁, HasDerivAt Pi (Pid t) t ∧ HasDerivAt W (Wd t) t ∧
        HasDerivAt B (Bd t) t ∧ HasDerivAt bh (bhd t) t ∧ Bd t = Wd t + 2 * aeff t) →
      (∀ t ∈ Ioc s₀ s₁, a₀ ≤ a t ∧ 0 < Pi t ∧ 1 ≤ B t ∧ 1 ≤ bh t) →
      (∀ t ∈ Ioc s₀ s₁, |Pid t / Pi t| ≤ η * a t ∧ |bhd t / bh t| ≤ η * a t ∧
        |Wd t| ≤ η * a t ∧ |aeff t - a t| ≤ η * a t ∧ ε t ≤ η * a t) →
      (∀ t ∈ Ioc s₀ s₁, ∀ x, bh t < x → x < Re / lam t →
        HasDerivAt (fun σ => w₀ σ x) (wt t x) t ∧ HasDerivAt (w₀ t) (w1 t x) x ∧
        HasDerivAt (w1 t) (w2 t x) x ∧ -B t ≤ w₀ t x - W t ∧ w₀ t x - W t ≤ B t ∧
        |w1 t x| ≤ C₁ / x ∧ |w2 t x| ≤ C₂ / x ^ 2 ∧
        |wt t x + aeff t * (x * w1 t x + 2)| ≤ η * a t) →
      ∀ t ∈ Ioc s₀ s₁, ∀ x, bh t < x → x < Re / lam t →
        DifferentiableAt ℝ (fun σ => hotBar ρ (1 / 2) Pi W B bh w₀ σ x) t ∧
        DifferentiableAt ℝ (fun y => hotBar ρ (1 / 2) Pi W B bh w₀ t y) x ∧
        DifferentiableAt ℝ (deriv fun y => hotBar ρ (1 / 2) Pi W B bh w₀ t y) x ∧
        1 / 4 * a t * hotBar ρ (1 / 2) Pi W B bh w₀ t x ≤
          deriv (fun σ => hotBar ρ (1 / 2) Pi W B bh w₀ σ x) t -
            ν * deriv (deriv fun y => hotBar ρ (1 / 2) Pi W B bh w₀ t y) x +
            aeff t * x * deriv (fun y => hotBar ρ (1 / 2) Pi W B bh w₀ t y) x -
            ε t * hotBar ρ (1 / 2) Pi W B bh w₀ t x := by
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have h2ρ : 0 < (2 : ℝ) ^ (ρ - 1) := by positivity
  obtain ⟨Cl, hCldef⟩ : ∃ Cl : ℝ, Cl = (2 ^ (ρ - 1) * C₁ + 1 / 2) ^ 2 + 1 / 2 +
      2 ^ (ρ - 1) * C₂ + 2 ^ (ρ - 2) * C₁ ^ 2 := ⟨_, rfl⟩
  have hCl0 : 0 ≤ Cl := by rw [hCldef]; positivity
  refine ⟨1 / (8 * (8 + 2 ^ (ρ - 1))), 8 * Cl + 1, by positivity, by positivity, ?_⟩
  intro s₀ s₁ Re a Pi W B bh lam aeff ε Pid Wd Bd bhd w₀ wt w1 w2 hder hpos hoa hprof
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
    obtain ⟨-, hPi0, hB1, hbh1⟩ := hpos t ht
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
  intro t ht x hx1 hx2
  obtain ⟨hd1, hd2, hd3⟩ := hbar t ht x hx1 hx2
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, hd3.differentiableAt, ?_⟩
  obtain ⟨-, -, -, -, hrate⟩ := hder t ht
  obtain ⟨ha₀, hPi0, hB1, hbh1⟩ := hpos t ht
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
  have hfin : Fb * (a t / 4) ≤ Fb * (Pid t / Pi t - (Wd t + Bd t * (H ^ ρ - 1) +
        Q * ((wt t x - Wd t) - (w₀ t x - W t) * Bd t / B t)) + 1 / 2 * (bhd t / bh t) -
      ν * ((-(Q * w1 t x) - 1 / 2 / x) ^ 2 + (1 / 2 / x ^ 2 - Q * w2 t x -
        (ρ - 1) / (ρ * B t) * H ^ (ρ - 2) * w1 t x ^ 2)) +
      aeff t * x * (-(Q * w1 t x) - 1 / 2 / x) - ε t) := by
    rw [hbracket]; exact mul_le_mul_of_nonneg_left hbr hFb.le
  linarith [hfin]

end ThermoBlowup
