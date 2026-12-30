/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Theorem `hotfuelgradv5:theorem` and Corollary `hotfuelgradv5:gaussian` under pointwise regularity

`HotFuelChartW` is `HotFuelChart` without the continuity of `a_eff` and with the derivative data
in `s` at interior times `(s₀, s₁)` only (the form satisfied by a chart trajectory);
`SlowChartO.xi_log`, `fuel_window_weak`, `fuel_compare_weak`, `hot_fuel_cylinders_weak` are the
statements of `HotFuelGradient.lean`, `HotFuelCylinders.lean` for it (same proofs).
`hot_fuel_gradient_weak`, `hot_fuel_gaussian_weak` are `hot_fuel_gradient`, `hot_fuel_gaussian`
of `HotFuelTheorem.lean` with the regularity hypotheses weakened to: joint continuity of the fuel
on the closed value domain, differentiability in `x` on `(s₀, s₁]`, and at interior times a
second `x`-derivative and a time derivative satisfying the equation pointwise (no continuity of
the derivatives, of the coefficient `ε − 𝒜` or of `a_eff`), for `ν ∈ [ν₀, 1]`, `ν₀ ≥ 1/2`.  The
proofs are the same with `region_local_gradient_weak` in place of `region_local_gradient_nu`.
-/
import ThermoBlowup.HotTempGradientWeak
import ThermoBlowup.HotFuelTheorem

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-- The chart and profile facts of `hotfuelgradv5:section` (`HotFuelChart`) without the
continuity of `a_eff`, and with the derivative data in `s` (the slow chart `SlowChartO`, the
derivatives of `𝒲_h`, `B` and the parameter derivative of `w₀`) at interior times only. -/
structure HotFuelChartW (s₀ s₁ Cl K₀ c₀ C₁ Re : ℝ) (a P δ Ξ aeff e W B Wd Bd : ℝ → ℝ)
    (w₀ wt w1 : ℝ → ℝ → ℝ) : Prop where
  slow : SlowChartO s₀ s₁ Cl a P δ Ξ aeff e
  Wc : ContinuousOn W (Icc s₀ s₁)
  Bc : ContinuousOn B (Icc s₀ s₁)
  WBd : ∀ t ∈ Ioo s₀ s₁, HasDerivAt W (Wd t) t ∧ HasDerivAt B (Bd t) t ∧
    Bd t = Wd t + 2 * aeff t ∧ |Wd t| ≤ a t
  B1 : ∀ t ∈ Icc s₀ s₁, 1 ≤ B t
  w₀c : ContinuousOn (Function.uncurry w₀)
    {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ Re * Ξ p.1}
  px : ∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) < y → y < Re * Ξ t →
    HasDerivAt (w₀ t) (w1 t y) y ∧ -B t ≤ w₀ t y - W t ∧ w₀ t y - W t ≤ B t ∧ |w1 t y| ≤ C₁ / y
  pt : ∀ t ∈ Ioo s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) < y → y < Re * Ξ t →
    HasDerivAt (fun σ => w₀ σ y) (wt t y) t ∧ |wt t y + aeff t * (y * w1 t y + 2)| ≤ a t

/-- A `HotFuelChart` is a `HotFuelChartW`. -/
lemma HotFuelChart.toW {s₀ s₁ Cl K₀ c₀ C₁ Re : ℝ} {a P δ Ξ aeff e W B Wd Bd : ℝ → ℝ}
    {w₀ wt w1 : ℝ → ℝ → ℝ}
    (h : HotFuelChart s₀ s₁ Cl K₀ c₀ C₁ Re a P δ Ξ aeff e W B Wd Bd w₀ wt w1) :
    HotFuelChartW s₀ s₁ Cl K₀ c₀ C₁ Re a P δ Ξ aeff e W B Wd Bd w₀ wt w1 :=
  ⟨h.slow.toO, h.Wc, h.Bc, fun t ht => h.WBd t (Ioo_subset_Ioc_self ht), h.B1, h.w₀c, h.px,
    fun t ht => h.pt t (Ioo_subset_Ioc_self ht)⟩

section HotFuelWeak

/-- **The log-scale motion of `Ξ = 1/λ`**: `|log Ξ(s) - log Ξ(t)| ≤ 3a(s)(s - t)` over short
times. -/
lemma SlowChartO.xi_log {s₀ s₁ Cl : ℝ} {a P δ Ξ aeff e : ℝ → ℝ}
    (hS : SlowChartO s₀ s₁ Cl a P δ Ξ aeff e) (hCl : 0 ≤ Cl) {t s : ℝ} (ht : s₀ ≤ t)
    (hts : t ≤ s) (hs : s ≤ s₁) (h1 : Cl * (s - t) ≤ 1 / 4) :
    |log (Ξ s) - log (Ξ t)| ≤ 3 * a s * (s - t) := by
  have hsub : ∀ {u : ℝ}, t ≤ u → Icc u s ⊆ Icc s₀ s₁ := fun hu x hx =>
    ⟨ht.trans (hu.trans hx.1), hx.2.trans hs⟩
  have hsub' : ∀ {u : ℝ}, t ≤ u → ∀ τ ∈ Ioo u s, τ ∈ Ioo s₀ s₁ := fun hu τ hτ =>
    ⟨lt_of_le_of_lt (ht.trans hu) hτ.1, lt_of_lt_of_le hτ.2 hs⟩
  have hpos : ∀ τ ∈ Icc t s, 1 ≤ a τ ∧ 1 ≤ P τ ∧ 0 < δ τ ∧ 0 < Ξ τ ∧ 0 ≤ e τ ∧ e τ ≤ 1 ∧
      |aeff τ| ≤ 2 * a τ := fun τ hτ => hS.pos τ (hsub le_rfl hτ)
  have hCe : ∀ τ ∈ Ioo t s, Cl * e τ ≤ Cl := fun τ hτ =>
    mul_le_of_le_one_right hCl (hpos τ (Ioo_subset_Icc_self hτ)).2.2.2.2.2.1
  have ha : ∀ u, t ≤ u → u ≤ s → |a s - a u| ≤ Cl * (s - u) := by
    intro u hu hus
    refine abs_sub_le_of_deriv_le hus (hS.ac.mono (hsub hu)) fun τ hτ => ?_
    obtain ⟨p, hp, hpb⟩ := hS.ad τ (hsub' hu τ hτ)
    exact ⟨p, hp, hpb.trans (hCe τ ⟨lt_of_le_of_lt hu hτ.1, hτ.2⟩)⟩
  refine abs_sub_le_of_deriv_le hts
    (hS.Ξc.mono (hsub le_rfl) |>.log fun τ hτ => (hpos τ hτ).2.2.2.1.ne') fun τ hτ => ?_
  have hΞ := (hpos τ (Ioo_subset_Icc_self hτ)).2.2.2.1
  refine ⟨aeff τ * Ξ τ / Ξ τ, (hS.Ξd τ (hsub' le_rfl τ hτ)).log hΞ.ne', ?_⟩
  rw [mul_div_assoc, div_self hΞ.ne', mul_one]
  have hat : |a s - a τ| ≤ 1 / 4 := (ha τ hτ.1.le hτ.2.le).trans
    (le_trans (mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hCl) h1)
  have := (hpos τ (Ioo_subset_Icc_self hτ)).2.2.2.2.2.2
  have has := (hpos s ⟨hts, le_rfl⟩).1
  linarith [(abs_le.mp hat).1]

set_option maxHeartbeats 3000000 in
/-- **The backward window** of `hotfuelgradv5:cylinders` at one time `τ ∈ [s - r²/2, s]`:
comparability of the scales, containment of the cylinder `[x - 4r, x + 4r]` in the value domain
and the drift bounds, for `r = c/(P + ax)`. -/
lemma fuel_window_weak {Cl K₀ c₀ c Rg Re ν₀ : ℝ} {s₀ s₁ : ℝ} {a P δ Ξ aeff e : ℝ → ℝ}
    (hS : SlowChartO s₀ s₁ Cl a P δ Ξ aeff e) (hCl : 0 ≤ Cl) (hK₀ : 0 < K₀) (hc0 : 0 < c)
    (hc1 : c ≤ 1 / 160) (hc4 : 4 * c = √ν₀ / 40) (hRg : 0 < Rg) (hRe : Rg < Re)
    {s x r τ : ℝ} (hs : s ∈ Icc s₀ s₁) (has : 1 ≤ a s) (hPs : 1 ≤ P s) (h6as : 6 * a s ≤ P s)
    (hΞs : 0 < Ξ s) (hlogPs : log (P s) ≤ P s) (hPcl1 : 2 * Cl * (3 * K₀ + |c₀|) ≤ P s)
    (hPcl2 : 2 * Cl ≤ P s) (hPout : 4 * Rg + 2 * Re < P s * (Re - Rg))
    (hgap : stripCut K₀ c₀ (P s) + 2 / P s ≤ x) (hx1 : 1 ≤ x) (hx2 : x ≤ Rg * Ξ s)
    (hr : r = c / (P s + a s * x)) (hτ : τ ∈ Icc s₀ s) (hτr : s - r ^ 2 / 2 ≤ τ) :
    P τ ≤ 2 * P s ∧ P s ≤ 2 * P τ ∧ a τ ≤ 2 * a s ∧ a s ≤ 2 * a τ ∧
      δ τ ≤ 2 * δ s ∧ δ s ≤ 2 * δ τ ∧ 2 * a s * (s - τ) ≤ 1 ∧
      stripCut K₀ c₀ (P τ) < x - 4 * r ∧ x + 4 * r < Re * Ξ τ ∧
      r * |aeff τ * x| ≤ √ν₀ / 40 ∧ r ^ 2 * |aeff τ| ≤ 1 / 40 := by
  have hPs0 : 0 < P s := by linarith
  have has0 : 0 < a s := by linarith
  have hiP : 0 < 1 / P s := by positivity
  have hx0 : 0 < x := by linarith
  have hax : 0 < a s * x := mul_pos has0 hx0
  have hden : 0 < P s + a s * x := by linarith
  have hr0 : 0 < r := by rw [hr]; exact div_pos hc0 hden
  have hrd : r * P s + r * (a s * x) = c := by rw [← mul_add, hr]; field_simp
  have hrP : r * P s ≤ c := by linarith [mul_pos hr0 hax]
  have hrax : r * (a s * x) ≤ c := by linarith [mul_pos hr0 hPs0]
  have hrPc : r ≤ c * (1 / P s) := by rw [mul_one_div, le_div_iff₀ hPs0]; exact hrP
  have hcι : c * (1 / P s) ≤ 1 / 160 * (1 / P s) := mul_le_mul_of_nonneg_right hc1 hiP.le
  have hr2 : r ^ 2 ≤ c ^ 2 / P s ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_self_le_mul_self (mul_nonneg hr0.le hPs0.le) hrP
    calc r ^ 2 * P s ^ 2 = (r * P s) * (r * P s) := by ring
      _ ≤ c * c := this
      _ = c ^ 2 := by ring
  have hτI : τ ∈ Icc s₀ s₁ := ⟨hτ.1, hτ.2.trans hs.2⟩
  obtain ⟨haτ, hPτ, hδτ, hΞτ, -, -, haeffτ⟩ := hS.pos τ hτI
  have hq0 : 0 ≤ s - τ := by linarith [hτ.2]
  have hq : s - τ ≤ c ^ 2 / P s ^ 2 / 2 := by linarith
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hP2 : P s ≤ P s ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hPs0.le hPs
  have hq2 : (s - τ) * (2 * P s ^ 2) ≤ 1 := by
    have h1 : (s - τ) * (2 * P s ^ 2) ≤ c ^ 2 / P s ^ 2 / 2 * (2 * P s ^ 2) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    have e : c ^ 2 / P s ^ 2 / 2 * (2 * P s ^ 2) = c ^ 2 := by field_simp
    linarith
  have h1 : Cl * (s - τ) ≤ 1 / 4 := by
    have : Cl * (s - τ) ≤ (P s ^ 2 / 2) * (s - τ) :=
      mul_le_mul_of_nonneg_right (by linarith) hq0
    linarith
  have h2 : 12 * a s * (s - τ) ≤ 1 := by
    have : 12 * a s * (s - τ) ≤ (2 * P s ^ 2) * (s - τ) :=
      mul_le_mul_of_nonneg_right (by linarith) hq0
    linarith
  obtain ⟨hcP1, hcP2, hca, hcδ1, hcδ2, -⟩ := hS.compare hCl hτ.1 hτ.2 hs.2 h1 h2
  have hca' := abs_le.mp hca
  -- the motion of the earlier cut
  have hcm := hS.cut_motion hCl (c₀ := c₀) hK₀.le hτ.1 hτ.2 hs.2 h1 h2
  have hcm2 : 2 * Cl * (K₀ * (2 + log (P s)) + |c₀|) / P s * (s - τ) ≤ 1 / 2 * (1 / P s) := by
    have hA : K₀ * (2 + log (P s)) + |c₀| ≤ (3 * K₀ + |c₀|) * P s := by
      have h3 : K₀ * (2 + log (P s)) ≤ K₀ * (3 * P s) :=
        mul_le_mul_of_nonneg_left (by linarith) hK₀.le
      have h4 : |c₀| ≤ |c₀| * P s := le_mul_of_one_le_right (abs_nonneg _) hPs
      linarith
    have hB : 2 * Cl * (K₀ * (2 + log (P s)) + |c₀|) * (s - τ) ≤ 1 / 2 := by
      have h5 : 2 * Cl * (K₀ * (2 + log (P s)) + |c₀|) ≤ 2 * Cl * ((3 * K₀ + |c₀|) * P s) :=
        mul_le_mul_of_nonneg_left hA (by linarith)
      have h6 : 2 * Cl * ((3 * K₀ + |c₀|) * P s) ≤ P s * P s := by
        have := mul_le_mul_of_nonneg_right hPcl1 hPs0.le
        linarith
      have h7 : 2 * Cl * (K₀ * (2 + log (P s)) + |c₀|) * (s - τ) ≤ P s * P s * (s - τ) :=
        mul_le_mul_of_nonneg_right (h5.trans h6) hq0
      linarith
    calc 2 * Cl * (K₀ * (2 + log (P s)) + |c₀|) / P s * (s - τ)
        = 2 * Cl * (K₀ * (2 + log (P s)) + |c₀|) * (s - τ) * (1 / P s) := by ring
      _ ≤ 1 / 2 * (1 / P s) := mul_le_mul_of_nonneg_right hB hiP.le
  have hb0τ : stripCut K₀ c₀ (P τ) ≤ stripCut K₀ c₀ (P s) + 1 / 2 * (1 / P s) := by
    linarith [(abs_le.mp (hcm.trans hcm2)).1]
  have hcut : stripCut K₀ c₀ (P τ) < x - 4 * r := by
    have h2P : 2 / P s = 2 * (1 / P s) := by ring
    linarith
  -- the outer boundary
  have hxi := hS.xi_log hCl hτ.1 hτ.2 hs.2 h1
  have hu : 3 * a s * (s - τ) ≤ c * (1 / P s) := by
    have h3 : a s * (s - τ) ≤ c ^ 2 / (2 * P s) := by
      calc a s * (s - τ) ≤ P s * (c ^ 2 / P s ^ 2 / 2) :=
            mul_le_mul (by linarith) hq hq0 hPs0.le
        _ = c ^ 2 / (2 * P s) := by field_simp
    have h4 : c ^ 2 / (2 * P s) = c / 2 * (c * (1 / P s)) := by field_simp
    have h5 : 0 ≤ c * (1 / P s) := by positivity
    have h6 : 3 * (c / 2) * (c * (1 / P s)) ≤ 1 * (c * (1 / P s)) :=
      mul_le_mul_of_nonneg_right (by linarith) h5
    linarith
  have hΞτ' : exp (-(c * (1 / P s))) * Ξ s ≤ Ξ τ := by
    have h6 : Ξ s ≤ exp (c * (1 / P s)) * Ξ τ :=
      le_exp_mul_of_log_sub_le hΞs hΞτ (by linarith [(abs_le.mp hxi).2])
    have h7 : exp (-(c * (1 / P s))) * exp (c * (1 / P s)) = 1 := by
      rw [← exp_add]; simp
    calc exp (-(c * (1 / P s))) * Ξ s ≤ exp (-(c * (1 / P s))) * (exp (c * (1 / P s)) * Ξ τ) :=
          mul_le_mul_of_nonneg_left h6 (exp_pos _).le
      _ = Ξ τ := by rw [← mul_assoc, h7, one_mul]
  have hexp : 1 - c * (1 / P s) ≤ exp (-(c * (1 / P s))) := by
    linarith [Real.add_one_le_exp (-(c * (1 / P s)))]
  have hout : x + 4 * r < Re * Ξ τ := by
    have hk : (4 * Rg + 2 * Re) * (1 / P s) < Re - Rg := by
      calc (4 * Rg + 2 * Re) * (1 / P s) < P s * (Re - Rg) * (1 / P s) :=
            mul_lt_mul_of_pos_right hPout hiP
        _ = Re - Rg := by field_simp
    have hcι' : c * (1 / P s) ≤ 1 / P s := mul_le_of_le_one_left hiP.le (by linarith)
    have h8 : (4 * Rg + Re) * (c * (1 / P s)) ≤ (4 * Rg + Re) * (1 / P s) :=
      mul_le_mul_of_nonneg_left hcι' (by linarith)
    have h8' : 0 < Re * (1 / P s) := mul_pos (by linarith) hiP
    have hk2 : Rg * (1 + 4 * (c * (1 / P s))) < Re * (1 - c * (1 / P s)) := by linarith
    have h9' : c * (1 / P s) ≤ x * (c * (1 / P s)) :=
      le_mul_of_one_le_left (by positivity) hx1
    have h9 : x + 4 * r ≤ x * (1 + 4 * (c * (1 / P s))) := by linarith
    have h10 : x * (1 + 4 * (c * (1 / P s))) ≤ Rg * Ξ s * (1 + 4 * (c * (1 / P s))) :=
      mul_le_mul_of_nonneg_right hx2 (by positivity)
    have h11 := mul_lt_mul_of_pos_right hk2 hΞs
    have h12 : (1 - c * (1 / P s)) * Ξ s ≤ Ξ τ :=
      (mul_le_mul_of_nonneg_right hexp hΞs.le).trans hΞτ'
    have h13 : Re * ((1 - c * (1 / P s)) * Ξ s) ≤ Re * Ξ τ :=
      mul_le_mul_of_nonneg_left h12 (by linarith)
    linarith
  -- the drift
  have haτs : a τ ≤ 2 * a s := by linarith [hca'.1, hca'.2]
  have hasτ : a s ≤ 2 * a τ := by linarith [hca'.1, hca'.2]
  have hdrift1 : r * |aeff τ * x| ≤ √ν₀ / 40 := by
    rw [abs_mul, abs_of_pos hx0, ← hc4]
    calc r * (|aeff τ| * x) ≤ r * (4 * a s * x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hx0.le) hr0.le
      _ = 4 * (r * (a s * x)) := by ring
      _ ≤ 4 * c := by linarith
  have hdrift2 : r ^ 2 * |aeff τ| ≤ 1 / 40 := by
    have hc2' : c ^ 2 ≤ (1 / 160) ^ 2 := pow_le_pow_left₀ hc0.le hc1 2
    have ha2 : a s ≤ P s ^ 2 := by linarith
    calc r ^ 2 * |aeff τ| ≤ c ^ 2 / P s ^ 2 * (4 * a s) :=
          mul_le_mul hr2 (by linarith) (abs_nonneg _) (by positivity)
      _ ≤ (1 / 160) ^ 2 / P s ^ 2 * (4 * P s ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right hc2' (by positivity)) (by linarith)
            (by positivity) (by positivity)
      _ ≤ 1 / 40 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  exact ⟨hcP1, hcP2, haτs, hasτ, hcδ1, hcδ2, by linarith, hcut, hout, hdrift1, hdrift2⟩



set_option maxHeartbeats 3000000 in
/-- **Parabolic comparability of the barrier** (`hotfuelgradv5:cylinders`): on a backward window
`[t, s]` on which the cylinder `[x - 4r, x + 4r]` lies in the value domain and the scales are
comparable, `|log F̄(t, y) - log F̄(s, x)| ≤ 4 + J + K_t + C_x`. -/
lemma fuel_compare_weak {ρ J Cst K₀ c₀ Cl C₁ Re Cx Kt : ℝ} (hρ : 2 ≤ ρ) (hJ : 0 ≤ J) (hCst : 0 < Cst)
    (hC₁ : 0 ≤ C₁) (hCxdef : Cx = 2 ^ (ρ - 1) * C₁ + 1 / 2)
    (hKtdef : Kt = 1 + 5 * (2 ^ ρ + 1) + 2 ^ (ρ - 1) * (12 + 2 * C₁))
    {s₀ s₁ : ℝ} {a P δ Ξ aeff e W B Wd Bd : ℝ → ℝ} {w₀ wt w1 : ℝ → ℝ → ℝ}
    (hH : HotFuelChartW s₀ s₁ Cl K₀ c₀ C₁ Re a P δ Ξ aeff e W B Wd Bd w₀ wt w1)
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
    have hσIoc : σ ∈ Ioo s₀ s₁ := ⟨lt_of_le_of_lt ht.1 hσ.1, lt_of_lt_of_le hσ.2 hs.2⟩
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
theorem hot_fuel_cylinders_weak {ρ ν₀ J Cst K₀ K₁ c₀ Cl C₁ Rg Re : ℝ} (hρ : 2 ≤ ρ) (hν₀ : 0 < ν₀)
    (hν₀1 : ν₀ ≤ 1) (hJ : 0 ≤ J) (hCst : 0 < Cst) (hK₀ : 0 < K₀) (hK : K₀ < K₁) (hCl : 0 ≤ Cl)
    (hC₁ : 0 ≤ C₁) (hRg : 0 < Rg) (hRe : Rg < Re) :
    ∃ P₀ c Cx Ct Λ : ℝ, 0 < c ∧ c ≤ 1 / 160 ∧ 0 ≤ Λ ∧
      ∀ {s₀ s₁ : ℝ} {a P δ Ξ aeff e W B Wd Bd : ℝ → ℝ} {w₀ wt w1 : ℝ → ℝ → ℝ},
      HotFuelChartW s₀ s₁ Cl K₀ c₀ C₁ Re a P δ Ξ aeff e W B Wd Bd w₀ wt w1 →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) < y → y < Re * Ξ t →
        ∃ ℓ, HasDerivAt (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t)
          (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y * ℓ) y ∧ |ℓ| ≤ Cx / y) ∧
      (∀ t ∈ Ioo s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) < y → y < Re * Ξ t →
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
  have hlt : ∀ t ∈ Ioo s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) < y → y < Re * Ξ t →
      ∃ ℓ, HasDerivAt (fun σ => fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ σ y)
        (fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y * ℓ) t ∧
        |ℓ| ≤ ((3 + J) * Cl + Kt + Cl * (K₀ + |c₀|)) * a t := by
    intro t ht y hy1 hy2
    have htI : t ∈ Icc s₀ s₁ := ⟨ht.1.le, ht.2.le⟩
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
    fuel_window_weak hS hCl hK₀ hc0 hc1 hc4 hRg hRe hs has hPs h6as hΞs hlogPs hPcl1 hPcl2 hPout
      (by linarith) hx1' hx2 hr hτ hτr
  obtain ⟨hcP1, hcP2, hat1, hat2, hcδ1, hcδ2, hqa, hcut, hout, hd1, hd2⟩ := hwin t ht htr
  refine ⟨hcut, hout, hd1, hd2, hcP1, hat1, ?_⟩
  intro y hy
  have hw' : ∀ τ ∈ Icc t s, stripCut K₀ c₀ (P τ) < x - 4 * r ∧ x + 4 * r < Re * Ξ τ ∧
      a τ ≤ 2 * a s := fun τ hτ => by
    obtain ⟨-, -, h1, -, -, -, -, h2, h3, -, -⟩ :=
      hwin τ ⟨ht.1.trans hτ.1, hτ.2⟩ (le_trans htr hτ.1)
    exact ⟨h2, h3, h1⟩
  have hsum := fuel_compare_weak hρ hJ hCst hC₁ hCxdef hKtdef hH
    (fun t ht => ⟨(hglob t ht).2.2.2.2.2.2.2.2.2.1, (hglob t ht).2.2.2.2.2.2.2.2.2.2.1⟩)
    hs ht hx0 h8r hr0 hy hw' ⟨hcP1, hcP2⟩ ⟨hat1, hat2⟩ ⟨hcδ1, hcδ2⟩ hqa
  have hsum' := abs_le.mp hsum
  have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
  exact ⟨le_exp_mul_of_log_sub_le (hFpos t htI y) (hFpos s hs x) (by linarith),
    le_exp_mul_of_log_sub_le (hFpos s hs x) (hFpos t htI y) (by linarith)⟩


set_option maxHeartbeats 4000000 in
/-- **Theorem `hotfuelgradv5:theorem`, as stated** (hot fuel and compensated fuel gradients).
Let `𝓕` be a nonnegative classical solution of the raw fuel equation
`𝓕_s = ν𝓕_xx - a_effx𝓕_x + (ε - 𝒜)𝓕` (`ν ∈ [ν₀, 1]`, `|ε| ≤ 1`) on the value domain
`b₀(s) ≤ x ≤ X_e(s) = R_eΞ(s)` with the chart and profile facts `HotFuelChart`, for large
parameters (`P ≥ P₀a²`). Assume the value barrier `0 ≤ 𝓕 ≤ F̄ = C_*aδ²P^{-J}E₀^{-1}(b₀/x)^{1/2}`
(`hotfuelgradv5:value`), the potential bound `0 ≤ 𝒜 ≤ C_pP²` (`hotfuelgradv5:potential`) and the
initial gradient bound `|∂_x𝓕(s₀, y)| ≤ N_in a₀^k(P₀ + a₀y)F̄(s₀, y)`
(`hotfuelgradv5:initialgradient`), and the reference facts used in the proof: `0 ≤ f ≤ F̄`
(`hotfuelgradv5:referencesubtraction`), the hot Riccati bound `|xf'| ≤ C_RPf` and
`E = e^{w₀} ≥ c_EP²/x²`. Then on `b₁(s) ≤ x ≤ R_gΞ(s)`, for all `s ∈ [s₀, s₁]`, with
`u = 𝓕 - f` and `N(a) = Na^k` (`N` independent of the time-interval length):
* `(hotfuelgradv5:barriergradient)`: `|D𝓕| + |Du| ≤ N(a)x(P + ax)F̄`;
* `(hotfuelgradv5:polynomial)`: `|Du| ≤ N(a)aδ²P^{-J-1}{x^{5/2} + (a/P)x^{7/2}}`;
* `(hotfuelgradv5:compensated)`: `√Ee^{Q_B(y_h)}|Du| ≤ N(a)aδ²P^{-J}{x^{3/2} + (a/P)x^{5/2}}`. -/
theorem hot_fuel_gradient_weak {ρ ν₀ J Cst K₀ K₁ c₀ Cl C₁ Rg Re Cp Nin CR cE : ℝ} {kin : ℕ}
    (hρ : 2 ≤ ρ) (hν₀ : 0 < ν₀) (hν₀1 : ν₀ ≤ 1) (hν₀h : 1 / 2 ≤ ν₀) (hJ : 0 ≤ J) (hCst : 0 < Cst) (hK₀ : 0 < K₀)
    (hK : K₀ < K₁) (hCl : 0 ≤ Cl) (hC₁ : 0 ≤ C₁) (hRg : 0 < Rg) (hRe : Rg < Re) (hCp : 0 ≤ Cp)
    (hNin : 0 ≤ Nin) (hCR : 0 ≤ CR) (hcE : 0 < cE) :
    ∃ P₀ N : ℝ, 0 ≤ N ∧
      ∀ {ν s₀ s₁ : ℝ} {a P δ Ξ aeff e W B Wd Bd ε : ℝ → ℝ}
        {w₀ wt w1 F Ab f f1 : ℝ → ℝ → ℝ},
      ν₀ ≤ ν → ν ≤ 1 →
      HotFuelChartW s₀ s₁ Cl K₀ c₀ C₁ Re a P δ Ξ aeff e W B Wd Bd w₀ wt w1 →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t) →
      ContinuousOn (Function.uncurry F)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ Re * Ξ p.1} →
      (∀ t ∈ Ioc s₀ s₁, ∀ y ∈ Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t),
        DifferentiableAt ℝ (F t) y) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t),
        ∃ Fxx Ft : ℝ, HasDerivAt (deriv (F t)) Fxx y ∧ HasDerivAt (fun t' => F t' y) Ft t ∧
          Ft = ν * Fxx - aeff t * y * deriv (F t) y + (ε t - Ab t y) * F t y) →
      (∀ t ∈ Icc s₀ s₁, |ε t| ≤ 1) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) ≤ y → y ≤ Re * Ξ t →
        0 ≤ F t y ∧ F t y ≤ fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t),
        0 ≤ Ab t y ∧ Ab t y ≤ Cp * P t ^ 2) →
      (∀ y ∈ Ioo (stripCut K₀ c₀ (P s₀)) (Re * Ξ s₀),
        HasDerivAt (F s₀) (deriv (F s₀) y) y ∧
          |deriv (F s₀) y| ≤
            Nin * a s₀ ^ kin * (P s₀ + a s₀ * y) * fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s₀ y) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₁ c₀ (P t) ≤ y → y ≤ Rg * Ξ t →
        HasDerivAt (f t) (f1 t y) y ∧ 0 ≤ f t y ∧ f t y ≤ fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y ∧
          |y * f1 t y| ≤ CR * P t * f t y ∧ cE * P t ^ 2 / y ^ 2 ≤ exp (w₀ t y)) →
      ∀ s ∈ Icc s₀ s₁, ∀ x, stripCut K₁ c₀ (P s) ≤ x → x ≤ Rg * Ξ s →
        |x * deriv (F s) x| + |x * deriv (fun y => F s y - f s y) x| ≤
            N * a s ^ kin * x * (P s + a s * x) * fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s x ∧
          |x * deriv (fun y => F s y - f s y) x| ≤
            N * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J - 1) *
              (x ^ (5 / 2 : ℝ) + a s / P s * x ^ (7 / 2 : ℝ)) ∧
          √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) *
              |x * deriv (fun y => F s y - f s y) x| ≤
            N * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J) *
              (x ^ (3 / 2 : ℝ) + a s / P s * x ^ (5 / 2 : ℝ)) := by
  obtain ⟨Cloc, hCloc1, hloc⟩ := region_local_gradient_weak
  obtain ⟨P₀, c, Cx, Ct, Λ, hc0, hc1, hΛ, hcyl⟩ :=
    hot_fuel_cylinders_weak (Cst := Cst) (c₀ := c₀) hρ hν₀ hν₀1 hJ hCst hK₀ hK hCl hC₁ hRg hRe
  have hsν₀ : 0 < √ν₀ := Real.sqrt_pos.mpr hν₀
  have hCloc0 : 0 ≤ Cloc := by linarith
  obtain ⟨N₀, hN₀def⟩ : ∃ N₀ : ℝ,
      N₀ = Cloc / √ν₀ * exp Λ * (1 / c + 1 + 4 * Cp + 4 * Nin * 2 ^ kin) := ⟨_, rfl⟩
  have hN₀ : 0 ≤ N₀ := by rw [hN₀def]; positivity
  obtain ⟨N₁, hN₁def⟩ : ∃ N₁ : ℝ, N₁ = 2 * N₀ + CR := ⟨_, rfl⟩
  have hN₁ : 0 ≤ N₁ := by rw [hN₁def]; positivity
  obtain ⟨K₂, hK₂def⟩ : ∃ K₂ : ℝ, K₂ = 1 + Cst * √2 / cE + Cst * √2 / √cE := ⟨_, rfl⟩
  have hK₂a : 0 ≤ Cst * √2 / cE := by positivity
  have hK₂b : 0 ≤ Cst * √2 / √cE := by positivity
  have hK₂1 : 1 ≤ K₂ := by rw [hK₂def]; linarith
  refine ⟨P₀, N₁ * K₂, by positivity, ?_⟩
  intro ν s₀ s₁ a P δ Ξ aeff e W B Wd Bd ε w₀ wt w1 F Ab f f1 hνν hν1 hH hbig hFc hdx hpw
    hε hval hpot hinit href s hs x hx1 hx2
  have hS := hH.slow
  obtain ⟨-, -, hcylpt, hcut⟩ := hcyl hH hbig
  obtain ⟨hr0, h8r, hx1', hcylS⟩ := hcylpt s hs x hx1 hx2 _ rfl
  set r := c / (P s + a s * x) with hr
  obtain ⟨has, hPs, hδs, hΞs, -, -, -⟩ := hS.pos s hs
  have hν0 : 0 < ν := by linarith
  have hx0 : 0 < x := by linarith
  have hPs0 : 0 < P s := by linarith
  have has0 : 0 < a s := by linarith
  have hD : 0 < P s + a s * x := by positivity
  -- the barrier at the point
  set Fb := fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s x with hFb
  have hPi : 0 < Cst * a s * δ s ^ 2 * P s ^ (-J) := by
    have : 0 < P s ^ (-J) := Real.rpow_pos_of_pos hPs0 _
    positivity
  have hFb0 : 0 < Fb := by
    show 0 < Cst * a s * δ s ^ 2 * P s ^ (-J) *
      exp (-(hbL ρ W B w₀ s x) + 1 / 2 * (log (stripCut K₀ c₀ (P s)) - log x))
    exact mul_pos hPi (exp_pos _)
  -- the data of the local estimate
  set M := exp Λ * Fb with hM
  set Hm := (1 + 4 * Cp * P s ^ 2) * M with hHm
  set L₀ := Nin * 2 ^ kin * a s ^ kin * (4 * (P s + a s * x)) * M with hL₀
  have hM0 : 0 < M := by positivity
  -- containment in the open value domain at time `s`
  obtain ⟨hcuts, houts, -, -, -, -, -⟩ := hcylS s ⟨hs.1, le_rfl⟩ (by
    have := sq_nonneg r; linarith)
  have hxin1 : stripCut K₀ c₀ (P s) < x := by linarith
  have hxin2 : x < Re * Ξ s := by linarith
  -- the derivative of `𝓕(s, ·)` at `x`
  have hFd : HasDerivAt (F s) (deriv (F s) x) x := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h
      exact (hinit x ⟨hxin1, hxin2⟩).1
    · exact (hdx s ⟨h, hs.2⟩ x ⟨hxin1, hxin2⟩).hasDerivAt
  -- the local gradient estimate
  have hνhalf : 1 / 2 ≤ ν := hν₀h.trans hνν
  have hsν₀1 : √ν₀ ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [one_pow]; exact hν₀1⟩
  have hsν1 : √ν ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [one_pow]; exact hν1⟩
  have hsqν : √ν₀ ≤ √ν := Real.sqrt_le_sqrt hνν
  have hloc' := hloc (d := ν) (lo := fun t => stripCut K₀ c₀ (P t)) (hi := fun t => Re * Ξ t)
    (A := aeff)
    (v := F) (H := fun t y => (ε t - Ab t y) * F t y) (M := M) (Hm := Hm) (L₀ := L₀)
    hνhalf hν1 hFc hdx hpw hs hr0
    (fun t ht htr => ⟨(hcylS t ht htr).1, (hcylS t ht htr).2.1⟩)
    (fun t ht htr => ⟨(hcylS t ht htr).2.2.1.trans (by linarith),
      (hcylS t ht htr).2.2.2.1⟩)
    (fun t ht htr y hy => by
      obtain ⟨h1, h2, -, -, -, -, h7⟩ := hcylS t ht htr
      have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
      obtain ⟨hF0, hF1⟩ := hval t htI y (by linarith [hy.1]) (by linarith [hy.2])
      rw [abs_of_nonneg hF0]
      exact hF1.trans (h7 y hy).1)
    (by positivity)
    (fun t ht0 htr hts y hy => by
      have hts' : t ∈ Icc s₀ s := ⟨ht0.le, hts.le⟩
      obtain ⟨h1, h2, -, -, h5, -, h7⟩ := hcylS t hts' htr.le
      have htI : t ∈ Icc s₀ s₁ := ⟨ht0.le, hts.le.trans hs.2⟩
      have hyin1 : stripCut K₀ c₀ (P t) < y := by linarith [hy.1]
      have hyin2 : y < Re * Ξ t := by linarith [hy.2]
      obtain ⟨hF0, hF1⟩ := hval t htI y hyin1.le hyin2.le
      obtain ⟨hA0, hA1⟩ := hpot t ⟨ht0, lt_of_lt_of_le hts hs.2⟩ y ⟨hyin1, hyin2⟩
      have hPt0 : 0 ≤ P t := by linarith [(hS.pos t htI).2.1]
      have hP2 : P t ^ 2 ≤ 4 * P s ^ 2 := by nlinarith
      have hco : |ε t - Ab t y| ≤ 1 + 4 * Cp * P s ^ 2 := by
        have h8 := hε t htI
        have h9 : Cp * P t ^ 2 ≤ Cp * (4 * P s ^ 2) := mul_le_mul_of_nonneg_left hP2 hCp
        rw [abs_le] at h8 ⊢; constructor <;> nlinarith
      have hFM : |F t y| ≤ M := by
        rw [abs_of_nonneg hF0]; exact hF1.trans (h7 y (Ioo_subset_Icc_self hy)).1
      show |(ε t - Ab t y) * F t y| ≤ Hm
      rw [abs_mul]
      exact mul_le_mul hco hFM (abs_nonneg _) (by positivity))
    (by positivity)
    (fun hs0 y hy => by
      have hts : s₀ ∈ Icc s₀ s := ⟨le_rfl, hs.1⟩
      obtain ⟨h1, h2, -, -, h5, h6, h7⟩ := hcylS s₀ hts (by linarith)
      obtain ⟨hd, hb⟩ := hinit y ⟨by linarith [hy.1], by linarith [hy.2]⟩
      refine ⟨hd, hb.trans ?_⟩
      have hy0 : 0 < y := by linarith [hy.1]
      have ha0 : 0 ≤ a s₀ := by linarith [(hS.pos s₀ ⟨le_rfl, hs.1.trans hs.2⟩).1]
      have hP00 : 0 ≤ P s₀ := by linarith [(hS.pos s₀ ⟨le_rfl, hs.1.trans hs.2⟩).2.1]
      have hak : a s₀ ^ kin ≤ 2 ^ kin * a s ^ kin := by
        rw [← mul_pow]; exact pow_le_pow_left₀ ha0 h6 kin
      have hPy : P s₀ + a s₀ * y ≤ 4 * (P s + a s * x) := by
        have : a s₀ * y ≤ (2 * a s) * (2 * x) :=
          mul_le_mul h6 (by linarith [hy.2]) hy0.le (by linarith)
        nlinarith
      have hFb' := (h7 y (Ioo_subset_Icc_self hy)).1
      have hF0 : 0 ≤ fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s₀ y := by
        show 0 ≤ Cst * a s₀ * δ s₀ ^ 2 * P s₀ ^ (-J) *
          exp (-(hbL ρ W B w₀ s₀ y) + 1 / 2 * (log (stripCut K₀ c₀ (P s₀)) - log y))
        have : 0 ≤ P s₀ ^ (-J) := Real.rpow_nonneg hP00 _
        have : 0 ≤ δ s₀ ^ 2 := sq_nonneg _
        positivity
      calc Nin * a s₀ ^ kin * (P s₀ + a s₀ * y) * fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s₀ y
          ≤ Nin * (2 ^ kin * a s ^ kin) * (4 * (P s + a s * x)) * M := by
            apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hak hNin) hPy
              (by positivity) (by positivity)) hFb' hF0 (by positivity)
        _ = L₀ := by rw [hL₀]; ring)
    hFd
  -- the arithmetic of the local bound
  have hak1 : 1 ≤ a s ^ kin := one_le_pow₀ has
  have hdF : |deriv (F s) x| ≤ N₀ * a s ^ kin * (P s + a s * x) * Fb := by
    have hMr : M / r = M * (P s + a s * x) / c := by rw [hr]; field_simp
    have hrHm : r * Hm ≤ (1 + 4 * Cp) * (P s + a s * x) * M := by
      have h1 : c * (1 + 4 * Cp * P s ^ 2) ≤ (1 + 4 * Cp) * (P s + a s * x) ^ 2 := by
        have h2 : P s ^ 2 ≤ (P s + a s * x) ^ 2 :=
          pow_le_pow_left₀ hPs0.le (by linarith [mul_pos has0 hx0]) 2
        have h3 : 1 ≤ P s ^ 2 := by nlinarith
        have h4 : c * (1 + 4 * Cp * P s ^ 2) ≤ 1 + 4 * Cp * P s ^ 2 := by
          have : 0 ≤ 1 + 4 * Cp * P s ^ 2 := by positivity
          nlinarith
        nlinarith
      rw [hr, hHm, div_mul_eq_mul_div, div_le_iff₀ hD]
      have := mul_le_mul_of_nonneg_right h1 hM0.le
      nlinarith
    have hS1 : M / r + r * Hm + L₀ ≤
        exp Λ * (1 / c + 1 + 4 * Cp + 4 * Nin * 2 ^ kin) * a s ^ kin * (P s + a s * x) * Fb := by
      rw [hMr]
      have e1 : M * (P s + a s * x) / c = 1 / c * (P s + a s * x) * M := by ring
      rw [e1, hL₀]
      have hX : 0 ≤ (P s + a s * x) * M := by positivity
      have h5 : (1 / c + (1 + 4 * Cp)) * ((P s + a s * x) * M) ≤
          (1 / c + (1 + 4 * Cp)) * ((P s + a s * x) * M) * a s ^ kin :=
        le_mul_of_one_le_right (by positivity) hak1
      have e2 : exp Λ * (1 / c + 1 + 4 * Cp + 4 * Nin * 2 ^ kin) * a s ^ kin *
          (P s + a s * x) * Fb = (1 / c + (1 + 4 * Cp)) * ((P s + a s * x) * M) * a s ^ kin +
            Nin * 2 ^ kin * a s ^ kin * (4 * (P s + a s * x)) * M := by rw [hM]; ring
      rw [e2]
      nlinarith
    have hS0 : 0 ≤ M / r + r * Hm + L₀ := by positivity
    calc |deriv (F s) x| ≤ Cloc * (M / r + r * Hm + L₀) / √ν :=
          hloc'.trans (le_div_self (mul_nonneg hCloc0 hS0) (Real.sqrt_pos.mpr hν0) hsν1)
      _ ≤ Cloc * (M / r + r * Hm + L₀) / √ν₀ :=
          div_le_div_of_nonneg_left (by positivity) hsν₀ hsqν
      _ ≤ Cloc * (exp Λ * (1 / c + 1 + 4 * Cp + 4 * Nin * 2 ^ kin) * a s ^ kin *
            (P s + a s * x) * Fb) / √ν₀ := by
          apply div_le_div_of_nonneg_right _ hsν₀.le
          exact mul_le_mul_of_nonneg_left hS1 hCloc0
      _ = N₀ * a s ^ kin * (P s + a s * x) * Fb := by rw [hN₀def]; ring
  -- the reference profile at the point
  obtain ⟨hfd, hf0, hfF, hRic, hE⟩ := href s hs x hx1 hx2
  have hud : HasDerivAt (fun y => F s y - f s y) (deriv (F s) x - f1 s x) x := hFd.sub hfd
  rw [hud.deriv]
  have hDF : |x * deriv (F s) x| ≤ N₀ * a s ^ kin * x * (P s + a s * x) * Fb := by
    rw [abs_mul, abs_of_pos hx0]
    calc x * |deriv (F s) x| ≤ x * (N₀ * a s ^ kin * (P s + a s * x) * Fb) :=
          mul_le_mul_of_nonneg_left hdF hx0.le
      _ = N₀ * a s ^ kin * x * (P s + a s * x) * Fb := by ring
  have hPx : P s ≤ a s ^ kin * x * (P s + a s * x) := by
    have h1 : P s ≤ x * (P s + a s * x) := by nlinarith
    calc P s ≤ x * (P s + a s * x) := h1
      _ ≤ a s ^ kin * (x * (P s + a s * x)) := le_mul_of_one_le_left (by positivity) hak1
      _ = a s ^ kin * x * (P s + a s * x) := by ring
  have hDu : |x * (deriv (F s) x - f1 s x)| ≤ (N₀ + CR) * a s ^ kin * x * (P s + a s * x) * Fb := by
    have h1 : |x * (deriv (F s) x - f1 s x)| ≤ |x * deriv (F s) x| + |x * f1 s x| := by
      rw [show x * (deriv (F s) x - f1 s x) = x * deriv (F s) x - x * f1 s x by ring]
      exact abs_sub _ _
    have h2 : |x * f1 s x| ≤ CR * P s * Fb := hRic.trans
      (mul_le_mul_of_nonneg_left hfF (by positivity))
    have h3 : CR * P s * Fb ≤ CR * (a s ^ kin * x * (P s + a s * x)) * Fb :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPx hCR) hFb0.le
    calc |x * (deriv (F s) x - f1 s x)| ≤ N₀ * a s ^ kin * x * (P s + a s * x) * Fb +
          CR * (a s ^ kin * x * (P s + a s * x)) * Fb := by linarith
      _ = (N₀ + CR) * a s ^ kin * x * (P s + a s * x) * Fb := by ring
  have hG0 : 0 ≤ a s ^ kin * x * (P s + a s * x) * Fb := by positivity
  -- the closed form of the barrier
  have hb0 : 0 < stripCut K₀ c₀ (P s) := by linarith [(hcut s hs).1]
  have hFbeq := fuelBar_eq (ρ := ρ) (J := J) (Cst := Cst) (a := a) (δ := δ) (W := W) (B := B)
    (w₀ := w₀) hb0 hx0
  rw [← hFb] at hFbeq
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx0
  have hsb : √(stripCut K₀ c₀ (P s)) ≤ √2 := Real.sqrt_le_sqrt (hcut s hs).2
  have hQ : 0 ≤ QBf ρ (B s) (w₀ s x - W s) := by
    obtain ⟨-, hr1, -, -⟩ := hH.px s hs x hxin1 hxin2
    have hB1 := hH.B1 s hs
    exact QBf_nonneg (by linarith) (by linarith) (by nlinarith)
  have hcEP : 0 < cE * P s ^ 2 / x ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- `(hotfuelgradv5:barriergradient)`
    have h := add_le_add hDF hDu
    calc |x * deriv (F s) x| + |x * (deriv (F s) x - f1 s x)|
        ≤ N₀ * a s ^ kin * x * (P s + a s * x) * Fb +
          (N₀ + CR) * a s ^ kin * x * (P s + a s * x) * Fb := h
      _ = N₁ * (a s ^ kin * x * (P s + a s * x) * Fb) := by rw [hN₁def]; ring
      _ ≤ N₁ * K₂ * (a s ^ kin * x * (P s + a s * x) * Fb) := by
          rw [mul_assoc N₁ K₂]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hG0 hK₂1) hN₁
      _ = N₁ * K₂ * a s ^ kin * x * (P s + a s * x) * Fb := by ring
  · -- `(hotfuelgradv5:polynomial)`, from `E₀ ≥ E ≥ c_EP²/x²`
    have hexp : exp (-(w₀ s x + QBf ρ (B s) (w₀ s x - W s))) ≤ x ^ 2 / (cE * P s ^ 2) := by
      have h1 : exp (-(w₀ s x + QBf ρ (B s) (w₀ s x - W s))) ≤ exp (-(w₀ s x)) :=
        exp_le_exp.mpr (by linarith)
      have h2 : exp (-(w₀ s x)) = 1 / exp (w₀ s x) := by rw [exp_neg, one_div]
      have h3 : 1 / exp (w₀ s x) ≤ 1 / (cE * P s ^ 2 / x ^ 2) := one_div_le_one_div_of_le hcEP hE
      have h4 : 1 / (cE * P s ^ 2 / x ^ 2) = x ^ 2 / (cE * P s ^ 2) := by field_simp
      linarith
    have hFbp : Fb ≤ Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (cE * P s ^ 2)) * (x * √x) := by
      rw [hFbeq]
      have hxs : x ^ 2 / √x = x * √x := by
        rw [div_eq_iff hsx.ne']
        have := Real.mul_self_sqrt hx0.le
        linear_combination (-x) * this
      calc Cst * a s * δ s ^ 2 * P s ^ (-J) * exp (-(w₀ s x + QBf ρ (B s) (w₀ s x - W s))) *
            (√(stripCut K₀ c₀ (P s)) / √x)
          ≤ Cst * a s * δ s ^ 2 * P s ^ (-J) * (x ^ 2 / (cE * P s ^ 2)) * (√2 / √x) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hexp hPi.le)
              (div_le_div_of_nonneg_right hsb hsx.le) (by positivity) (by positivity)
        _ = Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (cE * P s ^ 2)) * (x ^ 2 / √x) := by
            field_simp
        _ = Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (cE * P s ^ 2)) * (x * √x) := by rw [hxs]
    have h5 : x ^ (5 / 2 : ℝ) = x ^ 2 * √x := by
      rw [show (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num]; exact rpow_nat_add_half hx0 2
    have h7 : x ^ (7 / 2 : ℝ) = x ^ 3 * √x := by
      rw [show (7 / 2 : ℝ) = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num]; exact rpow_nat_add_half hx0 3
    have hPJ : P s ^ (-J - 1) = P s ^ (-J) / P s := by
      rw [Real.rpow_sub_one hPs0.ne']
    calc |x * (deriv (F s) x - f1 s x)| ≤ (N₀ + CR) * a s ^ kin * x * (P s + a s * x) * Fb := hDu
      _ ≤ N₁ * (a s ^ kin * x * (P s + a s * x) * Fb) := by
          rw [hN₁def]
          have : (N₀ + CR) * a s ^ kin * x * (P s + a s * x) * Fb =
              (N₀ + CR) * (a s ^ kin * x * (P s + a s * x) * Fb) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith) hG0
      _ ≤ N₁ * (a s ^ kin * x * (P s + a s * x) *
            (Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (cE * P s ^ 2)) * (x * √x))) := by
          apply mul_le_mul_of_nonneg_left _ hN₁
          exact mul_le_mul_of_nonneg_left hFbp (by positivity)
      _ = N₁ * (Cst * √2 / cE) * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J - 1) *
            (x ^ (5 / 2 : ℝ) + a s / P s * x ^ (7 / 2 : ℝ)) := by
          rw [h5, h7, hPJ, pow_succ]
          field_simp
          ring
      _ ≤ N₁ * K₂ * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J - 1) *
            (x ^ (5 / 2 : ℝ) + a s / P s * x ^ (7 / 2 : ℝ)) := by
          have hK : N₁ * (Cst * √2 / cE) ≤ N₁ * K₂ :=
            mul_le_mul_of_nonneg_left (by rw [hK₂def]; linarith) hN₁
          have hT : 0 ≤ a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J - 1) *
              (x ^ (5 / 2 : ℝ) + a s / P s * x ^ (7 / 2 : ℝ)) := by
            have : 0 ≤ P s ^ (-J - 1) := Real.rpow_nonneg hPs0.le _
            have : 0 ≤ x ^ (5 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
            have : 0 ≤ x ^ (7 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
            positivity
          have := mul_le_mul_of_nonneg_right hK hT
          linarith
  · -- `(hotfuelgradv5:compensated)`, from `√Ee^{Q_B(y_h)}/E₀ = 1/√E`
    have hw : √(exp (w₀ s x)) = exp (w₀ s x / 2) := (exp_half _).symm
    have hcomp : √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) * Fb =
        Cst * a s * δ s ^ 2 * P s ^ (-J) * exp (-(w₀ s x / 2)) *
          (√(stripCut K₀ c₀ (P s)) / √x) := by
      rw [hFbeq, hw]
      have e : exp (w₀ s x / 2) * exp (QBf ρ (B s) (w₀ s x - W s)) *
          exp (-(w₀ s x + QBf ρ (B s) (w₀ s x - W s))) = exp (-(w₀ s x / 2)) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      calc exp (w₀ s x / 2) * exp (QBf ρ (B s) (w₀ s x - W s)) *
            (Cst * a s * δ s ^ 2 * P s ^ (-J) * exp (-(w₀ s x + QBf ρ (B s) (w₀ s x - W s))) *
              (√(stripCut K₀ c₀ (P s)) / √x))
          = Cst * a s * δ s ^ 2 * P s ^ (-J) * (exp (w₀ s x / 2) *
              exp (QBf ρ (B s) (w₀ s x - W s)) *
                exp (-(w₀ s x + QBf ρ (B s) (w₀ s x - W s)))) *
              (√(stripCut K₀ c₀ (P s)) / √x) := by ring
        _ = _ := by rw [e]
    have hexp2 : exp (-(w₀ s x / 2)) ≤ x / (√cE * P s) := by
      have h1 : √(cE * P s ^ 2 / x ^ 2) ≤ exp (w₀ s x / 2) := by
        rw [exp_half]; exact Real.sqrt_le_sqrt hE
      have h2 : √(cE * P s ^ 2 / x ^ 2) = √cE * P s / x := by
        rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ x ^ 2), Real.sqrt_sq hx0.le,
          Real.sqrt_mul hcE.le, Real.sqrt_sq hPs0.le]
      rw [h2] at h1
      have h3 : 0 < √cE * P s / x := by positivity
      rw [exp_neg]
      calc (exp (w₀ s x / 2))⁻¹ ≤ (√cE * P s / x)⁻¹ := inv_anti₀ h3 h1
        _ = x / (√cE * P s) := by rw [inv_div]
    have hcompb : √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) * Fb ≤
        Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (√cE * P s)) * √x := by
      rw [hcomp]
      have hxs : x / √x = √x := by
        rw [div_eq_iff hsx.ne']; exact (Real.mul_self_sqrt hx0.le).symm
      calc Cst * a s * δ s ^ 2 * P s ^ (-J) * exp (-(w₀ s x / 2)) *
            (√(stripCut K₀ c₀ (P s)) / √x)
          ≤ Cst * a s * δ s ^ 2 * P s ^ (-J) * (x / (√cE * P s)) * (√2 / √x) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hexp2 hPi.le)
              (div_le_div_of_nonneg_right hsb hsx.le) (by positivity) (by positivity)
        _ = Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (√cE * P s)) * (x / √x) := by
            field_simp
        _ = Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (√cE * P s)) * √x := by rw [hxs]
    have h3 : x ^ (3 / 2 : ℝ) = x ^ 1 * √x := by
      rw [show (3 / 2 : ℝ) = ((1 : ℕ) : ℝ) + 1 / 2 by norm_num]; exact rpow_nat_add_half hx0 1
    have h5 : x ^ (5 / 2 : ℝ) = x ^ 2 * √x := by
      rw [show (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num]; exact rpow_nat_add_half hx0 2
    have hwgt : 0 ≤ √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) := by positivity
    calc √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) * |x * (deriv (F s) x - f1 s x)|
        ≤ √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) *
            (N₁ * (a s ^ kin * x * (P s + a s * x) * Fb)) := by
          apply mul_le_mul_of_nonneg_left _ hwgt
          calc |x * (deriv (F s) x - f1 s x)| ≤ (N₀ + CR) * a s ^ kin * x * (P s + a s * x) * Fb :=
                hDu
            _ = (N₀ + CR) * (a s ^ kin * x * (P s + a s * x) * Fb) := by ring
            _ ≤ N₁ * (a s ^ kin * x * (P s + a s * x) * Fb) :=
                mul_le_mul_of_nonneg_right (by rw [hN₁def]; linarith) hG0
      _ = N₁ * (a s ^ kin * x * (P s + a s * x)) *
            (√(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) * Fb) := by ring
      _ ≤ N₁ * (a s ^ kin * x * (P s + a s * x)) *
            (Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (√cE * P s)) * √x) :=
          mul_le_mul_of_nonneg_left hcompb (by positivity)
      _ = N₁ * (Cst * √2 / √cE) * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J) *
            (x ^ (3 / 2 : ℝ) + a s / P s * x ^ (5 / 2 : ℝ)) := by
          rw [h3, h5, pow_succ]
          field_simp
          ring
      _ ≤ N₁ * K₂ * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J) *
            (x ^ (3 / 2 : ℝ) + a s / P s * x ^ (5 / 2 : ℝ)) := by
          have hK : N₁ * (Cst * √2 / √cE) ≤ N₁ * K₂ :=
            mul_le_mul_of_nonneg_left (by rw [hK₂def]; linarith) hN₁
          have hT : 0 ≤ a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J) *
              (x ^ (3 / 2 : ℝ) + a s / P s * x ^ (5 / 2 : ℝ)) := by
            have : 0 ≤ P s ^ (-J) := Real.rpow_nonneg hPs0.le _
            have : 0 ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
            have : 0 ≤ x ^ (5 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
            positivity
          have := mul_le_mul_of_nonneg_right hK hT
          linarith


set_option maxHeartbeats 4000000 in
/-- **Corollary `hotfuelgradv5:gaussian`, as stated** (hot common and natural Gaussian norms).
Under the hypotheses of `hot_fuel_gradient`, with the proved scale `P ≤ c_P√a e^{a/2}` and the
two-sided comparison `P^{-L} ≤ N'μ` (the facts the corollary's proof quotes), on
`ℋ(s) = [b₁(s), R_g/λ(s)]`, `m₁ = e^{-ax²/2}`, `m_ν = e^{-aLx²/2}` and with `N(a) = Na^{k+1}` times
a fixed power of `1 + a`:
`‖Du‖_{L²(m₁;ℋ)} ≤ N(a)δ²P^{-J-3/2}` (`hotfuelgradv5:common`),
`∫_ℋ m_ν|Du| ≤ N(a)δ²P^{-J-1-L} ≤ N(a)δ²P^{-J-1}μ` (`hotfuelgradv5:naturalmass`),
`‖Du‖_{L²(m_ν;ℋ)} ≤ N(a)δ²P^{-J-1-L/2} ≤ N(a)δ²P^{-J-1}√μ` (`hotfuelgradv5:naturalnorm`),
`‖√Ee^{Q_B(y_h)}Du‖_{L²(m₁;ℋ)} ≤ N(a)δ²P^{-J-1/2}` (`hotfuelgradv5:boostnorm`). -/
theorem hot_fuel_gaussian_weak {ρ ν₀ J Cst K₀ K₁ c₀ Cl C₁ Rg Re Cp Nin CR cE L cP : ℝ} {kin : ℕ}
    (hρ : 2 ≤ ρ) (hν₀ : 0 < ν₀) (hν₀1 : ν₀ ≤ 1) (hν₀h : 1 / 2 ≤ ν₀) (hJ : 0 ≤ J) (hCst : 0 < Cst) (hK₀ : 0 < K₀)
    (hK : K₀ < K₁) (hCl : 0 ≤ Cl) (hC₁ : 0 ≤ C₁) (hRg : 0 < Rg) (hRe : Rg < Re) (hCp : 0 ≤ Cp)
    (hNin : 0 ≤ Nin) (hCR : 0 ≤ CR) (hcE : 0 < cE) (hL : 0 < L) (hcP : 0 < cP) :
    ∃ P₀ N : ℝ, 0 ≤ N ∧
      ∀ {ν s₀ s₁ : ℝ} {a P δ Ξ aeff e W B Wd Bd ε N' μ : ℝ → ℝ}
        {w₀ wt w1 F Ab f f1 : ℝ → ℝ → ℝ},
      ν₀ ≤ ν → ν ≤ 1 →
      HotFuelChartW s₀ s₁ Cl K₀ c₀ C₁ Re a P δ Ξ aeff e W B Wd Bd w₀ wt w1 →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t) →
      ContinuousOn (Function.uncurry F)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ Re * Ξ p.1} →
      (∀ t ∈ Ioc s₀ s₁, ∀ y ∈ Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t),
        DifferentiableAt ℝ (F t) y) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t),
        ∃ Fxx Ft : ℝ, HasDerivAt (deriv (F t)) Fxx y ∧ HasDerivAt (fun t' => F t' y) Ft t ∧
          Ft = ν * Fxx - aeff t * y * deriv (F t) y + (ε t - Ab t y) * F t y) →
      (∀ t ∈ Icc s₀ s₁, |ε t| ≤ 1) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) ≤ y → y ≤ Re * Ξ t →
        0 ≤ F t y ∧ F t y ≤ fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t),
        0 ≤ Ab t y ∧ Ab t y ≤ Cp * P t ^ 2) →
      (∀ y ∈ Ioo (stripCut K₀ c₀ (P s₀)) (Re * Ξ s₀),
        HasDerivAt (F s₀) (deriv (F s₀) y) y ∧
          |deriv (F s₀) y| ≤
            Nin * a s₀ ^ kin * (P s₀ + a s₀ * y) * fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s₀ y) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₁ c₀ (P t) ≤ y → y ≤ Rg * Ξ t →
        HasDerivAt (f t) (f1 t y) y ∧ 0 ≤ f t y ∧ f t y ≤ fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y ∧
          |y * f1 t y| ≤ CR * P t * f t y ∧ cE * P t ^ 2 / y ^ 2 ≤ exp (w₀ t y)) →
      (∀ t ∈ Icc s₀ s₁, P t ≤ cP * √(a t) * exp (a t / 2) ∧ 0 ≤ N' t ∧ 0 ≤ μ t ∧
        P t ^ (-L) ≤ N' t * μ t) →
      ∀ s ∈ Icc s₀ s₁,
        √(∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
            (x * deriv (fun y => F s y - f s y) x) ^ 2 * gw (a s) x) ≤
          N * a s ^ (kin + 1) * (1 + a s) ^ (1 / 4 : ℝ) * δ s ^ 2 * P s ^ (-J - 3 / 2) ∧
        ∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
            |x * deriv (fun y => F s y - f s y) x| * gw (L * a s) x ≤
          N * a s ^ (kin + 1) * (1 + a s) ^ (L / 2) * δ s ^ 2 * P s ^ (-J - 1 - L) ∧
        ∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
            |x * deriv (fun y => F s y - f s y) x| * gw (L * a s) x ≤
          N * N' s * a s ^ (kin + 1) * (1 + a s) ^ (L / 2) * δ s ^ 2 * P s ^ (-J - 1) * μ s ∧
        √(∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
            (x * deriv (fun y => F s y - f s y) x) ^ 2 * gw (L * a s) x) ≤
          N * a s ^ (kin + 1) * (1 + a s) ^ (L / 4) * δ s ^ 2 * P s ^ (-J - 1 - L / 2) ∧
        √(∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
            (x * deriv (fun y => F s y - f s y) x) ^ 2 * gw (L * a s) x) ≤
          N * √(N' s) * a s ^ (kin + 1) * (1 + a s) ^ (L / 4) * δ s ^ 2 * P s ^ (-J - 1) *
            √(μ s) ∧
        √(∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
            (√(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) *
              (x * deriv (fun y => F s y - f s y) x)) ^ 2 * gw (a s) x) ≤
          N * a s ^ (kin + 1) * (1 + a s) ^ (1 / 4 : ℝ) * δ s ^ 2 * P s ^ (-J - 1 / 2) := by
  classical
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨P₀, Nt, hNt, hgrad⟩ := hot_fuel_gradient_weak (kin := kin) (Cl := Cl) (C₁ := C₁)
    hρ hν₀ hν₀1 hν₀h hJ hCst hK₀ hK hCl hC₁ hRg hRe hCp hNin hCR hcE
  obtain ⟨P₁, c, Cx, Ct, Λ, -, -, -, hcylT⟩ := hot_fuel_cylinders_weak (Cst := Cst) (c₀ := c₀) (J := J)
    hρ hν₀ hν₀1 hJ hCst hK₀ hK hCl hC₁ hRg hRe
  obtain ⟨C, hC, hgn⟩ := hot_gaussian_norms hL hcP
  refine ⟨max (max P₀ P₁) 1, C * Nt, by positivity, ?_⟩
  intro ν s₀ s₁ a P δ Ξ aeff e W B Wd Bd ε N' μ w₀ wt w1 F Ab f f1 hνν hν1 hH hbig hFc hdx hpw
    hε hval hpot hinit href hscale s hs
  have hS := hH.slow
  have hbig₀ : ∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t := fun t ht =>
    le_trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (sq_nonneg _)) (hbig t ht)
  have hbig₁ : ∀ t ∈ Icc s₀ s₁, P₁ * a t ^ 2 ≤ P t := fun t ht =>
    le_trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (sq_nonneg _)) (hbig t ht)
  have hpt := hgrad hνν hν1 hH hbig₀ hFc hdx hpw hε hval hpot hinit href
  obtain ⟨-, -, -, hcutR⟩ := hcylT hH hbig₁
  obtain ⟨has, hPs, hδs, hΞs, -, -, -⟩ := hS.pos s hs
  obtain ⟨hPsc, hN'0, hμ0, hPL⟩ := hscale s hs
  have haP : a s ≤ P s := by
    have h1 : a s ≤ a s ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) has
    have h2 : 1 * a s ^ 2 ≤ max (max P₀ P₁) 1 * a s ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    linarith [hbig s hs]
  -- the cuts
  obtain ⟨hb01, hb02⟩ := hcutR s hs
  have hb₁ : stripCut K₀ c₀ (P s) ≤ stripCut K₁ c₀ (P s) := by
    unfold stripCut
    have hlog : 0 ≤ log (P s) := Real.log_nonneg hPs
    have hP0 : 0 < P s := by linarith
    have : (K₀ * log (P s) - c₀) / P s ≤ (K₁ * log (P s) - c₀) / P s :=
      div_le_div_of_nonneg_right (by nlinarith) hP0.le
    linarith
  have hb₁1 : 1 ≤ stripCut K₁ c₀ (P s) := le_trans hb01 hb₁
  -- the measurable data
  set Du : ℝ → ℝ := fun x => x * deriv (fun y => F s y - f s y) x with hDu
  have hDum : Measurable Du := measurable_id.mul (measurable_deriv _)
  set wf : ℝ → ℝ := fun x => √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) with hwf
  have hwc : ContinuousOn wf (Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s)) := by
    have hmap : MapsTo (fun x : ℝ => (s, x)) (Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ Re * Ξ p.1} :=
      fun x hx => ⟨hs, le_trans hb₁ hx.1, le_trans hx.2
        (mul_le_mul_of_nonneg_right hRe.le hΞs.le)⟩
    have hw0 : ContinuousOn (fun x => w₀ s x) (Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s)) :=
      hH.w₀c.comp (continuous_const.prodMk continuous_id).continuousOn hmap
    have hB0 : 0 < B s := by linarith [hH.B1 s hs]
    have eQ : (fun x => QBf ρ (B s) (w₀ s x - W s)) = fun x =>
        B s * ((1 + (w₀ s x - W s) / (ρ * B s)) ^ ρ - 1) - (w₀ s x - W s) := by
      funext x; simp only [QBf]
    have hQ : ContinuousOn (fun x => QBf ρ (B s) (w₀ s x - W s))
        (Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s)) := by
      rw [eQ]
      exact (continuousOn_const.mul (((continuousOn_const.add ((hw0.sub continuousOn_const).div_const
        _)).rpow_const fun _ _ => Or.inr hρ0.le).sub continuousOn_const)).sub
          (hw0.sub continuousOn_const)
    exact (hw0.rexp.sqrt).mul hQ.rexp
  set w' : ℝ → ℝ := (Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s)).piecewise wf (fun _ => 0) with hw'
  have hwm : Measurable w' := hwc.measurable_piecewise continuousOn_const measurableSet_Icc
  have hw'eq : ∀ x ∈ Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s), w' x = wf x := fun x hx => by
    rw [hw']; exact Set.piecewise_eq_of_mem _ _ _ hx
  -- the pointwise bounds of `hotfuelgradv5:theorem`
  have pt1 : ∀ x ∈ Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s), |Du x| ≤
      Nt * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J - 1) *
        (x ^ (5 / 2 : ℝ) + a s / P s * x ^ (7 / 2 : ℝ)) := fun x hx =>
    (hpt s hs x hx.1 hx.2).2.1
  have pt2 : ∀ x ∈ Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s), |w' x * Du x| ≤
      Nt * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J) *
        (x ^ (3 / 2 : ℝ) + a s / P s * x ^ (5 / 2 : ℝ)) := by
    intro x hx
    rw [hw'eq x hx, abs_mul, abs_of_nonneg (by rw [hwf]; positivity)]
    exact (hpt s hs x hx.1 hx.2).2.2
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgn (N := Nt * a s ^ (kin + 1)) (N' := N' s) (μ := μ s)
    has hPs haP hPsc hb₁1 (by positivity) hN'0 hμ0 hDum hwm pt1 pt2 hPL
  have e6 : ∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s), (w' x * Du x) ^ 2 * gw (a s) x =
      ∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
        (√(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) *
          (x * deriv (fun y => F s y - f s y) x)) ^ 2 * gw (a s) x :=
    setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [hw'eq x hx]
  rw [e6] at g6
  refine ⟨le_of_le_of_eq g1 (by ring), le_of_le_of_eq g2 (by ring), le_of_le_of_eq g3 (by ring),
    le_of_le_of_eq g4 (by ring), le_of_le_of_eq g5 (by ring), le_of_le_of_eq g6 (by ring)⟩


end HotFuelWeak

end ThermoBlowup
