/-
Copyright (c) 2026. All rights reserved.

# Hot fuel and compensated fuel gradients (`hotfuelgradv5:cylinders`, `hotfuelgradv5:theorem`)

The local estimate on a moving region with diffusion `ν` (`region_local_gradient_nu`) follows from
the unit-diffusion estimate (`region_local_gradient`) by the change of variables `y = √ν ζ`, which
keeps the drift coefficient `A(t)` and turns `ν∂_y²` into `∂_ζ²`.
-/
import ThermoBlowup.HotTempGradient
import ThermoBlowup.HotBarrier

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

section HotFuelGradient

lemma deriv_comp_mul_left_real (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y => f (c * y)) x = c * deriv f (c * x) := by
  have := deriv_comp_mul_left c f x
  simpa [smul_eq_mul] using this

set_option maxHeartbeats 4000000 in
/-- **The local gradient estimate on a moving region with diffusion `ν ∈ (0, 1]`**:
for `v_t = νv_yy - A(t)yv_y + H` the conclusion of `region_local_gradient` holds with the drift
condition `r|A(t)x| ≤ √ν/40` and the bound `|v_y(s, x)| ≤ C(M/r + rH_m + L₀)/√ν`. -/
theorem region_local_gradient_nu : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {ν s₀ s₁ s x r M Hm L₀ : ℝ} {lo hi A : ℝ → ℝ} {v H : ℝ → ℝ → ℝ}, 0 < ν → ν ≤ 1 →
      ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1} →
      (∀ t ∈ Ioc s₀ s₁, ContDiffOn ℝ 2 (v t) (Ioo (lo t) (hi t))) →
      ContinuousOn (Function.uncurry (dSpace v))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (lo t) (hi t),
        HasDerivAt (fun t' => v t' y) (dTime v t y) t) →
      ContinuousOn (Function.uncurry (dTime v))
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} →
      ContinuousOn (Function.uncurry H)
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (lo t) (hi t),
        dTime v t y = ν * dSpace2 v t y - A t * y * dSpace v t y + H t y) →
      Continuous A →
      s ∈ Icc s₀ s₁ → 0 < r →
      (∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t → lo t < x - 4 * r ∧ x + 4 * r < hi t) →
      (∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t →
        r * |A t * x| ≤ √ν / 40 ∧ r ^ 2 * |A t| ≤ 1 / 40) →
      (∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t → ∀ y ∈ Icc (x - 4 * r) (x + 4 * r), |v t y| ≤ M) →
      0 ≤ Hm →
      (∀ t, s₀ < t → s - r ^ 2 / 2 < t → t < s → ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
        |H t y| ≤ Hm) →
      0 ≤ L₀ →
      (s - s₀ < r ^ 2 / 2 → ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧ |deriv (v s₀) y| ≤ L₀) →
      HasDerivAt (v s) (deriv (v s) x) x →
      |deriv (v s) x| ≤ C * (M / r + r * Hm + L₀) / √ν := by
  obtain ⟨C, hC1, hloc⟩ := region_local_gradient
  refine ⟨C, hC1, ?_⟩
  intro ν s₀ s₁ s x r M Hm L₀ lo hi A v H hν0 hν1 hvc hsp hdxc htime hdtc hHc hpde hA hs hr hcont
    hdrift hM hHm0 hHm hL₀ hinit hfin
  set σ := √ν with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr hν0
  have hσ1 : σ ≤ 1 := by rw [hσ, show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hν1
  have hσ2 : σ * σ = ν := Real.mul_self_sqrt hν0.le
  -- the rescaled function `Z(t, ζ) = v(t, σζ)`
  set Z : ℝ → ℝ → ℝ := fun t ζ => v t (σ * ζ) with hZ
  set H' : ℝ → ℝ → ℝ := fun t ζ => H t (σ * ζ) with hH'
  have hdSZ : ∀ t ζ, dSpace Z t ζ = σ * dSpace v t (σ * ζ) := fun t ζ =>
    deriv_comp_mul_left_real σ (v t) ζ
  have hdS2Z : ∀ t ζ, dSpace2 Z t ζ = ν * dSpace2 v t (σ * ζ) := by
    intro t ζ
    have h1 : deriv (Z t) = fun ζ => σ * deriv (v t) (σ * ζ) := funext fun ζ =>
      deriv_comp_mul_left_real σ (v t) ζ
    show deriv (deriv (Z t)) ζ = _
    rw [h1, deriv_const_mul_field, deriv_comp_mul_left_real σ (deriv (v t)) ζ, ← hσ2]
    unfold dSpace2; ring
  have hdTZ : ∀ t ζ, dTime Z t ζ = dTime v t (σ * ζ) := fun t ζ => rfl
  -- the map of the regions
  have hmapsC : ∀ (S : Set ℝ) (f g : ℝ → ℝ),
      MapsTo (fun p : ℝ × ℝ => (p.1, σ * p.2))
        {p : ℝ × ℝ | p.1 ∈ S ∧ f p.1 / σ ≤ p.2 ∧ p.2 ≤ g p.1 / σ}
        {p : ℝ × ℝ | p.1 ∈ S ∧ f p.1 ≤ p.2 ∧ p.2 ≤ g p.1} := by
    intro S f g p hp
    refine ⟨hp.1, ?_, ?_⟩
    · have := hp.2.1; rw [div_le_iff₀ hσ0] at this; simp only; linarith
    · have := hp.2.2; rw [le_div_iff₀ hσ0] at this; simp only; linarith
  have hmapsO : ∀ (S : Set ℝ) (f g : ℝ → ℝ),
      MapsTo (fun p : ℝ × ℝ => (p.1, σ * p.2))
        {p : ℝ × ℝ | p.1 ∈ S ∧ f p.1 / σ < p.2 ∧ p.2 < g p.1 / σ}
        {p : ℝ × ℝ | p.1 ∈ S ∧ f p.1 < p.2 ∧ p.2 < g p.1} := by
    intro S f g p hp
    refine ⟨hp.1, ?_, ?_⟩
    · have := hp.2.1; rw [div_lt_iff₀ hσ0] at this; simp only; linarith
    · have := hp.2.2; rw [lt_div_iff₀ hσ0] at this; simp only; linarith
  have hφc : Continuous fun p : ℝ × ℝ => (p.1, σ * p.2) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hIoo : ∀ t ζ, ζ ∈ Ioo (lo t / σ) (hi t / σ) → σ * ζ ∈ Ioo (lo t) (hi t) := by
    intro t ζ hζ
    constructor
    · have := hζ.1; rw [div_lt_iff₀ hσ0] at this; linarith
    · have := hζ.2; rw [lt_div_iff₀ hσ0] at this; linarith
  have hb := hloc (s₀ := s₀) (s₁ := s₁) (s := s) (x := x / σ) (r := r) (M := M) (Hm := Hm)
    (L₀ := σ * L₀) (lo := fun t => lo t / σ) (hi := fun t => hi t / σ) (A := A) (v := Z) (H := H')
    (hvc.comp hφc.continuousOn (hmapsC _ _ _))
    (fun t ht => (hsp t ht).comp (contDiff_const.mul contDiff_id).contDiffOn
      fun ζ hζ => hIoo t ζ hζ)
    (by
      have h : ContinuousOn (fun p : ℝ × ℝ => σ * Function.uncurry (dSpace v) (p.1, σ * p.2))
          {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ lo p.1 / σ < p.2 ∧ p.2 < hi p.1 / σ} :=
        continuousOn_const.mul (hdxc.comp hφc.continuousOn (hmapsO _ _ _))
      refine h.congr fun p _ => ?_
      exact hdSZ p.1 p.2)
    (fun t ht ζ hζ => htime t ht (σ * ζ) (hIoo t ζ hζ))
    (hdtc.comp hφc.continuousOn (hmapsO _ _ _))
    (hHc.comp hφc.continuousOn (hmapsO _ _ _))
    (by
      intro t ht ζ hζ
      rw [hdTZ, hdS2Z, hdSZ, hpde t ht (σ * ζ) (hIoo t ζ hζ)]
      ring)
    hA hs hr
    (by
      intro t ht htr
      obtain ⟨h1, h2⟩ := hcont t ht htr
      constructor
      · rw [div_lt_iff₀ hσ0]
        have : x / σ * σ = x := div_mul_cancel₀ x hσ0.ne'
        nlinarith
      · rw [lt_div_iff₀ hσ0]
        have : x / σ * σ = x := div_mul_cancel₀ x hσ0.ne'
        nlinarith)
    (by
      intro t ht htr
      obtain ⟨h1, h2⟩ := hdrift t ht htr
      refine ⟨?_, h2⟩
      rw [show A t * (x / σ) = A t * x / σ by ring, abs_div, abs_of_pos hσ0,
        mul_div_assoc', div_le_iff₀ hσ0]
      linarith)
    (by
      intro t ht htr ζ hζ
      apply hM t ht htr (σ * ζ)
      have h1 := hζ.1; have h2 := hζ.2
      have e : σ * (x / σ) = x := by field_simp
      constructor
      · nlinarith
      · nlinarith)
    hHm0
    (by
      intro t ht0 htr hts ζ hζ
      apply hHm t ht0 htr hts (σ * ζ)
      have h1 := hζ.1; have h2 := hζ.2
      have e : σ * (x / σ) = x := by field_simp
      constructor
      · nlinarith
      · nlinarith)
    (mul_nonneg hσ0.le hL₀)
    (by
      intro htr ζ hζ
      have hy : σ * ζ ∈ Ioo (x - 4 * r) (x + 4 * r) := by
        have h1 := hζ.1; have h2 := hζ.2
        have e : σ * (x / σ) = x := by field_simp
        constructor
        · nlinarith
        · nlinarith
      obtain ⟨hd, hbd⟩ := hinit htr (σ * ζ) hy
      have hcomp : HasDerivAt (Z s₀) (deriv (v s₀) (σ * ζ) * σ) ζ := by
        have hl : HasDerivAt (fun ζ => σ * ζ) σ ζ := by
          simpa using (hasDerivAt_id ζ).const_mul σ
        exact hd.comp ζ hl
      have hdv : deriv (Z s₀) ζ = σ * deriv (v s₀) (σ * ζ) := by rw [hcomp.deriv]; ring
      refine ⟨by rw [hdv]; convert hcomp using 1; ring, ?_⟩
      rw [hdv, abs_mul, abs_of_pos hσ0]
      exact mul_le_mul_of_nonneg_left hbd hσ0.le)
    (by
      have hl : HasDerivAt (fun ζ => σ * ζ) σ (x / σ) := by
        simpa using (hasDerivAt_id (x / σ)).const_mul σ
      have e : σ * (x / σ) = x := by field_simp
      have hd : HasDerivAt (v s) (deriv (v s) (σ * (x / σ))) (σ * (x / σ)) := by rw [e]; exact hfin
      have hcomp := hd.comp (x / σ) hl
      have hdv : deriv (Z s) (x / σ) = deriv (v s) (σ * (x / σ)) * σ := hcomp.deriv
      rw [hdv]; exact hcomp)
  -- back to `v`
  have e : σ * (x / σ) = x := by field_simp
  have hdv : deriv (Z s) (x / σ) = σ * deriv (v s) x := by
    rw [show deriv (Z s) (x / σ) = σ * deriv (v s) (σ * (x / σ)) from
      deriv_comp_mul_left_real σ (v s) (x / σ), e]
  rw [hdv, abs_mul, abs_of_pos hσ0] at hb
  rw [le_div_iff₀ hσ0]
  have hC0 : 0 ≤ C := by linarith
  have hMr : 0 ≤ M / r := by
    have := hM s ⟨hs.1, le_rfl⟩ (by nlinarith) x ⟨by linarith, by linarith⟩
    exact div_nonneg (le_trans (abs_nonneg _) this) hr.le
  have h1 : C * (M / r + r * Hm + σ * L₀) ≤ C * (M / r + r * Hm + L₀) := by
    apply mul_le_mul_of_nonneg_left _ hC0
    have : σ * L₀ ≤ L₀ := mul_le_of_le_one_left hL₀ hσ1
    linarith
  linarith

/-- **The spatial logarithmic variation of the barrier** (`(hotfuelgradv5:logvariation)`, first
part): `|ℓ_x| ≤ (2^{ρ-1}C₁ + 1/2)/x` when `0 < H ≤ 2` and `|w₀'| ≤ C₁/x`. -/
lemma hb_logx_bound {ρ H w1 x C₁ : ℝ} (hρ : 2 ≤ ρ) (hH0 : 0 ≤ H) (hH2 : H ≤ 2) (hx : 0 < x)
    (hw1 : |w1| ≤ C₁ / x) :
    |-(H ^ (ρ - 1) * w1) - 1 / 2 / x| ≤ (2 ^ (ρ - 1) * C₁ + 1 / 2) / x := by
  have hQ0 : 0 ≤ H ^ (ρ - 1) := Real.rpow_nonneg hH0 _
  have hQ2 : H ^ (ρ - 1) ≤ 2 ^ (ρ - 1) := Real.rpow_le_rpow hH0 hH2 (by linarith)
  have h1 : |H ^ (ρ - 1) * w1| ≤ 2 ^ (ρ - 1) * (C₁ / x) := by
    rw [abs_mul, abs_of_nonneg hQ0]
    exact mul_le_mul hQ2 hw1 (abs_nonneg _) (by positivity)
  have h2 : |1 / 2 / x| = 1 / 2 / x := abs_of_nonneg (by positivity)
  calc |-(H ^ (ρ - 1) * w1) - 1 / 2 / x| = |H ^ (ρ - 1) * w1 + 1 / 2 / x| := by
        rw [show -(H ^ (ρ - 1) * w1) - 1 / 2 / x = -(H ^ (ρ - 1) * w1 + 1 / 2 / x) by ring,
          abs_neg]
    _ ≤ |H ^ (ρ - 1) * w1| + |1 / 2 / x| := abs_add_le _ _
    _ ≤ 2 ^ (ρ - 1) * (C₁ / x) + 1 / 2 / x := by rw [h2]; linarith
    _ = (2 ^ (ρ - 1) * C₁ + 1 / 2) / x := by ring

/-- The time derivative of `log E₀ = hbL` at fixed `x`. -/
lemma hbL_hasDerivAt_t {ρ : ℝ} {W B : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ} {s x Wd Bd wt : ℝ} (hρ : 1 ≤ ρ)
    (hB : B s ≠ 0) (hWd : HasDerivAt W Wd s) (hBd : HasDerivAt B Bd s)
    (hwt : HasDerivAt (fun σ => w₀ σ x) wt s) :
    HasDerivAt (fun σ => hbL ρ W B w₀ σ x)
      (Wd + Bd * (hbH ρ W B w₀ s x ^ ρ - 1) +
        hbH ρ W B w₀ s x ^ (ρ - 1) * ((wt - Wd) - (w₀ s x - W s) * Bd / B s)) s := by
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
  have h : HasDerivAt (fun σ => W σ + B σ * (hbH ρ W B w₀ σ x ^ ρ - 1))
      (Wd + (Bd * (hbH ρ W B w₀ s x ^ ρ - 1) + B s *
        (((wt - Wd) * (ρ * B s) - (w₀ s x - W s) * (ρ * Bd)) / (ρ * B s) ^ 2 * ρ *
          hbH ρ W B w₀ s x ^ (ρ - 1)))) s := hWd.add (hBd.mul (hp.sub_const 1))
  show HasDerivAt (fun σ => W σ + B σ * (hbH ρ W B w₀ σ x ^ ρ - 1)) _ s
  convert h using 1
  field_simp
  ring

/-- **The temporal variation of `log E₀`** (`(hotfuelgradv5:logvariation)`, second part): with the
chart rate `B_s = (𝒲_h)_s + 2a_eff`, `|(𝒲_h)_s| ≤ a`, `|a_eff| ≤ 2a`, `|ℰ_h| ≤ a`, `|w₀'| ≤ C₁/x`
and `H ∈ [0, 2]`, `|∂_s log E₀| ≤ K_t a`. -/
lemma hbL_t_bound {ρ a Wd Bd aeff H w0W B wt w1 x C₁ : ℝ} (hρ : 2 ≤ ρ) (ha : 0 ≤ a)
    (hW : |Wd| ≤ a) (haeff : |aeff| ≤ 2 * a) (hrate : Bd = Wd + 2 * aeff) (hH0 : 0 ≤ H)
    (hH2 : H ≤ 2) (hB : 0 < B) (hw0W : |w0W| ≤ B) (hE : |wt + aeff * (x * w1 + 2)| ≤ a)
    (hx : 0 < x) (hw1 : |w1| ≤ C₁ / x) (hC₁ : 0 ≤ C₁) :
    |Wd + Bd * (H ^ ρ - 1) + H ^ (ρ - 1) * ((wt - Wd) - w0W * Bd / B)| ≤
      (1 + 5 * (2 ^ ρ + 1) + 2 ^ (ρ - 1) * (12 + 2 * C₁)) * a := by
  have hBd : |Bd| ≤ 5 * a := by
    rw [hrate]
    calc |Wd + 2 * aeff| ≤ |Wd| + |2 * aeff| := abs_add_le _ _
      _ ≤ a + 2 * (2 * a) := by rw [abs_mul, abs_two]; linarith
      _ = 5 * a := by ring
  have hQ0 : 0 ≤ H ^ (ρ - 1) := Real.rpow_nonneg hH0 _
  have hQ2 : H ^ (ρ - 1) ≤ 2 ^ (ρ - 1) := Real.rpow_le_rpow hH0 hH2 (by linarith)
  have hHρ : |H ^ ρ - 1| ≤ 2 ^ ρ + 1 := by
    have h1 : H ^ ρ ≤ 2 ^ ρ := Real.rpow_le_rpow hH0 hH2 (by linarith)
    have h2 : 0 ≤ H ^ ρ := Real.rpow_nonneg hH0 _
    rw [abs_le]; constructor <;> linarith
  have hxw : |x * w1| ≤ C₁ := by
    rw [abs_mul, abs_of_pos hx]
    calc x * |w1| ≤ x * (C₁ / x) := mul_le_mul_of_nonneg_left hw1 hx.le
      _ = C₁ := by field_simp
  have hwt : |wt| ≤ a + 2 * a * (C₁ + 2) := by
    have h1 : |aeff * (x * w1 + 2)| ≤ 2 * a * (C₁ + 2) := by
      rw [abs_mul]
      exact mul_le_mul haeff (le_trans (abs_add_le _ _) (by rw [abs_two]; linarith))
        (abs_nonneg _) (by linarith)
    have h2 := abs_sub (wt + aeff * (x * w1 + 2)) (aeff * (x * w1 + 2))
    rw [show wt + aeff * (x * w1 + 2) - aeff * (x * w1 + 2) = wt by ring] at h2
    linarith
  have hw0Bd : |w0W * Bd / B| ≤ 5 * a := by
    rw [abs_div, abs_mul, abs_of_pos hB, div_le_iff₀ hB]
    calc |w0W| * |Bd| ≤ B * (5 * a) := mul_le_mul hw0W hBd (abs_nonneg _) hB.le
      _ = 5 * a * B := by ring
  have hin : |(wt - Wd) - w0W * Bd / B| ≤ (12 + 2 * C₁) * a := by
    have h1 := abs_sub (wt - Wd) (w0W * Bd / B)
    have h2 := abs_sub wt Wd
    linarith
  have hQin : |H ^ (ρ - 1) * ((wt - Wd) - w0W * Bd / B)| ≤ 2 ^ (ρ - 1) * ((12 + 2 * C₁) * a) := by
    rw [abs_mul, abs_of_nonneg hQ0]
    exact mul_le_mul hQ2 hin (abs_nonneg _) (by positivity)
  have hBdH : |Bd * (H ^ ρ - 1)| ≤ 5 * a * (2 ^ ρ + 1) := by
    rw [abs_mul]; exact mul_le_mul hBd hHρ (abs_nonneg _) (by linarith)
  calc |Wd + Bd * (H ^ ρ - 1) + H ^ (ρ - 1) * ((wt - Wd) - w0W * Bd / B)|
      ≤ |Wd| + |Bd * (H ^ ρ - 1)| + |H ^ (ρ - 1) * ((wt - Wd) - w0W * Bd / B)| := by
        have h1 := abs_add_le (Wd + Bd * (H ^ ρ - 1)) (H ^ (ρ - 1) * ((wt - Wd) - w0W * Bd / B))
        have h2 := abs_add_le Wd (Bd * (H ^ ρ - 1))
        linarith
    _ ≤ a + 5 * a * (2 ^ ρ + 1) + 2 ^ (ρ - 1) * ((12 + 2 * C₁) * a) := by linarith
    _ = (1 + 5 * (2 ^ ρ + 1) + 2 ^ (ρ - 1) * (12 + 2 * C₁)) * a := by ring

/-- `H = 1 + y_h/(ρB) ∈ [1/2, 3/2]` on the scalar range `-B ≤ y_h ≤ B`, `ρ ≥ 2`. -/
lemma hbH_range {ρ : ℝ} {W B : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ} {t y : ℝ} (hρ : 2 ≤ ρ) (hB : 0 < B t)
    (h1 : -B t ≤ w₀ t y - W t) (h2 : w₀ t y - W t ≤ B t) :
    1 / 2 ≤ hbH ρ W B w₀ t y ∧ hbH ρ W B w₀ t y ≤ 3 / 2 := by
  have hρB : 0 < ρ * B t := by positivity
  have key : |(w₀ t y - W t) / (ρ * B t)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hρB, div_le_iff₀ hρB]
    have : |w₀ t y - W t| ≤ B t := abs_le.mpr ⟨h1, h2⟩
    nlinarith
  have := abs_le.mp key
  unfold hbH
  constructor <;> linarith [this.1, this.2]

/-- `log E₀ = w₀ + Q_B(y_h)`: the barrier exponent `hbL` is `w₀ + QBf ρ B (w₀ - 𝒲_h)`. -/
lemma hbL_eq_QBf {ρ : ℝ} {W B : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ} {t y : ℝ} :
    hbL ρ W B w₀ t y = w₀ t y + QBf ρ (B t) (w₀ t y - W t) := by
  unfold hbL hbH QBf; ring

/-- Logarithms of quantities comparable within a factor `2` differ by at most `1`. -/
lemma abs_log_sub_le_one_of_two {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : p ≤ 2 * q)
    (h2 : q ≤ 2 * p) : |log p - log q| ≤ 1 := by
  have l1 : log p ≤ log 2 + log q := by
    rw [← Real.log_mul two_ne_zero hq.ne']; exact Real.log_le_log hp h1
  have l2 : log q ≤ log 2 + log p := by
    rw [← Real.log_mul two_ne_zero hp.ne']; exact Real.log_le_log hq h2
  have := Real.log_two_lt_d9
  rw [abs_le]; constructor <;> linarith

/-- `log(C_*aδ²P^{-J}) = log C_* + log a + 2 log δ - J log P`. -/
lemma log_fuelPi {Cst a δ P J : ℝ} (hC : 0 < Cst) (ha : 0 < a) (hδ : 0 < δ) (hP : 0 < P) :
    log (Cst * a * δ ^ 2 * P ^ (-J)) = log Cst + log a + 2 * log δ - J * log P := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul hC.ne' ha.ne', Real.log_pow, Real.log_rpow hP]
  push_cast; ring

/-- **The log-scale motion of `Ξ = 1/λ`**: `|log Ξ(s) - log Ξ(t)| ≤ 3a(s)(s - t)` over short
times. -/
lemma SlowChart.xi_log {s₀ s₁ Cl : ℝ} {a P δ Ξ aeff e : ℝ → ℝ}
    (hS : SlowChart s₀ s₁ Cl a P δ Ξ aeff e) (hCl : 0 ≤ Cl) {t s : ℝ} (ht : s₀ ≤ t)
    (hts : t ≤ s) (hs : s ≤ s₁) (h1 : Cl * (s - t) ≤ 1 / 4) :
    |log (Ξ s) - log (Ξ t)| ≤ 3 * a s * (s - t) := by
  have hsub : ∀ {u : ℝ}, t ≤ u → Icc u s ⊆ Icc s₀ s₁ := fun hu x hx =>
    ⟨ht.trans (hu.trans hx.1), hx.2.trans hs⟩
  have hsub' : ∀ {u : ℝ}, t ≤ u → ∀ τ ∈ Ioo u s, τ ∈ Ioc s₀ s₁ := fun hu τ hτ =>
    ⟨lt_of_le_of_lt (ht.trans hu) hτ.1, hτ.2.le.trans hs⟩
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

/-- The hot fuel barrier `F̄ = C_*aδ²P^{-J}E₀^{-1}(b₀/x)^{1/2}` of `(hotfuelgradv5:value)`, with the
earlier hot cut `b₀ = 1 + (K₀ log P - c₀)/P` of `(hotfuelgradv5:buffers)`. -/
noncomputable def fuelBar (ρ J Cst K₀ c₀ : ℝ) (a P δ W B : ℝ → ℝ) (w₀ : ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ :=
  hotBar ρ (1 / 2) (fun t => Cst * a t * δ t ^ 2 * P t ^ (-J)) W B
    (fun t => stripCut K₀ c₀ (P t)) w₀

/-- The chart and profile facts of `hotfuelgradv5:section` in explicit form: the slow scales
(`|a_s| + |(log P)_s| ≤ C_l e`, `(log δ)_s`, the frame `Ξ = 1/λ` with `Ξ_s = a_effΞ`), the chart
rate `B_s = (𝒲_h)_s + 2a_eff` with `|(𝒲_h)_s| ≤ a`, and the profile facts on the value domain
`b₀ ≤ x ≤ R_eΞ`: `-B ≤ y_h ≤ B`, `|w₀'| ≤ C₁/x` and `|ℰ_h| = |w₀_s + a_eff(xw₀' + 2)| ≤ a`. -/
structure HotFuelChart (s₀ s₁ Cl K₀ c₀ C₁ Re : ℝ) (a P δ Ξ aeff e W B Wd Bd : ℝ → ℝ)
    (w₀ wt w1 : ℝ → ℝ → ℝ) : Prop where
  slow : SlowChart s₀ s₁ Cl a P δ Ξ aeff e
  aeffc : Continuous aeff
  Wc : ContinuousOn W (Icc s₀ s₁)
  Bc : ContinuousOn B (Icc s₀ s₁)
  WBd : ∀ t ∈ Ioc s₀ s₁, HasDerivAt W (Wd t) t ∧ HasDerivAt B (Bd t) t ∧
    Bd t = Wd t + 2 * aeff t ∧ |Wd t| ≤ a t
  B1 : ∀ t ∈ Icc s₀ s₁, 1 ≤ B t
  w₀c : ContinuousOn (Function.uncurry w₀)
    {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ Re * Ξ p.1}
  px : ∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) < y → y < Re * Ξ t →
    HasDerivAt (w₀ t) (w1 t y) y ∧ -B t ≤ w₀ t y - W t ∧ w₀ t y - W t ≤ B t ∧ |w1 t y| ≤ C₁ / y
  pt : ∀ t ∈ Ioc s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) < y → y < Re * Ξ t →
    HasDerivAt (fun σ => w₀ σ y) (wt t y) t ∧ |wt t y + aeff t * (y * w1 t y + 2)| ≤ a t

set_option maxHeartbeats 3000000 in
/-- **The backward window** of `hotfuelgradv5:cylinders` at one time `τ ∈ [s - r²/2, s]`:
comparability of the scales, containment of the cylinder `[x - 4r, x + 4r]` in the value domain
and the drift bounds, for `r = c/(P + ax)`. -/
lemma fuel_window {Cl K₀ c₀ c Rg Re ν₀ : ℝ} {s₀ s₁ : ℝ} {a P δ Ξ aeff e : ℝ → ℝ}
    (hS : SlowChart s₀ s₁ Cl a P δ Ξ aeff e) (hCl : 0 ≤ Cl) (hK₀ : 0 < K₀) (hc0 : 0 < c)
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

end HotFuelGradient

end ThermoBlowup
