/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Lemma `coldgradv5:strip` for the constructed family

"The derivative trace follows from wider strip values": for the raw perturbation `(u, v)` of a
chart of the constructed family, on two nested logarithmic strips
`I_in(s) ⋐ I_out(s)`, `I_K(s) = {x ≥ 0 : |c₀ + P_b(s)(x − 1)| ≤ K log P_b(s)}`,

  `sup_{I_out(s)} |(u, v)| ≤ N(a)Δ`,  `sup_{I_out(s₀)} |∂ₓ(u, v)(s₀)| ≤ N(a₀)P₀Δ₀`

imply `sup_{I_in(s)} |∂ₓ(u, v)| ≤ N(a)P_bΔ` uniformly down to `s = s₀`
(`coldgradv5_strip_family`).

The proof follows the paper.  On the outer strip the reference profile is bounded
(`StripFacts`), Taylor's formula gives `|Q_B(y_h + v)| ≤ N(a)/B` and, keeping the exact
cancellation, `|(f + u)e^{v + Q_B(y_h + v)} − f| ≤ N(a)Δ` (`strip_reaction`), so both raw
equations have scalar forcing `≤ N(a)P_b²Δ` (`strip_forcing`, `strip_point`).  At an inner-strip
point one takes the backward parabolic cylinder of spatial radius `r = 1/P_b` and time length
`r²` (cut at `s₀`); the slow scale bounds give comparability of `P_b`, `Δ` on the cylinder
(`strip_time_compare`) and the cylinder stays in the outer strip (`strip_cylinder_mem`).  The
localized estimate `|z_x| ≤ C{r⁻¹ sup|z| + r sup|G_z|}`, with the initial Lipschitz norm on
cylinders meeting `s₀`, is `Coupling.local_gradient_estimate` of `LocalCoupling.lean`.
-/
import ThermoBlowup.StripFacts

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-! ### Slow variation along the trajectory -/

/-- A function with nonnegative interior derivative is nondecreasing on a closed interval. -/
lemma le_of_interior_deriv_nonneg {f : ℝ → ℝ} {s₀ s₁ : ℝ} (hc : ContinuousOn f (Icc s₀ s₁))
    (hd : ∀ s ∈ Ioo s₀ s₁, ∃ f' : ℝ, HasDerivAt f f' s ∧ 0 ≤ f')
    {s t : ℝ} (hs : s ∈ Icc s₀ s₁) (ht : t ∈ Icc s₀ s₁) (hst : s ≤ t) : f s ≤ f t := by
  have hm : MonotoneOn f (Icc s₀ s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) hc ?_ ?_
    · intro σ hσ
      rw [interior_Icc] at hσ
      obtain ⟨f', hf', -⟩ := hd σ hσ
      exact hf'.differentiableAt.differentiableWithinAt
    · intro σ hσ
      rw [interior_Icc] at hσ
      obtain ⟨f', hf', hb⟩ := hd σ hσ
      rw [hf'.deriv]; exact hb
  exact hm hs ht hst

/-- Lipschitz bound on a closed interval from a bound for the interior derivative. -/
lemma abs_sub_le_of_interior_deriv_bound {f : ℝ → ℝ} {s₀ s₁ C : ℝ}
    (hc : ContinuousOn f (Icc s₀ s₁))
    (hd : ∀ s ∈ Ioo s₀ s₁, ∃ f' : ℝ, HasDerivAt f f' s ∧ |f'| ≤ C)
    {s t : ℝ} (hs : s ∈ Icc s₀ s₁) (ht : t ∈ Icc s₀ s₁) (hst : s ≤ t) :
    |f t - f s| ≤ C * (t - s) := by
  have hcl : ContinuousOn (fun σ : ℝ => C * σ) (Icc s₀ s₁) :=
    (continuous_const.mul continuous_id).continuousOn
  have h1 : (fun σ => C * σ - f σ) s ≤ (fun σ => C * σ - f σ) t := by
    refine le_of_interior_deriv_nonneg (hcl.sub hc) ?_ hs ht hst
    intro σ hσ
    obtain ⟨f', hf', hb⟩ := hd σ hσ
    have hl : HasDerivAt (fun σ : ℝ => C * σ) (C * 1) σ := (hasDerivAt_id' σ).const_mul C
    refine ⟨C * 1 - f', hl.sub hf', ?_⟩
    have := (abs_le.mp hb).2
    linarith
  have h2 : (fun σ => C * σ + f σ) s ≤ (fun σ => C * σ + f σ) t := by
    refine le_of_interior_deriv_nonneg (hcl.add hc) ?_ hs ht hst
    intro σ hσ
    obtain ⟨f', hf', hb⟩ := hd σ hσ
    have hl : HasDerivAt (fun σ : ℝ => C * σ) (C * 1) σ := (hasDerivAt_id' σ).const_mul C
    refine ⟨C * 1 + f', hl.add hf', ?_⟩
    have := (abs_le.mp hb).1
    linarith
  simp only at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **Comparability along the trajectory**: if `β_s = eβ` with `0 ≤ e ≤ 1` and
`|β ∂_β P_b| ≤ 3P_b`, then `log β` is nondecreasing and 1-Lipschitz and `log P_b` is
3-Lipschitz in `s`. -/
lemma strip_time_compare {β e Pf : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hβc : ContinuousOn β (Icc s₀ s₁)) (hβd : ∀ s ∈ Ioo s₀ s₁, HasDerivAt β (e s * β s) s)
    (hβ0 : ∀ s ∈ Icc s₀ s₁, 0 < β s) (he : ∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ 1)
    (hdP : ∀ s ∈ Icc s₀ s₁, ∃ P' : ℝ, HasDerivAt Pf P' (β s) ∧ |β s * P'| ≤ 3 * Pf (β s))
    (hP0 : ∀ s ∈ Icc s₀ s₁, 0 < Pf (β s))
    {s t : ℝ} (hs : s ∈ Icc s₀ s₁) (ht : t ∈ Icc s₀ s₁) (hst : s ≤ t) :
    log (β s) ≤ log (β t) ∧ log (β t) ≤ log (β s) + (t - s) ∧
      |log (Pf (β t)) - log (Pf (β s))| ≤ 3 * (t - s) := by
  have hlc : ContinuousOn (fun σ => log (β σ)) (Icc s₀ s₁) :=
    hβc.log (fun σ hσ => (hβ0 σ hσ).ne')
  have hld : ∀ σ ∈ Ioo s₀ s₁, HasDerivAt (fun σ => log (β σ)) (e σ) σ := by
    intro σ hσ
    have hσ' := Ioo_subset_Icc_self hσ
    have h := (hβd σ hσ).log (hβ0 σ hσ').ne'
    have e1 : e σ * β σ / β σ = e σ := by
      have := (hβ0 σ hσ').ne'
      field_simp
    rwa [e1] at h
  have hPc : ContinuousOn (fun σ => log (Pf (β σ))) (Icc s₀ s₁) := by
    apply ContinuousOn.log
    · intro σ hσ
      obtain ⟨P', hP', -⟩ := hdP σ hσ
      exact hP'.continuousAt.comp_continuousWithinAt (hβc σ hσ)
    · exact fun σ hσ => (hP0 σ hσ).ne'
  have hPd : ∀ σ ∈ Ioo s₀ s₁, ∃ f' : ℝ, HasDerivAt (fun σ => log (Pf (β σ))) f' σ ∧ |f'| ≤ 3 := by
    intro σ hσ
    have hσ' := Ioo_subset_Icc_self hσ
    obtain ⟨P', hP', hb⟩ := hdP σ hσ'
    have h1 : HasDerivAt (fun σ => Pf (β σ)) (P' * (e σ * β σ)) σ :=
      HasDerivAt.comp (h₂ := Pf) (h := β) σ hP' (hβd σ hσ)
    have h2 := h1.log (hP0 σ hσ').ne'
    refine ⟨P' * (e σ * β σ) / Pf (β σ), h2, ?_⟩
    rw [abs_div, abs_of_pos (hP0 σ hσ'), div_le_iff₀ (hP0 σ hσ')]
    have e2 : P' * (e σ * β σ) = e σ * (β σ * P') := by ring
    rw [e2, abs_mul, abs_of_nonneg (he σ hσ').1]
    have h3 := (he σ hσ').2
    have h4 := abs_nonneg (β σ * P')
    have h5 : e σ * |β σ * P'| ≤ 1 * |β σ * P'| := mul_le_mul_of_nonneg_right h3 h4
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact le_of_interior_deriv_nonneg hlc
      (fun σ hσ => ⟨e σ, hld σ hσ, (he σ (Ioo_subset_Icc_self hσ)).1⟩) hs ht hst
  · have h := abs_sub_le_of_interior_deriv_bound (C := 1) hlc
      (fun σ hσ => ⟨e σ, hld σ hσ, by
        rw [abs_of_nonneg (he σ (Ioo_subset_Icc_self hσ)).1]
        exact (he σ (Ioo_subset_Icc_self hσ)).2⟩) hs ht hst
    have := (abs_le.mp h).2
    linarith
  · exact abs_sub_le_of_interior_deriv_bound hPc hPd hs ht hst

/-! ### Geometry of the strips -/

/-- Points of a logarithmic strip are within `3/5` of `x = 1`. -/
lemma strip_x_near_one {c₀ P Ko x : ℝ} (hc₀ : |c₀| ≤ 5 / 4) (hP : 10 ^ 8 ≤ P)
    (hK : Ko * log P ≤ P / 2 + 5 / 4) (hx : |c₀ + P * (x - 1)| ≤ Ko * log P) :
    |x - 1| ≤ 3 / 5 := by
  have hP0 : 0 < P := by linarith
  have h1 : |P * (x - 1)| ≤ Ko * log P + 5 / 4 := by
    have e : P * (x - 1) = (c₀ + P * (x - 1)) - c₀ := by ring
    rw [e]
    have := abs_sub (c₀ + P * (x - 1)) c₀
    linarith
  rw [abs_mul, abs_of_pos hP0] at h1
  have h2 : P * |x - 1| ≤ P * (3 / 5) := by nlinarith
  exact le_of_mul_le_mul_left h2 hP0

/-- **A parabolic cylinder of radius `1/P_e` around an inner-strip point stays in the outer
strip**, when the scale varies by `|log P_s − log P_e| ≤ 3r²`. -/
lemma strip_cylinder_mem {c₀ Pe Ps Kin Kout xc x r : ℝ} (hPe : 10 ^ 8 ≤ Pe)
    (hr : r = 1 / Pe) (hKout : 0 ≤ Kout)
    (hlog : |log Ps - log Pe| ≤ 3 * r ^ 2) (hPs : 0 < Ps)
    (hxc : |c₀ + Pe * (xc - 1)| ≤ Kin * log Pe) (hxc1 : |xc - 1| ≤ 3 / 5)
    (hx : |x - xc| ≤ r) (hKK : 2 + 3 * Kout ≤ (Kout - Kin) * log Pe) :
    |x - 1| ≤ 1 ∧ |c₀ + Ps * (x - 1)| ≤ Kout * log Ps := by
  have hPe0 : 0 < Pe := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 10 ^ 8 := by
    rw [hr]; exact one_div_le_one_div_of_le (by norm_num) hPe
  have hr2 : r ^ 2 ≤ 1 / 10 ^ 8 * r := by nlinarith
  have hrP : Pe * r = 1 := by rw [hr]; field_simp
  have hθ1 : |log Ps - log Pe| ≤ 1 := by nlinarith
  have hexp : exp (log Ps - log Pe) = Ps / Pe := by
    rw [exp_sub, exp_log hPs, exp_log hPe0]
  have h1 := Real.abs_exp_sub_one_le hθ1
  rw [hexp] at h1
  have h2 : |Ps - Pe| ≤ 1 := by
    have e : Ps - Pe = Pe * (Ps / Pe - 1) := by field_simp
    rw [e, abs_mul, abs_of_pos hPe0]
    have h3 : Pe * |Ps / Pe - 1| ≤ Pe * (2 * (3 * r ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hPe0.le
    have h4 : Pe * (2 * (3 * r ^ 2)) = 6 * r * (Pe * r) := by ring
    rw [h4, hrP] at h3
    linarith
  have hx1 : |x - 1| ≤ 1 := by
    have e : x - 1 = (x - xc) + (xc - 1) := by ring
    rw [e]
    have := abs_add_le (x - xc) (xc - 1)
    linarith
  refine ⟨hx1, ?_⟩
  have e : c₀ + Ps * (x - 1) = (c₀ + Pe * (xc - 1)) + (Ps - Pe) * (x - 1) + Pe * (x - xc) := by
    ring
  have h5 : |(Ps - Pe) * (x - 1)| ≤ 1 := by
    rw [abs_mul]
    have := mul_le_mul h2 hx1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have h6 : |Pe * (x - xc)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hPe0]
    have := mul_le_mul_of_nonneg_left hx hPe0.le
    linarith
  have h7 : |c₀ + Ps * (x - 1)| ≤ Kin * log Pe + 2 := by
    rw [e]
    have a1 := abs_add_le ((c₀ + Pe * (xc - 1)) + (Ps - Pe) * (x - 1)) (Pe * (x - xc))
    have a2 := abs_add_le (c₀ + Pe * (xc - 1)) ((Ps - Pe) * (x - 1))
    linarith
  have h8 : log Pe - 1 ≤ log Ps := by
    have := (abs_le.mp hθ1).1
    linarith
  have h9 : Kout * (log Pe - 1) ≤ Kout * log Ps := mul_le_mul_of_nonneg_left h8 hKout
  nlinarith

/-! ### The forcing on the strip -/

/-- The constant of the Taylor bound `|Q_B(z)| ≤ c_ρ z²/B`. -/
noncomputable def qbC (ρ : ℝ) : ℝ :=
  ρ * (ρ - 1) * ((1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2)) / ρ ^ 2

lemma qbC_nonneg {ρ : ℝ} (hρ : 1 ≤ ρ) : 0 ≤ qbC ρ := by
  unfold qbC
  have h1 : 0 ≤ ρ - 1 := by linarith
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (ρ - 2) := Real.rpow_nonneg (by norm_num) _
  have h3 : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (ρ - 2) := Real.rpow_nonneg (by norm_num) _
  have h4 : 0 ≤ ρ := by linarith
  positivity

/-- **The reaction bracket on the strip**, keeping the exact cancellation:
`|(f + u)e^{v + Q_B(y_h + v)} − f| ≤ 2f(|v| + c_ρZ²/B) + 3|u|` when `|y_h + v| ≤ Z ≤ ρB/2`
and `|v| + c_ρZ²/B ≤ 1`. -/
lemma strip_reaction {ρ B f u v yh Z : ℝ} (hρ : 1 ≤ ρ) (hB : 0 < B) (hf : 0 ≤ f)
    (hz : |yh + v| ≤ Z) (hZB : Z ≤ ρ * B / 2) (hsm : |v| + qbC ρ * Z ^ 2 / B ≤ 1) :
    |(f + u) * rawExp ρ B yh v - f| ≤ 2 * f * (|v| + qbC ρ * Z ^ 2 / B) + 3 * |u| := by
  have hρ0 : 0 < ρ := by linarith
  have hQ := QB_bound hρ hB (z := yh + v) (hz.trans hZB)
  have hqc := qbC_nonneg hρ
  have hz2 : (yh + v) ^ 2 ≤ Z ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hQ' : |B * ((1 + (yh + v) / (ρ * B)) ^ ρ - 1) - (yh + v)| ≤ qbC ρ * Z ^ 2 / B := by
    refine hQ.trans ?_
    have e : ρ * (ρ - 1) * ((1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2)) * (yh + v) ^ 2
        / (ρ ^ 2 * B) = qbC ρ * (yh + v) ^ 2 / B := by
      unfold qbC
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ hB.le
    exact mul_le_mul_of_nonneg_left hz2 hqc
  obtain ⟨t, ht⟩ : ∃ t, t = v + (B * ((1 + (yh + v) / (ρ * B)) ^ ρ - 1) - (yh + v)) := ⟨_, rfl⟩
  have htb : |t| ≤ |v| + qbC ρ * Z ^ 2 / B := by
    rw [ht]
    have := abs_add_le v (B * ((1 + (yh + v) / (ρ * B)) ^ ρ - 1) - (yh + v))
    linarith
  have ht1 : |t| ≤ 1 := htb.trans hsm
  have h1 := Real.abs_exp_sub_one_le ht1
  have h2 : exp t ≤ 3 := by
    have := (abs_le.mp h1).2
    linarith
  have hr : rawExp ρ B yh v = exp t := by rw [ht]; rfl
  rw [hr]
  have e : (f + u) * exp t - f = f * (exp t - 1) + u * exp t := by ring
  rw [e]
  have a1 := abs_add_le (f * (exp t - 1)) (u * exp t)
  rw [abs_mul, abs_mul, abs_of_nonneg hf, abs_of_pos (exp_pos t)] at a1
  have a2 : f * |exp t - 1| ≤ f * (2 * (|v| + qbC ρ * Z ^ 2 / B)) :=
    mul_le_mul_of_nonneg_left (by linarith) hf
  have a3 : |u| * exp t ≤ |u| * 3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg u)
  linarith

/-- **The scalar forcings of the raw equations on the strip**: with the reference bounds
`≤ c₃T`, the chart coefficients `≤ c₁TΔ̄`, the reaction bracket `≤ c₄T²Δ̄` and `E ≤ 2P̄²`,
both forcings are `≤ N T³P̄²Δ̄`. -/
lemma strip_forcing {T Pbar Δbar c₁ c₂ c₃ c₄ c₅ c₆ e b c μ f bfd xf xw bwd yh E R L ε : ℝ}
    (hT : 1 ≤ T) (hP : 1 ≤ Pbar) (hΔ : 0 ≤ Δbar)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hc₅ : 0 ≤ c₅)
    (he : |e| ≤ c₁ * T * Δbar) (hb : |b| ≤ c₁ * T * Δbar) (hc : |c| ≤ c₁ * T * Δbar)
    (hμ : |μ| ≤ c₂ * T) (hf : |f| ≤ c₃ * T) (hbfd : |bfd| ≤ c₃ * T * (c₃ * T))
    (hxf : |xf| ≤ c₃ * T * Pbar) (hxw : |xw| ≤ c₃ * T * Pbar) (hbwd : |bwd| ≤ c₃ * T)
    (hyh : |yh| ≤ c₃ * T) (hE : |E| ≤ 2 * Pbar ^ 2) (hR : |R| ≤ c₄ * T ^ 2 * Δbar)
    (hε : |ε| ≤ c₅ * T) (hone : 1 ≤ c₆ * (Pbar ^ 2 * Δbar)) (hL : |L| ≤ 2) :
    |e * (f - bfd) + 2 * μ * b * f + c * xf - E * R|
        ≤ (c₁ * (c₃ + c₃ ^ 2) + 2 * c₂ * c₁ * c₃ + c₁ * c₃ + 2 * c₄) * T ^ 3 * Pbar ^ 2 * Δbar ∧
      |c * xw + ε * yh - e * bwd + L * (E * R)|
        ≤ (2 * c₁ * c₃ + c₅ * c₃ * c₆ + 4 * c₄) * T ^ 3 * Pbar ^ 2 * Δbar := by
  have hT0 : 0 ≤ T := by linarith
  have hP0 : 0 ≤ Pbar := by linarith
  obtain ⟨U, hU⟩ : ∃ U, U = T ^ 3 * Pbar ^ 2 := ⟨_, rfl⟩
  have hP2 : 1 ≤ Pbar ^ 2 := one_le_pow₀ hP
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT
  have hT23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ hT (by norm_num)
  have hT2 : 0 ≤ T ^ 2 := by positivity
  have hU3 : T ^ 3 ≤ U := by rw [hU]; exact le_mul_of_one_le_right (by positivity) hP2
  have hU2 : T ^ 2 ≤ U := hT23.trans hU3
  have hU2P : T ^ 2 * Pbar ≤ U := by
    rw [hU]
    have h1 : T ^ 2 * Pbar ≤ T ^ 3 * Pbar := mul_le_mul_of_nonneg_right hT23 hP0
    have h2 : T ^ 3 * Pbar ≤ T ^ 3 * Pbar ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    linarith
  have hU2PP : T ^ 2 * Pbar ^ 2 ≤ U := by
    rw [hU]; exact mul_le_mul_of_nonneg_right hT23 (by positivity)
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  -- the individual terms
  have t1 : |e * (f - bfd)| ≤ c₁ * (c₃ + c₃ ^ 2) * U * Δbar := by
    rw [abs_mul]
    have h1 : |f - bfd| ≤ c₃ * T + c₃ * T * (c₃ * T) := by
      have := abs_sub f bfd
      linarith
    have h2 : |e| * |f - bfd| ≤ c₁ * T * Δbar * (c₃ * T + c₃ * T * (c₃ * T)) :=
      mul_le_mul he h1 (abs_nonneg _) (by positivity)
    have h3 : c₁ * T * Δbar * (c₃ * T + c₃ * T * (c₃ * T))
        = c₁ * c₃ * Δbar * T ^ 2 + c₁ * c₃ ^ 2 * Δbar * T ^ 3 := by ring
    have h4 : c₁ * c₃ * Δbar * T ^ 2 ≤ c₁ * c₃ * Δbar * U :=
      mul_le_mul_of_nonneg_left hU2 (by positivity)
    have h5 : c₁ * c₃ ^ 2 * Δbar * T ^ 3 ≤ c₁ * c₃ ^ 2 * Δbar * U :=
      mul_le_mul_of_nonneg_left hU3 (by positivity)
    have h6 : c₁ * (c₃ + c₃ ^ 2) * U * Δbar = c₁ * c₃ * Δbar * U + c₁ * c₃ ^ 2 * Δbar * U := by
      ring
    linarith
  have t2 : |2 * μ * b * f| ≤ 2 * c₂ * c₁ * c₃ * U * Δbar := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |μ| * |b| ≤ c₂ * T * (c₁ * T * Δbar) :=
      mul_le_mul hμ hb (abs_nonneg _) (by positivity)
    have h2 : |μ| * |b| * |f| ≤ c₂ * T * (c₁ * T * Δbar) * (c₃ * T) :=
      mul_le_mul h1 hf (abs_nonneg _) (by positivity)
    have h3 : c₂ * T * (c₁ * T * Δbar) * (c₃ * T) = c₂ * c₁ * c₃ * Δbar * T ^ 3 := by ring
    have h4 : c₂ * c₁ * c₃ * Δbar * T ^ 3 ≤ c₂ * c₁ * c₃ * Δbar * U :=
      mul_le_mul_of_nonneg_left hU3 (by positivity)
    have h5 : 2 * |μ| * |b| * |f| = 2 * (|μ| * |b| * |f|) := by ring
    nlinarith
  have t3 : ∀ {y : ℝ}, |y| ≤ c₃ * T * Pbar → |c * y| ≤ c₁ * c₃ * U * Δbar := by
    intro y hy
    rw [abs_mul]
    have h1 : |c| * |y| ≤ c₁ * T * Δbar * (c₃ * T * Pbar) :=
      mul_le_mul hc hy (abs_nonneg _) (by positivity)
    have h2 : c₁ * T * Δbar * (c₃ * T * Pbar) = c₁ * c₃ * Δbar * (T ^ 2 * Pbar) := by ring
    have h3 : c₁ * c₃ * Δbar * (T ^ 2 * Pbar) ≤ c₁ * c₃ * Δbar * U :=
      mul_le_mul_of_nonneg_left hU2P (by positivity)
    have h4 : c₁ * c₃ * U * Δbar = c₁ * c₃ * Δbar * U := by ring
    linarith
  have t4 : |E * R| ≤ 2 * c₄ * U * Δbar := by
    rw [abs_mul]
    have h1 : |E| * |R| ≤ 2 * Pbar ^ 2 * (c₄ * T ^ 2 * Δbar) :=
      mul_le_mul hE hR (abs_nonneg _) (by positivity)
    have h2 : 2 * Pbar ^ 2 * (c₄ * T ^ 2 * Δbar) = 2 * c₄ * Δbar * (T ^ 2 * Pbar ^ 2) := by ring
    have h3 : 2 * c₄ * Δbar * (T ^ 2 * Pbar ^ 2) ≤ 2 * c₄ * Δbar * U :=
      mul_le_mul_of_nonneg_left hU2PP (by positivity)
    have h4 : 2 * c₄ * U * Δbar = 2 * c₄ * Δbar * U := by ring
    linarith
  have t5 : |ε * yh| ≤ c₅ * c₃ * c₆ * U * Δbar := by
    rw [abs_mul]
    have h1 : |ε| * |yh| ≤ c₅ * T * (c₃ * T) := mul_le_mul hε hyh (abs_nonneg _) (by positivity)
    have h2 : c₅ * T * (c₃ * T) = c₅ * c₃ * T ^ 2 := by ring
    have h3 : c₅ * c₃ * T ^ 2 * 1 ≤ c₅ * c₃ * T ^ 2 * (c₆ * (Pbar ^ 2 * Δbar)) :=
      mul_le_mul_of_nonneg_left hone (by positivity)
    have hc6 : 0 ≤ c₆ * Δbar := by
      by_contra hneg
      push Not at hneg
      have : c₆ * (Pbar ^ 2 * Δbar) = Pbar ^ 2 * (c₆ * Δbar) := by ring
      nlinarith
    have h4 : c₅ * c₃ * T ^ 2 * (c₆ * (Pbar ^ 2 * Δbar))
        = c₅ * c₃ * (c₆ * Δbar) * (T ^ 2 * Pbar ^ 2) := by ring
    have h5 : c₅ * c₃ * (c₆ * Δbar) * (T ^ 2 * Pbar ^ 2) ≤ c₅ * c₃ * (c₆ * Δbar) * U :=
      mul_le_mul_of_nonneg_left hU2PP (by positivity)
    have h6 : c₅ * c₃ * c₆ * U * Δbar = c₅ * c₃ * (c₆ * Δbar) * U := by ring
    linarith
  have t6 : |e * bwd| ≤ c₁ * c₃ * U * Δbar := by
    rw [abs_mul]
    have h1 : |e| * |bwd| ≤ c₁ * T * Δbar * (c₃ * T) :=
      mul_le_mul he hbwd (abs_nonneg _) (by positivity)
    have h2 : c₁ * T * Δbar * (c₃ * T) = c₁ * c₃ * Δbar * T ^ 2 := by ring
    have h3 : c₁ * c₃ * Δbar * T ^ 2 ≤ c₁ * c₃ * Δbar * U :=
      mul_le_mul_of_nonneg_left hU2 (by positivity)
    have h4 : c₁ * c₃ * U * Δbar = c₁ * c₃ * Δbar * U := by ring
    linarith
  have t7 : |L * (E * R)| ≤ 4 * c₄ * U * Δbar := by
    rw [abs_mul]
    have h1 : |L| * |E * R| ≤ 2 * (2 * c₄ * U * Δbar) :=
      mul_le_mul hL t4 (abs_nonneg _) (by norm_num)
    linarith
  have e1 : (c₁ * (c₃ + c₃ ^ 2) + 2 * c₂ * c₁ * c₃ + c₁ * c₃ + 2 * c₄) * T ^ 3 * Pbar ^ 2 * Δbar
      = c₁ * (c₃ + c₃ ^ 2) * U * Δbar + 2 * c₂ * c₁ * c₃ * U * Δbar + c₁ * c₃ * U * Δbar
        + 2 * c₄ * U * Δbar := by rw [hU]; ring
  have e2 : (2 * c₁ * c₃ + c₅ * c₃ * c₆ + 4 * c₄) * T ^ 3 * Pbar ^ 2 * Δbar
      = c₁ * c₃ * U * Δbar + c₅ * c₃ * c₆ * U * Δbar + c₁ * c₃ * U * Δbar
        + 4 * c₄ * U * Δbar := by rw [hU]; ring
  constructor
  · rw [e1]
    have a1 := abs_sub (e * (f - bfd) + 2 * μ * b * f + c * xf) (E * R)
    have a2 := abs_add_le (e * (f - bfd) + 2 * μ * b * f) (c * xf)
    have a3 := abs_add_le (e * (f - bfd)) (2 * μ * b * f)
    have := t3 hxf
    linarith
  · rw [e2]
    have a1 := abs_add_le (c * xw + ε * yh - e * bwd) (L * (E * R))
    have a2 := abs_sub (c * xw + ε * yh) (e * bwd)
    have a3 := abs_add_le (c * xw) (ε * yh)
    have := t3 hxw
    linarith

/-- **From the localized estimate to the gradient bound** `≤ N T³P_eΔ̄`. -/
lemma strip_final_arith {d r Pe T Δbar M Γ S A₁ ε₀ cv c₅ cΓ Ci zx : ℝ} (hd1 : 1 / 2 ≤ d)
    (hd2 : d ≤ 1) (hPe : 1 ≤ Pe) (hr : r = 1 / Pe) (hT : 1 ≤ T) (hΔ : 0 ≤ Δbar) (hcv : 0 ≤ cv)
    (hc₅ : 0 ≤ c₅) (hcΓ : 0 ≤ cΓ) (hCi : 0 ≤ Ci)
    (hM : M = cv * T * Δbar) (hA₁ : A₁ = 4 * T) (hε₀ : ε₀ = c₅ * T)
    (hΓ : Γ = cΓ * T ^ 3 * (2 * Pe) ^ 2 * Δbar) (hS : S ≤ Ci * T * (2 * Pe) * Δbar)
    (h : |zx| ≤ 2 * S + 2 * r / d
      * (2 * M / r ^ 2 + 8 * d * M / r ^ 2 + 8 * M * A₁ / r + 6 * M * ε₀ + 2 * Γ)) :
    |zx| ≤ (4 * Ci + 168 * cv + 24 * cv * c₅ + 32 * cΓ) * T ^ 3 * Pe * Δbar := by
  have hPe0 : 0 < Pe := by linarith
  have hd0 : 0 < d := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hΓ0 : 0 ≤ Γ := by rw [hΓ]; positivity
  have hA0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hε0 : 0 ≤ ε₀ := by rw [hε₀]; positivity
  have e1 : 2 * r / d * (2 * M / r ^ 2 + 8 * d * M / r ^ 2 + 8 * M * A₁ / r + 6 * M * ε₀ + 2 * Γ)
      = (4 * M * Pe + 16 * d * M * Pe + 16 * M * A₁ + 12 * M * ε₀ / Pe + 4 * Γ / Pe) / d := by
    rw [hr]; field_simp; ring
  have hinvP : 1 / Pe ≤ 1 := by rw [div_le_one hPe0]; exact hPe
  have h1 : 12 * M * ε₀ / Pe ≤ 12 * M * ε₀ := by
    have : 12 * M * ε₀ / Pe = 12 * M * ε₀ * (1 / Pe) := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hinvP
  have h2 : 16 * d * M * Pe ≤ 16 * M * Pe := by
    have : 16 * d * M * Pe = d * (16 * M * Pe) := by ring
    rw [this]
    exact mul_le_of_le_one_left (by positivity) hd2
  have h3 : (4 * M * Pe + 16 * d * M * Pe + 16 * M * A₁ + 12 * M * ε₀ / Pe + 4 * Γ / Pe) / d
      ≤ 2 * (4 * M * Pe + 16 * M * Pe + 16 * M * A₁ + 12 * M * ε₀ + 4 * Γ / Pe) := by
    rw [div_le_iff₀ hd0]
    have hpos : 0 ≤ 4 * M * Pe + 16 * M * Pe + 16 * M * A₁ + 12 * M * ε₀ + 4 * Γ / Pe := by
      positivity
    nlinarith
  have hΓP : 4 * Γ / Pe = 16 * cΓ * T ^ 3 * Pe * Δbar := by
    rw [hΓ]; field_simp; ring
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT
  have hT13 : T ≤ T ^ 3 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 3 := pow_le_pow_right₀ hT (by norm_num)
  have hT23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ hT (by norm_num)
  obtain ⟨W, hW⟩ : ∃ W, W = T ^ 3 * Pe * Δbar := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have b1 : M * Pe ≤ cv * W := by
    rw [hM, hW]
    have : cv * T * Δbar * Pe = cv * Pe * Δbar * T := by ring
    rw [this]
    have h := mul_le_mul_of_nonneg_left hT13 (by positivity : 0 ≤ cv * Pe * Δbar)
    linarith
  have b2 : M * A₁ ≤ 4 * cv * W := by
    rw [hM, hA₁, hW]
    have e : cv * T * Δbar * (4 * T) = 4 * cv * Δbar * T ^ 2 := by ring
    rw [e]
    have h4 : 4 * cv * Δbar * T ^ 2 ≤ 4 * cv * Δbar * T ^ 3 :=
      mul_le_mul_of_nonneg_left hT23 (by positivity)
    have h5 : 4 * cv * Δbar * T ^ 3 * 1 ≤ 4 * cv * Δbar * T ^ 3 * Pe :=
      mul_le_mul_of_nonneg_left hPe (by positivity)
    linarith
  have b3 : M * ε₀ ≤ cv * c₅ * W := by
    rw [hM, hε₀, hW]
    have e : cv * T * Δbar * (c₅ * T) = cv * c₅ * Δbar * T ^ 2 := by ring
    rw [e]
    have h4 : cv * c₅ * Δbar * T ^ 2 ≤ cv * c₅ * Δbar * T ^ 3 :=
      mul_le_mul_of_nonneg_left hT23 (by positivity)
    have h5 : cv * c₅ * Δbar * T ^ 3 * 1 ≤ cv * c₅ * Δbar * T ^ 3 * Pe :=
      mul_le_mul_of_nonneg_left hPe (by positivity)
    linarith
  have b4 : S ≤ 2 * Ci * W := by
    rw [hW]
    have e : Ci * T * (2 * Pe) * Δbar = 2 * Ci * Pe * Δbar * T := by ring
    rw [e] at hS
    have h4 : 2 * Ci * Pe * Δbar * T ≤ 2 * Ci * Pe * Δbar * T ^ 3 :=
      mul_le_mul_of_nonneg_left hT13 (by positivity)
    linarith
  have e5 : (4 * Ci + 168 * cv + 24 * cv * c₅ + 32 * cΓ) * T ^ 3 * Pe * Δbar
      = 4 * Ci * W + 168 * cv * W + 24 * cv * c₅ * W + 32 * cΓ * W := by rw [hW]; ring
  have e6 : 16 * cΓ * T ^ 3 * Pe * Δbar = 16 * cΓ * W := by rw [hW]; ring
  rw [e1, hΓP, e6] at h
  rw [e5]
  rw [hΓP, e6] at h3
  linarith

set_option maxHeartbeats 1600000 in
/-- **The scalar forcing of the raw equations at a point of the strip**: with the chart
coefficients `≤ C_g TΔ̄`, the perturbation `≤ C_v TΔ̄` and `a⁷ ≤ T`, `P_b ≤ P̄`, both raw forcings
are `≤ N T³P̄²Δ̄`. -/
lemma strip_point {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hνL : ν * L = 1)
    {Ko CS β x e b c h B uu vv T Pbar Δbar Cg Cv cQ : ℝ}
    (Fs : StripFacts K K' ν Ko CS β) (hCS : 0 ≤ CS) (hCg : 0 ≤ Cg) (hCv : 0 ≤ Cv) (hcQ : 0 ≤ cQ)
    (hx0 : 0 ≤ x)
    (hx : |innerC0 + Pstar (famA K K' ν β) * (x - 1)| ≤ Ko * log (Pstar (famA K K' ν β)))
    (hT : famA K K' ν β ^ 7 ≤ T) (hPP : Pstar (famA K K' ν β) ≤ Pbar) (hΔ : 0 ≤ Δbar)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (he : e ≤ Cg * T * Δbar)
    (hb : |b| ≤ Cg * T * Δbar) (hc : |c| ≤ Cg * T * Δbar) (hb1 : |b| ≤ 1) (hh1 : |h| ≤ 1)
    (hu : |uu| ≤ Cv * T * Δbar) (hv : |vv| ≤ Cv * T * Δbar) (hv1 : |vv| ≤ 1 / 2)
    (hB : 0 < B) (hZB : (CS + 8) * famA K K' ν β ≤ ρ * B / 2)
    (hQ1 : qbC ρ * ((CS + 8) * famA K K' ν β) ^ 2 / B ≤ 1 / 2)
    (hQ2 : qbC ρ * ((CS + 8) * famA K K' ν β) ^ 2 / B ≤ cQ * T * Δbar)
    (hone : 1 ≤ Pbar ^ 2 * Δbar) :
    |e * (refF K K' ν β x - β * deriv (fun β' => refF K K' ν β' x) β)
        + 2 * famMu K K' ν β * b * refF K K' ν β x + c * (-(x * refF' K K' ν β x))
        - exp (refW K K' ν β x) * ((refF K K' ν β x + uu)
          * rawExp ρ B (refW K K' ν β x - calW β - 2 * h) vv - refF K K' ν β x)|
      ≤ (Cg * ((CS + 8) + (CS + 8) ^ 2) + 2 * (16 * exp 7) * Cg * (CS + 8) + Cg * (CS + 8)
          + 2 * (2 * (CS + 8) * (Cv + cQ) + 3 * Cv)) * T ^ 3 * Pbar ^ 2 * Δbar ∧
    |c * (-(x * refW' K K' ν β x) - 2)
        + (e + (1 + 2 * b) * famMu K K' ν β) * (refW K K' ν β x - calW β - 2 * h)
        - e * (β * deriv (fun β' => refW K K' ν β' x) β)
        + L * (exp (refW K K' ν β x) * ((refF K K' ν β x + uu)
          * rawExp ρ B (refW K K' ν β x - calW β - 2 * h) vv - refF K K' ν β x))|
      ≤ (2 * Cg * (CS + 8) + (1 + 48 * exp 7) * (CS + 8) * 1
          + 4 * (2 * (CS + 8) * (Cv + cQ) + 3 * Cv)) * T ^ 3 * Pbar ^ 2 * Δbar ∧
    |e + (1 + 2 * b) * famMu K K' ν β| ≤ (1 + 48 * exp 7) * T := by
  obtain ⟨hν1, hν2⟩ := hν
  have hν0 : 0 < ν := by linarith
  obtain ⟨hfpos, hfle, hwle, hxf, hxw, ⟨fd, hfd, hfdb⟩, ⟨wd, hwd, hwdb⟩⟩ := Fs.hstrip x hx0 hx
  have cf := Fs.cf
  obtain ⟨a, ha⟩ : ∃ a, a = famA K K' ν β := ⟨_, rfl⟩
  obtain ⟨Pb, hPbdef⟩ : ∃ Pb, Pb = Pstar (famA K K' ν β) := ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = famMu K K' ν β := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f, f = refF K K' ν β x := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = refW K K' ν β x := ⟨_, rfl⟩
  have ha50 : 50000 ≤ a := by rw [ha]; exact cf.ha
  have hβ1 : 1 < β := cf.hβ
  have hPb8 : 10 ^ 8 ≤ Pb := by rw [hPbdef]; exact cf.hPb
  have hmu0 : 0 < μ := by rw [hμdef]; exact cf.hmu
  have hmuP := cf.hmuP
  have hEmax := cf.hEmax
  have hd0 := cf.hd0 x
  have hW := cf.hW
  rw [← hPbdef] at hPP hxf hxw hmuP hEmax
  rw [← ha] at hT hZB hQ1 hQ2 hfle hwle hxf hxw hfdb hwdb hmuP
  rw [← hμdef] at hmuP
  rw [← hfdef] at hfpos hfle hfdb
  rw [← hwdef] at hwle hd0
  rw [hfd.deriv, hwd.deriv, ← hμdef, ← hfdef, ← hwdef]
  clear Fs cf hfd hwd hx
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hPb1 : 1 ≤ Pb := by linarith
  have hPbar1 : 1 ≤ Pbar := by linarith
  -- powers of `a` below `T`
  have ha17 : a ≤ a ^ 7 := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ 7 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha37 : a ^ 3 ≤ a ^ 7 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha27 : a ^ 2 ≤ a ^ 7 := pow_le_pow_right₀ ha1 (by norm_num)
  have haT : a ≤ T := ha17.trans hT
  have ha3T : a ^ 3 ≤ T := ha37.trans hT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hc3 : 0 ≤ CS + 8 := by linarith
  -- μ
  have hμb : |μ| ≤ 16 * exp 7 * T := by
    rw [abs_of_pos hmu0]
    have h1 : β ^ (1 - 1 / ν) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hβ1.le
      have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith
      linarith
    have h2 : μ * 1 ≤ μ * Pb := mul_le_mul_of_nonneg_left hPb1 hmu0.le
    have h3 : 16 * exp 7 * a ^ 3 * β ^ (1 - 1 / ν) ≤ 16 * exp 7 * a ^ 3 * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 16 * exp 7 * a ^ 3 ≤ 16 * exp 7 * T :=
      mul_le_mul_of_nonneg_left ha3T (by positivity)
    linarith
  -- the reference
  have hfb : |f| ≤ (CS + 8) * T := by
    rw [abs_of_pos hfpos]
    have h1 : CS * a ≤ CS * T := mul_le_mul_of_nonneg_left haT hCS
    linarith
  have hfb' : f ≤ (CS + 8) * T := by rw [abs_of_pos hfpos] at hfb; exact hfb
  have hbfd : |β * fd| ≤ (CS + 8) * T * ((CS + 8) * T) := by
    have h1 : CS * a ≤ (CS + 8) * T := by
      have h1 : CS * a ≤ CS * T := mul_le_mul_of_nonneg_left haT hCS
      linarith
    have h2 : CS * a * f ≤ (CS + 8) * T * ((CS + 8) * T) :=
      mul_le_mul h1 hfb' hfpos.le (by positivity)
    linarith
  have hgrad : CS * a ^ 7 * Pb ≤ (CS + 8) * T * Pbar := by
    have h1 : CS * a ^ 7 ≤ (CS + 8) * T := by
      have h1 : CS * a ^ 7 ≤ CS * T := mul_le_mul_of_nonneg_left hT hCS
      linarith
    exact mul_le_mul h1 hPP (by linarith) (by positivity)
  have hxfb : |-(x * refF' K K' ν β x)| ≤ (CS + 8) * T * Pbar := by
    rw [abs_neg]; linarith
  have hxwb : |-(x * refW' K K' ν β x) - 2| ≤ (CS + 8) * T * Pbar := by
    have e1 : -(x * refW' K K' ν β x) - 2 = -(x * refW' K K' ν β x + 2) := by ring
    rw [e1, abs_neg]; linarith
  have hbwd : |β * wd| ≤ (CS + 8) * T := by
    have h1 : CS * a ≤ CS * T := mul_le_mul_of_nonneg_left haT hCS
    linarith
  -- `y_h`
  have hyh0 : |w - calW β - 2 * h| ≤ CS * a + 7 := by
    have e1 : w - calW β - 2 * h = (w - refWmax K K' ν β) + (refWmax K K' ν β - calW β)
        + (-(2 * h)) := by ring
    rw [e1]
    have a1 := abs_add_le ((w - refWmax K K' ν β) + (refWmax K K' ν β - calW β)) (-(2 * h))
    have a2 := abs_add_le (w - refWmax K K' ν β) (refWmax K K' ν β - calW β)
    have a3 : |-(2 * h)| = 2 * |h| := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hyh : |w - calW β - 2 * h| ≤ (CS + 8) * T := by
    have h1 : CS * a ≤ CS * T := mul_le_mul_of_nonneg_left haT hCS
    linarith
  have hz : |(w - calW β - 2 * h) + vv| ≤ (CS + 8) * a := by
    have a1 := abs_add_le (w - calW β - 2 * h) vv
    linarith
  -- `E`
  have hE : |exp w| ≤ 2 * Pbar ^ 2 := by
    rw [abs_of_pos (exp_pos _)]
    have h1 : exp w ≤ exp (refWmax K K' ν β) := exp_le_exp.mpr (by linarith)
    have h2 : Pb ^ 2 ≤ Pbar ^ 2 := pow_le_pow_left₀ (by linarith) hPP 2
    linarith
  -- the reaction bracket
  have hρ1 : (1 : ℝ) ≤ (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hsm : |vv| + qbC ρ * ((CS + 8) * a) ^ 2 / B ≤ 1 := by linarith
  have hR0 := strip_reaction (ρ := (ρ : ℝ)) (u := uu) hρ1 hB hfpos.le hz hZB hsm
  have hR : |(f + uu) * rawExp ρ B (w - calW β - 2 * h) vv - f|
      ≤ (2 * (CS + 8) * (Cv + cQ) + 3 * Cv) * T ^ 2 * Δbar := by
    refine hR0.trans ?_
    have hq0 : 0 ≤ qbC ρ * ((CS + 8) * a) ^ 2 / B :=
      div_nonneg (mul_nonneg (qbC_nonneg hρ1) (sq_nonneg _)) hB.le
    have h1 : |vv| + qbC ρ * ((CS + 8) * a) ^ 2 / B ≤ (Cv + cQ) * T * Δbar := by
      have : (Cv + cQ) * T * Δbar = Cv * T * Δbar + cQ * T * Δbar := by ring
      linarith
    have h2 : 2 * f * (|vv| + qbC ρ * ((CS + 8) * a) ^ 2 / B)
        ≤ 2 * ((CS + 8) * T) * ((Cv + cQ) * T * Δbar) :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have h3 : 3 * |uu| ≤ 3 * (Cv * T * Δbar) := by linarith
    have h4 : Cv * T * Δbar ≤ Cv * T ^ 2 * Δbar := by
      have h5 : T ≤ T ^ 2 := by
        have := mul_le_mul_of_nonneg_left hT1 hT0
        rw [sq]; linarith
      have h6 : Cv * Δbar * T ≤ Cv * Δbar * T ^ 2 :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      linarith
    have e5 : (2 * (CS + 8) * (Cv + cQ) + 3 * Cv) * T ^ 2 * Δbar
        = 2 * ((CS + 8) * T) * ((Cv + cQ) * T * Δbar) + 3 * (Cv * T ^ 2 * Δbar) := by ring
    linarith
  -- the scalar coefficient
  have hε : |e + (1 + 2 * b) * μ| ≤ (1 + 48 * exp 7) * T := by
    have a1 := abs_add_le e ((1 + 2 * b) * μ)
    rw [abs_of_nonneg he0, abs_mul] at a1
    have h1 : |1 + 2 * b| ≤ 3 := by
      have := abs_add_le 1 (2 * b)
      rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      linarith
    have h2 : |1 + 2 * b| * |μ| ≤ 3 * (16 * exp 7 * T) :=
      mul_le_mul h1 hμb (abs_nonneg _) (by norm_num)
    have h3 : (1 + 48 * exp 7) * T = T + 48 * exp 7 * T := by ring
    linarith
  have hL : |L| ≤ 2 := by
    have hL0 : 0 < L := by
      by_contra hneg
      push Not at hneg
      have := mul_nonpos_of_nonneg_of_nonpos hν0.le hneg
      linarith
    rw [abs_of_pos hL0]
    have := mul_le_mul_of_nonneg_right hν1 hL0.le
    linarith
  have hec : |e| ≤ Cg * T * Δbar := by rw [abs_of_nonneg he0]; exact he
  obtain ⟨g1, g2⟩ := strip_forcing (c₆ := 1) hT1 hPbar1 hΔ hCg (by positivity) hc3 (by positivity)
    (by positivity) hec hb hc hμb hfb hbfd hxfb hxwb hbwd hyh hE hR hε (by linarith) hL
  exact ⟨g1, g2, hε⟩

/-! ### The thresholds -/

/-- The facts used at each time of the trajectory, for `β` beyond the threshold: the strip
facts at the cut `max K_out 7`, and the smallness of the chart coefficients, of the
perturbation, of the Taylor remainder and of the cylinder. -/
structure StripSmall (K K' : ℝ → ℝ → ℝ) (ν : ℝ) (ρ : ℕ) (Kp Kin Kout CS Cg CM Cv aM : ℝ)
    (Dg DM Dv D₀ : ℕ) (β : ℝ) : Prop where
  sf : StripFacts K K' ν (max Kout 7) CS β
  haM : aM ≤ famA K K' ν β
  he1 : Cg * famA K K' ν β ^ Dg * β ^ (-pExp ρ) ≤ 1
  hd1 : Cg * famA K K' ν β ^ Dg * (CM * famA K K' ν β ^ DM * β ^ (1 - pExp ρ)) ≤ 1
  hv1 : Cv * famA K K' ν β ^ Dv * (CM * famA K K' ν β ^ DM * β ^ (1 - pExp ρ)) ≤ 1 / 2
  hB0 : 0 < (β / (ρ * Kp)) ^ pExp ρ
  hZB : (CS + 8) * famA K K' ν β ≤ ρ * (β / (ρ * Kp)) ^ pExp ρ / 2
  hQ1 : qbC ρ * ((CS + 8) * famA K K' ν β) ^ 2 / (β / (ρ * Kp)) ^ pExp ρ ≤ 1 / 2
  hKK : 2 + 3 * Kout ≤ (Kout - Kin) * log (Pstar (famA K K' ν β))
  hsm : 8 * (3 + 48 * exp 7) * (3 * famA K K' ν β) ^ D₀ ≤ Pstar (famA K K' ν β) ^ 2

lemma mul_rpow_neg_le_one {X β γ : ℝ} (hβ : 0 < β) (h : X ≤ β ^ γ) : X * β ^ (-γ) ≤ 1 := by
  have h1 : β ^ γ * β ^ (-γ) = 1 := by
    rw [← Real.rpow_add hβ]; simp
  have h2 : 0 < β ^ (-γ) := Real.rpow_pos_of_pos hβ _
  have h3 := mul_le_mul_of_nonneg_right h h2.le
  linarith

set_option maxHeartbeats 800000 in
/-- The per-time facts hold for all large `β`. -/
lemma strip_small {ρ : ℕ} (hρ : 2 ≤ ρ) {ν Kp Kin Kout CS Cg CM Cv aM : ℝ} (hKp : 0 < Kp)
    (hKK : Kin < Kout) (hCS : 0 ≤ CS) (Dg DM Dv D₀ : ℕ) {βS : ℝ}
    (hS : ∀ β ≥ βS, StripFacts K K' ν (max Kout 7) CS β) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      StripSmall K K' ν ρ Kp Kin Kout CS Cg CM Cv aM Dg DM Dv D₀ β := by
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hp0 : 0 < pExp ρ := by linarith
  have hp10 : 0 < pExp ρ - 1 := by linarith
  have hρ0 : (0 : ℝ) < ρ := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hρK : 0 < (ρ : ℝ) * Kp := mul_pos hρ0 hKp
  have hKpp : 0 < ((ρ : ℝ) * Kp) ^ pExp ρ := Real.rpow_pos_of_pos hρK _
  obtain ⟨β1, h1⟩ := Filter.eventually_atTop.mp (eventually_poly_le_rpow Cg Dg hp0)
  obtain ⟨β2, h2⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (Cg * CM) (Dg + DM) hp10)
  obtain ⟨β3, h3⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (2 * (Cv * CM)) (Dv + DM) hp10)
  obtain ⟨β4, h4⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (2 * (CS + 8) * ((ρ : ℝ) * Kp) ^ pExp ρ / ρ) 1 hp0)
  obtain ⟨β5, h5⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (2 * qbC ρ * (CS + 8) ^ 2 * ((ρ : ℝ) * Kp) ^ pExp ρ) 2 hp0)
  obtain ⟨β7, h7⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (8 * (3 + 48 * exp 7) * 3 ^ D₀) D₀ (one_pos : (0 : ℝ) < 1))
  refine ⟨max (max (max βS β1) (max β2 β3)) (max (max β4 β5)
    (max β7 (max (exp aM) (exp ((2 + 3 * Kout) / (Kout - Kin)))))), fun β hβ => ?_⟩
  have hm1 := le_max_left (max (max βS β1) (max β2 β3)) (max (max β4 β5)
    (max β7 (max (exp aM) (exp ((2 + 3 * Kout) / (Kout - Kin))))))
  have hm2 := le_max_right (max (max βS β1) (max β2 β3)) (max (max β4 β5)
    (max β7 (max (exp aM) (exp ((2 + 3 * Kout) / (Kout - Kin))))))
  have hβS : βS ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ
  have hβ1 : β1 ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ
  have hβ2 : β2 ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ
  have hβ3 : β3 ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ
  have hβ4 : β4 ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2) hβ
  have hβ5 : β5 ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2) hβ
  have hβ7 : β7 ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2) hβ
  have hβ8 : exp aM ≤ β :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) hm2) hβ
  have hβ9 : exp ((2 + 3 * Kout) / (Kout - Kin)) ≤ β :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) hm2) hβ
  have Fs := hS β hβS
  have cf := Fs.cf
  obtain ⟨a, ha⟩ : ∃ a, a = famA K K' ν β := ⟨_, rfl⟩
  have ha50 : 50000 ≤ a := by rw [ha]; exact cf.ha
  have ha0 : 0 ≤ a := by linarith
  have halog : a ≤ 3 * log β := by rw [ha]; exact cf.halog
  have hloga : log β ≤ a := by rw [ha]; exact cf.hloga
  have hβ0 : 0 < β := by linarith [cf.hβ]
  have hPβ := cf.hPβ
  have hPb8 := cf.hPb
  have hB0 : 0 < (β / (ρ * Kp)) ^ pExp ρ := Real.rpow_pos_of_pos (div_pos hβ0 hρK) _
  have hBeq : (β / (ρ * Kp)) ^ pExp ρ = β ^ pExp ρ / ((ρ : ℝ) * Kp) ^ pExp ρ :=
    Real.div_rpow hβ0.le hρK.le _
  have e1p : (1 - pExp ρ) = -(pExp ρ - 1) := by ring
  refine { sf := Fs, haM := ?_, he1 := ?_, hd1 := ?_, hv1 := ?_, hB0 := hB0, hZB := ?_,
           hQ1 := ?_, hKK := ?_, hsm := ?_ }
  · -- a ≥ a_M
    have h := Real.log_le_log (exp_pos _) hβ8
    rw [Real.log_exp] at h
    rw [← ha]; linarith
  · rw [← ha]
    exact mul_rpow_neg_le_one hβ0 (h1 β hβ1 a ha0 halog)
  · rw [← ha, e1p]
    have h := mul_rpow_neg_le_one hβ0 (h2 β hβ2 a ha0 halog)
    have e : Cg * a ^ Dg * (CM * a ^ DM * β ^ (-(pExp ρ - 1)))
        = Cg * CM * a ^ (Dg + DM) * β ^ (-(pExp ρ - 1)) := by
      rw [pow_add]; ring
    rw [e]; exact h
  · rw [← ha, e1p]
    have h := mul_rpow_neg_le_one hβ0 (h3 β hβ3 a ha0 halog)
    have e : Cv * a ^ Dv * (CM * a ^ DM * β ^ (-(pExp ρ - 1)))
        = (2 * (Cv * CM) * a ^ (Dv + DM) * β ^ (-(pExp ρ - 1))) / 2 := by
      rw [pow_add]; ring
    rw [e]; linarith
  · rw [← ha, hBeq]
    have h := h4 β hβ4 a ha0 halog
    rw [pow_one] at h
    have e : 2 * (CS + 8) * ((ρ : ℝ) * Kp) ^ pExp ρ / ρ * a * (ρ / (2 * ((ρ : ℝ) * Kp) ^ pExp ρ))
        = (CS + 8) * a := by
      field_simp
    have hpos : 0 < (ρ : ℝ) / (2 * ((ρ : ℝ) * Kp) ^ pExp ρ) := by positivity
    have h' := mul_le_mul_of_nonneg_right h hpos.le
    rw [e] at h'
    have e2 : β ^ pExp ρ * ((ρ : ℝ) / (2 * ((ρ : ℝ) * Kp) ^ pExp ρ))
        = ρ * (β ^ pExp ρ / ((ρ : ℝ) * Kp) ^ pExp ρ) / 2 := by
      field_simp
    rw [e2] at h'
    exact h'
  · rw [← ha, hBeq]
    have h := h5 β hβ5 a ha0 halog
    rw [div_le_iff₀ (by positivity)]
    have e : (1 : ℝ) / 2 * (β ^ pExp ρ / ((ρ : ℝ) * Kp) ^ pExp ρ)
        = β ^ pExp ρ / (2 * ((ρ : ℝ) * Kp) ^ pExp ρ) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have e2 : qbC ρ * ((CS + 8) * a) ^ 2 * (2 * ((ρ : ℝ) * Kp) ^ pExp ρ)
        = 2 * qbC ρ * (CS + 8) ^ 2 * ((ρ : ℝ) * Kp) ^ pExp ρ * a ^ 2 := by ring
    rw [e2]; exact h
  · have h := Real.log_le_log (exp_pos _) hβ9
    rw [Real.log_exp] at h
    have hlogP : log β ≤ log (Pstar (famA K K' ν β)) := Real.log_le_log hβ0 hPβ
    have hd : 0 < Kout - Kin := by linarith
    have h' : (2 + 3 * Kout) / (Kout - Kin) ≤ log (Pstar (famA K K' ν β)) := h.trans hlogP
    rw [div_le_iff₀ hd] at h'
    linarith
  · rw [← ha]
    have h := h7 β hβ7 a ha0 halog
    rw [Real.rpow_one] at h
    have e : 8 * (3 + 48 * exp 7) * (3 * a) ^ D₀ = 8 * (3 + 48 * exp 7) * 3 ^ D₀ * a ^ D₀ := by
      rw [mul_pow]; ring
    rw [e]
    have h8 : Pstar (famA K K' ν β) ≤ Pstar (famA K K' ν β) ^ 2 := by
      have h9 : (1 : ℝ) ≤ Pstar (famA K K' ν β) := by linarith
      have := mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ Pstar (famA K K' ν β))
      rw [sq]; linarith
    rw [ha]
    rw [ha] at h
    linarith

/-! ### The cylinder -/

/-- **Comparability of the scales on the cylinder** (time length `≤ r² = P_e⁻²`):
`a_s ≤ 3a_e`, `P_s ≤ 2P_e` and `β_s^{1−p} ≤ 3β_e^{1−p}`. -/
lemma strip_cyl_time {as ae βs βe Ps Pe r p : ℝ} (hPe : 10 ^ 8 ≤ Pe) (hr : r = 1 / Pe)
    (hβs : 0 < βs) (hβe : 0 < βe) (hPs : 0 < Ps) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (h1 : log βs ≤ log βe) (h2 : log βe ≤ log βs + r ^ 2)
    (h3 : |log Ps - log Pe| ≤ 3 * r ^ 2)
    (has : as ≤ 3 * log βs) (hae : log βe ≤ ae) :
    as ≤ 3 * ae ∧ Ps ≤ 2 * Pe ∧ βs ^ (1 - p) ≤ 3 * βe ^ (1 - p) := by
  have hPe0 : 0 < Pe := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 10 ^ 8 := by
    rw [hr]; exact one_div_le_one_div_of_le (by norm_num) hPe
  have hr2 : r ^ 2 ≤ 1 / 10 ^ 8 := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hθ1 : |log Ps - log Pe| ≤ 1 := by linarith
    have hexp : exp (log Ps - log Pe) = Ps / Pe := by
      rw [exp_sub, exp_log hPs, exp_log hPe0]
    have h4 := Real.abs_exp_sub_one_le hθ1
    rw [hexp] at h4
    have h5 : Ps / Pe ≤ 2 := by
      have := (abs_le.mp h4).2
      linarith
    rwa [div_le_iff₀ hPe0] at h5
  · rw [Real.rpow_def_of_pos hβs, Real.rpow_def_of_pos hβe]
    have h6 : log βs * (1 - p) ≤ log βe * (1 - p) + 1 := by
      have h7 : 0 ≤ p - 1 := by linarith
      have h8 : (log βe - log βs) * (p - 1) ≤ r ^ 2 * 1 :=
        mul_le_mul (by linarith) (by linarith) h7 (by positivity)
      nlinarith
    have h9 : exp (log βs * (1 - p)) ≤ exp (log βe * (1 - p) + 1) := exp_le_exp.mpr h6
    rw [exp_add] at h9
    have h10 : exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have h11 : exp (log βe * (1 - p)) * exp 1 ≤ exp (log βe * (1 - p)) * 3 :=
      mul_le_mul_of_nonneg_left h10 (exp_pos _).le
    linarith

set_option maxHeartbeats 1600000 in
/-- **The forcing and the coefficients at a point of the cylinder**, in the scales of the end
time: `T = (3a_e)^{D₀}`, `P̄ = 2P_e`, `Δ̄ = (1 + C_M)T R̄` with `β_s^{1−p} ≤ R̄`. -/
lemma strip_cyl_forcing {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hνL : ν * L = 1) {Km Kp Kin Kout CS Cg CM Cv aM : ℝ} {Dg DM Dv D₀ : ℕ} (hKm : 0 < Km)
    (hCS : 0 ≤ CS) (hCg : 0 ≤ Cg) (hCv : 0 ≤ Cv) (hCM : 0 ≤ CM)
    (hDg : Dg ≤ D₀) (hDv : Dv ≤ D₀) (hDM : DM ≤ D₀) (h7 : 7 ≤ D₀)
    {β x e b c h Kf uu vv M0 A Pe Rbar : ℝ}
    (Fs : StripSmall K K' ν ρ Kp Kin Kout CS Cg CM Cv aM Dg DM Dv D₀ β)
    (hx0 : 0 ≤ x)
    (hx : |innerC0 + Pstar (famA K K' ν β) * (x - 1)| ≤ Kout * log (Pstar (famA K K' ν β)))
    (haA : famA K K' ν β ≤ 3 * A) (hPP : Pstar (famA K K' ν β) ≤ 2 * Pe)
    (hR : β ^ (1 - pExp ρ) ≤ Rbar)
    (hone : 1 ≤ (2 * Pe) ^ 2 * ((1 + CM) * (3 * A) ^ D₀ * Rbar))
    (hKf : Km ≤ Kf ∧ Kf ≤ Kp)
    (he : 0 ≤ e ∧ e ≤ Cg * famA K K' ν β ^ Dg * β ^ (-pExp ρ))
    (hM0 : 0 ≤ M0 ∧ M0 ≤ CM * famA K K' ν β ^ DM)
    (hbhc : |b| + |h| + |c| ≤ Cg * famA K K' ν β ^ Dg * (M0 * β ^ (1 - pExp ρ)))
    (huv : |uu| + |vv| ≤ Cv * famA K K' ν β ^ Dv * (M0 * β ^ (1 - pExp ρ))) :
    (|e * (refF K K' ν β x - β * deriv (fun β' => refF K K' ν β' x) β)
        + 2 * famMu K K' ν β * b * refF K K' ν β x + c * (-(x * refF' K K' ν β x))
        - exp (refW K K' ν β x) * ((refF K K' ν β x + uu)
          * rawExp ρ (chartB ρ β Kf) (refW K K' ν β x - calW β - 2 * h) vv - refF K K' ν β x)|
      ≤ (Cg * ((CS + 8) + (CS + 8) ^ 2) + 2 * (16 * exp 7) * Cg * (CS + 8) + Cg * (CS + 8)
          + 2 * (2 * (CS + 8) * (Cv + qbC ρ * (CS + 8) ^ 2 * ((ρ : ℝ) * Kp) ^ pExp ρ) + 3 * Cv))
        * ((3 * A) ^ D₀) ^ 3 * (2 * Pe) ^ 2 * ((1 + CM) * (3 * A) ^ D₀ * Rbar)) ∧
    (|c * (-(x * refW' K K' ν β x) - 2)
        + (e + (1 + 2 * b) * famMu K K' ν β) * (refW K K' ν β x - calW β - 2 * h)
        - e * (β * deriv (fun β' => refW K K' ν β' x) β)
        + L * (exp (refW K K' ν β x) * ((refF K K' ν β x + uu)
          * rawExp ρ (chartB ρ β Kf) (refW K K' ν β x - calW β - 2 * h) vv - refF K K' ν β x))|
      ≤ (2 * Cg * (CS + 8) + (1 + 48 * exp 7) * (CS + 8) * 1
          + 4 * (2 * (CS + 8) * (Cv + qbC ρ * (CS + 8) ^ 2 * ((ρ : ℝ) * Kp) ^ pExp ρ) + 3 * Cv))
        * ((3 * A) ^ D₀) ^ 3 * (2 * Pe) ^ 2 * ((1 + CM) * (3 * A) ^ D₀ * Rbar)) ∧
    |e + (1 + 2 * b) * famMu K K' ν β| ≤ (1 + 48 * exp 7) * (3 * A) ^ D₀ ∧
    |uu| ≤ Cv * (3 * A) ^ D₀ * ((1 + CM) * (3 * A) ^ D₀ * Rbar) ∧
    |vv| ≤ Cv * (3 * A) ^ D₀ * ((1 + CM) * (3 * A) ^ D₀ * Rbar) ∧
    |famA K K' ν β + c| ≤ 2 * (3 * A) ^ D₀ := by
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have sf := Fs.sf
  have cf := sf.cf
  obtain ⟨a, ha⟩ : ∃ a, a = famA K K' ν β := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T, T = (3 * A) ^ D₀ := ⟨_, rfl⟩
  obtain ⟨Δbar, hΔdef⟩ : ∃ Δbar, Δbar = (1 + CM) * T * Rbar := ⟨_, rfl⟩
  have ha50 : 50000 ≤ a := by rw [ha]; exact cf.ha
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hβ1 : 1 < β := cf.hβ
  have hβ0 : 0 < β := by linarith
  have h3A : 1 ≤ 3 * A := by rw [← ha] at haA; linarith
  have hpow : ∀ k : ℕ, k ≤ D₀ → a ^ k ≤ T := by
    intro k hk
    rw [hTdef]
    rw [← ha] at haA
    exact (pow_le_pow_left₀ ha0 haA k).trans (pow_le_pow_right₀ h3A hk)
  have hT1 : 1 ≤ T := by rw [hTdef]; exact one_le_pow₀ h3A
  have hT0 : 0 ≤ T := by linarith
  have hRpos : 0 < β ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
  have hRbar0 : 0 ≤ Rbar := by linarith
  have hΔ0 : 0 ≤ Δbar := by rw [hΔdef]; positivity
  have hRΔ : Rbar ≤ Δbar := by
    rw [hΔdef]
    have h1 : 1 * Rbar ≤ T * Rbar := mul_le_mul_of_nonneg_right hT1 hRbar0
    have h2 : 0 ≤ CM * (T * Rbar) := by positivity
    nlinarith
  have hβp : β ^ (-pExp ρ) ≤ Δbar := by
    have h1 : β ^ (-pExp ρ) ≤ β ^ (1 - pExp ρ) :=
      Real.rpow_le_rpow_of_exponent_le hβ1.le (by linarith)
    linarith
  -- `Δ(s) ≤ Δ̄`
  have hΔs : M0 * β ^ (1 - pExp ρ) ≤ Δbar := by
    have h1 : M0 * β ^ (1 - pExp ρ) ≤ CM * a ^ DM * Rbar := by
      rw [ha]
      exact mul_le_mul hM0.2 hR hRpos.le (le_trans hM0.1 hM0.2)
    have h2 : CM * a ^ DM * Rbar ≤ CM * T * Rbar := by
      apply mul_le_mul_of_nonneg_right _ hRbar0
      exact mul_le_mul_of_nonneg_left (hpow DM hDM) hCM
    have h3 : 0 ≤ T * Rbar := by positivity
    rw [hΔdef]
    nlinarith
  have hΔs0 : 0 ≤ M0 * β ^ (1 - pExp ρ) := mul_nonneg hM0.1 hRpos.le
  -- the chart coefficients
  have hgT : Cg * a ^ Dg ≤ Cg * T := mul_le_mul_of_nonneg_left (hpow Dg hDg) hCg
  have hgT0 : 0 ≤ Cg * a ^ Dg := by positivity
  have hebd : e ≤ Cg * T * Δbar := by
    have h1 := he.2
    rw [← ha] at h1
    have h2 : Cg * a ^ Dg * β ^ (-pExp ρ) ≤ Cg * T * Δbar :=
      mul_le_mul hgT hβp (Real.rpow_pos_of_pos hβ0 _).le (by positivity)
    linarith
  have he1 : e ≤ 1 := by
    have h1 := he.2
    have h2 := Fs.he1
    linarith
  have hsum : |b| + |h| + |c| ≤ Cg * T * Δbar := by
    rw [← ha] at hbhc
    have h2 : Cg * a ^ Dg * (M0 * β ^ (1 - pExp ρ)) ≤ Cg * T * Δbar :=
      mul_le_mul hgT hΔs hΔs0 (by positivity)
    linarith
  have hsum1 : |b| + |h| + |c| ≤ 1 := by
    have h1 := Fs.hd1
    rw [← ha] at h1 hbhc
    have h2 : M0 * β ^ (1 - pExp ρ) ≤ CM * a ^ DM * β ^ (1 - pExp ρ) := by
      rw [ha]
      exact mul_le_mul_of_nonneg_right hM0.2 hRpos.le
    have h3 : Cg * a ^ Dg * (M0 * β ^ (1 - pExp ρ))
        ≤ Cg * a ^ Dg * (CM * a ^ DM * β ^ (1 - pExp ρ)) :=
      mul_le_mul_of_nonneg_left h2 hgT0
    linarith
  have hb := abs_nonneg b
  have hh := abs_nonneg h
  have hc := abs_nonneg c
  have hvT : Cv * a ^ Dv ≤ Cv * T := mul_le_mul_of_nonneg_left (hpow Dv hDv) hCv
  have hvT0 : 0 ≤ Cv * a ^ Dv := by positivity
  have huvb : |uu| + |vv| ≤ Cv * T * Δbar := by
    rw [← ha] at huv
    have h2 : Cv * a ^ Dv * (M0 * β ^ (1 - pExp ρ)) ≤ Cv * T * Δbar :=
      mul_le_mul hvT hΔs hΔs0 (by positivity)
    linarith
  have huv1 : |uu| + |vv| ≤ 1 / 2 := by
    have h1 := Fs.hv1
    rw [← ha] at h1 huv
    have h2 : M0 * β ^ (1 - pExp ρ) ≤ CM * a ^ DM * β ^ (1 - pExp ρ) := by
      rw [ha]
      exact mul_le_mul_of_nonneg_right hM0.2 hRpos.le
    have h3 : Cv * a ^ Dv * (M0 * β ^ (1 - pExp ρ))
        ≤ Cv * a ^ Dv * (CM * a ^ DM * β ^ (1 - pExp ρ)) :=
      mul_le_mul_of_nonneg_left h2 hvT0
    linarith
  have hu0 := abs_nonneg uu
  have hv0 := abs_nonneg vv
  -- the chart scale `B`
  have hρ0 : (0 : ℝ) < ρ := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hρ1 : (1 : ℝ) ≤ ρ := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hKf0 : 0 < Kf := by linarith [hKf.1]
  have hKp0 : 0 < Kp := by linarith [hKf.2]
  have hB0 := Fs.hB0
  have hBB : (β / (ρ * Kp)) ^ pExp ρ ≤ chartB ρ β Kf := by
    unfold chartB
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    apply div_le_div_of_nonneg_left hβ0.le (by positivity)
    exact mul_le_mul_of_nonneg_left hKf.2 hρ0.le
  have hB : 0 < chartB ρ β Kf := lt_of_lt_of_le hB0 hBB
  have hZB : (CS + 8) * a ≤ ρ * chartB ρ β Kf / 2 := by
    have h1 := Fs.hZB
    rw [← ha] at h1
    have h2 : (ρ : ℝ) * (β / (ρ * Kp)) ^ pExp ρ ≤ ρ * chartB ρ β Kf :=
      mul_le_mul_of_nonneg_left hBB hρ0.le
    linarith
  have hqc := qbC_nonneg hρ1
  have hnum0 : 0 ≤ qbC ρ * ((CS + 8) * a) ^ 2 := mul_nonneg hqc (sq_nonneg _)
  have hQle : qbC ρ * ((CS + 8) * a) ^ 2 / chartB ρ β Kf
      ≤ qbC ρ * ((CS + 8) * a) ^ 2 / (β / (ρ * Kp)) ^ pExp ρ :=
    div_le_div_of_nonneg_left hnum0 hB0 hBB
  have hQ1 : qbC ρ * ((CS + 8) * a) ^ 2 / chartB ρ β Kf ≤ 1 / 2 := by
    have h1 := Fs.hQ1
    rw [← ha] at h1
    linarith
  have hQ2 : qbC ρ * ((CS + 8) * a) ^ 2 / chartB ρ β Kf
      ≤ qbC ρ * (CS + 8) ^ 2 * ((ρ : ℝ) * Kp) ^ pExp ρ * T * Δbar := by
    refine hQle.trans ?_
    have hρK : 0 < (ρ : ℝ) * Kp := mul_pos hρ0 hKp0
    have hKpp : 0 < ((ρ : ℝ) * Kp) ^ pExp ρ := Real.rpow_pos_of_pos hρK _
    have hBeq : (β / (ρ * Kp)) ^ pExp ρ = β ^ pExp ρ / ((ρ : ℝ) * Kp) ^ pExp ρ :=
      Real.div_rpow hβ0.le hρK.le _
    have hβpp : 0 < β ^ pExp ρ := Real.rpow_pos_of_pos hβ0 _
    have e1 : qbC ρ * ((CS + 8) * a) ^ 2 / (β / (ρ * Kp)) ^ pExp ρ
        = qbC ρ * (CS + 8) ^ 2 * ((ρ : ℝ) * Kp) ^ pExp ρ * a ^ 2 * β ^ (-pExp ρ) := by
      rw [hBeq, Real.rpow_neg hβ0.le]
      field_simp
    rw [e1]
    have h2 : a ^ 2 ≤ T := hpow 2 (by omega)
    have h3 : qbC ρ * (CS + 8) ^ 2 * ((ρ : ℝ) * Kp) ^ pExp ρ * a ^ 2
        ≤ qbC ρ * (CS + 8) ^ 2 * ((ρ : ℝ) * Kp) ^ pExp ρ * T :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    exact mul_le_mul h3 hβp (Real.rpow_pos_of_pos hβ0 _).le (by positivity)
  -- the strip at the cut `max K_out 7`
  have hPb1 : 1 ≤ Pstar (famA K K' ν β) := by linarith [cf.hPb]
  have hx' : |innerC0 + Pstar (famA K K' ν β) * (x - 1)|
      ≤ max Kout 7 * log (Pstar (famA K K' ν β)) :=
    hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hPb1))
  have hT7 : famA K K' ν β ^ 7 ≤ T := by rw [← ha]; exact hpow 7 h7
  have hone' : 1 ≤ (2 * Pe) ^ 2 * Δbar := by rw [hΔdef, hTdef]; exact hone
  have key := strip_point (K := K) (K' := K') hρ hν hνL (e := e) (b := b) (c := c) (h := h)
    (B := chartB ρ β Kf) (uu := uu) (vv := vv) (T := T) (Pbar := 2 * Pe) (Δbar := Δbar)
    (Cg := Cg) (Cv := Cv) (cQ := qbC ρ * (CS + 8) ^ 2 * ((ρ : ℝ) * Kp) ^ pExp ρ)
    sf hCS hCg hCv (by positivity) hx0 hx' hT7 hPP hΔ0 he.1 he1 hebd (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hB
    (by rw [ha] at hZB; exact hZB) (by rw [ha] at hQ1; exact hQ1) (by rw [ha] at hQ2; exact hQ2)
    hone'
  obtain ⟨g1, g2, g3⟩ := key
  rw [← hTdef, ← hΔdef]
  refine ⟨g1, g2, g3, by linarith, by linarith, ?_⟩
  rw [← ha]
  have h1 := abs_add_le a c
  rw [abs_of_nonneg ha0] at h1
  have h2 : a ≤ T := by
    have := hpow 1 (by omega)
    rwa [pow_one] at this
  linarith

/-- **The localized estimate on the cylinder** of radius `r = 1/P_e` (cut at the initial
time), for a scalar equation `z_s = d z_xx − A x z_x + ε z + G`. -/
lemma strip_scalar_core {d s₀ se xc Pe r T Δbar cv c₅ cΓ Ci : ℝ} (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1)
    (hPe : 1 ≤ Pe) (hr : r = 1 / Pe) (hT : 1 ≤ T) (hΔ : 0 ≤ Δbar) (hcv : 0 ≤ cv) (hc₅ : 0 ≤ c₅)
    (hcΓ : 0 ≤ cΓ) (hCi : 0 ≤ Ci) (hs0e : s₀ ≤ se)
    {A ε : ℝ → ℝ} {z G : ℝ → ℝ → ℝ}
    (hzc : ContinuousOn (Function.uncurry z)
      (Icc (max s₀ (se - r ^ 2)) se ×ˢ Icc (xc - r) (xc + r)))
    (hreg : ∀ s ∈ Ioo (max s₀ (se - r ^ 2)) se, ∀ x ∈ Ioo (xc - r) (xc + r),
      DifferentiableAt ℝ (fun σ => z σ x) s ∧ DifferentiableAt ℝ (z s) x ∧
      DifferentiableAt ℝ (deriv (z s)) x ∧
      deriv (fun σ => z σ x) s
        = d * deriv (deriv (z s)) x - A s * x * deriv (z s) x + ε s * z s x + G s x ∧
      |G s x| ≤ cΓ * T ^ 3 * (2 * Pe) ^ 2 * Δbar)
    (hA : ∀ s ∈ Ioo (max s₀ (se - r ^ 2)) se, |A s| ≤ 2 * T ∧ |ε s| ≤ c₅ * T ∧
      ∀ x ∈ Icc (xc - r) (xc + r), |A s * x| ≤ 4 * T)
    (hzM : ∀ s ∈ Icc (max s₀ (se - r ^ 2)) se, ∀ x ∈ Icc (xc - r) (xc + r),
      |z s x| ≤ cv * T * Δbar)
    (hinit : se - r ^ 2 ≤ s₀ → ∀ x ∈ Icc (xc - r) (xc + r),
      DifferentiableAt ℝ (z s₀) x ∧ |deriv (z s₀) x| ≤ Ci * T * (2 * Pe) * Δbar)
    (hsmall : 8 * (2 + c₅) * T ≤ Pe ^ 2)
    (hze : DifferentiableAt ℝ (z se) xc) :
    |deriv (z se) xc| ≤ (4 * Ci + 168 * cv + 24 * cv * c₅ + 32 * cΓ) * T ^ 3 * Pe * Δbar := by
  have hPe0 : 0 < Pe := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hT0 : 0 ≤ T := by linarith
  have hbe : max s₀ (se - r ^ 2) ≤ se := max_le hs0e (by nlinarith [sq_nonneg r])
  have hS0 : 0 ≤ Ci * T * (2 * Pe) * Δbar := by positivity
  have hsm : 4 * r ^ 2 * (2 * T + c₅ * T) ≤ d := by
    have e : 4 * r ^ 2 * (2 * T + c₅ * T) = 4 * ((2 + c₅) * T) / Pe ^ 2 := by
      rw [hr]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) / 2 * Pe ^ 2 ≤ d * Pe ^ 2 := mul_le_mul_of_nonneg_right hd1 (by positivity)
    linarith
  have hcase : se - max s₀ (se - r ^ 2) = r ^ 2 ∨ ∀ x y, xc - r ≤ y → y ≤ x → x ≤ xc + r →
      |z (max s₀ (se - r ^ 2)) x - z (max s₀ (se - r ^ 2)) y|
        ≤ Ci * T * (2 * Pe) * Δbar * (x - y) := by
    rcases le_or_gt s₀ (se - r ^ 2) with hc | hc
    · left
      rw [max_eq_right hc]; ring
    · right
      rw [max_eq_left hc.le]
      intro x y hy hyx hx
      have hi := hinit hc.le
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := z s₀)
        (s := Icc (xc - r) (xc + r)) (C := Ci * T * (2 * Pe) * Δbar)
        (fun ξ hξ => (hi ξ hξ).1) (fun ξ hξ => by
          rw [Real.norm_eq_abs]; exact (hi ξ hξ).2) (convex_Icc _ _)
        (show y ∈ Icc (xc - r) (xc + r) from ⟨hy, by linarith⟩)
        (show x ∈ Icc (xc - r) (xc + r) from ⟨by linarith, hx⟩)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x - y)] at hmv
      exact hmv
  have h := Coupling.local_gradient_estimate (d := d) (r := r) (sb := max s₀ (se - r ^ 2))
    (se := se) (xc := xc) (M := cv * T * Δbar) (Γ := cΓ * T ^ 3 * (2 * Pe) ^ 2 * Δbar)
    (S := Ci * T * (2 * Pe) * Δbar) (A₀ := 2 * T) (A₁ := 4 * T) (ε₀ := c₅ * T)
    (by linarith) hr0 (by positivity) (by positivity) hS0 (by positivity) (by positivity)
    (A := A) (ε := ε) (z := z) (zs := fun s x => deriv (fun σ => z σ x) s)
    (zx := fun s x => deriv (z s) x) (zxx := fun s x => deriv (deriv (z s)) x)
    (fun s hs => (hA s hs).1) (fun s hs x hx => (hA s hs).2.2 x hx) (fun s hs => (hA s hs).2.1)
    hzc (fun s hs x hx => (hreg s hs x hx).1.hasDerivAt)
    (fun s hs x hx => (hreg s hs x hx).2.1.hasDerivAt)
    (fun s hs x hx => (hreg s hs x hx).2.2.1.hasDerivAt)
    (fun s hs x hx => by
      obtain ⟨-, -, -, heq, hG⟩ := hreg s hs x hx
      have e : deriv (fun σ => z σ x) s - d * deriv (deriv (z s)) x
          + A s * (x * deriv (z s) x) - ε s * z s x = G s x := by
        rw [heq]; ring
      show |deriv (fun σ => z σ x) s - d * deriv (deriv (z s)) x
          + A s * (x * deriv (z s) x) - ε s * z s x| ≤ _
      rw [e]; exact hG)
    hzM hsm hcase hbe hze.hasDerivAt
  exact strip_final_arith hd1 hd2 hPe hr hT hΔ hcv hc₅ hcΓ hCi rfl rfl rfl rfl le_rfl h

/-! ### The lemma -/

/-- Powers of `a_s` and the tube scale on the cylinder, in the scales of the end time. -/
lemma strip_cyl_scale {a A β M0 CM Rbar p : ℝ} {DM D₀ k : ℕ} (ha : 1 ≤ a) (haA : a ≤ 3 * A)
    (hk : k ≤ D₀) (hDM : DM ≤ D₀) (hCM : 0 ≤ CM) (hβ : 0 < β) (hR : β ^ (1 - p) ≤ Rbar)
    (hM0 : 0 ≤ M0 ∧ M0 ≤ CM * a ^ DM) :
    a ^ k ≤ (3 * A) ^ D₀ ∧ M0 * β ^ (1 - p) ≤ (1 + CM) * (3 * A) ^ D₀ * Rbar := by
  have ha0 : 0 ≤ a := by linarith
  have h3A : 1 ≤ 3 * A := by linarith
  have hpow : ∀ j : ℕ, j ≤ D₀ → a ^ j ≤ (3 * A) ^ D₀ := fun j hj =>
    (pow_le_pow_left₀ ha0 haA j).trans (pow_le_pow_right₀ h3A hj)
  refine ⟨hpow k hk, ?_⟩
  have hRpos : 0 < β ^ (1 - p) := Real.rpow_pos_of_pos hβ _
  have hRbar0 : 0 ≤ Rbar := by linarith
  have hT1 : 1 ≤ (3 * A) ^ D₀ := one_le_pow₀ h3A
  have h1 : M0 * β ^ (1 - p) ≤ CM * a ^ DM * Rbar :=
    mul_le_mul hM0.2 hR hRpos.le (le_trans hM0.1 hM0.2)
  have h2 : CM * a ^ DM * Rbar ≤ CM * (3 * A) ^ D₀ * Rbar := by
    apply mul_le_mul_of_nonneg_right _ hRbar0
    exact mul_le_mul_of_nonneg_left (hpow DM hDM) hCM
  have h3 : 0 ≤ (3 * A) ^ D₀ * Rbar := by positivity
  nlinarith

/-- `1 ≤ P̄²Δ̄`. -/
lemma strip_one_le {Pe βe p CM T : ℝ} (hβ : 1 ≤ βe) (hPβ : βe ≤ Pe) (hp : p ≤ 2) (hCM : 0 ≤ CM)
    (hT : 1 ≤ T) : 1 ≤ (2 * Pe) ^ 2 * ((1 + CM) * T * (3 * βe ^ (1 - p))) := by
  have hβ0 : 0 < βe := by linarith
  have hq : 1 / βe ≤ βe ^ (1 - p) := by
    have h1 : βe ^ (-1 : ℝ) ≤ βe ^ (1 - p) := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
    have h2 : βe ^ (-1 : ℝ) = 1 / βe := by rw [Real.rpow_neg_one, one_div]
    linarith
  have hq0 : 0 < 1 / βe := by positivity
  have h3 : 3 * (1 / βe) ≤ (1 + CM) * T * (3 * βe ^ (1 - p)) := by
    have h4 : 1 * 1 ≤ (1 + CM) * T := mul_le_mul (by linarith) hT (by norm_num) (by linarith)
    have h5 : 1 * (3 * (1 / βe)) ≤ (1 + CM) * T * (3 * βe ^ (1 - p)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    linarith
  have h6 : βe ^ 2 ≤ (2 * Pe) ^ 2 := pow_le_pow_left₀ hβ0.le (by linarith) 2
  have h7 : βe ^ 2 * (3 * (1 / βe)) ≤ (2 * Pe) ^ 2 * ((1 + CM) * T * (3 * βe ^ (1 - p))) :=
    mul_le_mul h6 h3 (by positivity) (by positivity)
  have h8 : βe ^ 2 * (3 * (1 / βe)) = 3 * βe := by field_simp
  linarith

/-- The final form `|u_x| + |v_x| ≤ C a^D P_b Δ` of the gradient bound. -/
lemma strip_conclude {zu zv C₁ T Pe Δbar CM cM M0 Rm A : ℝ} {D₀ : ℕ}
    (hu : |zu| ≤ C₁ * T ^ 3 * Pe * Δbar) (hv : |zv| ≤ C₁ * T ^ 3 * Pe * Δbar)
    (hT : T = (3 * A) ^ D₀) (hΔ : Δbar = (1 + CM) * T * (3 * Rm)) (hcM : 0 < cM)
    (hM0 : cM ≤ M0) (hRm : 0 ≤ Rm) (hC₁ : 0 ≤ C₁) (hCM : 0 ≤ CM) (hPe : 0 ≤ Pe) (hA : 0 ≤ A) :
    |zu| + |zv| ≤ 2 * (C₁ * (3 * (1 + CM) / cM) * 3 ^ (4 * D₀)) * A ^ (4 * D₀) * Pe
      * (M0 * Rm) := by
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have h1 : Rm ≤ M0 * Rm / cM := by
    rw [le_div_iff₀ hcM]
    have := mul_le_mul_of_nonneg_right hM0 hRm
    linarith
  have hT4 : T ^ 4 = 3 ^ (4 * D₀) * A ^ (4 * D₀) := by
    rw [hT, ← pow_mul, mul_pow, mul_comm D₀ 4]
  have e1 : C₁ * T ^ 3 * Pe * Δbar = C₁ * T ^ 4 * Pe * (1 + CM) * 3 * Rm := by
    rw [hΔ]; ring
  have h2 : C₁ * T ^ 4 * Pe * (1 + CM) * 3 * Rm
      ≤ C₁ * T ^ 4 * Pe * (1 + CM) * 3 * (M0 * Rm / cM) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have e2 : 2 * (C₁ * (3 * (1 + CM) / cM) * 3 ^ (4 * D₀)) * A ^ (4 * D₀) * Pe * (M0 * Rm)
      = 2 * (C₁ * T ^ 4 * Pe * (1 + CM) * 3 * (M0 * Rm / cM)) := by
    rw [hT4]; field_simp
  rw [e2]
  rw [e1] at hu hv
  linarith

set_option maxHeartbeats 6400000 in
/-- **Lemma `coldgradv5:strip` for the constructed family** (the derivative trace follows from
wider strip values).  Let `(u, v)` be a raw perturbation of a chart of the constructed family
(`β_s = eβ`, `0 ≤ e ≤ N(a)β^{−p}`, `|b| + |h| + |c| ≤ N(a)Δ`, `Δ = M₀(a)β^{1−p}`) and fix two
nested logarithmic strips `I_K(s) = {x ≥ 0 : |c₀ + P_b(s)(x − 1)| ≤ K log P_b(s)}`,
`0 < K_in < K_out`.  Suppose the raw equations `(coldtrajv5:u)`, `(coldtrajv5:v)` hold on the
outer strip (the raw chart is uncut there) and

  `sup_{I_out(s)} |(u, v)| ≤ N(a)Δ`,  `sup_{I_out(s₀)} |∂ₓ(u, v)(s₀)| ≤ N(a₀)P₀Δ₀`.

Then `sup_{I_in(s)} |∂ₓ(u, v)| ≤ N(a)P_bΔ` for all `s ∈ [s₀, s₁]` (uniformly down to
`s = s₀`, and in the time length), with `N(a) = C a^D` depending only on the constants. -/
theorem coldgradv5_strip_family (hF : ColdFamily K K') {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hνL : ν * L = 1)
    {Km Kp : ℝ} (hKm : 0 < Km) (hKmp : Km ≤ Kp) {Cg : ℝ} (hCg : 0 ≤ Cg) (Dg : ℕ)
    {M₀ : ℝ → ℝ} {aM cM CM : ℝ} (hcM : 0 < cM) (DM : ℕ)
    (hM₀ : ∀ a : ℝ, aM ≤ a → cM ≤ M₀ a ∧ M₀ a ≤ CM * a ^ DM)
    {Kin Kout : ℝ} (hKin : 0 < Kin) (hKK : Kin < Kout)
    {Cv : ℝ} (hCv : 0 ≤ Cv) (Dv : ℕ) {Ci : ℝ} (hCi : 0 ≤ Ci) (Di : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∃ β₀ : ℝ,
      ∀ (s₀ s₁ : ℝ) (β Kf h b c e : ℝ → ℝ) (u v : ℝ → ℝ → ℝ), s₀ ≤ s₁ →
      ContinuousOn β (Icc s₀ s₁) → (∀ s ∈ Icc s₀ s₁, β₀ ≤ β s) →
      (∀ s ∈ Ioo s₀ s₁, HasDerivAt β (e s * β s) s) →
      (∀ s ∈ Icc s₀ s₁, Km ≤ Kf s ∧ Kf s ≤ Kp) →
      (∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ)) →
      (∀ s ∈ Icc s₀ s₁, |b s| + |h s| + |c s| ≤
        Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      ContinuousOn (Function.uncurry u)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧
          |innerC0 + Pstar (famA K K' ν (β q.1)) * (q.2 - 1)| ≤ Kout * log (Pstar (famA K K' ν (β q.1)))} →
      ContinuousOn (Function.uncurry v)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧
          |innerC0 + Pstar (famA K K' ν (β q.1)) * (q.2 - 1)| ≤ Kout * log (Pstar (famA K K' ν (β q.1)))} →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x →
        |innerC0 + Pstar (famA K K' ν (β s)) * (x - 1)| ≤ Kout * log (Pstar (famA K K' ν (β s))) →
        DifferentiableAt ℝ (u s) x ∧ DifferentiableAt ℝ (v s) x) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x →
        |innerC0 + Pstar (famA K K' ν (β s)) * (x - 1)| ≤ Kout * log (Pstar (famA K K' ν (β s))) →
        DifferentiableAt ℝ (fun σ => u σ x) s ∧ DifferentiableAt ℝ (deriv (u s)) x ∧
        deriv (fun σ => u σ x) s =
          ν * deriv (deriv (u s)) x - (famA K K' ν (β s) + c s) * x * deriv (u s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * u s x +
            e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x →
        |innerC0 + Pstar (famA K K' ν (β s)) * (x - 1)| ≤ Kout * log (Pstar (famA K K' ν (β s))) →
        DifferentiableAt ℝ (fun σ => v σ x) s ∧ DifferentiableAt ℝ (deriv (v s)) x ∧
        deriv (fun σ => v σ x) s =
          deriv (deriv (v s)) x - (famA K K' ν (β s) + c s) * x * deriv (v s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * v s x +
            c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))) →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x →
        |innerC0 + Pstar (famA K K' ν (β s)) * (x - 1)| ≤ Kout * log (Pstar (famA K K' ν (β s))) →
        |u s x| + |v s x| ≤ Cv * famA K K' ν (β s) ^ Dv * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x →
        |innerC0 + Pstar (famA K K' ν (β s₀)) * (x - 1)| ≤ Kout * log (Pstar (famA K K' ν (β s₀))) →
        |deriv (u s₀) x| + |deriv (v s₀) x| ≤ Ci * famA K K' ν (β s₀) ^ Di *
          Pstar (famA K K' ν (β s₀)) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) →
      ∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x →
        |innerC0 + Pstar (famA K K' ν (β s)) * (x - 1)| ≤ Kin * log (Pstar (famA K K' ν (β s))) →
        |deriv (u s) x| + |deriv (v s) x| ≤ C * famA K K' ν (β s) ^ D *
          Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
  obtain ⟨CS, hCS, βS, hS⟩ := log_strip_facts hF (Ko := max Kout 7) (le_max_right _ _)
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hKp : 0 < Kp := lt_of_lt_of_le hKm hKmp
  have hKout0 : 0 ≤ Kout := by linarith
  obtain ⟨β₀, hβ₀⟩ := strip_small (K := K) (K' := K') hρ (ν := ν) (Kin := Kin) (Kout := Kout)
    (CS := CS) (Cg := Cg) (CM := CM) (Cv := Cv) (aM := aM) hKp hKK hCS Dg DM Dv
    (Dg + Dv + Di + DM + 7) (βS := βS) (fun β hβ => hS β hβ ν hν)
  have hCM : 0 ≤ CM := by
    obtain ⟨h1, h2⟩ := hM₀ (max aM 1) (le_max_left _ _)
    have h3 : (0 : ℝ) < (max aM 1) ^ DM := by positivity
    by_contra hneg
    push Not at hneg
    have : CM * (max aM 1) ^ DM < 0 := mul_neg_of_neg_of_pos hneg h3
    linarith
  have hρ1 : (1 : ℝ) ≤ ρ := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hcQ0 : 0 ≤ qbC ρ * (CS + 8) ^ 2 * ((ρ : ℝ) * Kp) ^ pExp ρ := by
    have h1 := qbC_nonneg hρ1
    have h2 : (0 : ℝ) ≤ ((ρ : ℝ) * Kp) ^ pExp ρ := Real.rpow_nonneg (by positivity) _
    positivity
  obtain ⟨cu, hcu⟩ : ∃ cu, cu = (Cg * ((CS + 8) + (CS + 8) ^ 2) + 2 * (16 * exp 7) * Cg * (CS + 8) + Cg * (CS + 8)
          + 2 * (2 * (CS + 8) * (Cv + qbC ρ * (CS + 8) ^ 2 * ((ρ : ℝ) * Kp) ^ pExp ρ) + 3 * Cv)) := ⟨_, rfl⟩
  obtain ⟨cw, hcw⟩ : ∃ cw, cw = (2 * Cg * (CS + 8) + (1 + 48 * exp 7) * (CS + 8) * 1
          + 4 * (2 * (CS + 8) * (Cv + qbC ρ * (CS + 8) ^ 2 * ((ρ : ℝ) * Kp) ^ pExp ρ) + 3 * Cv)) := ⟨_, rfl⟩
  have hcu0 : 0 ≤ cu := by rw [hcu]; positivity
  have hcw0 : 0 ≤ cw := by rw [hcw]; positivity
  refine ⟨2 * ((4 * Ci + 168 * Cv + 24 * Cv * (1 + 48 * exp 7) + 32 * (cu + cw)) * (3 * (1 + CM) / cM)
    * 3 ^ (4 * (Dg + Dv + Di + DM + 7))), by positivity, 4 * (Dg + Dv + Di + DM + 7), β₀, ?_⟩
  intro s₀ s₁ β Kf h b c e u v hs01 hβc hβ₀' hβd hKf he hbhc hcu' hcv' hdx hequ heqv hval hinit
    se hse xc hxc0 hxc
  have Fs : ∀ s ∈ Icc s₀ s₁, StripSmall K K' ν ρ Kp Kin Kout CS Cg CM Cv aM Dg DM Dv
      (Dg + Dv + Di + DM + 7) (β s) := fun s hs => hβ₀ (β s) (hβ₀' s hs)
  have hβpos : ∀ s ∈ Icc s₀ s₁, 0 < β s := fun s hs => by linarith [(Fs s hs).sf.cf.hβ]
  have he01 : ∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ 1 :=
    fun s hs => ⟨(he s hs).1, (he s hs).2.trans (Fs s hs).he1⟩
  have hPpos : ∀ s ∈ Icc s₀ s₁, 0 < Pstar (famA K K' ν (β s)) :=
    fun s hs => by linarith [(Fs s hs).sf.cf.hPb]
  have hcmp : ∀ {s t : ℝ}, s ∈ Icc s₀ s₁ → t ∈ Icc s₀ s₁ → s ≤ t →
      log (β s) ≤ log (β t) ∧ log (β t) ≤ log (β s) + (t - s) ∧
        |log (Pstar (famA K K' ν (β t))) - log (Pstar (famA K K' ν (β s)))| ≤ 3 * (t - s) :=
    fun hs ht hst => strip_time_compare (Pf := fun b => Pstar (famA K K' ν b)) hβc hβd hβpos he01
      (fun s hs => (Fs s hs).sf.cf.hdP) hPpos hs ht hst
  have hM0s : ∀ s ∈ Icc s₀ s₁, 0 ≤ M₀ (famA K K' ν (β s)) ∧
      M₀ (famA K K' ν (β s)) ≤ CM * famA K K' ν (β s) ^ DM := fun s hs => by
    obtain ⟨h1, h2⟩ := hM₀ _ (Fs s hs).haM
    exact ⟨by linarith, h2⟩
  -- the end time
  have Fe := Fs se hse
  have cfe := Fe.sf.cf
  obtain ⟨A, hA⟩ : ∃ A, A = famA K K' ν (β se) := ⟨_, rfl⟩
  obtain ⟨Pe, hPe⟩ : ∃ Pe, Pe = Pstar (famA K K' ν (β se)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / Pe := ⟨_, rfl⟩
  obtain ⟨Rm, hRm⟩ : ∃ Rm, Rm = β se ^ (1 - pExp ρ) := ⟨_, rfl⟩
  have hPe8 : 10 ^ 8 ≤ Pe := by rw [hPe]; exact cfe.hPb
  have hPe1 : 1 ≤ Pe := by linarith
  have hA50 : 50000 ≤ A := by rw [hA]; exact cfe.ha
  have h3A : 1 ≤ 3 * A := by linarith
  have hT1 : 1 ≤ (3 * A) ^ (Dg + Dv + Di + DM + 7) := one_le_pow₀ h3A
  have hβe1 : 1 < β se := cfe.hβ
  have hRm0 : 0 < Rm := by rw [hRm]; exact Real.rpow_pos_of_pos (by linarith) _
  have hΔ0 : 0 ≤ (1 + CM) * (3 * A) ^ (Dg + Dv + Di + DM + 7) * (3 * Rm) := by positivity
  have hone : 1 ≤ (2 * Pe) ^ 2 * ((1 + CM) * (3 * A) ^ (Dg + Dv + Di + DM + 7) * (3 * Rm)) := by
    rw [hRm]
    exact strip_one_le hβe1.le (by rw [hPe]; exact cfe.hPβ) hp2 hCM hT1
  have hc0 := innerC0_bounds
  have hc0abs : |innerC0| ≤ 5 / 4 := by
    rw [abs_le]; constructor <;> linarith
  have hlogPe : 0 ≤ log Pe := Real.log_nonneg hPe1
  -- the cylinder
  have hsb_mem : ∀ s ∈ Icc (max s₀ (se - r ^ 2)) se, s ∈ Icc s₀ s₁ ∧ se - s ≤ r ^ 2 :=
    fun s hs => ⟨⟨(le_max_left _ _).trans hs.1, hs.2.trans hse.2⟩, by
      have := (le_max_right s₀ (se - r ^ 2)).trans hs.1
      linarith⟩
  have hT : ∀ s ∈ Icc (max s₀ (se - r ^ 2)) se, famA K K' ν (β s) ≤ 3 * A ∧
      Pstar (famA K K' ν (β s)) ≤ 2 * Pe ∧ β s ^ (1 - pExp ρ) ≤ 3 * Rm ∧
      |log (Pstar (famA K K' ν (β s))) - log Pe| ≤ 3 * r ^ 2 := by
    intro s hs
    obtain ⟨hs', hsr⟩ := hsb_mem s hs
    obtain ⟨c1, c2, c3⟩ := hcmp hs' hse hs.2
    have c3' : |log (Pstar (famA K K' ν (β s))) - log Pe| ≤ 3 * r ^ 2 := by
      rw [hPe, abs_sub_comm]; linarith
    have cfs := (Fs s hs').sf.cf
    obtain ⟨t1, t2, t3⟩ := strip_cyl_time (p := pExp ρ) hPe8 hr (hβpos s hs') (hβpos se hse)
      (hPpos s hs') hp1 hp2 c1 (by linarith) c3' cfs.halog
      (show log (β se) ≤ A by rw [hA]; exact cfe.hloga)
    exact ⟨t1, t2, by rw [hRm]; exact t3, c3'⟩
  have hKinlog : Kin * log Pe ≤ Pe / 2 + 5 / 4 := by
    have h1 := cfe.hζ0
    unfold coldZeta at h1
    rw [← hPe] at h1
    have h2 : (max Kout 7 * log Pe + innerC0) / Pe ≤ 1 / 2 := by linarith
    rw [div_le_iff₀ (by linarith)] at h2
    have h3 : Kin * log Pe ≤ max Kout 7 * log Pe :=
      mul_le_mul_of_nonneg_right (hKK.le.trans (le_max_left _ _)) hlogPe
    linarith
  have hxcP : |innerC0 + Pe * (xc - 1)| ≤ Kin * log Pe := by rw [hPe]; exact hxc
  have hxc1 : |xc - 1| ≤ 3 / 5 := strip_x_near_one hc0abs hPe8 hKinlog hxcP
  have hr0 : 0 < r := by rw [hr]; positivity
  have hmem : ∀ s ∈ Icc (max s₀ (se - r ^ 2)) se, ∀ x ∈ Icc (xc - r) (xc + r), 0 ≤ x ∧ x ≤ 2 ∧
      |innerC0 + Pstar (famA K K' ν (β s)) * (x - 1)| ≤ Kout * log (Pstar (famA K K' ν (β s))) := by
    intro s hs x hx
    obtain ⟨-, -, -, c3'⟩ := hT s hs
    have hxr : |x - xc| ≤ r := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    obtain ⟨m1, m2⟩ := strip_cylinder_mem (c₀ := innerC0) hPe8 hr hKout0 c3'
      (hPpos s (hsb_mem s hs).1) hxcP hxc1 hxr (by rw [hPe]; exact Fe.hKK)
    have := abs_le.mp m1
    exact ⟨by linarith, by linarith, m2⟩
  have hxcmem : xc ∈ Icc (xc - r) (xc + r) := ⟨by linarith, by linarith⟩
  -- the forcing and the coefficients at the points of the cylinder
  have hpt := fun (s : ℝ) (hs : s ∈ Icc (max s₀ (se - r ^ 2)) se) (x : ℝ)
      (hx : x ∈ Icc (xc - r) (xc + r)) =>
    strip_cyl_forcing (K := K) (K' := K') hρ hν hνL hKm hCS hCg hCv hCM
      (show Dg ≤ (Dg + Dv + Di + DM + 7) by omega) (show Dv ≤ (Dg + Dv + Di + DM + 7) by omega)
      (show DM ≤ (Dg + Dv + Di + DM + 7) by omega) (show 7 ≤ (Dg + Dv + Di + DM + 7) by omega)
      (Fs s (hsb_mem s hs).1) (hmem s hs x hx).1 (hmem s hs x hx).2.2 (hT s hs).1 (hT s hs).2.1
      (hT s hs).2.2.1 hone (hKf s (hsb_mem s hs).1) (he s (hsb_mem s hs).1)
      (hM0s s (hsb_mem s hs).1) (hbhc s (hsb_mem s hs).1)
      (hval s (hsb_mem s hs).1 x (hmem s hs x hx).1 (hmem s hs x hx).2.2) (L := L)
  have hIoo : ∀ s ∈ Ioo (max s₀ (se - r ^ 2)) se, s ∈ Ioo s₀ s₁ :=
    fun s hs => ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, lt_of_lt_of_le hs.2 hse.2⟩
  have hsmallT : 8 * (2 + (1 + 48 * exp 7)) * (3 * A) ^ (Dg + Dv + Di + DM + 7) ≤ Pe ^ 2 := by
    have h1 := Fe.hsm
    rw [← hPe, ← hA] at h1
    have e1 : 8 * (2 + (1 + 48 * exp 7)) * (3 * A) ^ (Dg + Dv + Di + DM + 7)
        = 8 * (3 + 48 * exp 7) * (3 * A) ^ (Dg + Dv + Di + DM + 7) := by ring
    rw [e1]; exact h1
  have hxcout : |innerC0 + Pstar (famA K K' ν (β se)) * (xc - 1)| ≤ Kout * log (Pstar (famA K K' ν (β se))) := by
    refine hxc.trans (mul_le_mul_of_nonneg_right hKK.le ?_)
    rw [← hPe]; exact hlogPe
  have hAx : ∀ s ∈ Ioo (max s₀ (se - r ^ 2)) se, ∀ x ∈ Icc (xc - r) (xc + r),
      |(famA K K' ν (β s) + c s) * x| ≤ 4 * (3 * A) ^ (Dg + Dv + Di + DM + 7) := by
    intro s hs x hx
    have h1 := (hpt s (Ioo_subset_Icc_self hs) x hx).2.2.2.2.2
    obtain ⟨hx0, hx2, -⟩ := hmem s (Ioo_subset_Icc_self hs) x hx
    rw [abs_mul, abs_of_nonneg hx0]
    have h2 := mul_le_mul h1 hx2 hx0 (by positivity)
    linarith
  have hinitpt : se - r ^ 2 ≤ s₀ → ∀ x ∈ Icc (xc - r) (xc + r),
      (DifferentiableAt ℝ (u s₀) x ∧ DifferentiableAt ℝ (v s₀) x) ∧
      |deriv (u s₀) x| + |deriv (v s₀) x| ≤ Ci * (3 * A) ^ (Dg + Dv + Di + DM + 7) * (2 * Pe)
        * ((1 + CM) * (3 * A) ^ (Dg + Dv + Di + DM + 7) * (3 * Rm)) := by
    intro hc x hx
    have hs0 : s₀ ∈ Icc (max s₀ (se - r ^ 2)) se := by
      rw [max_eq_left hc]; exact ⟨le_rfl, hse.1⟩
    have hs0' : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs01⟩
    obtain ⟨hx0, -, hxs⟩ := hmem s₀ hs0 x hx
    obtain ⟨t1, t2, t3, -⟩ := hT s₀ hs0
    refine ⟨hdx s₀ hs0' x hx0 hxs, (hinit x hx0 hxs).trans ?_⟩
    have ha1 : 1 ≤ famA K K' ν (β s₀) := by linarith [(Fs s₀ hs0').sf.cf.ha]
    obtain ⟨q1, q2⟩ := strip_cyl_scale (k := Di) (D₀ := (Dg + Dv + Di + DM + 7)) (p := pExp ρ) ha1 t1
      (by omega) (show DM ≤ (Dg + Dv + Di + DM + 7) by omega) hCM (hβpos s₀ hs0') t3 (hM0s s₀ hs0')
    have hΔs0 : 0 ≤ M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ) :=
      mul_nonneg (hM0s s₀ hs0').1 (Real.rpow_pos_of_pos (hβpos s₀ hs0') _).le
    have h1 : Ci * famA K K' ν (β s₀) ^ Di ≤ Ci * (3 * A) ^ (Dg + Dv + Di + DM + 7) :=
      mul_le_mul_of_nonneg_left q1 hCi
    have h2 : Ci * famA K K' ν (β s₀) ^ Di * Pstar (famA K K' ν (β s₀))
        ≤ Ci * (3 * A) ^ (Dg + Dv + Di + DM + 7) * (2 * Pe) :=
      mul_le_mul h1 t2 (hPpos s₀ hs0').le (by positivity)
    exact mul_le_mul h2 q2 hΔs0 (by positivity)
  -- the fuel component
  have hu := strip_scalar_core (d := ν) (s₀ := s₀) (se := se) (xc := xc) (Pe := Pe) (r := r)
    (T := (3 * A) ^ (Dg + Dv + Di + DM + 7)) (Δbar := (1 + CM) * (3 * A) ^ (Dg + Dv + Di + DM + 7) * (3 * Rm))
    (cv := Cv) (c₅ := 1 + 48 * exp 7) (cΓ := cu + cw) (Ci := Ci) hν1 hν2 hPe1 hr hT1 hΔ0 hCv
    (by positivity) (by positivity) hCi hse.1
    (A := fun s => famA K K' ν (β s) + c s)
    (ε := fun s => e s + (1 + 2 * b s) * famMu K K' ν (β s)) (z := u)
    (G := fun s x => e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))
    (hcu'.mono (fun q hq => ⟨(hsb_mem q.1 hq.1).1, (hmem q.1 hq.1 q.2 hq.2).1,
      (hmem q.1 hq.1 q.2 hq.2).2.2⟩))
    (fun s hs x hx => by
      have hs' := Ioo_subset_Icc_self hs
      have hx' := Ioo_subset_Icc_self hx
      obtain ⟨hx0, -, hxs⟩ := hmem s hs' x hx'
      obtain ⟨d1, d2, heq⟩ := hequ s (hIoo s hs) x hx0 hxs
      refine ⟨d1, (hdx s (hsb_mem s hs').1 x hx0 hxs).1, d2, ?_, ?_⟩
      · rw [heq]; ring
      · have g := (hpt s hs' x hx').1
        rw [← hcu] at g
        refine g.trans ?_
        have hnn : 0 ≤ ((3 * A) ^ (Dg + Dv + Di + DM + 7)) ^ 3 * (2 * Pe) ^ 2
            * ((1 + CM) * (3 * A) ^ (Dg + Dv + Di + DM + 7) * (3 * Rm)) := by positivity
        nlinarith)
    (fun s hs => ⟨(hpt s (Ioo_subset_Icc_self hs) xc hxcmem).2.2.2.2.2,
      (hpt s (Ioo_subset_Icc_self hs) xc hxcmem).2.2.1, hAx s hs⟩)
    (fun s hs x hx => (hpt s hs x hx).2.2.2.1)
    (fun hc x hx => ⟨(hinitpt hc x hx).1.1, by
      have := (hinitpt hc x hx).2
      have h0 := abs_nonneg (deriv (v s₀) x)
      linarith⟩)
    hsmallT (hdx se hse xc hxc0 hxcout).1
  -- the thermal component
  have hv := strip_scalar_core (d := 1) (s₀ := s₀) (se := se) (xc := xc) (Pe := Pe) (r := r)
    (T := (3 * A) ^ (Dg + Dv + Di + DM + 7)) (Δbar := (1 + CM) * (3 * A) ^ (Dg + Dv + Di + DM + 7) * (3 * Rm))
    (cv := Cv) (c₅ := 1 + 48 * exp 7) (cΓ := cu + cw) (Ci := Ci) (by norm_num) le_rfl hPe1 hr hT1
    hΔ0 hCv (by positivity) (by positivity) hCi hse.1
    (A := fun s => famA K K' ν (β s) + c s)
    (ε := fun s => e s + (1 + 2 * b s) * famMu K K' ν (β s)) (z := v)
    (G := fun s x => c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)))
    (hcv'.mono (fun q hq => ⟨(hsb_mem q.1 hq.1).1, (hmem q.1 hq.1 q.2 hq.2).1,
      (hmem q.1 hq.1 q.2 hq.2).2.2⟩))
    (fun s hs x hx => by
      have hs' := Ioo_subset_Icc_self hs
      have hx' := Ioo_subset_Icc_self hx
      obtain ⟨hx0, -, hxs⟩ := hmem s hs' x hx'
      obtain ⟨d1, d2, heq⟩ := heqv s (hIoo s hs) x hx0 hxs
      refine ⟨d1, (hdx s (hsb_mem s hs').1 x hx0 hxs).2, d2, ?_, ?_⟩
      · rw [heq]; ring
      · have g := (hpt s hs' x hx').2.1
        rw [← hcw] at g
        refine g.trans ?_
        have hnn : 0 ≤ ((3 * A) ^ (Dg + Dv + Di + DM + 7)) ^ 3 * (2 * Pe) ^ 2
            * ((1 + CM) * (3 * A) ^ (Dg + Dv + Di + DM + 7) * (3 * Rm)) := by positivity
        nlinarith)
    (fun s hs => ⟨(hpt s (Ioo_subset_Icc_self hs) xc hxcmem).2.2.2.2.2,
      (hpt s (Ioo_subset_Icc_self hs) xc hxcmem).2.2.1, hAx s hs⟩)
    (fun s hs x hx => (hpt s hs x hx).2.2.2.2.1)
    (fun hc x hx => ⟨(hinitpt hc x hx).1.2, by
      have := (hinitpt hc x hx).2
      have h0 := abs_nonneg (deriv (u s₀) x)
      linarith⟩)
    hsmallT (hdx se hse xc hxc0 hxcout).2
  -- conclusion
  have hfin := strip_conclude (D₀ := (Dg + Dv + Di + DM + 7)) (CM := CM) (cM := cM)
    (M0 := M₀ A) (Rm := Rm) (A := A) hu hv rfl rfl hcM (hM₀ A (by rw [hA]; exact Fe.haM)).1
    hRm0.le (by positivity) hCM (by linarith) (by linarith)
  rw [← hPe, ← hA, ← hRm]
  exact hfin

end ThermoBlowup
