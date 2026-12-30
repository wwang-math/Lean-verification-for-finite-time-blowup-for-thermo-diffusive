/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Differentiable dependence of ODE solutions on a parameter

"Finite-interval smooth dependence follows from the ordinary differential equation" (proof of
Lemma `zonev3:C1`). This file proves it for a field `F(x, z, r)` on a finite-dimensional space
that is `C¹` in `(z, r)` with a continuous and bounded derivative:

* `gronwallBound_le`: `gronwallBound δ K ε x ≤ (δ + εx)e^{Kx}`.
* `fderiv_remainder_uniform`: the first-order remainder of `F` is small uniformly on compact
  sets (Heine–Cantor and the mean value inequality).
* `ode_param_lipschitz`: solutions depend Lipschitz-continuously on the parameter.
* `ode_param_hasDerivAt`: `r ↦ y(x, r)` is differentiable, and its derivative is the solution
  `J` of the variational equation `J' = DF(x, y, r₀)(J, 1)`, `J(a) = y₀'(r₀)`.
* `exists_variational`: the variational equation has a solution on `[a, b]`.
-/
import ThermoBlowup.GlobalODE
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.UniformSpace.HeineCantor

open Real Set Filter Topology Metric Asymptotics

namespace ThermoBlowup

/-- `gronwallBound δ K ε x ≤ (δ + εx)e^{Kx}` for `δ, ε, K, x ≥ 0`. -/
lemma gronwallBound_le {δ K ε x : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * exp (K * x) := by
  rcases eq_or_lt_of_le hK with h | h
  · rw [← h, gronwallBound_K0]
    simp
  · rw [gronwallBound_of_K_ne_0 h.ne']
    have h1 : exp (K * x) - 1 ≤ K * x * exp (K * x) := by
      have := add_one_le_exp (-(K * x))
      have e : exp (-(K * x)) * exp (K * x) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (K * x)]
    have h2 : ε / K * (exp (K * x) - 1) ≤ ε * x * exp (K * x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h]
      nlinarith
    nlinarith [exp_pos (K * x)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A derivative bound gives a Lipschitz bound on `E × ℝ`. -/
lemma norm_sub_le_of_fderiv_bound {G : E × ℝ → E} {DG : E × ℝ → (E × ℝ →L[ℝ] E)} {L : ℝ}
    (hG : ∀ q, HasFDerivAt G (DG q) q) (hL : ∀ q, ‖DG q‖ ≤ L) (q q' : E × ℝ) :
    ‖G q - G q'‖ ≤ L * ‖q - q'‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun q _ => (hG q).hasFDerivWithinAt) (fun q _ => hL q) (mem_univ q') (mem_univ q)

/-- **The first-order remainder is uniformly small on compact sets.** -/
theorem fderiv_remainder_uniform {F : ℝ → E → ℝ → E} {DF : ℝ → E → ℝ → (E × ℝ →L[ℝ] E)}
    {K : Set (ℝ × E)} (r₀ : ℝ) (hK : IsCompact K)
    (hDF : ∀ x z r, HasFDerivAt (fun q : E × ℝ => F x q.1 q.2) (DF x z r) (z, r))
    (hDFc : Continuous fun p : ℝ × E × ℝ => DF p.1 p.2.1 p.2.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ∀ η : E, ∀ ρ : ℝ, ‖η‖ ≤ δ → |ρ| ≤ δ →
      ‖F p.1 (p.2 + η) (r₀ + ρ) - F p.1 p.2 r₀ - DF p.1 p.2 r₀ (η, ρ)‖ ≤
        ε * (‖η‖ + |ρ|) := by
  -- a compact neighbourhood of `K × {r₀}`
  set Φ : (ℝ × E) × (E × ℝ) → ℝ × E × ℝ := fun w => (w.1.1, w.1.2 + w.2.1, r₀ + w.2.2) with hΦ
  have hΦc : Continuous Φ := by fun_prop
  set K' := Φ '' (K ×ˢ (closedBall (0 : E) 1 ×ˢ closedBall (0 : ℝ) 1)) with hK'
  have hK'c : IsCompact K' :=
    (hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image hΦc
  have huc := hK'c.uniformContinuousOn_of_continuous hDFc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ', hδ', hδ'K⟩ := huc ε hε
  refine ⟨min (δ' / 2) 1, lt_min (by positivity) one_pos, fun p hp η ρ hη hρ => ?_⟩
  have hη1 : ‖η‖ ≤ 1 := hη.trans (min_le_right _ _)
  have hρ1 : |ρ| ≤ 1 := hρ.trans (min_le_right _ _)
  have hηδ : ‖η‖ < δ' := lt_of_le_of_lt (hη.trans (min_le_left _ _)) (by linarith)
  have hρδ : |ρ| < δ' := lt_of_le_of_lt (hρ.trans (min_le_left _ _)) (by linarith)
  -- the segment
  set g : ℝ → E := fun t => F p.1 (p.2 + t • η) (r₀ + t * ρ) - t • DF p.1 p.2 r₀ (η, ρ) with hg
  have hseg : ∀ t, HasDerivAt (fun t : ℝ => ((p.2 + t • η, r₀ + t * ρ) : E × ℝ)) (η, ρ) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => p.2 + t • η) η t := by
      simpa using ((hasDerivAt_id t).smul_const η).const_add p.2
    have h2 : HasDerivAt (fun t : ℝ => r₀ + t * ρ) ρ t := by
      simpa using ((hasDerivAt_id t).mul_const ρ).const_add r₀
    exact h1.prodMk h2
  have hgd : ∀ t, HasDerivAt g (DF p.1 (p.2 + t • η) (r₀ + t * ρ) (η, ρ) -
      DF p.1 p.2 r₀ (η, ρ)) t := by
    intro t
    have hF := (hDF p.1 (p.2 + t • η) (r₀ + t * ρ)).comp_hasDerivAt t (hseg t)
    have hlin : HasDerivAt (fun t : ℝ => t • DF p.1 p.2 r₀ (η, ρ)) (DF p.1 p.2 r₀ (η, ρ)) t := by
      simpa using (hasDerivAt_id t).smul_const (DF p.1 p.2 r₀ (η, ρ))
    exact hF.sub hlin
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖DF p.1 (p.2 + t • η) (r₀ + t * ρ) (η, ρ) -
      DF p.1 p.2 r₀ (η, ρ)‖ ≤ ε * (‖η‖ + |ρ|) := by
    intro t ht
    have hmem1 : (p.1, p.2 + t • η, r₀ + t * ρ) ∈ K' := by
      refine ⟨(p, (t • η, t * ρ)), ⟨hp, ?_, ?_⟩, rfl⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        nlinarith [norm_nonneg η, ht.2]
      · rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
        nlinarith [abs_nonneg ρ, ht.2]
    have hmem0 : (p.1, p.2, r₀) ∈ K' := by
      refine ⟨(p, (0, 0)), ⟨hp, ?_, ?_⟩, ?_⟩
      · simp
      · simp
      · simp [hΦ]
    have hdist : dist (p.1, p.2 + t • η, r₀ + t * ρ) (p.1, p.2, r₀) < δ' := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self]
      simp only [dist_eq_norm, add_sub_cancel_left]
      have h1 : ‖t • η‖ < δ' := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        nlinarith [norm_nonneg η, ht.2]
      have h2 : |t * ρ| < δ' := by
        rw [abs_mul, abs_of_nonneg ht.1]
        nlinarith [abs_nonneg ρ, ht.2]
      exact max_lt (by linarith [hδ']) (max_lt h1 h2)
    have hD := hδ'K _ hmem1 _ hmem0 hdist
    rw [dist_eq_norm] at hD
    calc ‖DF p.1 (p.2 + t • η) (r₀ + t * ρ) (η, ρ) - DF p.1 p.2 r₀ (η, ρ)‖
        = ‖(DF p.1 (p.2 + t • η) (r₀ + t * ρ) - DF p.1 p.2 r₀) (η, ρ)‖ := by
          rw [ContinuousLinearMap.sub_apply]
      _ ≤ ‖DF p.1 (p.2 + t • η) (r₀ + t * ρ) - DF p.1 p.2 r₀‖ * ‖((η, ρ) : E × ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * (‖η‖ + |ρ|) := by
          apply mul_le_mul hD.le _ (norm_nonneg _) hε.le
          rw [Prod.norm_def, Real.norm_eq_abs]
          exact max_le (by linarith [abs_nonneg ρ]) (by linarith [norm_nonneg η])
  have hmv := convex_Icc (0 : ℝ) 1 |>.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (fun t _ => (hgd t).hasDerivWithinAt) hbound (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simp only [hg, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero] at hmv
  calc ‖F p.1 (p.2 + η) (r₀ + ρ) - F p.1 p.2 r₀ - DF p.1 p.2 r₀ (η, ρ)‖
      = ‖F p.1 (p.2 + η) (r₀ + ρ) - DF p.1 p.2 r₀ (η, ρ) - F p.1 p.2 r₀‖ := by
        congr 1; abel
    _ ≤ ε * (‖η‖ + |ρ|) * ‖(1 : ℝ)‖ := hmv
    _ = ε * (‖η‖ + |ρ|) := by simp

/-- A solution of `y' = F(x, y, r)` on `[a, b]` (right derivatives on `[a, b)`). -/
def IsODESol (F : ℝ → E → ℝ → E) (a b r : ℝ) (y : ℝ → E) : Prop :=
  ContinuousOn y (Icc a b) ∧ ∀ x ∈ Ico a b, HasDerivWithinAt y (F x (y x) r) (Ici x) x

/-- **Lipschitz dependence on the parameter and the initial value.** -/
theorem ode_param_lipschitz {F : ℝ → E → ℝ → E} {DF : ℝ → E → ℝ → (E × ℝ →L[ℝ] E)} {L a b : ℝ}
    (hab : a ≤ b) (hL0 : 0 ≤ L)
    (hDF : ∀ x z r, HasFDerivAt (fun q : E × ℝ => F x q.1 q.2) (DF x z r) (z, r))
    (hL : ∀ x z r, ‖DF x z r‖ ≤ L) {y₁ y₂ : ℝ → E} {r₁ r₂ : ℝ} (h₁ : IsODESol F a b r₁ y₁)
    (h₂ : IsODESol F a b r₂ y₂) :
    ∀ x ∈ Icc a b, ‖y₁ x - y₂ x‖ ≤ (‖y₁ a - y₂ a‖ + L * |r₁ - r₂| * (b - a)) * exp (L * (b - a)) := by
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun x => y₁ x - y₂ x)
    (f' := fun x => F x (y₁ x) r₁ - F x (y₂ x) r₂) (δ := ‖y₁ a - y₂ a‖) (K := L)
    (ε := L * |r₁ - r₂|) (h₁.1.sub h₂.1) (fun x hx => (h₁.2 x hx).sub (h₂.2 x hx)) le_rfl
    (fun x _ => by
      have h := norm_sub_le_of_fderiv_bound (G := fun q : E × ℝ => F x q.1 q.2)
        (fun q => hDF x q.1 q.2) (fun q => hL x q.1 q.2) (y₁ x, r₁) (y₂ x, r₂)
      simp only at h
      have hn : ‖((y₁ x, r₁) : E × ℝ) - (y₂ x, r₂)‖ ≤ ‖y₁ x - y₂ x‖ + |r₁ - r₂| := by
        rw [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
        exact max_le (by linarith [abs_nonneg (r₁ - r₂)]) (by linarith [norm_nonneg (y₁ x - y₂ x)])
      nlinarith [mul_le_mul_of_nonneg_left hn hL0])
  intro x hx
  have hb := hG x hx
  have hxa : 0 ≤ x - a := by linarith [hx.1]
  refine hb.trans ((gronwallBound_le (norm_nonneg _) hL0 (by positivity) hxa).trans ?_)
  have h1 : x - a ≤ b - a := by linarith [hx.2]
  gcongr

set_option maxHeartbeats 800000 in
/-- **Differentiable dependence on a parameter.** If `F` is `C¹` in `(z, r)` with a continuous,
bounded derivative `DF`, and `y(·, r)` solve `y' = F(x, y, r)` on `[a, b]` with
`y(a, r) = y₀(r)`, `y₀` differentiable at `r₀`, then `r ↦ y(x, r)` is differentiable at `r₀`
and its derivative is the solution `J` of `J' = DF(x, y(x, r₀), r₀)(J, 1)`, `J(a) = y₀'(r₀)`. -/
theorem ode_param_hasDerivAt {F : ℝ → E → ℝ → E} {DF : ℝ → E → ℝ → (E × ℝ →L[ℝ] E)}
    {L a b r₀ ρ₀ : ℝ} {y : ℝ → ℝ → E} {y0 : ℝ → E} {y0' : E} {J : ℝ → E}
    (hab : a ≤ b) (hρ₀ : 0 < ρ₀) (hL0 : 0 ≤ L)
    (hDF : ∀ x z r, HasFDerivAt (fun q : E × ℝ => F x q.1 q.2) (DF x z r) (z, r))
    (hDFc : Continuous fun p : ℝ × E × ℝ => DF p.1 p.2.1 p.2.2)
    (hL : ∀ x z r, ‖DF x z r‖ ≤ L)
    (hy : ∀ r ∈ ball r₀ ρ₀, IsODESol F a b r (fun x => y x r))
    (hy0 : ∀ r ∈ ball r₀ ρ₀, y a r = y0 r) (hy0' : HasDerivAt y0 y0' r₀)
    (hJc : ContinuousOn J (Icc a b))
    (hJ : ∀ x ∈ Ico a b, HasDerivWithinAt J (DF x (y x r₀) r₀ (J x, 1)) (Ici x) x)
    (hJ0 : J a = y0') :
    ∀ x ∈ Icc a b, HasDerivAt (fun r => y x r) (J x) r₀ := by
  intro x₁ hx₁
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  set T := b - a with hT
  have hT0 : 0 ≤ T := by linarith
  set Λ := exp (L * T) with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_exp (by positivity)
  have hΛ0 : 0 < Λ := exp_pos _
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  -- the compact graph of the reference solution
  set K := (fun x => ((x, y x r₀) : ℝ × E)) '' Icc a b with hKdef
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk (hy r₀ hr₀).1)
  -- a Lipschitz constant for the data
  obtain ⟨C₀, hC₀⟩ := hy0'.isBigO_sub.bound
  set C₁ := (|C₀| + L * T) * Λ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set ε' := c / (2 * Λ * (C₁ + 1) * (T + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  set ε'' := c / (2 * Λ) with hε''
  have hε''0 : 0 < ε'' := by positivity
  obtain ⟨δ, hδ, hrem⟩ := fderiv_remainder_uniform (F := F) (DF := DF) r₀ hKc hDF hDFc hε'0
  have hlo := (hasDerivAt_iff_isLittleO.mp hy0')
  rw [isLittleO_iff] at hlo
  have hlo' := hlo hε''0
  have hball : ∀ᶠ r in 𝓝 r₀, r ∈ ball r₀ ρ₀ := ball_mem_nhds r₀ hρ₀
  have hsmall : ∀ᶠ r in 𝓝 r₀, |r - r₀| * (C₁ + 1) ≤ δ := by
    have : Tendsto (fun r => |r - r₀| * (C₁ + 1)) (𝓝 r₀) (𝓝 (|r₀ - r₀| * (C₁ + 1))) :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).mul
        continuous_const).tendsto r₀
    simp only [sub_self, abs_zero, zero_mul] at this
    exact this.eventually (eventually_le_nhds hδ)
  filter_upwards [hC₀, hlo', hball, hsmall] with r hr1 hr2 hr3 hr4
  set ρ := r - r₀ with hρ
  have hρC : |ρ| * C₁ ≤ δ := by linarith [abs_nonneg ρ]
  have hρδ : |ρ| ≤ δ := by linarith [mul_nonneg (abs_nonneg ρ) hC₁0]
  -- Lipschitz bound for `y(·, r) − y(·, r₀)`
  have hlip := ode_param_lipschitz hab hL0 hDF hL (hy r hr3) (hy r₀ hr₀)
  have hlipr : ∀ t ∈ Icc a b, ‖y t r - y t r₀‖ ≤ C₁ * |ρ| := by
    intro t ht
    have h := hlip t ht
    rw [hy0 r hr3, hy0 r₀ hr₀] at h
    have hr1' : ‖y0 r - y0 r₀‖ ≤ |C₀| * |ρ| := by
      rw [Real.norm_eq_abs] at hr1
      exact hr1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (abs_nonneg _))
    calc ‖y t r - y t r₀‖ ≤ (‖y0 r - y0 r₀‖ + L * |r - r₀| * T) * Λ := h
      _ ≤ (|C₀| * |ρ| + L * |ρ| * T) * Λ := by gcongr
      _ = C₁ * |ρ| := by rw [hC₁]; ring
  -- the remainder `z`
  set z : ℝ → E := fun t => y t r - y t r₀ - ρ • J t with hz
  have hzc : ContinuousOn z (Icc a b) :=
    ((hy r hr3).1.sub (hy r₀ hr₀).1).sub (hJc.const_smul ρ)
  have hzd : ∀ t ∈ Ico a b, HasDerivWithinAt z
      (F t (y t r) r - F t (y t r₀) r₀ - ρ • DF t (y t r₀) r₀ (J t, 1)) (Ici t) t :=
    fun t ht => (((hy r hr3).2 t ht).sub ((hy r₀ hr₀).2 t ht)).sub ((hJ t ht).const_smul ρ)
  have hzb : ∀ t ∈ Ico a b, ‖F t (y t r) r - F t (y t r₀) r₀ - ρ • DF t (y t r₀) r₀ (J t, 1)‖ ≤
      L * ‖z t‖ + ε' * (C₁ + 1) * |ρ| := by
    intro t ht
    have htI : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hpK : ((t, y t r₀) : ℝ × E) ∈ K := ⟨t, htI, rfl⟩
    set η := y t r - y t r₀ with hη
    have hηb : ‖η‖ ≤ C₁ * |ρ| := hlipr t htI
    have hηδ : ‖η‖ ≤ δ := by linarith [hρC]
    have hR := hrem _ hpK η ρ hηδ hρδ
    simp only at hR
    have e1 : y t r₀ + η = y t r := by rw [hη]; abel
    have e2 : r₀ + ρ = r := by rw [hρ]; ring
    rw [e1, e2] at hR
    have harg : ((η, ρ) : E × ℝ) - ρ • ((J t, 1) : E × ℝ) = (z t, 0) := by
      rw [Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, mul_one, sub_self]
    have hlin : DF t (y t r₀) r₀ (η, ρ) - ρ • DF t (y t r₀) r₀ (J t, 1) =
        DF t (y t r₀) r₀ (z t, 0) := by
      rw [← map_smul, ← map_sub, harg]
    have hsplit : F t (y t r) r - F t (y t r₀) r₀ - ρ • DF t (y t r₀) r₀ (J t, 1) =
        (F t (y t r) r - F t (y t r₀) r₀ - DF t (y t r₀) r₀ (η, ρ)) +
          DF t (y t r₀) r₀ (z t, 0) := by
      rw [← hlin]; abel
    rw [hsplit]
    have hDz : ‖DF t (y t r₀) r₀ (z t, 0)‖ ≤ L * ‖z t‖ := by
      calc ‖DF t (y t r₀) r₀ (z t, 0)‖ ≤ ‖DF t (y t r₀) r₀‖ * ‖((z t, 0) : E × ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * ‖z t‖ := by
            apply mul_le_mul (hL _ _ _) _ (norm_nonneg _) hL0
            rw [Prod.norm_def, norm_zero]
            exact max_le le_rfl (norm_nonneg _)
    have hR' : ε' * (‖η‖ + |ρ|) ≤ ε' * (C₁ + 1) * |ρ| := by
      have h1 : ‖η‖ + |ρ| ≤ (C₁ + 1) * |ρ| := by linarith
      calc ε' * (‖η‖ + |ρ|) ≤ ε' * ((C₁ + 1) * |ρ|) := mul_le_mul_of_nonneg_left h1 hε'0.le
        _ = ε' * (C₁ + 1) * |ρ| := by ring
    calc _ ≤ ‖F t (y t r) r - F t (y t r₀) r₀ - DF t (y t r₀) r₀ (η, ρ)‖ +
          ‖DF t (y t r₀) r₀ (z t, 0)‖ := norm_add_le _ _
      _ ≤ ε' * (‖η‖ + |ρ|) + L * ‖z t‖ := add_le_add hR hDz
      _ ≤ L * ‖z t‖ + ε' * (C₁ + 1) * |ρ| := by linarith
  have hz0 : ‖z a‖ ≤ ε'' * |ρ| := by
    have e : z a = y0 r - y0 r₀ - (r - r₀) • y0' := by
      simp only [hz, hy0 r hr3, hy0 r₀ hr₀, hJ0, hρ]
    rw [e]
    simpa [Real.norm_eq_abs] using hr2
  have hGr := norm_le_gronwallBound_of_norm_deriv_right_le hzc hzd hz0 hzb x₁ hx₁
  have hxa : 0 ≤ x₁ - a := by linarith [hx₁.1]
  have hGb := gronwallBound_le (by positivity : (0 : ℝ) ≤ ε'' * |ρ|) hL0
    (by positivity : (0 : ℝ) ≤ ε' * (C₁ + 1) * |ρ|) hxa
  have hx1T : x₁ - a ≤ T := by rw [hT]; linarith [hx₁.2]
  have hexp : exp (L * (x₁ - a)) ≤ Λ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx1T hL0)
  have hfin : (ε'' * |ρ| + ε' * (C₁ + 1) * |ρ| * (x₁ - a)) * exp (L * (x₁ - a)) ≤ c * |ρ| := by
    have hCn : C₁ + 1 ≠ 0 := by positivity
    have hTn : T + 1 ≠ 0 := by positivity
    have h1 : (ε'' * |ρ| + ε' * (C₁ + 1) * |ρ| * (x₁ - a)) ≤ (ε'' + ε' * (C₁ + 1) * T) * |ρ| := by
      have h := mul_le_mul_of_nonneg_left hx1T (by positivity : (0 : ℝ) ≤ ε' * (C₁ + 1) * |ρ|)
      have e : (ε'' + ε' * (C₁ + 1) * T) * |ρ| = ε'' * |ρ| + ε' * (C₁ + 1) * |ρ| * T := by ring
      linarith
    have e1 : ε'' * Λ = c / 2 := by rw [hε'']; field_simp
    have e2 : ε' * (C₁ + 1) * T * Λ ≤ c / 2 := by
      have e : ε' * (C₁ + 1) * T * Λ = c / 2 * (T / (T + 1)) := by rw [hε']; field_simp
      rw [e]
      have hT1 : T / (T + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact mul_le_of_le_one_right (by positivity) hT1
    have h2 : (ε'' + ε' * (C₁ + 1) * T) * Λ ≤ c := by
      have e : (ε'' + ε' * (C₁ + 1) * T) * Λ = ε'' * Λ + ε' * (C₁ + 1) * T * Λ := by ring
      linarith
    calc (ε'' * |ρ| + ε' * (C₁ + 1) * |ρ| * (x₁ - a)) * exp (L * (x₁ - a))
        ≤ ((ε'' + ε' * (C₁ + 1) * T) * |ρ|) * Λ :=
          mul_le_mul h1 hexp (exp_pos _).le (by positivity)
      _ = ((ε'' + ε' * (C₁ + 1) * T) * Λ) * |ρ| := by ring
      _ ≤ c * |ρ| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have := hGr.trans (hGb.trans hfin)
  simpa [hz, Real.norm_eq_abs] using this

/-- **The variational equation has a solution** on `[a, b]` for every initial value. -/
theorem exists_variational {DF : ℝ → E → ℝ → (E × ℝ →L[ℝ] E)} {L a b r₀ : ℝ} {y₀ : ℝ → E}
    (hab : a ≤ b) (hL0 : 0 ≤ L) (hDFc : Continuous fun p : ℝ × E × ℝ => DF p.1 p.2.1 p.2.2)
    (hL : ∀ x z r, ‖DF x z r‖ ≤ L) (hyc : ContinuousOn y₀ (Icc a b)) (J₀ : E) :
    ∃ J : ℝ → E, J a = J₀ ∧ ∀ x ∈ Icc a b, HasDerivAt J (DF x (y₀ x) r₀ (J x, 1)) x := by
  set cl : ℝ → ℝ := fun t => max a (min t b) with hcl
  have hclc : Continuous cl := by fun_prop
  have hclI : ∀ t, cl t ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hclid : ∀ t ∈ Icc a b, cl t = t := fun t ht => by
    simp only [hcl, min_eq_left ht.2, max_eq_right ht.1]
  have hyc' : Continuous fun t => y₀ (cl t) :=
    hyc.comp_continuous hclc hclI
  have hA : Continuous fun t => DF (cl t) (y₀ (cl t)) r₀ :=
    hDFc.comp (hclc.prodMk (hyc'.prodMk continuous_const))
  set G : ℝ → E → E := fun t v => DF (cl t) (y₀ (cl t)) r₀ (v, 1) with hG
  have hLip : LipField G L L :=
    { cont := fun v => hA.clm_apply continuous_const
      hK := hL0
      hB := hL0
      lip := fun t v w => by
        rw [dist_eq_norm, dist_eq_norm]
        have e : G t v - G t w = DF (cl t) (y₀ (cl t)) r₀ (v - w, 0) := by
          simp only [hG, ← map_sub, Prod.mk_sub_mk, sub_self]
        rw [e]
        calc ‖DF (cl t) (y₀ (cl t)) r₀ (v - w, 0)‖ ≤ ‖DF (cl t) (y₀ (cl t)) r₀‖ *
              ‖((v - w, 0) : E × ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ L * ‖v - w‖ := by
              apply mul_le_mul (hL _ _ _) _ (norm_nonneg _) hL0
              rw [Prod.norm_def, norm_zero]
              exact max_le le_rfl (norm_nonneg _)
      bound := fun t v => by
        calc ‖G t v‖ ≤ ‖DF (cl t) (y₀ (cl t)) r₀‖ * ‖((v, 1) : E × ℝ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ L * (‖v‖ + 1) := by
              apply mul_le_mul (hL _ _ _) _ (norm_nonneg _) hL0
              rw [Prod.norm_def, norm_one]
              exact max_le (by linarith) (by linarith [norm_nonneg v])
          _ = L * ‖v‖ + L := by ring }
  obtain ⟨J, hJa, hJ⟩ := hLip.exists_global a J₀
  refine ⟨J, hJa, fun x hx => ?_⟩
  have := hJ x
  simp only [hG, hclid x hx] at this
  exact this

/-- **Differentiable dependence on a parameter**, with the variational solution constructed. -/
theorem ode_param_deriv {F : ℝ → E → ℝ → E} {DF : ℝ → E → ℝ → (E × ℝ →L[ℝ] E)}
    {L a b r₀ ρ₀ : ℝ} {y : ℝ → ℝ → E} {y0 : ℝ → E} {y0' : E}
    (hab : a ≤ b) (hρ₀ : 0 < ρ₀) (hL0 : 0 ≤ L)
    (hDF : ∀ x z r, HasFDerivAt (fun q : E × ℝ => F x q.1 q.2) (DF x z r) (z, r))
    (hDFc : Continuous fun p : ℝ × E × ℝ => DF p.1 p.2.1 p.2.2)
    (hL : ∀ x z r, ‖DF x z r‖ ≤ L)
    (hy : ∀ r ∈ ball r₀ ρ₀, IsODESol F a b r (fun x => y x r))
    (hy0 : ∀ r ∈ ball r₀ ρ₀, y a r = y0 r) (hy0' : HasDerivAt y0 y0' r₀) :
    ∃ J : ℝ → E, J a = y0' ∧ (∀ x ∈ Icc a b, HasDerivAt J (DF x (y x r₀) r₀ (J x, 1)) x) ∧
      ∀ x ∈ Icc a b, HasDerivAt (fun r => y x r) (J x) r₀ := by
  obtain ⟨J, hJa, hJ⟩ := exists_variational (r₀ := r₀) hab hL0 hDFc hL
    (hy r₀ (mem_ball_self hρ₀)).1 y0'
  refine ⟨J, hJa, hJ, ode_param_hasDerivAt hab hρ₀ hL0 hDF hDFc hL hy hy0 hy0'
    (fun x hx => (hJ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hJ x (Ico_subset_Icc_self hx)).hasDerivWithinAt) hJa⟩

/-! ### Dependence on the initial value, for a field that is `C¹` near the solutions

Here the parameter enters only through the initial value (a parameter in the field can be
added to the state as a constant component), and the derivative of the field is only assumed
bounded on a convex set that contains the solutions. -/

/-- **Differentiable dependence on the initial value.** If `G` is `C¹` with derivative `DG`,
`‖DG‖ ≤ L` on a convex set `S` that contains the solutions `y(·, r)` of `y' = G(x, y)` on
`[a, b]`, and `y(a, r) = y₀(r)` with `y₀` differentiable at `r₀`, then `r ↦ y(x, r)` is
differentiable at `r₀` with derivative the solution `J` of `J' = DG(x, y(x, r₀))J`,
`J(a) = y₀'(r₀)`. -/
theorem ode_initial_hasDerivAt {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {S : Set E}
    {L a b r₀ ρ₀ : ℝ} {y : ℝ → ℝ → E} {y0 : ℝ → E} {y0' : E} {J : ℝ → E}
    (hab : a ≤ b) (hρ₀ : 0 < ρ₀) (hL0 : 0 ≤ L) (hS : Convex ℝ S)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z)
    (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    (hL : ∀ x ∈ Icc a b, ∀ z ∈ S, ‖DG x z‖ ≤ L)
    (hy : ∀ r ∈ ball r₀ ρ₀, ContinuousOn (fun x => y x r) (Icc a b) ∧
      ∀ x ∈ Ico a b, HasDerivWithinAt (fun x => y x r) (G x (y x r)) (Ici x) x)
    (hyS : ∀ r ∈ ball r₀ ρ₀, ∀ x ∈ Icc a b, y x r ∈ S)
    (hy0 : ∀ r ∈ ball r₀ ρ₀, y a r = y0 r) (hy0' : HasDerivAt y0 y0' r₀)
    (hJc : ContinuousOn J (Icc a b))
    (hJ : ∀ x ∈ Ico a b, HasDerivWithinAt J (DG x (y x r₀) (J x)) (Ici x) x)
    (hJ0 : J a = y0') :
    ∀ x ∈ Icc a b, HasDerivAt (fun r => y x r) (J x) r₀ := by
  intro x₁ hx₁
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  set T := b - a with hT
  have hT0 : 0 ≤ T := by linarith
  set Λ := exp (L * T) with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_exp (by positivity)
  have hΛ0 : 0 < Λ := exp_pos _
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  -- the Lipschitz bound on `S`
  have hGlip : ∀ x ∈ Icc a b, ∀ z ∈ S, ∀ w ∈ S, ‖G x z - G x w‖ ≤ L * ‖z - w‖ :=
    fun x hx z hz w hw => hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun q _ => (hDG x q).hasFDerivWithinAt) (fun q hq => hL x hx q hq) hw hz
  -- the compact graph of the reference solution
  set K := (fun x => ((x, y x r₀) : ℝ × E)) '' Icc a b with hKdef
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk (hy r₀ hr₀).1)
  obtain ⟨C₀, hC₀⟩ := hy0'.isBigO_sub.bound
  set C₁ := |C₀| * Λ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set ε' := c / (2 * Λ * (C₁ + 1) * (T + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  set ε'' := c / (2 * Λ) with hε''
  have hε''0 : 0 < ε'' := by positivity
  obtain ⟨δ, hδ, hrem⟩ := fderiv_remainder_uniform (F := fun x z (_ : ℝ) => G x z)
    (DF := fun x z _ => (DG x z).comp (ContinuousLinearMap.fst ℝ E ℝ)) r₀ hKc
    (fun x z _ => (hDG x z).comp (z, _) hasFDerivAt_fst)
    ((hDGc.comp (continuous_fst.prodMk continuous_snd.fst)).clm_comp continuous_const) hε'0
  have hlo := (hasDerivAt_iff_isLittleO.mp hy0')
  rw [isLittleO_iff] at hlo
  have hlo' := hlo hε''0
  have hball : ∀ᶠ r in 𝓝 r₀, r ∈ ball r₀ ρ₀ := ball_mem_nhds r₀ hρ₀
  have hsmall : ∀ᶠ r in 𝓝 r₀, |r - r₀| * (C₁ + 1) ≤ δ := by
    have : Tendsto (fun r => |r - r₀| * (C₁ + 1)) (𝓝 r₀) (𝓝 (|r₀ - r₀| * (C₁ + 1))) :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).mul
        continuous_const).tendsto r₀
    simp only [sub_self, abs_zero, zero_mul] at this
    exact this.eventually (eventually_le_nhds hδ)
  filter_upwards [hC₀, hlo', hball, hsmall] with r hr1 hr2 hr3 hr4
  set ρ := r - r₀ with hρ
  have hρC : |ρ| * C₁ ≤ δ := by linarith [abs_nonneg ρ]
  -- Lipschitz bound for `y(·, r) − y(·, r₀)`
  have hlipr : ∀ t ∈ Icc a b, ‖y t r - y t r₀‖ ≤ C₁ * |ρ| := by
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun x => y x r - y x r₀)
      (f' := fun x => G x (y x r) - G x (y x r₀)) (δ := ‖y a r - y a r₀‖) (K := L) (ε := 0)
      ((hy r hr3).1.sub (hy r₀ hr₀).1) (fun x hx => ((hy r hr3).2 x hx).sub ((hy r₀ hr₀).2 x hx))
      le_rfl (fun x hx => by
        have hxI := Ico_subset_Icc_self hx
        simpa using hGlip x hxI _ (hyS r hr3 x hxI) _ (hyS r₀ hr₀ x hxI))
    intro t ht
    have h := (hG t ht).trans (gronwallBound_le (norm_nonneg _) hL0 le_rfl (by linarith [ht.1]))
    rw [hy0 r hr3, hy0 r₀ hr₀] at h
    have hr1' : ‖y0 r - y0 r₀‖ ≤ |C₀| * |ρ| := by
      rw [Real.norm_eq_abs] at hr1
      exact hr1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (abs_nonneg _))
    have hexp : exp (L * (t - a)) ≤ Λ :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by rw [hT]; linarith [ht.2]) hL0)
    calc ‖y t r - y t r₀‖ ≤ (‖y0 r - y0 r₀‖ + 0 * (t - a)) * exp (L * (t - a)) := h
      _ ≤ (|C₀| * |ρ|) * Λ := by
          rw [zero_mul, add_zero]
          exact mul_le_mul hr1' hexp (exp_pos _).le (by positivity)
      _ = C₁ * |ρ| := by rw [hC₁]; ring
  -- the remainder `z`
  set z : ℝ → E := fun t => y t r - y t r₀ - ρ • J t with hz
  have hzc : ContinuousOn z (Icc a b) :=
    ((hy r hr3).1.sub (hy r₀ hr₀).1).sub (hJc.const_smul ρ)
  have hzd : ∀ t ∈ Ico a b, HasDerivWithinAt z
      (G t (y t r) - G t (y t r₀) - ρ • DG t (y t r₀) (J t)) (Ici t) t :=
    fun t ht => (((hy r hr3).2 t ht).sub ((hy r₀ hr₀).2 t ht)).sub ((hJ t ht).const_smul ρ)
  have hzb : ∀ t ∈ Ico a b, ‖G t (y t r) - G t (y t r₀) - ρ • DG t (y t r₀) (J t)‖ ≤
      L * ‖z t‖ + ε' * (C₁ + 1) * |ρ| := by
    intro t ht
    have htI : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hpK : ((t, y t r₀) : ℝ × E) ∈ K := ⟨t, htI, rfl⟩
    set η := y t r - y t r₀ with hη
    have hηb : ‖η‖ ≤ C₁ * |ρ| := hlipr t htI
    have hηδ : ‖η‖ ≤ δ := by linarith [hρC]
    have hR := hrem _ hpK η 0 hηδ (by simpa using hδ.le)
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.coe_fst', abs_zero, add_zero] at hR
    have e1 : y t r₀ + η = y t r := by rw [hη]; abel
    rw [e1] at hR
    have hlin : DG t (y t r₀) η - ρ • DG t (y t r₀) (J t) = DG t (y t r₀) (z t) := by
      rw [← map_smul, ← map_sub]
    have hsplit : G t (y t r) - G t (y t r₀) - ρ • DG t (y t r₀) (J t) =
        (G t (y t r) - G t (y t r₀) - DG t (y t r₀) η) + DG t (y t r₀) (z t) := by
      rw [← hlin]; abel
    rw [hsplit]
    have hDz : ‖DG t (y t r₀) (z t)‖ ≤ L * ‖z t‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hL t htI _ (hyS r₀ hr₀ t htI)) (norm_nonneg _))
    have hR' : ε' * ‖η‖ ≤ ε' * (C₁ + 1) * |ρ| := by
      have h1 : ‖η‖ ≤ (C₁ + 1) * |ρ| := by linarith [abs_nonneg ρ]
      calc ε' * ‖η‖ ≤ ε' * ((C₁ + 1) * |ρ|) := mul_le_mul_of_nonneg_left h1 hε'0.le
        _ = ε' * (C₁ + 1) * |ρ| := by ring
    calc _ ≤ ‖G t (y t r) - G t (y t r₀) - DG t (y t r₀) η‖ + ‖DG t (y t r₀) (z t)‖ :=
          norm_add_le _ _
      _ ≤ ε' * ‖η‖ + L * ‖z t‖ := add_le_add hR hDz
      _ ≤ L * ‖z t‖ + ε' * (C₁ + 1) * |ρ| := by linarith
  have hz0 : ‖z a‖ ≤ ε'' * |ρ| := by
    have e : z a = y0 r - y0 r₀ - (r - r₀) • y0' := by
      simp only [hz, hy0 r hr3, hy0 r₀ hr₀, hJ0, hρ]
    rw [e]
    simpa [Real.norm_eq_abs] using hr2
  have hGr := norm_le_gronwallBound_of_norm_deriv_right_le hzc hzd hz0 hzb x₁ hx₁
  have hxa : 0 ≤ x₁ - a := by linarith [hx₁.1]
  have hGb := gronwallBound_le (by positivity : (0 : ℝ) ≤ ε'' * |ρ|) hL0
    (by positivity : (0 : ℝ) ≤ ε' * (C₁ + 1) * |ρ|) hxa
  have hx1T : x₁ - a ≤ T := by rw [hT]; linarith [hx₁.2]
  have hexp : exp (L * (x₁ - a)) ≤ Λ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx1T hL0)
  have hfin : (ε'' * |ρ| + ε' * (C₁ + 1) * |ρ| * (x₁ - a)) * exp (L * (x₁ - a)) ≤ c * |ρ| := by
    have hCn : C₁ + 1 ≠ 0 := by positivity
    have hTn : T + 1 ≠ 0 := by positivity
    have h1 : (ε'' * |ρ| + ε' * (C₁ + 1) * |ρ| * (x₁ - a)) ≤ (ε'' + ε' * (C₁ + 1) * T) * |ρ| := by
      have h := mul_le_mul_of_nonneg_left hx1T (by positivity : (0 : ℝ) ≤ ε' * (C₁ + 1) * |ρ|)
      have e : (ε'' + ε' * (C₁ + 1) * T) * |ρ| = ε'' * |ρ| + ε' * (C₁ + 1) * |ρ| * T := by ring
      linarith
    have e1 : ε'' * Λ = c / 2 := by rw [hε'']; field_simp
    have e2 : ε' * (C₁ + 1) * T * Λ ≤ c / 2 := by
      have e : ε' * (C₁ + 1) * T * Λ = c / 2 * (T / (T + 1)) := by rw [hε']; field_simp
      rw [e]
      have hT1 : T / (T + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact mul_le_of_le_one_right (by positivity) hT1
    have h2 : (ε'' + ε' * (C₁ + 1) * T) * Λ ≤ c := by
      have e : (ε'' + ε' * (C₁ + 1) * T) * Λ = ε'' * Λ + ε' * (C₁ + 1) * T * Λ := by ring
      linarith
    calc (ε'' * |ρ| + ε' * (C₁ + 1) * |ρ| * (x₁ - a)) * exp (L * (x₁ - a))
        ≤ ((ε'' + ε' * (C₁ + 1) * T) * |ρ|) * Λ :=
          mul_le_mul h1 hexp (exp_pos _).le (by positivity)
      _ = ((ε'' + ε' * (C₁ + 1) * T) * Λ) * |ρ| := by ring
      _ ≤ c * |ρ| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have := hGr.trans (hGb.trans hfin)
  simpa [hz, Real.norm_eq_abs] using this

theorem ode_initial_uniform {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {S : Set E}
    {L a b r₀ ρ₀ : ℝ} {y : ℝ → ℝ → E} {y0 : ℝ → E} {y0' : E} {J : ℝ → E}
    (hab : a ≤ b) (hρ₀ : 0 < ρ₀) (hL0 : 0 ≤ L) (hS : Convex ℝ S)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z)
    (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    (hL : ∀ x ∈ Icc a b, ∀ z ∈ S, ‖DG x z‖ ≤ L)
    (hy : ∀ r ∈ ball r₀ ρ₀, ContinuousOn (fun x => y x r) (Icc a b) ∧
      ∀ x ∈ Ico a b, HasDerivWithinAt (fun x => y x r) (G x (y x r)) (Ici x) x)
    (hyS : ∀ r ∈ ball r₀ ρ₀, ∀ x ∈ Icc a b, y x r ∈ S)
    (hy0 : ∀ r ∈ ball r₀ ρ₀, y a r = y0 r) (hy0' : HasDerivAt y0 y0' r₀)
    (hJc : ContinuousOn J (Icc a b))
    (hJ : ∀ x ∈ Ico a b, HasDerivWithinAt J (DG x (y x r₀) (J x)) (Ici x) x)
    (hJ0 : J a = y0') :
    ∀ c > 0, ∀ᶠ r in 𝓝 r₀, ∀ x ∈ Icc a b, ‖y x r - y x r₀ - (r - r₀) • J x‖ ≤ c * |r - r₀| := by
  intro c hc
  set T := b - a with hT
  have hT0 : 0 ≤ T := by linarith
  set Λ := exp (L * T) with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_exp (by positivity)
  have hΛ0 : 0 < Λ := exp_pos _
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  -- the Lipschitz bound on `S`
  have hGlip : ∀ x ∈ Icc a b, ∀ z ∈ S, ∀ w ∈ S, ‖G x z - G x w‖ ≤ L * ‖z - w‖ :=
    fun x hx z hz w hw => hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun q _ => (hDG x q).hasFDerivWithinAt) (fun q hq => hL x hx q hq) hw hz
  -- the compact graph of the reference solution
  set K := (fun x => ((x, y x r₀) : ℝ × E)) '' Icc a b with hKdef
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk (hy r₀ hr₀).1)
  obtain ⟨C₀, hC₀⟩ := hy0'.isBigO_sub.bound
  set C₁ := |C₀| * Λ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set ε' := c / (2 * Λ * (C₁ + 1) * (T + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  set ε'' := c / (2 * Λ) with hε''
  have hε''0 : 0 < ε'' := by positivity
  obtain ⟨δ, hδ, hrem⟩ := fderiv_remainder_uniform (F := fun x z (_ : ℝ) => G x z)
    (DF := fun x z _ => (DG x z).comp (ContinuousLinearMap.fst ℝ E ℝ)) r₀ hKc
    (fun x z _ => (hDG x z).comp (z, _) hasFDerivAt_fst)
    ((hDGc.comp (continuous_fst.prodMk continuous_snd.fst)).clm_comp continuous_const) hε'0
  have hlo := (hasDerivAt_iff_isLittleO.mp hy0')
  rw [isLittleO_iff] at hlo
  have hlo' := hlo hε''0
  have hball : ∀ᶠ r in 𝓝 r₀, r ∈ ball r₀ ρ₀ := ball_mem_nhds r₀ hρ₀
  have hsmall : ∀ᶠ r in 𝓝 r₀, |r - r₀| * (C₁ + 1) ≤ δ := by
    have : Tendsto (fun r => |r - r₀| * (C₁ + 1)) (𝓝 r₀) (𝓝 (|r₀ - r₀| * (C₁ + 1))) :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).mul
        continuous_const).tendsto r₀
    simp only [sub_self, abs_zero, zero_mul] at this
    exact this.eventually (eventually_le_nhds hδ)
  filter_upwards [hC₀, hlo', hball, hsmall] with r hr1 hr2 hr3 hr4
  intro x₁ hx₁
  set ρ := r - r₀ with hρ
  have hρC : |ρ| * C₁ ≤ δ := by linarith [abs_nonneg ρ]
  -- Lipschitz bound for `y(·, r) − y(·, r₀)`
  have hlipr : ∀ t ∈ Icc a b, ‖y t r - y t r₀‖ ≤ C₁ * |ρ| := by
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun x => y x r - y x r₀)
      (f' := fun x => G x (y x r) - G x (y x r₀)) (δ := ‖y a r - y a r₀‖) (K := L) (ε := 0)
      ((hy r hr3).1.sub (hy r₀ hr₀).1) (fun x hx => ((hy r hr3).2 x hx).sub ((hy r₀ hr₀).2 x hx))
      le_rfl (fun x hx => by
        have hxI := Ico_subset_Icc_self hx
        simpa using hGlip x hxI _ (hyS r hr3 x hxI) _ (hyS r₀ hr₀ x hxI))
    intro t ht
    have h := (hG t ht).trans (gronwallBound_le (norm_nonneg _) hL0 le_rfl (by linarith [ht.1]))
    rw [hy0 r hr3, hy0 r₀ hr₀] at h
    have hr1' : ‖y0 r - y0 r₀‖ ≤ |C₀| * |ρ| := by
      rw [Real.norm_eq_abs] at hr1
      exact hr1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (abs_nonneg _))
    have hexp : exp (L * (t - a)) ≤ Λ :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by rw [hT]; linarith [ht.2]) hL0)
    calc ‖y t r - y t r₀‖ ≤ (‖y0 r - y0 r₀‖ + 0 * (t - a)) * exp (L * (t - a)) := h
      _ ≤ (|C₀| * |ρ|) * Λ := by
          rw [zero_mul, add_zero]
          exact mul_le_mul hr1' hexp (exp_pos _).le (by positivity)
      _ = C₁ * |ρ| := by rw [hC₁]; ring
  -- the remainder `z`
  set z : ℝ → E := fun t => y t r - y t r₀ - ρ • J t with hz
  have hzc : ContinuousOn z (Icc a b) :=
    ((hy r hr3).1.sub (hy r₀ hr₀).1).sub (hJc.const_smul ρ)
  have hzd : ∀ t ∈ Ico a b, HasDerivWithinAt z
      (G t (y t r) - G t (y t r₀) - ρ • DG t (y t r₀) (J t)) (Ici t) t :=
    fun t ht => (((hy r hr3).2 t ht).sub ((hy r₀ hr₀).2 t ht)).sub ((hJ t ht).const_smul ρ)
  have hzb : ∀ t ∈ Ico a b, ‖G t (y t r) - G t (y t r₀) - ρ • DG t (y t r₀) (J t)‖ ≤
      L * ‖z t‖ + ε' * (C₁ + 1) * |ρ| := by
    intro t ht
    have htI : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hpK : ((t, y t r₀) : ℝ × E) ∈ K := ⟨t, htI, rfl⟩
    set η := y t r - y t r₀ with hη
    have hηb : ‖η‖ ≤ C₁ * |ρ| := hlipr t htI
    have hηδ : ‖η‖ ≤ δ := by linarith [hρC]
    have hR := hrem _ hpK η 0 hηδ (by simpa using hδ.le)
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.coe_fst', abs_zero, add_zero] at hR
    have e1 : y t r₀ + η = y t r := by rw [hη]; abel
    rw [e1] at hR
    have hlin : DG t (y t r₀) η - ρ • DG t (y t r₀) (J t) = DG t (y t r₀) (z t) := by
      rw [← map_smul, ← map_sub]
    have hsplit : G t (y t r) - G t (y t r₀) - ρ • DG t (y t r₀) (J t) =
        (G t (y t r) - G t (y t r₀) - DG t (y t r₀) η) + DG t (y t r₀) (z t) := by
      rw [← hlin]; abel
    rw [hsplit]
    have hDz : ‖DG t (y t r₀) (z t)‖ ≤ L * ‖z t‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hL t htI _ (hyS r₀ hr₀ t htI)) (norm_nonneg _))
    have hR' : ε' * ‖η‖ ≤ ε' * (C₁ + 1) * |ρ| := by
      have h1 : ‖η‖ ≤ (C₁ + 1) * |ρ| := by linarith [abs_nonneg ρ]
      calc ε' * ‖η‖ ≤ ε' * ((C₁ + 1) * |ρ|) := mul_le_mul_of_nonneg_left h1 hε'0.le
        _ = ε' * (C₁ + 1) * |ρ| := by ring
    calc _ ≤ ‖G t (y t r) - G t (y t r₀) - DG t (y t r₀) η‖ + ‖DG t (y t r₀) (z t)‖ :=
          norm_add_le _ _
      _ ≤ ε' * ‖η‖ + L * ‖z t‖ := add_le_add hR hDz
      _ ≤ L * ‖z t‖ + ε' * (C₁ + 1) * |ρ| := by linarith
  have hz0 : ‖z a‖ ≤ ε'' * |ρ| := by
    have e : z a = y0 r - y0 r₀ - (r - r₀) • y0' := by
      simp only [hz, hy0 r hr3, hy0 r₀ hr₀, hJ0, hρ]
    rw [e]
    simpa [Real.norm_eq_abs] using hr2
  have hGr := norm_le_gronwallBound_of_norm_deriv_right_le hzc hzd hz0 hzb x₁ hx₁
  have hxa : 0 ≤ x₁ - a := by linarith [hx₁.1]
  have hGb := gronwallBound_le (by positivity : (0 : ℝ) ≤ ε'' * |ρ|) hL0
    (by positivity : (0 : ℝ) ≤ ε' * (C₁ + 1) * |ρ|) hxa
  have hx1T : x₁ - a ≤ T := by rw [hT]; linarith [hx₁.2]
  have hexp : exp (L * (x₁ - a)) ≤ Λ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx1T hL0)
  have hfin : (ε'' * |ρ| + ε' * (C₁ + 1) * |ρ| * (x₁ - a)) * exp (L * (x₁ - a)) ≤ c * |ρ| := by
    have hCn : C₁ + 1 ≠ 0 := by positivity
    have hTn : T + 1 ≠ 0 := by positivity
    have h1 : (ε'' * |ρ| + ε' * (C₁ + 1) * |ρ| * (x₁ - a)) ≤ (ε'' + ε' * (C₁ + 1) * T) * |ρ| := by
      have h := mul_le_mul_of_nonneg_left hx1T (by positivity : (0 : ℝ) ≤ ε' * (C₁ + 1) * |ρ|)
      have e : (ε'' + ε' * (C₁ + 1) * T) * |ρ| = ε'' * |ρ| + ε' * (C₁ + 1) * |ρ| * T := by ring
      linarith
    have e1 : ε'' * Λ = c / 2 := by rw [hε'']; field_simp
    have e2 : ε' * (C₁ + 1) * T * Λ ≤ c / 2 := by
      have e : ε' * (C₁ + 1) * T * Λ = c / 2 * (T / (T + 1)) := by rw [hε']; field_simp
      rw [e]
      have hT1 : T / (T + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact mul_le_of_le_one_right (by positivity) hT1
    have h2 : (ε'' + ε' * (C₁ + 1) * T) * Λ ≤ c := by
      have e : (ε'' + ε' * (C₁ + 1) * T) * Λ = ε'' * Λ + ε' * (C₁ + 1) * T * Λ := by ring
      linarith
    calc (ε'' * |ρ| + ε' * (C₁ + 1) * |ρ| * (x₁ - a)) * exp (L * (x₁ - a))
        ≤ ((ε'' + ε' * (C₁ + 1) * T) * |ρ|) * Λ :=
          mul_le_mul h1 hexp (exp_pos _).le (by positivity)
      _ = ((ε'' + ε' * (C₁ + 1) * T) * Λ) * |ρ| := by ring
      _ ≤ c * |ρ| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have := hGr.trans (hGb.trans hfin)
  simpa [hz] using this


/-- The linear equation `J' = A(x)J` with `A` continuous on `[a, b]` has a solution on `[a, b]`
for every initial value. -/
theorem exists_linear_sol {A : ℝ → (E →L[ℝ] E)} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (J₀ : E) :
    ∃ J : ℝ → E, J a = J₀ ∧ ∀ x ∈ Icc a b, HasDerivAt J (A x (J x)) x := by
  set cl : ℝ → ℝ := fun t => max a (min t b) with hcl
  have hclc : Continuous cl := by fun_prop
  have hclI : ∀ t, cl t ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hclid : ∀ t ∈ Icc a b, cl t = t := fun t ht => by
    simp only [hcl, min_eq_left ht.2, max_eq_right ht.1]
  have hA' : Continuous fun t => A (cl t) := hA.comp_continuous hclc hclI
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL a (left_mem_Icc.mpr hab))
  set G : ℝ → E → E := fun t v => A (cl t) v with hG
  have hLip : LipField G L 0 :=
    { cont := fun v => hA'.clm_apply continuous_const
      hK := hL0
      hB := le_rfl
      lip := fun t v w => by
        rw [dist_eq_norm, dist_eq_norm, hG]
        simp only
        rw [← map_sub]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hL _ (hclI t)) (norm_nonneg _))
      bound := fun t v => by
        rw [hG, add_zero]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hL _ (hclI t)) (norm_nonneg _)) }
  obtain ⟨J, hJa, hJ⟩ := hLip.exists_global a J₀
  refine ⟨J, hJa, fun x hx => ?_⟩
  have := hJ x
  simp only [hG, hclid x hx] at this
  exact this

/-- **Differentiable dependence on the initial value**, with the derivative constructed: for a
`C¹` field and solutions staying in a compact convex set `S`. -/
theorem ode_initial_deriv {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {S : Set E}
    {a b r₀ ρ₀ : ℝ} {y : ℝ → ℝ → E} {y0 : ℝ → E} {y0' : E}
    (hab : a ≤ b) (hρ₀ : 0 < ρ₀) (hS : Convex ℝ S) (hSc : IsCompact S)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z)
    (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    (hy : ∀ r ∈ ball r₀ ρ₀, ContinuousOn (fun x => y x r) (Icc a b) ∧
      ∀ x ∈ Ico a b, HasDerivWithinAt (fun x => y x r) (G x (y x r)) (Ici x) x)
    (hyS : ∀ r ∈ ball r₀ ρ₀, ∀ x ∈ Icc a b, y x r ∈ S)
    (hy0 : ∀ r ∈ ball r₀ ρ₀, y a r = y0 r) (hy0' : HasDerivAt y0 y0' r₀) :
    ∃ J : ℝ → E, J a = y0' ∧ (∀ x ∈ Icc a b, HasDerivAt J (DG x (y x r₀) (J x)) x) ∧
      ∀ x ∈ Icc a b, HasDerivAt (fun r => y x r) (J x) r₀ := by
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod hSc).exists_bound_of_continuousOn
    (f := fun p : ℝ × E => DG p.1 p.2) hDGc.continuousOn
  have hL0 : 0 ≤ L := by
    obtain ⟨z, hz⟩ : S.Nonempty := ⟨_, hyS r₀ hr₀ a (left_mem_Icc.mpr hab)⟩
    exact (norm_nonneg _).trans (hL (a, z) ⟨left_mem_Icc.mpr hab, hz⟩)
  have hAc : ContinuousOn (fun x => DG x (y x r₀)) (Icc a b) :=
    hDGc.comp_continuousOn (continuousOn_id.prodMk (hy r₀ hr₀).1)
  obtain ⟨J, hJa, hJ⟩ := exists_linear_sol hab hAc y0'
  refine ⟨J, hJa, hJ, ode_initial_hasDerivAt hab hρ₀ hL0 hS hDG hDGc
    (fun x hx z hz => hL (x, z) ⟨hx, hz⟩) hy hyS hy0 hy0'
    (fun x hx => (hJ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hJ x (Ico_subset_Icc_self hx)).hasDerivWithinAt) hJa⟩

/-- **Differentiable dependence on the terminal value** (the same statement for an equation
integrated backward from `x = b`). -/
theorem ode_initial_deriv_back {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {S : Set E}
    {a b r₀ ρ₀ : ℝ} {y : ℝ → ℝ → E} {y0 : ℝ → E} {y0' : E}
    (hab : a ≤ b) (hρ₀ : 0 < ρ₀) (hS : Convex ℝ S) (hSc : IsCompact S)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z)
    (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    (hy : ∀ r ∈ ball r₀ ρ₀, ∀ x ∈ Icc a b, HasDerivAt (fun x => y x r) (G x (y x r)) x)
    (hyS : ∀ r ∈ ball r₀ ρ₀, ∀ x ∈ Icc a b, y x r ∈ S)
    (hy0 : ∀ r ∈ ball r₀ ρ₀, y b r = y0 r) (hy0' : HasDerivAt y0 y0' r₀) :
    ∃ J : ℝ → E, J b = y0' ∧ (∀ x ∈ Icc a b, HasDerivAt J (DG x (y x r₀) (J x)) x) ∧
      ∀ x ∈ Icc a b, HasDerivAt (fun r => y x r) (J x) r₀ := by
  have hneg : ∀ x, x ∈ Icc (-b) (-a) → -x ∈ Icc a b := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hyr : ∀ r ∈ ball r₀ ρ₀, ∀ x ∈ Icc (-b) (-a),
      HasDerivAt (fun x => y (-x) r) (-G (-x) (y (-x) r)) x := by
    intro r hr x hx
    have h := (hy r hr (-x) (hneg x hx)).scomp x (hasDerivAt_neg x)
    simpa [Function.comp_def] using h
  obtain ⟨J, hJ0, hJ, hJd⟩ := ode_initial_deriv (G := fun x z => -G (-x) z)
    (DG := fun x z => -DG (-x) z) (y := fun x r => y (-x) r) (y0 := y0) (S := S)
    (by linarith : -b ≤ -a) hρ₀ hS hSc (fun x z => (hDG (-x) z).neg)
    ((hDGc.comp (continuous_fst.neg.prodMk continuous_snd)).neg)
    (fun r hr => ⟨fun x hx => (hyr r hr x hx).continuousAt.continuousWithinAt,
      fun x hx => (hyr r hr x (Ico_subset_Icc_self hx)).hasDerivWithinAt⟩)
    (fun r hr x hx => hyS r hr (-x) (hneg x hx))
    (fun r hr => by simpa using hy0 r hr) hy0'
  refine ⟨fun x => J (-x), by simpa using hJ0, fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : -x ∈ Icc (-b) (-a) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := (hJ (-x) hx').scomp x (hasDerivAt_neg x)
    simpa [Function.comp_def] using h
  · have hx' : -x ∈ Icc (-b) (-a) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa using hJd (-x) hx'

/-! ### Fréchet dependence on a vector of initial data -/

section Frechet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Differentiable dependence on the initial value, for a vector parameter, uniformly in
`x`.** -/
theorem ode_initial_fderiv_uniform {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {S : Set E}
    {L a b ρ₀ : ℝ} {r₀ : V} {y : ℝ → V → E} {y0 : V → E} {y0' : V →L[ℝ] E}
    {J : ℝ → (V →L[ℝ] E)}
    (hab : a ≤ b) (hρ₀ : 0 < ρ₀) (hL0 : 0 ≤ L) (hS : Convex ℝ S)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z)
    (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    (hL : ∀ x ∈ Icc a b, ∀ z ∈ S, ‖DG x z‖ ≤ L)
    (hy : ∀ r ∈ ball r₀ ρ₀, ContinuousOn (fun x => y x r) (Icc a b) ∧
      ∀ x ∈ Ico a b, HasDerivWithinAt (fun x => y x r) (G x (y x r)) (Ici x) x)
    (hyS : ∀ r ∈ ball r₀ ρ₀, ∀ x ∈ Icc a b, y x r ∈ S)
    (hy0 : ∀ r ∈ ball r₀ ρ₀, y a r = y0 r) (hy0' : HasFDerivAt y0 y0' r₀)
    (hJc : ContinuousOn J (Icc a b))
    (hJ : ∀ x ∈ Ico a b, HasDerivWithinAt J ((DG x (y x r₀)).comp (J x)) (Ici x) x)
    (hJ0 : J a = y0') :
    ∀ c > 0, ∀ᶠ r in 𝓝 r₀, ∀ x ∈ Icc a b, ‖y x r - y x r₀ - J x (r - r₀)‖ ≤ c * ‖r - r₀‖ := by
  intro c hc
  set T := b - a with hT
  have hT0 : 0 ≤ T := by linarith
  set Λ := exp (L * T) with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_exp (by positivity)
  have hΛ0 : 0 < Λ := exp_pos _
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  have hGlip : ∀ x ∈ Icc a b, ∀ z ∈ S, ∀ w ∈ S, ‖G x z - G x w‖ ≤ L * ‖z - w‖ :=
    fun x hx z hz w hw => hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun q _ => (hDG x q).hasFDerivWithinAt) (fun q hq => hL x hx q hq) hw hz
  set K := (fun x => ((x, y x r₀) : ℝ × E)) '' Icc a b with hKdef
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk (hy r₀ hr₀).1)
  obtain ⟨C₀, hC₀⟩ := hy0'.isBigO_sub.bound
  set C₁ := |C₀| * Λ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set ε' := c / (2 * Λ * (C₁ + 1) * (T + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  set ε'' := c / (2 * Λ) with hε''
  have hε''0 : 0 < ε'' := by positivity
  obtain ⟨δ, hδ, hrem⟩ := fderiv_remainder_uniform (F := fun x z (_ : ℝ) => G x z)
    (DF := fun x z _ => (DG x z).comp (ContinuousLinearMap.fst ℝ E ℝ)) (0 : ℝ) hKc
    (fun x z _ => (hDG x z).comp (z, _) hasFDerivAt_fst)
    ((hDGc.comp (continuous_fst.prodMk continuous_snd.fst)).clm_comp continuous_const) hε'0
  have hlo := (hasFDerivAt_iff_isLittleO.mp hy0')
  rw [isLittleO_iff] at hlo
  have hlo' := hlo hε''0
  have hball : ∀ᶠ r in 𝓝 r₀, r ∈ ball r₀ ρ₀ := ball_mem_nhds r₀ hρ₀
  have hsmall : ∀ᶠ r in 𝓝 r₀, ‖r - r₀‖ * (C₁ + 1) ≤ δ := by
    have : Tendsto (fun r => ‖r - r₀‖ * (C₁ + 1)) (𝓝 r₀) (𝓝 (‖r₀ - r₀‖ * (C₁ + 1))) :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).mul
        continuous_const).tendsto r₀
    simp only [sub_self, norm_zero, zero_mul] at this
    exact this.eventually (eventually_le_nhds hδ)
  filter_upwards [hC₀, hlo', hball, hsmall] with r hr1 hr2 hr3 hr4
  intro x₁ hx₁
  set ρ := r - r₀ with hρ
  have hρC : ‖ρ‖ * C₁ ≤ δ := by linarith [norm_nonneg ρ]
  have hlipr : ∀ t ∈ Icc a b, ‖y t r - y t r₀‖ ≤ C₁ * ‖ρ‖ := by
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun x => y x r - y x r₀)
      (f' := fun x => G x (y x r) - G x (y x r₀)) (δ := ‖y a r - y a r₀‖) (K := L) (ε := 0)
      ((hy r hr3).1.sub (hy r₀ hr₀).1) (fun x hx => ((hy r hr3).2 x hx).sub ((hy r₀ hr₀).2 x hx))
      le_rfl (fun x hx => by
        have hxI := Ico_subset_Icc_self hx
        simpa using hGlip x hxI _ (hyS r hr3 x hxI) _ (hyS r₀ hr₀ x hxI))
    intro t ht
    have h := (hG t ht).trans (gronwallBound_le (norm_nonneg _) hL0 le_rfl (by linarith [ht.1]))
    rw [hy0 r hr3, hy0 r₀ hr₀] at h
    have hr1' : ‖y0 r - y0 r₀‖ ≤ |C₀| * ‖ρ‖ :=
      hr1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (norm_nonneg _))
    have hexp : exp (L * (t - a)) ≤ Λ :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by rw [hT]; linarith [ht.2]) hL0)
    calc ‖y t r - y t r₀‖ ≤ (‖y0 r - y0 r₀‖ + 0 * (t - a)) * exp (L * (t - a)) := h
      _ ≤ (|C₀| * ‖ρ‖) * Λ := by
          rw [zero_mul, add_zero]
          exact mul_le_mul hr1' hexp (exp_pos _).le (by positivity)
      _ = C₁ * ‖ρ‖ := by rw [hC₁]; ring
  set z : ℝ → E := fun t => y t r - y t r₀ - J t ρ with hz
  have hJρ : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => J t ρ) (DG t (y t r₀) (J t ρ)) (Ici t) t := by
    intro t ht
    have h := (hJ t ht).clm_apply (hasDerivWithinAt_const t (Ici t) ρ)
    refine h.congr_deriv ?_
    simp
  have hzc : ContinuousOn z (Icc a b) :=
    ((hy r hr3).1.sub (hy r₀ hr₀).1).sub (hJc.clm_apply continuousOn_const)
  have hzd : ∀ t ∈ Ico a b, HasDerivWithinAt z
      (G t (y t r) - G t (y t r₀) - DG t (y t r₀) (J t ρ)) (Ici t) t :=
    fun t ht => (((hy r hr3).2 t ht).sub ((hy r₀ hr₀).2 t ht)).sub (hJρ t ht)
  have hzb : ∀ t ∈ Ico a b, ‖G t (y t r) - G t (y t r₀) - DG t (y t r₀) (J t ρ)‖ ≤
      L * ‖z t‖ + ε' * (C₁ + 1) * ‖ρ‖ := by
    intro t ht
    have htI : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hpK : ((t, y t r₀) : ℝ × E) ∈ K := ⟨t, htI, rfl⟩
    set η := y t r - y t r₀ with hη
    have hηb : ‖η‖ ≤ C₁ * ‖ρ‖ := hlipr t htI
    have hηδ : ‖η‖ ≤ δ := by linarith [hρC]
    have hR := hrem _ hpK η 0 hηδ (by simpa using hδ.le)
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.coe_fst', abs_zero, add_zero] at hR
    have e1 : y t r₀ + η = y t r := by rw [hη]; abel
    rw [e1] at hR
    have hlin : DG t (y t r₀) η - DG t (y t r₀) (J t ρ) = DG t (y t r₀) (z t) := by
      rw [← map_sub]
    have hsplit : G t (y t r) - G t (y t r₀) - DG t (y t r₀) (J t ρ) =
        (G t (y t r) - G t (y t r₀) - DG t (y t r₀) η) + DG t (y t r₀) (z t) := by
      rw [← hlin]; abel
    rw [hsplit]
    have hDz : ‖DG t (y t r₀) (z t)‖ ≤ L * ‖z t‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hL t htI _ (hyS r₀ hr₀ t htI)) (norm_nonneg _))
    have hR' : ε' * ‖η‖ ≤ ε' * (C₁ + 1) * ‖ρ‖ := by
      have h1 : ‖η‖ ≤ (C₁ + 1) * ‖ρ‖ := by linarith [norm_nonneg ρ]
      calc ε' * ‖η‖ ≤ ε' * ((C₁ + 1) * ‖ρ‖) := mul_le_mul_of_nonneg_left h1 hε'0.le
        _ = ε' * (C₁ + 1) * ‖ρ‖ := by ring
    calc _ ≤ ‖G t (y t r) - G t (y t r₀) - DG t (y t r₀) η‖ + ‖DG t (y t r₀) (z t)‖ :=
          norm_add_le _ _
      _ ≤ ε' * ‖η‖ + L * ‖z t‖ := add_le_add hR hDz
      _ ≤ L * ‖z t‖ + ε' * (C₁ + 1) * ‖ρ‖ := by linarith
  have hz0 : ‖z a‖ ≤ ε'' * ‖ρ‖ := by
    have e : z a = y0 r - y0 r₀ - y0' (r - r₀) := by
      simp only [hz, hy0 r hr3, hy0 r₀ hr₀, hJ0, hρ]
    rw [e]; exact hr2
  have hGr := norm_le_gronwallBound_of_norm_deriv_right_le hzc hzd hz0 hzb x₁ hx₁
  have hxa : 0 ≤ x₁ - a := by linarith [hx₁.1]
  have hGb := gronwallBound_le (by positivity : (0 : ℝ) ≤ ε'' * ‖ρ‖) hL0
    (by positivity : (0 : ℝ) ≤ ε' * (C₁ + 1) * ‖ρ‖) hxa
  have hx1T : x₁ - a ≤ T := by rw [hT]; linarith [hx₁.2]
  have hexp : exp (L * (x₁ - a)) ≤ Λ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx1T hL0)
  have hfin : (ε'' * ‖ρ‖ + ε' * (C₁ + 1) * ‖ρ‖ * (x₁ - a)) * exp (L * (x₁ - a)) ≤ c * ‖ρ‖ := by
    have hCn : C₁ + 1 ≠ 0 := by positivity
    have hTn : T + 1 ≠ 0 := by positivity
    have h1 : (ε'' * ‖ρ‖ + ε' * (C₁ + 1) * ‖ρ‖ * (x₁ - a)) ≤ (ε'' + ε' * (C₁ + 1) * T) * ‖ρ‖ := by
      have h := mul_le_mul_of_nonneg_left hx1T (by positivity : (0 : ℝ) ≤ ε' * (C₁ + 1) * ‖ρ‖)
      have e : (ε'' + ε' * (C₁ + 1) * T) * ‖ρ‖ = ε'' * ‖ρ‖ + ε' * (C₁ + 1) * ‖ρ‖ * T := by ring
      linarith
    have e1 : ε'' * Λ = c / 2 := by rw [hε'']; field_simp
    have e2 : ε' * (C₁ + 1) * T * Λ ≤ c / 2 := by
      have e : ε' * (C₁ + 1) * T * Λ = c / 2 * (T / (T + 1)) := by rw [hε']; field_simp
      rw [e]
      have hT1 : T / (T + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact mul_le_of_le_one_right (by positivity) hT1
    have h2 : (ε'' + ε' * (C₁ + 1) * T) * Λ ≤ c := by
      have e : (ε'' + ε' * (C₁ + 1) * T) * Λ = ε'' * Λ + ε' * (C₁ + 1) * T * Λ := by ring
      linarith
    calc (ε'' * ‖ρ‖ + ε' * (C₁ + 1) * ‖ρ‖ * (x₁ - a)) * exp (L * (x₁ - a))
        ≤ ((ε'' + ε' * (C₁ + 1) * T) * ‖ρ‖) * Λ :=
          mul_le_mul h1 hexp (exp_pos _).le (by positivity)
      _ = ((ε'' + ε' * (C₁ + 1) * T) * Λ) * ‖ρ‖ := by ring
      _ ≤ c * ‖ρ‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  exact hGr.trans (hGb.trans hfin)

/-- **Fréchet dependence on the initial data**, with the derivative constructed: for a `C¹`
field and solutions staying in a compact convex set. -/
theorem ode_initial_fderiv {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {S : Set E}
    {a b ρ₀ : ℝ} {r₀ : V} {y : ℝ → V → E} {y0 : V → E} {y0' : V →L[ℝ] E}
    (hab : a ≤ b) (hρ₀ : 0 < ρ₀) (hS : Convex ℝ S) (hSc : IsCompact S)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z)
    (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    (hy : ∀ r ∈ ball r₀ ρ₀, ContinuousOn (fun x => y x r) (Icc a b) ∧
      ∀ x ∈ Ico a b, HasDerivWithinAt (fun x => y x r) (G x (y x r)) (Ici x) x)
    (hyS : ∀ r ∈ ball r₀ ρ₀, ∀ x ∈ Icc a b, y x r ∈ S)
    (hy0 : ∀ r ∈ ball r₀ ρ₀, y a r = y0 r) (hy0' : HasFDerivAt y0 y0' r₀) :
    ∃ J : ℝ → (V →L[ℝ] E), J a = y0' ∧
      (∀ x ∈ Icc a b, HasDerivAt J ((DG x (y x r₀)).comp (J x)) x) ∧
      (∀ x ∈ Icc a b, HasFDerivAt (fun r => y x r) (J x) r₀) ∧
      ∀ c > 0, ∀ᶠ r in 𝓝 r₀, ∀ x ∈ Icc a b, ‖y x r - y x r₀ - J x (r - r₀)‖ ≤ c * ‖r - r₀‖ := by
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod hSc).exists_bound_of_continuousOn
    (f := fun p : ℝ × E => DG p.1 p.2) hDGc.continuousOn
  have hL0 : 0 ≤ L := by
    obtain ⟨z, hz⟩ : S.Nonempty := ⟨_, hyS r₀ hr₀ a (left_mem_Icc.mpr hab)⟩
    exact (norm_nonneg _).trans (hL (a, z) ⟨left_mem_Icc.mpr hab, hz⟩)
  have hAc : ContinuousOn (fun x => ContinuousLinearMap.compL ℝ V E E (DG x (y x r₀)))
      (Icc a b) :=
    ((ContinuousLinearMap.compL ℝ V E E).continuous.comp hDGc).comp_continuousOn
      (continuousOn_id.prodMk (hy r₀ hr₀).1)
  obtain ⟨J, hJa, hJ⟩ := exists_linear_sol hab hAc y0'
  have hJ' : ∀ x ∈ Icc a b, HasDerivAt J ((DG x (y x r₀)).comp (J x)) x := fun x hx => hJ x hx
  have hunif := ode_initial_fderiv_uniform hab hρ₀ hL0 hS hDG hDGc
    (fun x hx z hz => hL (x, z) ⟨hx, hz⟩) hy hyS hy0 hy0'
    (fun x hx => (hJ' x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hJ' x (Ico_subset_Icc_self hx)).hasDerivWithinAt) hJa
  refine ⟨J, hJa, hJ', fun x hx => ?_, hunif⟩
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  filter_upwards [hunif c hc] with r hr
  exact hr x hx

end Frechet

end ThermoBlowup
