import ThermoBlowup.TermFreeze

/-!
# Corollary `evo:terminal`: the terminal temperature

`freeze` combines the heat average and the later source; `terminal_expansion` chooses the matching
time `|X| = 20λ(s_r)` and gives the bracket formula for `T_*(X)` with its scalings, and
`terminalInputs` proves `Need.TerminalInputs` for every profile family.
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup.Dyn

namespace ThermoBlowup.Terminal

namespace TCtx

variable {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ} {M₀ Nδ Nn : PosPoly}
  {Cstar S0 Ccap Fs : ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τinf : ℝ} {y : ChartTraj}

section

variable (H : TCtx ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap Fs F₀ T₀ F T τinf y)
include H

/-- `q ≤ c β` and `B ≤ c β²` along the trajectory. -/
lemma growth : ∃ c : ℝ, 0 < c ∧ ∀ s ≥ 0, tq y.β y.K s ≤ c * y.β s ∧
    tB ρ y.β y.K s ≤ c * y.β s ^ 2 := by
  have hK0 : 0 < y.K 0 := H.ch.K0 le_rfl
  have hρ2 := H.ch.rho2
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 := H.ch.p1
  have hp2 : pExp ρ ≤ 2 := by
    unfold pExp; rw [div_le_iff₀ (by linarith)]; linarith
  have hKb : ∀ s ≥ 0, y.K 0 / 2 ≤ y.K s := fun s hs => (H.ch.ch.K_bounds s hs).1.le
  refine ⟨2 / y.K 0 + (2 / (ρ * y.K 0)) ^ pExp ρ, by positivity, fun s hs => ⟨?_, ?_⟩⟩
  · have hβ := H.ch.beta0 hs
    have hK := H.ch.K0 hs
    have h1 : tq y.β y.K s ≤ 2 / y.K 0 * y.β s := by
      unfold tq
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hK hK0]
      nlinarith [hKb s hs]
    have h2 : 0 ≤ (2 / ((ρ : ℝ) * y.K 0)) ^ pExp (ρ : ℝ) * y.β s := by positivity
    linarith
  · have hβ := H.ch.beta0 hs
    have hβ1 := H.ch.beta1 hs
    have hK := H.ch.K0 hs
    have h1 : y.β s / ((ρ : ℝ) * y.K s) ≤ 2 / ((ρ : ℝ) * y.K 0) * y.β s := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left (hKb s hs) (by positivity : 0 ≤ (ρ : ℝ) * y.β s)
      linarith
    have h2 : tB ρ y.β y.K s ≤ (2 / ((ρ : ℝ) * y.K 0) * y.β s) ^ pExp ρ :=
      Real.rpow_le_rpow (by positivity) h1 (by linarith)
    rw [Real.mul_rpow (by positivity) hβ.le] at h2
    have h3 : y.β s ^ pExp (ρ : ℝ) ≤ y.β s ^ 2 := by
      rw [← Real.rpow_natCast (y.β s) 2]
      exact Real.rpow_le_rpow_of_exponent_le hβ1.le (by push_cast; exact hp2)
    have h4 : (2 / ((ρ : ℝ) * y.K 0)) ^ pExp (ρ : ℝ) * y.β s ^ pExp (ρ : ℝ) ≤
        (2 / ((ρ : ℝ) * y.K 0)) ^ pExp (ρ : ℝ) * y.β s ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 0 ≤ 2 / y.K 0 * y.β s ^ 2 := by positivity
    linarith

/-- The remaining small terms at late chart times. -/
lemma small_terms (C₂ : ℝ) (hC₂ : 0 ≤ C₂) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in atTop,
    tq y.β y.K s * (8 * ρ * Fs * Real.exp (-(tB ρ y.β y.K s / (4 * (ρ : ℝ))))) ≤ ε ∧
    tq y.β y.K s * (Fs * (4 + 4 * C₂) * Real.exp (-(12 * Real.log (y.β s)))) ≤ ε ∧
    2 * ((Ccap + 1) * ρ * tB ρ y.β y.K s) * Real.exp (-(12 * Real.log (y.β s))) ≤ ε ∧
    (√(Real.log (y.β s)))⁻¹ ≤ ε := by
  obtain ⟨c, hc, hg⟩ := H.growth
  have hFs := H.Fs0
  have hCc := H.hCcap
  have hρ2 := H.ch.rho2
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  -- a common constant
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = c * (8 * ρ * Fs) + c * (Fs * (4 + 4 * C₂)) +
      2 * ((Ccap + 1) * ρ * c) := ⟨_, rfl⟩
  have m1 : 0 ≤ c * (8 * ρ * Fs) := by positivity
  have m2 : 0 ≤ c * (Fs * (4 + 4 * C₂)) := by positivity
  have m3 : 0 ≤ 2 * ((Ccap + 1) * ρ * c) := by positivity
  have h1 : ∀ᶠ s in atTop, m / ε ≤ y.β s := H.beta_tendsto.eventually (eventually_ge_atTop _)
  have h2 : ∀ᶠ s in atTop, ∀ K, 0 < K → K ≤ C.Kplus →
      8 * ρ * Real.log (y.β s) ≤ chartB ρ (y.β s) K ∧ 8 * ρ ≤ chartB ρ (y.β s) K :=
    H.beta_tendsto.eventually (ev_B H.hν H.hρ hKp (8 * ρ))
  have h3 : ∀ᶠ s in atTop, (ε⁻¹) ^ 2 ≤ Real.log (y.β s) :=
    H.beta_tendsto.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop _))
  filter_upwards [h1, h2, h3, eventually_ge_atTop (0 : ℝ)] with s e1 e2 e3 hs
  have hβ1 := H.ch.beta1 hs
  have hβ := H.ch.beta0 hs
  have hq := H.ch.q0 hs
  have hB := H.ch.B0 hs
  obtain ⟨g1, g2⟩ := hg s hs
  have hexp2 : Real.exp (-(2 * Real.log (y.β s))) = (y.β s ^ 2)⁻¹ := by
    rw [Real.exp_neg, show 2 * Real.log (y.β s) = Real.log (y.β s ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  have hexp12 : Real.exp (-(12 * Real.log (y.β s))) ≤ (y.β s ^ 3)⁻¹ := by
    have : (y.β s ^ 3)⁻¹ = Real.exp (-(3 * Real.log (y.β s))) := by
      rw [Real.exp_neg, show 3 * Real.log (y.β s) = Real.log (y.β s ^ 3) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [this]
    apply Real.exp_le_exp.mpr
    linarith [Real.log_pos hβ1]
  have hle : ∀ d, 0 ≤ d → d ≤ m → d * (y.β s)⁻¹ ≤ ε := by
    intro d _ hd2
    rw [← div_eq_mul_inv, div_le_iff₀ hβ]
    rw [div_le_iff₀ hε] at e1
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h4 : Real.exp (-(tB ρ y.β y.K s / (4 * (ρ : ℝ)))) ≤ (y.β s ^ 2)⁻¹ := by
      rw [← hexp2]
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      rw [le_div_iff₀ (by positivity)]
      have := (e2 _ (H.Kmem hs).1 (H.Kmem hs).2).1
      have h5 : chartB ρ (y.β s) (y.K s) = tB ρ y.β y.K s := rfl
      rw [h5] at this
      linarith
    have h5 := mul_le_mul g1 (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8 * ρ * Fs))
      (by positivity) (by positivity)
    refine h5.trans (le_trans (le_of_eq ?_) (hle (c * (8 * ρ * Fs)) m1 (by rw [hm]; linarith)))
    field_simp
  · have h4 : Real.exp (-(12 * Real.log (y.β s))) ≤ (y.β s ^ 2)⁻¹ := by
      refine hexp12.trans (inv_anti₀ (by positivity) ?_)
      exact pow_le_pow_right₀ hβ1.le (by norm_num)
    have h5 := mul_le_mul g1 (mul_le_mul_of_nonneg_left h4
      (by positivity : 0 ≤ Fs * (4 + 4 * C₂))) (by positivity) (by positivity)
    refine h5.trans (le_trans (le_of_eq ?_)
      (hle (c * (Fs * (4 + 4 * C₂))) m2 (by rw [hm]; linarith)))
    field_simp
  · have h4 : 2 * ((Ccap + 1) * ρ * tB ρ y.β y.K s) ≤ 2 * ((Ccap + 1) * ρ * (c * y.β s ^ 2)) := by
      have := mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ (Ccap + 1) * ρ)
      linarith
    have h5 := mul_le_mul h4 hexp12 (Real.exp_pos _).le (by positivity)
    refine h5.trans (le_trans (le_of_eq ?_)
      (hle (2 * ((Ccap + 1) * ρ * c)) m3 (by rw [hm]; linarith)))
    field_simp
  · have hl0 : 0 < Real.log (y.β s) := Real.log_pos hβ1
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr hl0) hε]
    exact Real.le_sqrt_of_sq_le e3

set_option maxHeartbeats 2000000 in
/-- **The temperature is frozen after the matching time.** For every `η > 0` and all late `σ`: if
`|X| = 20λ(σ)`, then `|q(σ)T(t, X) - ((ρ - 1)B(σ) + 2 log P + log(ν/2) - 2 log|X|)| ≤ η` for all
`t ∈ (τ(σ), τ_∞)`. -/
theorem freeze (hext : ∀ s ≥ 0, ∀ X, 2 * C.R ≤ |X| → T (y.τ s) X ≤ tT ρ y.β y.K s)
    {η : ℝ} (hη : 0 < η) : ∃ S > 0, ∀ σ ≥ S, ∀ X, |X| = 20 * (y.state σ).lam ρ →
      ∀ t ∈ Ioo (y.τ σ) τinf,
        |tq y.β y.K σ * T t X - (((ρ : ℝ) - 1) * tB ρ y.β y.K σ + hotY ν (y.β σ) |X|)| ≤ η := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := fuel_cut_budget
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min (η / 40) (1 / 10) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hε1 : ε ≤ 1 / 10 := by rw [hεdef]; exact min_le_right _ _
  have hεη : 40 * ε ≤ η := by
    have : ε ≤ η / 40 := by rw [hεdef]; exact min_le_left _ _
    linarith
  obtain ⟨σ₁, hσ₁, hl⟩ := H.late (ev_late (C := C) (M₀ := M₀) (Nδ := Nδ) (Nn := Nn)
    H.hν H.hρ H.hCstar hε)
  obtain ⟨σ₂, hσ₂⟩ := eventually_atTop.mp (H.small_terms C₂ hC₂0 hε)
  refine ⟨max σ₁ σ₂, lt_of_lt_of_le hσ₁ (le_max_left _ _), fun σ hσ X hX t ht => ?_⟩
  have hσ1 : σ₁ ≤ σ := (le_max_left _ _).trans hσ
  have hσ0 : 0 ≤ σ := hσ₁.le.trans hσ1
  obtain ⟨e1, e2, e3, e4⟩ := hσ₂ σ ((le_max_right _ _).trans hσ)
  have hl' : ∀ s ≥ σ, Late (ν := ν) (ρ := ρ) (C := C) (M₀ := M₀) (Nδ := Nδ) (Nn := Nn)
      (Cstar := Cstar) ε (y.β s) := fun s hs => hl s (hσ1.trans hs)
  have hlσ := hl' σ le_rfl
  have hq := H.ch.q0 hσ0
  have hlam := lam_pos' ρ y σ
  have hFs := H.Fs0
  have hlog1 := hlσ.st.log1
  obtain ⟨g1, g2⟩ := H.lag_bound hσ0 (fun s hs => (hl' s hs).la) hlog1
  obtain ⟨hh, hhh⟩ : ∃ hh, hh = Real.exp (tL ρ y.β y.K σ) / (2 * Real.log (y.β σ)) := ⟨_, rfl⟩
  rw [← hhh] at g1 g2
  have hr0 : 0 < |X| := by rw [hX]; positivity
  have ht0 : 0 < t - y.τ σ := by linarith [ht.1]
  have hhh0 : 0 < hh := lt_of_lt_of_le ht0 (by linarith [ht.2])
  -- the source after `σ`
  have hst2 : ∀ s ≥ σ, StatX ν ρ C M₀ Nδ (2 * C.R / 15) (y.β s) := fun s hs => (hl' s hs).st
  have hE2 := H.E2_spec hσ0 hst2
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * ε * (tq y.β y.K σ)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hE1 : ∀ s > σ, HasDerivAt
      (fun t => 4 * c * Real.exp ((tL ρ y.β y.K t - tL ρ y.β y.K σ) / 4))
      (deriv (fun t => 4 * c * Real.exp ((tL ρ y.β y.K t - tL ρ y.β y.K σ) / 4)) s) s ∧
      c * (y.state s).a ν * Real.exp ((tL ρ y.β y.K s - tL ρ y.β y.K σ) / 4) ≤
        -deriv (fun t => 4 * c * Real.exp ((tL ρ y.β y.K t - tL ρ y.β y.K σ) / 4)) s := by
    intro s hs
    obtain ⟨E', h1, h2⟩ := H.ch.near_budget (σ := σ) hc0 (lt_of_le_of_lt hσ0 hs)
    rw [h1.deriv]; exact ⟨h1, h2⟩
  have hsub : Ici σ ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr hσ0
  have hr2 : |X| / 2 = 10 * (y.state σ).lam ρ := by rw [hX]; ring
  have hsrc := H.ch.source_after hC₂0 hC₂ H.ν0.le H.hν.2 H.τlim H.τ0 H.sol H.nnF hσ0 hr0 le_rfl g1
    (E := fun t => 4 * c * Real.exp ((tL ρ y.β y.K t - tL ρ y.β y.K σ) / 4) +
      8 * ρ * Fs * Real.exp (-(tB ρ y.β y.K t / (4 * (ρ : ℝ)))))
    (E' := fun s => deriv (fun t => 4 * c * Real.exp ((tL ρ y.β y.K t - tL ρ y.β y.K σ) / 4)) s +
      deriv (fun t => 8 * ρ * Fs * Real.exp (-(tB ρ y.β y.K t / (4 * (ρ : ℝ))))) s)
    ((continuousOn_const.mul
      (((H.ch.cont_L.mono hsub).sub continuousOn_const).div_const _).rexp).add
      (continuousOn_const.mul (((H.ch.cont_B.mono hsub).div_const _).neg.rexp)))
    (fun s hs => (hE1 s hs).1.fun_add (hE2 s hs).1)
    (fun s _ => by positivity)
    (fun s hs Y hY => by
      have h1 := H.near_source hext hε hε1 hσ0 hl' hs (Y := Y) (by rw [← hr2]; exact hY)
      rw [← hc] at h1
      have h2 := (hE1 s hs).2
      have h3 := (hE2 s hs).2
      linarith) ht
  -- the values of the budgets
  have hE1σ : 4 * c * Real.exp ((tL ρ y.β y.K σ - tL ρ y.β y.K σ) / 4) = 4 * c := by
    rw [sub_self, zero_div, Real.exp_zero, mul_one]
  rw [hE1σ] at hsrc
  rw [← hX] at g2
  have hlb0 : 0 < Real.log (y.β σ) := by linarith
  have hhr : hh ≤ |X| ^ 2 := by
    have h1 : hh ≤ 400 * Real.log (y.β σ) * hh := by
      have : (1 : ℝ) ≤ 400 * Real.log (y.β σ) := by linarith
      exact le_mul_of_one_le_left hhh0.le this
    exact h1.trans g2
  have hfar : farK |X| hh * (Fs * (4 * (|X| / 2) + C₂ * hh / (|X| / 2))) ≤
      Fs * (4 + 4 * C₂) * Real.exp (-(12 * Real.log (y.β σ))) := by
    have h1 : Real.exp (-((|X| / 2) ^ 2 / (8 * hh))) ≤ Real.exp (-(12 * Real.log (y.β σ))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      rw [le_div_iff₀ (by positivity)]
      have : 0 < Real.log (y.β σ) * hh := by positivity
      nlinarith
    have h2 : farK |X| hh * (Fs * (4 * (|X| / 2) + C₂ * hh / (|X| / 2))) =
        Fs * (4 + 4 * C₂ * (hh / |X| ^ 2)) * Real.exp (-((|X| / 2) ^ 2 / (8 * hh))) := by
      unfold farK
      field_simp
      ring
    rw [h2]
    have h3 : hh / |X| ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hhr
    have h4 : Fs * (4 + 4 * C₂ * (hh / |X| ^ 2)) ≤ Fs * (4 + 4 * C₂) := by
      apply mul_le_mul_of_nonneg_left _ hFs
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * C₂)
      linarith
    exact mul_le_mul h4 h1 (Real.exp_pos _).le (by positivity)
  -- the heat average
  have havg := H.avg_freeze (X := X) (h := t - y.τ σ) (hh := hh) hε hσ0 hlσ hX ht0
    (by linarith [ht.2]) (by rw [← hX]; exact g2)
  obtain ⟨q, hqdef⟩ : ∃ q, q = tq y.β y.K σ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = (((ρ : ℝ) - 1) * tB ρ y.β y.K σ + hotY ν (y.β σ) |X|) / q := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ Y, heatKernel (t - y.τ σ) (X - Y) * T (y.τ σ) Y := ⟨_, rfl⟩
  rw [← hqdef] at hq havg e1 e2 hc ⊢
  rw [← hV, ← hA] at havg
  rw [← hA] at hsrc
  have hqV : ((ρ : ℝ) - 1) * tB ρ y.β y.K σ + hotY ν (y.β σ) |X| = q * V := by
    rw [hV]; field_simp
  rw [hqV, ← mul_sub, abs_mul, abs_of_pos hq]
  have h1 : |T t X - V| ≤ (T t X - A) + |A - V| := by
    have := abs_add_le (T t X - A) (A - V)
    rw [abs_of_nonneg hsrc.1] at this
    have e : T t X - A + (A - V) = T t X - V := by ring
    rwa [e] at this
  have h2 := mul_le_mul_of_nonneg_left h1 hq.le
  have h3 := mul_le_mul_of_nonneg_left (hsrc.2.trans (add_le_add_right hfar _)) hq.le
  have h4 : q * (4 * c) = 16 * ε := by rw [hc]; field_simp; norm_num
  rw [mul_add] at h2
  rw [mul_add, mul_add, h4] at h3
  linarith

/-! ### The matching time -/

lemma lam_cont (hh : ContinuousOn y.h (Ici 0)) :
    ContinuousOn (fun s => (y.state s).lam ρ) (Ici 0) := by
  have h1 : (fun s => (y.state s).lam ρ) = fun s =>
      Real.exp ((tL ρ y.β y.K s) / 2 + y.h s) := rfl
  rw [h1]
  exact ((H.ch.cont_L.div_const 2).add hh).rexp

lemma lam_tendsto : Tendsto (fun s => (y.state s).lam ρ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨σ, hσ, hst⟩ := H.late (ev_statX H.hν H.hρ C M₀ Nδ hε)
  refine ⟨σ, fun s hs => ?_⟩
  have h1 := H.lam_le hε (hσ.le.trans hs) (hst s hs)
  have h2 := lam_pos' ρ y s
  rw [Real.dist_eq, sub_zero, abs_of_pos h2]
  linarith

/-- **The matching time.** There is `s_r` with `|X| = 20λ(s_r(X))` for small `X ≠ 0`, `s_r ≥ 0`, and
`s_r(X) → ∞` as `X → 0`. -/
lemma matching (hh : ContinuousOn y.h (Ici 0)) : ∃ s_r : ℝ → ℝ, (∀ X, 0 ≤ s_r X) ∧
    (∀ᶠ X in 𝓝[≠] (0 : ℝ), |X| = 20 * (y.state (s_r X)).lam ρ) ∧ Tendsto s_r (𝓝[≠] 0) atTop := by
  have hc := H.lam_cont hh
  have hex : ∀ X : ℝ, ∃ s : ℝ, 0 ≤ s ∧ (0 < |X| → |X| ≤ 20 * (y.state 0).lam ρ →
      |X| = 20 * (y.state s).lam ρ) := by
    intro X
    by_cases h1 : 0 < |X| ∧ |X| ≤ 20 * (y.state 0).lam ρ
    · obtain ⟨h1, h2⟩ := h1
      have h3 := H.lam_tendsto.const_mul 20
      rw [mul_zero] at h3
      obtain ⟨S, hS⟩ := eventually_atTop.mp (h3.eventually (gt_mem_nhds h1))
      have h4 : ContinuousOn (fun s => 20 * (y.state s).lam ρ) (Icc 0 (max S 0)) :=
        continuousOn_const.mul (hc.mono fun s hs => hs.1)
      obtain ⟨s, hs, hse⟩ := intermediate_value_Icc' (le_max_right S 0) h4
        ⟨(hS _ (le_max_left _ _)).le, h2⟩
      exact ⟨s, hs.1, fun _ _ => hse.symm⟩
    · exact ⟨0, le_rfl, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose s_r hs1 hs2 using hex
  have hsmall : ∀ m : ℝ, 0 < m → ∀ᶠ X in 𝓝[≠] (0 : ℝ), 0 < |X| ∧ |X| < m := by
    intro m hm
    have h1 : ∀ᶠ X in 𝓝 (0 : ℝ), |X| < m := by
      have : Tendsto (fun X : ℝ => |X|) (𝓝 0) (𝓝 0) := by
        have h2 := (continuous_abs : Continuous fun X : ℝ => |X|).tendsto 0
        simpa using h2
      exact this.eventually (gt_mem_nhds hm)
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with X h2 h3
    exact ⟨abs_pos.mpr h3, h2⟩
  have hl0 := lam_pos' ρ y 0
  have hev : ∀ᶠ X in 𝓝[≠] (0 : ℝ), |X| = 20 * (y.state (s_r X)).lam ρ := by
    filter_upwards [hsmall (20 * (y.state 0).lam ρ) (by positivity)] with X hX
    exact hs2 X hX.1 hX.2.le
  refine ⟨s_r, hs1, hev, ?_⟩
  rw [tendsto_atTop]
  intro S
  -- `λ ≥ m > 0` on `[0, S]`
  obtain ⟨m, hm, hmS⟩ : ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc 0 (max S 0), m ≤ (y.state s).lam ρ := by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (le_max_right S 0)) (hc.mono fun s hs => hs.1)
    exact ⟨_, lam_pos' ρ y s₀, fun s hs => hs₀ hs⟩
  filter_upwards [hev, hsmall (20 * m) (by positivity)] with X h1 h2
  by_contra h3
  push Not at h3
  have h4 := hmS (s_r X) ⟨hs1 X, h3.le.trans (le_max_left _ _)⟩
  linarith [h2.2]

/-! ### The scalings along the trajectory -/

/-- `|2 log P - 𝒲_h| ≤ 3`. -/
lemma bracket_bdd : ∀ᶠ s in atTop,
    |2 * Real.log (Dyn.refP ν (y.β s)) - (y.state s).Wh| ≤ 3 := by
  filter_upwards [H.beta_tendsto.eventually (ev_logP H.hν), eventually_ge_atTop (0 : ℝ)]
    with s h1 hs
  have h2 := abs_le.mp (H.log_lam hs)
  have h3 := two_log_lam ρ y s
  have h4 : (y.state s).B ρ = tB ρ y.β y.K s := rfl
  have h5 : tL ρ y.β y.K s = calW (y.β s) - tB ρ y.β y.K s := rfl
  have h6 := Real.log_two_lt_d9
  rw [h4] at h3
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `𝒲_h/B → 0`. -/
lemma Wh_div_B (c : ℝ) : Tendsto (fun s => ((y.state s).Wh + c) / tB ρ y.β y.K s) atTop (𝓝 0) := by
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : ∀ᶠ s in atTop, ∀ K, 0 < K → K ≤ C.Kplus →
      6 / ε * Real.log (y.β s) ≤ chartB ρ (y.β s) K ∧ 6 / ε ≤ chartB ρ (y.β s) K :=
    H.beta_tendsto.eventually (ev_B H.hν H.hρ hKp (6 / ε))
  have h2 : ∀ᶠ s in atTop, |c| + 1 ≤ Real.log (y.β s) :=
    H.beta_tendsto.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop _))
  have h3 : ∀ᶠ s in atTop, Real.log (Real.log (y.β s)) ≤ 1 * Real.log (y.β s) :=
    H.beta_tendsto.eventually (ev_loglog H.hν one_pos)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and (eventually_ge_atTop (0 : ℝ)))))
  refine ⟨S, fun s hs => ?_⟩
  obtain ⟨e1, e2, e3, hs0⟩ := hS s hs
  have hB := H.ch.B0 hs0
  have e4 : 6 / ε * Real.log (y.β s) ≤ tB ρ y.β y.K s := (e1 _ (H.Kmem hs0).1 (H.Kmem hs0).2).1
  have h4 := abs_le.mp (H.log_lam hs0)
  have h5 := two_log_lam ρ y s
  have h6 : (y.state s).B ρ = tB ρ y.β y.K s := rfl
  have h7 : tL ρ y.β y.K s = calW (y.β s) - tB ρ y.β y.K s := rfl
  rw [h6] at h5
  have hl1 : 1 ≤ Real.log (y.β s) := by linarith [abs_nonneg c]
  have hll : 0 ≤ Real.log (Real.log (y.β s)) := Real.log_nonneg hl1
  have h8 := Real.log_two_lt_d9
  have hc := abs_le.mp (le_refl |c|)
  have h9 : |(y.state s).Wh + c| < 6 * Real.log (y.β s) := by
    unfold calW at h7
    rw [abs_lt]
    constructor <;> linarith [h4.1, h4.2, hc.1, hc.2]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hB, div_lt_iff₀ hB]
  have h10 : 6 * Real.log (y.β s) ≤ ε * tB ρ y.β y.K s := by
    have := mul_le_mul_of_nonneg_left e4 hε.le
    have e5 : ε * (6 / ε * Real.log (y.β s)) = 6 * Real.log (y.β s) := by field_simp
    linarith
  linarith

omit H in
/-- `P/(βa) → 1`. -/
lemma P_ratio (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun β => Dyn.refP ν β / (β * Dyn.refA ν β)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : ∀ᶠ β in atTop, 4 / ε + 1 ≤ Real.log β :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (h1.and (ev_scales hν))
  refine ⟨S, fun β hβ => ?_⟩
  obtain ⟨e1, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hS β hβ
  have hβ0 : 0 < β := by linarith
  have ha0 : 0 < Dyn.refA ν β := by linarith
  have h2 : Dyn.refP ν β / (β * Dyn.refA ν β) - 1 =
      (Dyn.refP ν β - β * Dyn.refA ν β) / (β * Dyn.refA ν β) := by field_simp
  rw [Real.dist_eq, h2, abs_div, abs_of_pos (mul_pos hβ0 ha0), div_lt_iff₀ (mul_pos hβ0 ha0)]
  have h3 : 4 < ε * Dyn.refA ν β := by
    have h4 : 4 / ε < Dyn.refA ν β := by linarith
    rw [div_lt_iff₀ hε] at h4
    linarith
  have h5 := mul_lt_mul_of_pos_left h3 hβ0
  linarith

/-- `a/((2/p) log B) → 1`. -/
lemma a_ratio : Tendsto (fun s => Dyn.refA ν (y.β s) /
    (2 / pExp ρ * Real.log (tB ρ y.β y.K s))) atTop (𝓝 1) := by
  have hρ2 := H.ch.rho2
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp0 : 0 < pExp ρ := by linarith [H.ch.p1]
  have hK0 : 0 < y.K 0 := H.ch.K0 le_rfl
  -- `(2/p) log B = 2 log β - 2 log(ρK)`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * |Real.log (ρ * y.K 0)| + 2 * Real.log 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; have := Real.log_two_gt_d9; positivity
  have hlogB : ∀ s ≥ 0, |2 / pExp ρ * Real.log (tB ρ y.β y.K s) - 2 * Real.log (y.β s)| ≤ c := by
    intro s hs
    have hK := H.ch.K0 hs
    have hβ := H.ch.beta0 hs
    obtain ⟨k1, k2⟩ := H.ch.ch.K_bounds s hs
    have h1 : Real.log (tB ρ y.β y.K s) = pExp ρ * (Real.log (y.β s) - Real.log (ρ * y.K s)) := by
      unfold tB chartB
      rw [Real.log_rpow (by positivity), Real.log_div hβ.ne' (by positivity)]
    have h2 : 2 / pExp ρ * Real.log (tB ρ y.β y.K s) - 2 * Real.log (y.β s) =
        -(2 * Real.log (ρ * y.K s)) := by
      rw [h1]; field_simp; ring
    rw [h2, abs_neg, abs_mul, abs_two, hc]
    have h3 : Real.log (ρ * y.K s) ≤ Real.log (ρ * y.K 0) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left k2 hρ0.le)
    have h4 : Real.log (ρ * y.K 0) - Real.log 2 ≤ Real.log (ρ * y.K s) := by
      rw [← Real.log_div (by positivity) two_ne_zero]
      apply Real.log_le_log (by positivity)
      have := mul_le_mul_of_nonneg_left k1.le hρ0.le
      linarith
    have h5 : |Real.log (ρ * y.K s)| ≤ |Real.log (ρ * y.K 0)| + Real.log 2 := by
      have h6 := abs_le.mp (le_refl |Real.log (ρ * y.K 0)|)
      have h7 := Real.log_two_gt_d9
      rw [abs_le]
      constructor <;> linarith [h6.1, h6.2]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (ε / 4) 1 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have h1 : ∀ᶠ s in atTop, (c + 7) / κ + c + 1 ≤ Real.log (y.β s) :=
    H.beta_tendsto.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop _))
  have h2 := H.beta_tendsto.eventually (ev_scales H.hν)
  have h3 := H.beta_tendsto.eventually (ev_loglog H.hν hκ0)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and (eventually_ge_atTop (0 : ℝ)))))
  refine ⟨S, fun s hs => ?_⟩
  obtain ⟨e1, ⟨b1, b2, b3, b4, b5, b6, _⟩, e3, hs0⟩ := hS s hs
  have h4 := hlogB s hs0
  obtain ⟨D, hD⟩ : ∃ D, D = 2 / pExp ρ * Real.log (tB ρ y.β y.K s) := ⟨_, rfl⟩
  rw [← hD] at h4 ⊢
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log (y.β s) := ⟨_, rfl⟩
  rw [← hl] at h4 e1 b3 b4 b6 e3 b2
  have h5 := abs_le.mp h4
  have hckd : 0 ≤ (c + 7) / κ := by positivity
  have hDl : l ≤ D := by linarith [h5.1]
  have hl0 : 0 < l := by linarith
  have hD0 : 0 < D := by linarith
  have h6 : Dyn.refA ν (y.β s) / D - 1 = (Dyn.refA ν (y.β s) - D) / D := by field_simp
  rw [Real.dist_eq, h6, abs_div, abs_of_pos hD0, div_lt_iff₀ hD0]
  have h7 : |Dyn.refA ν (y.β s) - D| ≤ κ * l + 7 + c := by
    have := abs_sub_le (Dyn.refA ν (y.β s)) (2 * l) D
    rw [abs_sub_comm (2 * l) D] at this
    linarith
  have h8 : c + 7 ≤ κ * l := by
    have h9 : (c + 7) / κ ≤ l := by linarith
    rw [div_le_iff₀ hκ0] at h9
    linarith
  have h10 : κ ≤ ε / 4 := by rw [hκ]; exact min_le_left _ _
  have h11 : κ * l ≤ ε / 4 * D := mul_le_mul h10 hDl hl0.le (by positivity)
  have h12 : 0 < ε * D := by positivity
  linarith

set_option maxHeartbeats 2000000 in
/-- **Corollary `evo:terminal`, the bracket formula for the terminal temperature** along the matching
time `|X| = 20λ(s_r)`, with the scalings used for the sharp expansion. -/
theorem terminal_expansion (hh : ContinuousOn y.h (Ici 0))
    (hext : ∀ s ≥ 0, ∀ X, 2 * C.R ≤ |X| → T (y.τ s) X ≤ tT ρ y.β y.K s) :
    ∃ (Tstar : ℝ → ℝ) (D : ℝ) (s_r : ℝ → ℝ) (o : ℝ → ℝ),
      (∀ X : ℝ, X ≠ 0 → Tendsto (fun τ => T τ X) (𝓝[<] τinf) (𝓝 (Tstar X))) ∧
      Tendsto s_r (𝓝[≠] 0) atTop ∧
      Tendsto o (𝓝[≠] 0) (𝓝 0) ∧
      (∀ᶠ X in 𝓝[≠] 0,
        (y.state (s_r X)).B ρ =
          Real.log (1 / |X| ^ 2) + 2 * Real.log D + (y.state (s_r X)).Wh) ∧
      (∀ᶠ X in 𝓝[≠] 0,
        Tstar X = ((y.state (s_r X)).B ρ) ^ (1 / (ρ : ℝ)) +
          (2 * Real.log (Dyn.refP ν (y.β (s_r X))) + Real.log (ν / 2) - 2 * Real.log D -
            (y.state (s_r X)).Wh + o X) /
          ((ρ : ℝ) * ((y.state (s_r X)).B ρ) ^ (1 - 1 / (ρ : ℝ)))) ∧
      (∃ Cbr : ℝ, ∀ᶠ X in 𝓝[≠] 0,
        |2 * Real.log (Dyn.refP ν (y.β (s_r X))) - (y.state (s_r X)).Wh| ≤ Cbr) ∧
      Tendsto (fun X => (y.state (s_r X)).B ρ / Real.log (1 / |X| ^ 2)) (𝓝[≠] 0) (𝓝 1) ∧
      Tendsto (fun X => Dyn.refP ν (y.β (s_r X)) / (y.β (s_r X) * Dyn.refA ν (y.β (s_r X))))
        (𝓝[≠] 0) (𝓝 1) ∧
      Tendsto (fun X => Dyn.refA ν (y.β (s_r X)) /
        (2 / pExp ρ * Real.log ((y.state (s_r X)).B ρ))) (𝓝[≠] 0) (𝓝 1) := by
  classical
  have hlim : ∀ X : ℝ, ∃ L, X ≠ 0 → Tendsto (fun t => T t X) (𝓝[<] τinf) (𝓝 L) := by
    intro X
    by_cases hX : X = 0
    · exact ⟨0, fun h => absurd hX h⟩
    · obtain ⟨L, hL⟩ := H.terminal_limit hext hX
      exact ⟨L, fun _ => hL⟩
  choose Tstar hTs using hlim
  obtain ⟨s_r, hs0, hmatch, hsr⟩ := H.matching hh
  have hBdef : ∀ s, (y.state s).B ρ = tB ρ y.β y.K s := fun s => rfl
  -- the matching relation
  have hBeq : ∀ᶠ X in 𝓝[≠] (0 : ℝ), tB ρ y.β y.K (s_r X) =
      Real.log (1 / |X| ^ 2) + 2 * Real.log 20 + (y.state (s_r X)).Wh := by
    filter_upwards [hmatch] with X hX
    have hl := lam_pos' ρ y (s_r X)
    have h1 := two_log_lam ρ y (s_r X)
    rw [hBdef] at h1
    have h2 : Real.log (1 / |X| ^ 2) = -(2 * Real.log |X|) := by
      rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
    have h3 : Real.log |X| = Real.log 20 + Real.log ((y.state (s_r X)).lam ρ) := by
      rw [hX, Real.log_mul (by norm_num) hl.ne']
    rw [h2, h3]
    linarith
  obtain ⟨o, ho⟩ : ∃ o : ℝ → ℝ, o = fun X => tq y.β y.K (s_r X) * Tstar X -
      (((ρ : ℝ) - 1) * tB ρ y.β y.K (s_r X) + hotY ν (y.β (s_r X)) |X|) := ⟨_, rfl⟩
  refine ⟨Tstar, 20, s_r, o, hTs, hsr, ?_, hBeq, ?_, ⟨3, hsr.eventually H.bracket_bdd⟩, ?_,
    (P_ratio H.hν).comp (H.beta_tendsto.comp hsr), H.a_ratio.comp hsr⟩
  · -- `o → 0`
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨S, hS, hf⟩ := H.freeze hext (half_pos hε)
    filter_upwards [hmatch, hsr.eventually (eventually_ge_atTop S), self_mem_nhdsWithin]
      with X h1 h2 h3
    have hτ := H.τmem (hs0 X)
    have hlt : ∀ᶠ t in 𝓝[<] τinf, |tq y.β y.K (s_r X) * T t X -
        (((ρ : ℝ) - 1) * tB ρ y.β y.K (s_r X) + hotY ν (y.β (s_r X)) |X|)| ≤ ε / 2 := by
      filter_upwards [Ioo_mem_nhdsLT hτ.2] with t ht
      exact hf (s_r X) h2 X h1 t ht
    have hcont : Tendsto (fun t => |tq y.β y.K (s_r X) * T t X -
        (((ρ : ℝ) - 1) * tB ρ y.β y.K (s_r X) + hotY ν (y.β (s_r X)) |X|)|) (𝓝[<] τinf)
        (𝓝 |tq y.β y.K (s_r X) * Tstar X -
          (((ρ : ℝ) - 1) * tB ρ y.β y.K (s_r X) + hotY ν (y.β (s_r X)) |X|)|) :=
      (((hTs X h3).const_mul _).sub_const _).abs
    have h4 := le_of_tendsto hcont hlt
    rw [Real.dist_eq, sub_zero, ho]
    linarith
  · -- the bracket formula
    filter_upwards [hBeq] with X hX
    obtain ⟨Θ, hΘ0, -, hΘB, hqΘ, hΘq, hΘe⟩ := H.ch.amp_exists (hs0 X)
    have hq := H.ch.q0 (hs0 X)
    have hB := H.ch.B0 (hs0 X)
    have hρ2 := H.ch.rho2
    have hρ0 : (0 : ℝ) < ρ := by linarith
    have h1 : (ρ : ℝ) * tB ρ y.β y.K (s_r X) ^ (1 - 1 / (ρ : ℝ)) = tq y.β y.K (s_r X) := by
      have h2 : tB ρ y.β y.K (s_r X) ^ (1 - 1 / (ρ : ℝ)) = Θ ^ (ρ - 1) := by
        rw [← hΘB, ← Real.rpow_natCast Θ ρ, ← Real.rpow_mul hΘ0.le, ← Real.rpow_natCast Θ (ρ - 1)]
        congr 1
        rw [Nat.cast_sub (by have := H.hρ; omega)]
        push_cast; field_simp
      rw [h2, hΘq]
    rw [hBdef, h1, ← hΘe]
    have h3 : Real.log (1 / |X| ^ 2) = -(2 * Real.log |X|) := by
      rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [h3] at hX
    have h4 : 2 * Real.log (Dyn.refP ν (y.β (s_r X))) + Real.log (ν / 2) - 2 * Real.log 20 -
        (y.state (s_r X)).Wh + o X = tq y.β y.K (s_r X) * Tstar X -
          (ρ : ℝ) * tB ρ y.β y.K (s_r X) := by
      rw [ho]; unfold hotY; simp only; linarith
    rw [h4, ← hqΘ]
    field_simp
    ring
  · -- `B/log(1/|X|²) → 1`
    have h1 := (H.Wh_div_B (2 * Real.log 20)).comp hsr
    have h2 : Tendsto (fun X => (1 - ((y.state (s_r X)).Wh + 2 * Real.log 20) /
        tB ρ y.β y.K (s_r X))⁻¹) (𝓝[≠] 0) (𝓝 1) := by
      have h3 := (h1.const_sub 1).inv₀ (by norm_num)
      simpa using h3
    refine h2.congr' ?_
    filter_upwards [hBeq] with X hX
    have hB := H.ch.B0 (hs0 X)
    rw [hBdef]
    have h4 : Real.log (1 / |X| ^ 2) = tB ρ y.β y.K (s_r X) -
        ((y.state (s_r X)).Wh + 2 * Real.log 20) := by linarith
    have h5 : 1 - ((y.state (s_r X)).Wh + 2 * Real.log 20) / tB ρ y.β y.K (s_r X) =
        (tB ρ y.β y.K (s_r X) - ((y.state (s_r X)).Wh + 2 * Real.log 20)) /
          tB ρ y.β y.K (s_r X) := by rw [sub_div, div_self hB.ne']
    rw [h4, h5, inv_div]

end

end TCtx

set_option maxHeartbeats 1000000 in
/-- **Corollary `evo:terminal`: the physical part.** For every profile family, `Need.TerminalInputs`:
the temperature is bounded on `[0, τ_∞) × {|X| ≥ r}` for every `r > 0`, the terminal limit `T_*(X)`
exists for `X ≠ 0`, and it satisfies the bracket formula along the matching time with all scalings
used for the sharp expansion. -/
theorem terminalInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : VIIC.Need.TerminalInputs PF ρ C χ := by
  intro hν1 hν2 hρ _ hχ sc Nδ Nn Cstar S0 Ccap _ hCstar _ hCcap
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hR : 0 < 2 * C.R := by linarith [C.hR_pos]
  have hJ : 6 ≤ C.Jf := C.hH.trans C.hJf
  have hη : 0 < Real.exp (-(2 * Real.log (2 * C.R) + 3)) / 32 := by positivity
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.mp ((ev_statX hν hρ C sc.M0 Nδ hR).and
    ((ev_hotC hν hρ sc.M0 Nδ hCstar hJ hη).and (ev_scales hν)))
  refine ⟨max βmin β₁, le_max_left _ _, ?_⟩
  intro F₀ T₀ F T τinf Kinf y hβ₀ hF₀ _ hβs _ hKhi hτ0 _ _ hα hCtx hTraj _ hH2 hChart hτlim
  obtain ⟨α, -, hdat⟩ := hα
  have hch := tchart_of hTraj hChart
  -- times
  have hslab : ∀ t ∈ Ico 0 τinf, ∃ s > 0, t ∈ Ico 0 (y.τ (s + 1)) := by
    intro t ht
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds ht.2))
    exact ⟨max S 1, lt_of_lt_of_le one_pos (le_max_right _ _), ht.1,
      hS _ (by linarith [le_max_left S 1])⟩
  have hbdd : BddAbove (range F₀) :=
    hF₀.smooth.continuous.bddAbove_range_of_hasCompactSupport hF₀.compactSupport
  have H : TCtx ν ρ C χ sc.M0 Nδ Nn Cstar S0 Ccap (⨆ x, F₀ x) F₀ T₀ F T τinf y :=
    { hν := hν
      hρ := hρ
      hCstar := hCstar
      hCcap := hCcap
      ch := hch
      Kp := hKhi
      τ0 := hτ0
      τlim := hτlim
      sol := fun s hs => (hCtx s hs).sol
      evenT := fun t ht X => by
        obtain ⟨s, hs, hts⟩ := hslab t ht
        exact (hCtx s hs).even_T t hts X
      evenF := fun t ht X => by
        obtain ⟨s, hs, hts⟩ := hslab t ht
        exact (hCtx s hs).even_F t hts X
      nnF := fun t ht X => by
        obtain ⟨s, hs, hts⟩ := hslab t ht
        exact (hCtx s hs).sol.fuel_bound (by linarith) (fun y => (expPow_pos ρ y).le) hF₀.nonneg
          hF₀.smooth.continuous hF₀.compactSupport t hts X
      nnT := fun t ht X => by
        obtain ⟨s, hs, hts⟩ := hslab t ht
        exact (hCtx s hs).nonneg_T t hts X
      reg := fun s hs => (hH2 s hs s ⟨hs, le_rfl⟩).1
      cap := fun s hs X => ((hH2 s hs s ⟨hs, le_rfl⟩).2.1 X).2
      data := fun X hX => by
        have h1 : χ X = 0 := hχ.2.2.2.2 X (hX.trans (le_abs_self X))
        obtain ⟨h2, h3⟩ := hdat X
        constructor
        · rw [h2]; unfold familyF0; simp only [h1, mul_zero, zero_mul]
        · rw [h3]; unfold familyT0; simp only [h1, zero_mul] }
  have hβge : ∀ s ≥ 0, β₁ ≤ y.β s := fun s hs =>
    (le_max_right _ _).trans (hβs.trans (hch.mono_beta (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs))
  have hext : ∀ s ≥ 0, ∀ X, 2 * C.R ≤ |X| → T (y.τ s) X ≤ tT ρ y.β y.K s := fun s hs X hX =>
    H.le_tT_ext (fun s hs => (hβ₁ _ (hβge s hs)).1) (fun s hs => (hβ₁ _ (hβge s hs)).2.1)
      (fun s hs => (hβ₁ _ (hβge s hs)).2.2.2.2.2.2.1) hs hX
  exact ⟨fun r hr => H.exterior_bounded hext hr,
    H.terminal_expansion hTraj.1.2.2.2.2.1 hext⟩

/-- **Corollary `evo:terminal`** (`evo_terminal_statement'`) for every profile family: boundedness of
the temperature on `[0, τ_∞) × {|X| ≥ r}`, the terminal limit `T_*` and both sharp expansions
`T_*(X) = (log(1/|X|²))^{1/ρ} + o(1)` and
`T_*(X)^ρ = U + (2/p) log U + 2 log log U + log[2ν(ρK_∞/p)²] + o(1)`, `U = log(1/|X|²)`. -/
theorem evo_terminal_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : evo_terminal_statement' PF ρ C χ :=
  VIIC.evo_terminal_of PF ρ C χ (terminalInputs PF ρ C χ)

end ThermoBlowup.Terminal
