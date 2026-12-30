/-
Copyright (c) 2026. All rights reserved.

# Track EV, File 6: Shared Hot-Chart Gradient Engine (for #12 `rawprepv5:theorem` and #11 `hotfuelgradv5:prepared`)

Provides reusable hot-region infrastructure on `ChartCtx` trajectories:
1. `gaussian_poly_tail_Ici_one` & `gaussian_nu_poly_tail_Ici_one`: elementary Gaussian polynomial
   tail integrals on `Ioi x₀` (`x₀ ≥ 1`) for every `k : ℕ`, `a ≥ 1`.
2. `posPoly_le_const_mul_pow` & `physCutoff_deriv_bound`: polynomial power envelope and global
   derivative bound for `IsPhysCutoff R χ`.
3. `hot_chart_regularity`: joint continuity and `C^{1,2}` regularity of `(u, v, Φ, profW)` on
   `Icc s₀ s₁ ×ˢ Icc 0 Xmax` for any `Xmax > 0`, deduced from `DynV3.IsClassicalSolution.continuousOn_dSpace_Ico`,
   `DynV3.refProfile_joint_continuous`, `DynV1.prof_physODE_and_smooth`, and `DynStmtR1.coldtraj_raw_of_chartCtx`.
4. `chart_to_slowChart` & `chart_to_hotFuelChart`: exact instantiation of `HotTempGradient.SlowChart`
   and `HotFuelGradient.HotFuelChart` on any subinterval `[s₀, t₁]` (`t₁ ∈ Ioo s₀ s₁`).
5. `hot_temp_cutoff_chart`: applies `HotTempCutoff.hot_temp_cutoff` (with `q = 0`) on `[s₀, t₁]`
   and passes pointwise bounds to `s = s₁` by continuity.
6. `hot_fuel_cutoff_chart`: applies `HotFuelTheorem.hot_fuel_gradient` on `[s₀, t₁]`, passes to
   `s = s₁` by continuity, and combines with the cutoff product rule on `[b₁, 2 Ξ]`.
-/
import ThermoBlowup.DynV3
import ThermoBlowup.ColdDepthFacts
import ThermoBlowup.HotTempCutoff
import ThermoBlowup.HotFuelTheorem
import ThermoBlowup.HotForcingFamily

open Real Set MeasureTheory Filter Topology Metric
open ThermoBlowup
open ThermoBlowup.Dyn

namespace ThermoBlowup.Dyn.V

/-- Composing `ContinuousOn (Function.uncurry g) T` without exposing `g` to Lean's kernel `whnf`. -/
private lemma continuousOn_uncurry_comp {α : Type*} [TopologicalSpace α] {g : ℝ → ℝ → ℝ}
    {f₁ f₂ : α → ℝ} {s : Set α} {T : Set (ℝ × ℝ)}
    (hg : ContinuousOn (Function.uncurry g) T)
    (hf : ContinuousOn (fun a => (f₁ a, f₂ a)) s)
    (hmap : MapsTo (fun a => (f₁ a, f₂ a)) s T) :
    ContinuousOn (fun a => g (f₁ a) (f₂ a)) s :=
  hg.comp hf hmap

private lemma state_a_eq (y : ChartTraj) (ν t : ℝ) : (y.state t).a ν = refA ν (y.β t) := rfl
private lemma state_P_eq (y : ChartTraj) (ν t : ℝ) : (y.state t).P ν = refP ν (y.β t) := rfl
private lemma state_B_eq (y : ChartTraj) (ρ : ℕ) (t : ℝ) : (y.state t).B ρ = chartB ρ (y.β t) (y.K t) := rfl
private lemma stripCut_eq_cutPoint (K P : ℝ) : stripCut K innerC0 P = cutPoint K P := rfl

/-! ### Section 1: Elementary Gaussian polynomial tails and cutoff/polynomial helpers -/

set_option maxHeartbeats 600000 in
/-- For every `k : ℕ`, `a ≥ 1`, `x₀ ≥ 1`, `(1 + x)^k * gw a x` is integrable on `Ioi x₀` with
integral bounded by `C_k * exp(-(a / 2))`. -/
lemma gaussian_poly_tail_Ici_one (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a x₀ : ℝ}, 1 ≤ a → 1 ≤ x₀ →
      IntegrableOn (fun x => (1 + x) ^ k * gw a x) (Ioi x₀) ∧
      ∫ x in Ioi x₀, (1 + x) ^ k * gw a x ≤ C * Real.exp (-(a / 2)) := by
  refine ⟨4 * (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp 2, by positivity, ?_⟩
  intro a x₀ ha hx₀
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  -- Pointwise domination by `2^k * k! * exp(3/2) * exp(-a/2) * exp(-x/2)` on `Ioi x₀`
  have hdom : ∀ x ∈ Ioi x₀, (1 + x) ^ k * gw a x ≤
      (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (3 / 2) * Real.exp (-(a / 2)) * Real.exp (-(x / 2)) := by
    intro x hx
    have hx1 : 1 ≤ x := hx₀.trans hx.le
    have hu_nn : 0 ≤ (1 + x) / 2 := by linarith
    have hpow_exp : ((1 + x) / 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((1 + x) / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg hu_nn (k + 1)
      have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
      exact (Finset.single_le_sum (f := fun i => ((1 + x) / 2) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem).trans hsum
    have hpow : (1 + x) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp ((1 + x) / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hpow_exp (mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hfac_pos).le
      have hrew : (2 : ℝ) ^ k * (k.factorial : ℝ) * (((1 + x) / 2) ^ k / (k.factorial : ℝ)) = (1 + x) ^ k := by
        rw [div_pow]; field_simp [hfac_pos.ne']
      linarith
    have hgw_le : gw a x ≤ Real.exp (-(a / 2)) * Real.exp (-(x - 1)) := by
      unfold gw
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdiff : x - 1 ≤ a * (x - 1) * (x + 1) / 2 := by
        have hx1' : 0 ≤ x - 1 := by linarith
        have h1 : 2 ≤ a * (x + 1) := by nlinarith
        nlinarith
      linarith [show -(a * x ^ 2) / 2 = -(a / 2) - a * (x - 1) * (x + 1) / 2 by ring]
    have hmul := mul_le_mul hpow hgw_le (gw_pos a x).le (by positivity)
    have hexp_eq : Real.exp ((1 + x) / 2) * (Real.exp (-(a / 2)) * Real.exp (-(x - 1))) =
        Real.exp (3 / 2) * Real.exp (-(a / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (1 + x) ^ k * gw a x
        ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp ((1 + x) / 2) *
            (Real.exp (-(a / 2)) * Real.exp (-(x - 1))) := hmul
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) * (Real.exp ((1 + x) / 2) *
            (Real.exp (-(a / 2)) * Real.exp (-(x - 1)))) := by ring
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) * (Real.exp (3 / 2) * Real.exp (-(a / 2)) * Real.exp (-(x / 2))) := by
            rw [hexp_eq]
      _ = _ := by ring
  -- Integrability and exact integral of `exp(-(x / 2))` on `Ioi x₀`
  have hexp_int : IntegrableOn (fun x => Real.exp (-(x / 2))) (Ioi x₀) := by
    have h := integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) x₀
    have heq : (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) = fun x => Real.exp (-(x / 2)) :=
      funext fun x => by congr 1; ring
    rwa [heq] at h
  have hexp_val : (∫ x in Ioi x₀, Real.exp (-(x / 2))) = 2 * Real.exp (-(x₀ / 2)) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t => -2 * Real.exp (-(t / 2))) (Real.exp (-(x / 2))) x := fun x => by
      have h1 : HasDerivAt (fun t => -(t / 2)) (-(1 / 2)) x := ((hasDerivAt_id' x).div_const 2).neg
      have h2 := (h1.exp).const_mul (-2 : ℝ)
      refine h2.congr_deriv ?_; ring
    have hlim : Tendsto (fun t => -2 * Real.exp (-(t / 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -(t / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      simpa using (tendsto_exp_atBot.comp h1).const_mul (-2 : ℝ)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hd x₀).continuousAt.continuousWithinAt
      (fun x _ => hd x) hexp_int hlim
    linarith
  set M : ℝ := (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (3 / 2) * Real.exp (-(a / 2))
  have hM_nn : 0 ≤ M := by positivity
  have hint_dom : IntegrableOn (fun x => M * Real.exp (-(x / 2))) (Ioi x₀) := hexp_int.const_mul M
  have hint : IntegrableOn (fun x => (1 + x) ^ k * gw a x) (Ioi x₀) := by
    refine Integrable.mono' hint_dom
      (((continuous_const.add continuous_id).pow k).mul (continuous_gw a)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith [hx₀, (mem_Ioi.mp hx).le]) _) (gw_pos a x).le)]
    exact hdom x hx
  refine ⟨hint, ?_⟩
  have hmono := setIntegral_mono_on hint hint_dom measurableSet_Ioi hdom
  rw [integral_const_mul, hexp_val] at hmono
  have hexp_x0 : Real.exp (-(x₀ / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he32 : Real.exp (3 / 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  calc ∫ x in Ioi x₀, (1 + x) ^ k * gw a x
      ≤ M * (2 * Real.exp (-(x₀ / 2))) := hmono
    _ ≤ M * 2 := mul_le_mul_of_nonneg_left (by linarith) hM_nn
    _ = 2 * (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (3 / 2) * Real.exp (-(a / 2)) := by
          dsimp only [M]; ring
    _ ≤ 4 * (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(a / 2)) := by
          have h1 : 2 * (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (3 / 2) ≤
              4 * (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp 2 := by
            have h2 := mul_le_mul_of_nonneg_left he32 (by positivity : 0 ≤ 2 * (2 : ℝ) ^ k * (k.factorial : ℝ))
            have h3 : 0 ≤ 2 * (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp 2 := by positivity
            linarith
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- Natural-weight (`gwNu a ν`) polynomial tail integral on `Ioi x₀` (`x₀ ≥ 1`). -/
lemma gaussian_nu_poly_tail_Ici_one (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a ν x₀ : ℝ}, 1 ≤ a → ν ∈ Icc (1 / 2 : ℝ) 1 → 1 ≤ x₀ →
      IntegrableOn (fun x => (1 + x) ^ k * gwNu a ν x) (Ioi x₀) ∧
      ∫ x in Ioi x₀, (1 + x) ^ k * gwNu a ν x ≤ C * Real.exp (-(a / (2 * ν))) := by
  obtain ⟨C, hC, htail⟩ := gaussian_poly_tail_Ici_one k
  refine ⟨C, hC, fun {a ν x₀} ha hν hx₀ => ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  have haν : 1 ≤ a / ν := by rw [one_le_div hν0]; linarith [hν.2]
  have h1 := htail haν hx₀
  have hrew : (fun x => (1 + x) ^ k * gwNu a ν x) = fun x => (1 + x) ^ k * gw (a / ν) x := by
    funext x; unfold gwNu gw; rfl
  have hexp : Real.exp (-(a / ν / 2)) = Real.exp (-(a / (2 * ν))) := by congr 1; ring
  rw [hrew, ← hexp]; exact h1

/-- Any `PosPoly` is bounded by `K * a ^ p.deg` for `a ≥ 1`. -/
lemma posPoly_le_const_mul_pow (p : PosPoly) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 1 ≤ a → p.eval a ≤ K * a ^ p.deg := by
  refine ⟨(∑ k ∈ Finset.range (p.deg + 1), p.coeff k) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => p.nonneg k) one_pos, fun a ha => ?_⟩
  unfold PosPoly.eval
  calc ∑ k ∈ Finset.range (p.deg + 1), p.coeff k * a ^ k
      ≤ ∑ k ∈ Finset.range (p.deg + 1), p.coeff k * a ^ p.deg := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkd : k ≤ p.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hkd) (p.nonneg k)
    _ = (∑ k ∈ Finset.range (p.deg + 1), p.coeff k) * a ^ p.deg := (Finset.sum_mul _ _ _).symm
    _ ≤ ((∑ k ∈ Finset.range (p.deg + 1), p.coeff k) + 1) * a ^ p.deg :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)

/-- Global derivative bound for a smooth physical cutoff `IsPhysCutoff R χ`. -/
lemma physCutoff_deriv_bound {R : ℝ} {χ : ℝ → ℝ} (_hR : 0 < R) (hχ : IsPhysCutoff R χ) :
    ∃ Kχ : ℝ, 0 ≤ Kχ ∧ ∀ X : ℝ, HasDerivAt χ (deriv χ X) X ∧ |deriv χ X| ≤ Kχ := by
  have hχ_cd2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
  have hχ_diff : ∀ X, HasDerivAt χ (deriv χ X) X := fun X =>
    ((hχ_cd2.differentiable (by simp)).differentiableAt (x := X)).hasDerivAt
  have hχ'_cont : Continuous (deriv χ) := by
    have heq : deriv χ = fun X => fderiv ℝ χ X 1 := funext fun X =>
      ((hχ_cd2.differentiable (by simp)).differentiableAt (x := X)).hasFDerivAt.hasDerivAt.deriv
    rw [heq]
    exact (hχ_cd2.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(2 * R)) (b := 2 * R)).exists_bound_of_continuousOn hχ'_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun X => ⟨hχ_diff X, ?_⟩⟩
  by_cases hX : |X| ≤ 2 * R
  · exact (by simpa [Real.norm_eq_abs] using hM X (abs_le.mp hX) : |deriv χ X| ≤ M).trans (le_max_left _ _)
  · push Not at hX
    have hev : χ =ᶠ[𝓝 X] fun _ => 0 := by
      have hopen : IsOpen {Y : ℝ | 2 * R < |Y|} := isOpen_lt continuous_const continuous_abs
      exact Filter.eventually_of_mem (hopen.mem_nhds hX) fun Y hY => hχ.2.2.2.2 Y (le_of_lt hY)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

/-- `lawQB ρ B z = QBf (ρ : ℝ) B z`. -/
lemma lawQB_eq_QBf (ρ : ℕ) (B z : ℝ) : lawQB ρ B z = QBf (ρ : ℝ) B z := by
  unfold lawQB QBf; rw [Real.rpow_natCast]

/-- Exact algebraic positivity `1 + (yh + v) / (ρ B) = T / Θ` on any chart state. -/
lemma one_add_yh_add_v_div_eq {ν : ℝ} {ρ : ℕ} (hρ : 2 ≤ ρ) {T : ℝ → ℝ → ℝ}
    {y : ChartState} (hβ : 0 < y.β) (hK : 0 < y.K) (x : ℝ) :
    1 + (y.yh ν x + y.rawZv ν ρ T x) / ((ρ : ℝ) * y.B ρ) =
      T y.τ (y.lam ρ * x) / y.Theta ρ := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
  have hB0 : 0 < y.B ρ := B_pos_of_pos hρ hβ hK
  have hΘ0 : 0 < y.Theta ρ := Theta_pos_of_pos hρ hβ hK
  have hqΘ : y.q * y.Theta ρ = (ρ : ℝ) * y.B ρ := q_mul_Theta_eq hρ hβ hK
  have hsum : y.yh ν x + y.rawZv ν ρ T x = y.q * (T y.τ (y.lam ρ * x) - y.Theta ρ) := by
    unfold ChartState.yh ChartState.rawZv; ring
  rw [hsum, ← hqΘ]
  have hq0 : y.q ≠ 0 := (div_pos hβ hK).ne'
  field_simp [hq0, hΘ0.ne']
  ring

/-! ### Section 2: Joint regularity on `[s₀, s₁] × [0, Xmax]` for arbitrary `Xmax > 0` -/

set_option maxHeartbeats 1200000 in
/-- Joint continuity and `C^{1,2}` regularity of `rawZu`, `rawZv`, `fullFuel`, and `profW` on
`Icc s₀ s₁ ×ˢ Icc 0 Xmax` for arbitrary `Xmax > 0`. -/
lemma hot_chart_regularity {ν : ℝ} {ρ : ℕ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) :
    ∃ βreg : ℝ, 1 < βreg ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ Xmax : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        (∀ t ∈ Icc s₀ s₁, βreg ≤ y.β t) →
        0 < Xmax →
        let u : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZu ν ρ F z
        let v : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZv ν ρ T z
        let Φ : ℝ → ℝ → ℝ := fun t z => (y.state t).fullFuel ν ρ F z
        ContinuousOn (y.aEffWithin ν s₀ s₁) (Icc s₀ s₁) ∧
        ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) ∧
        ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) ∧
        ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ s₁) ∧
        ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) ∧
        ContinuousOn (Function.uncurry u) (Icc s₀ s₁ ×ˢ Icc 0 Xmax) ∧
        ContinuousOn (Function.uncurry v) (Icc s₀ s₁ ×ˢ Icc 0 Xmax) ∧
        ContinuousOn (Function.uncurry Φ) (Icc s₀ s₁ ×ˢ Icc 0 Xmax) ∧
        ContinuousOn (Function.uncurry (dSpace u)) (Icc s₀ s₁ ×ˢ Icc 0 Xmax) ∧
        ContinuousOn (Function.uncurry (dSpace v)) (Icc s₀ s₁ ×ˢ Icc 0 Xmax) ∧
        ContinuousOn (Function.uncurry (dSpace Φ)) (Icc s₀ s₁ ×ˢ Icc 0 Xmax) ∧
        ContinuousOn (Function.uncurry (dSpace2 v)) (Ioo s₀ s₁ ×ˢ Ioo 0 Xmax) ∧
        ContinuousOn (Function.uncurry fun t z => profW ν (y.β t) z) (Icc s₀ s₁ ×ˢ Icc 0 Xmax) ∧
        (∀ t ∈ Ioo s₀ s₁, ContDiffOn ℝ 2 (v t) (Ioo 0 Xmax) ∧ ContDiffOn ℝ 2 (Φ t) (Ioo 0 Xmax)) ∧
        (∀ t ∈ Icc s₀ s₁, ∀ x ∈ Ioo 0 Xmax,
          HasDerivAt (u t) (deriv (u t) x) x ∧ HasDerivAt (v t) (deriv (v t) x) x ∧
          HasDerivAt (Φ t) (deriv (Φ t) x) x) ∧
        (∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 Xmax,
          HasDerivAt (fun r => v r x) (dTime v t x) t ∧ HasDerivAt (fun r => Φ r x) (dTime Φ t x) t) ∧
        ContinuousOn (Function.uncurry (dTime v)) (Ioo s₀ s₁ ×ˢ Ioo 0 Xmax) ∧
        ContinuousOn (Function.uncurry (dTime Φ)) (Ioo s₀ s₁ ×ˢ Ioo 0 Xmax) ∧
        (∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 Xmax,
          dTime v t x = dSpace2 v t x - y.aEffWithin ν s₀ s₁ t * x * dSpace v t x +
            ((y.state t).eps ν ρ * v t x +
              ν⁻¹ * (profEvalE ν (y.β t) x * Real.exp (lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x))) *
                Real.exp (v t x + QBf (ρ : ℝ) ((y.state t).B ρ) ((y.state t).yh ν x + v t x) -
                  QBf (ρ : ℝ) ((y.state t).B ρ) ((y.state t).yh ν x)) * Φ t x +
              (-(profR canonK canonK' ν (y.β t) x) -
                (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
                (y.state t).eps ν ρ * (y.state t).yh ν x +
                y.cVelWithin ν s₀ s₁ t * refFaV ν (y.β t) x)) ∧
          dTime Φ t x = ν * dSpace2 Φ t x - y.aEffWithin ν s₀ s₁ t * x * dSpace Φ t x +
            ((y.state t).eps ν ρ -
              profEvalE ν (y.β t) x * Real.exp (v t x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + v t x))) *
              Φ t x) := by
  have hνpos : 0 < ν := by linarith [hν.1]
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  obtain ⟨βraw, hβraw, hraw⟩ := coldtraj_raw_of_chartCtx
  obtain ⟨βJ, hβJ, hJoint⟩ := refProfile_joint_continuous
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βsm, hβsm, hsm⟩ := prof_physODE_and_smooth
  set βreg := max (max βraw (βJ + 1)) (max (max βS βsm) (Real.exp 10))
  have hβreg_gt1 : 1 < βreg := lt_of_lt_of_le hβraw (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨βreg, hβreg_gt1, fun F₀ T₀ F T τmax y s₀ s₁ Xmax hctx hF₀_C1 hT₀_C1 hβ_all hXmax => ?_⟩
  have hβraw_all : ∀ t ∈ Icc s₀ s₁, βraw ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβ_all t ht)
  have hβJ_all : ∀ t ∈ Icc s₀ s₁, βJ < y.β t := fun t ht => by
    have : βJ + 1 ≤ y.β t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβ_all t ht)
    linarith
  have hβS_all : ∀ t ∈ Icc s₀ s₁, βS ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (hβ_all t ht))
  have hβsm_all : ∀ t ∈ Icc s₀ s₁, βsm ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (hβ_all t ht))
  have hβe10_all : ∀ t ∈ Icc s₀ s₁, Real.exp 10 ≤ y.β t := fun t ht =>
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (hβ_all t ht))
  have hβ1_all : ∀ t ∈ Icc s₀ s₁, 1 < y.β t := fun t ht => hctx.β_gt_one t ht
  have hK0_all : ∀ t ∈ Icc s₀ s₁, 0 < y.K t := fun t ht => hctx.K_pos t ht
  have hβ_c : ContinuousOn y.β (Icc s₀ s₁) := fun t ht => (hctx.deriv_β t ht).continuousWithinAt
  have hK_c : ContinuousOn y.K (Icc s₀ s₁) := fun t ht => (hctx.deriv_K t ht).continuousWithinAt
  have hτ_c : ContinuousOn y.τ (Icc s₀ s₁) := fun t ht => (hctx.deriv_τ t ht).continuousWithinAt
  have hh_c : ContinuousOn y.h (Icc s₀ s₁) := hctx.contDiff_h.continuousOn
  have hh'_c : ContinuousOn (derivWithin y.h (Icc s₀ s₁)) (Icc s₀ s₁) :=
    hctx.contDiff_h.continuousOn_derivWithin (uniqueDiffOn_Icc hctx.s₀_lt_s₁) le_rfl
  have ha_c : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ s₁) := fun t ht =>
    ((hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_c t ht))
  have hμ_c : ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ s₁) := fun t ht =>
    ((hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_c t ht))
  have hA_c : ContinuousOn (fun t => (y.state t).A) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hh_c)
  have hb_c : ContinuousOn (fun t => (y.state t).b) (Icc s₀ s₁) :=
    (hA_c.sub continuousOn_const).div_const 2
  have hc_c : ContinuousOn (y.cVelWithin ν s₀ s₁) (Icc s₀ s₁) :=
    ((continuousOn_const.mul ha_c).mul hb_c).sub hh'_c
  have haeff_c : ContinuousOn (y.aEffWithin ν s₀ s₁) (Icc s₀ s₁) := ha_c.add hc_c
  have hq_c : ContinuousOn (fun t => (y.state t).q) (Icc s₀ s₁) :=
    hβ_c.div hK_c fun t ht => (hK0_all t ht).ne'
  have hΘ_c : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ s₁) := by
    have h1 : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc s₀ s₁) :=
      hβ_c.div (continuousOn_const.mul hK_c) fun t ht => (mul_pos hρ0 (hK0_all t ht)).ne'
    exact h1.rpow_const fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hβ1_all t ht)) (mul_pos hρ0 (hK0_all t ht))).ne'
  have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) := by
    have h1 : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc s₀ s₁) :=
      hβ_c.div (continuousOn_const.mul hK_c) fun t ht => (mul_pos hρ0 (hK0_all t ht)).ne'
    exact h1.rpow_const fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hβ1_all t ht)) (mul_pos hρ0 (hK0_all t ht))).ne'
  have hcalW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) := by
    refine ContinuousOn.add (continuousOn_const.mul (hβ_c.log fun t ht => (lt_trans zero_lt_one (hβ1_all t ht)).ne'))
      (continuousOn_const.mul ((hβ_c.log fun t ht => (lt_trans zero_lt_one (hβ1_all t ht)).ne').log fun t ht =>
        (Real.log_pos (hβ1_all t ht)).ne'))
  have hcalWdot_c : ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ s₁) :=
    continuousOn_const.add (continuousOn_const.div (hβ_c.log fun t ht => (lt_trans zero_lt_one (hβ1_all t ht)).ne')
      fun t ht => (Real.log_pos (hβ1_all t ht)).ne')
  have hWh_c : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ s₁) :=
    hcalW_c.add (continuousOn_const.mul hh_c)
  have hlam_c : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (((hcalW_c.sub hB_c).div_const 2).add hh_c)
  have he_c : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ s₁) := by
    unfold ChartState.speedE chartSpeed
    exact (hA_c.mul ((continuousOn_const.mul ha_c).sub ((continuousOn_const.mul hB_c).mul hμ_c))).div
      ((continuousOn_const.mul hB_c).sub hcalWdot_c) fun t ht => sub_ne_zero.mpr (hctx.denom_pos t ht).ne'
  have hε_c : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) :=
    he_c.add (hA_c.mul hμ_c)
  -- Joint continuity of `(F, T, dSpace F, dSpace T)` up to `τ = 0` via `DynV3`
  have hg_cont : Continuous (expPow ρ) := Real.continuous_exp.comp (continuous_pow ρ)
  obtain ⟨hdF_c, hdT_c⟩ := IsClassicalSolution.continuousOn_dSpace_Ico hctx.sol hνpos hg_cont hF₀_C1 hT₀_C1
  obtain ⟨hJF, hJF', hJW, hJW', hJSU, hJSV⟩ := hJoint ν hν Xmax hXmax.le
  set D : Set (ℝ × ℝ) := Icc s₀ s₁ ×ˢ Icc 0 Xmax
  set Do : Set (ℝ × ℝ) := Ioo s₀ s₁ ×ˢ Ioo 0 Xmax
  have hDo_sub : Do ⊆ D := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hmap_phys : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) D :=
    (hτ_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1).prodMk
      ((hlam_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1).mul continuousOn_snd)
  have hmap_phys_mem : MapsTo (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) D (Ico 0 τmax ×ˢ univ) :=
    fun p hp => ⟨hctx.τ_mem p.1 hp.1, mem_univ _⟩
  have hmap_phys_o : MapsTo (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) Do (Ioo 0 τmax ×ˢ univ) :=
    fun p hp => ⟨hctx.τ_mem_Ioo hp.1, mem_univ _⟩
  have hmap_prof : ContinuousOn (fun p : ℝ × ℝ => (y.β p.1, p.2)) D :=
    (hβ_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1).prodMk continuousOn_snd
  have hmap_prof_mem : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2)) D (Ici βJ ×ˢ Icc 0 Xmax) :=
    fun p hp => ⟨(hβJ_all p.1 hp.1).le, hp.2⟩
  have hmap_prof_o : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2)) Do (Ioi βJ ×ˢ Icc 0 Xmax) :=
    fun p hp => ⟨hβJ_all p.1 (Ioo_subset_Icc_self hp.1), Ioo_subset_Icc_self hp.2⟩
  let u : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZu ν ρ F z
  let v : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZv ν ρ T z
  let Φ : ℝ → ℝ → ℝ := fun t z => (y.state t).fullFuel ν ρ F z
  have hΦ_c : ContinuousOn (Function.uncurry Φ) D :=
    ((hq_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1).mul continuousOn_const).mul
      (continuousOn_uncurry_comp (g := F) hctx.sol.cont_F hmap_phys hmap_phys_mem)
  have hf_c : ContinuousOn (Function.uncurry fun t z => profF ν (y.β t) z) D :=
    continuousOn_uncurry_comp (g := profF ν) hJF hmap_prof hmap_prof_mem
  have hw_c : ContinuousOn (Function.uncurry fun t z => profW ν (y.β t) z) D :=
    continuousOn_uncurry_comp (g := profW ν) hJW hmap_prof hmap_prof_mem
  have hu_c : ContinuousOn (Function.uncurry u) D := hΦ_c.sub hf_c
  have hv_c : ContinuousOn (Function.uncurry v) D :=
    (((hq_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1).mul
      ((continuousOn_uncurry_comp (g := T) hctx.sol.cont_T hmap_phys hmap_phys_mem).sub
        (hΘ_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1))).sub hw_c).add
      (hWh_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1)
  -- Spatial `HasDerivAt` formulas on `D`
  have hdΦ_has : ∀ t ∈ Icc s₀ s₁, ∀ x : ℝ,
      HasDerivAt (Φ t) ((y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * x)) x := by
    intro t ht x
    have hF_d : HasDerivAt (F (y.τ t)) (dSpace F (y.τ t) ((y.state t).lam ρ * x)) ((y.state t).lam ρ * x) := by
      rcases (hctx.τ_mem t ht).1.eq_or_lt with h0 | hpos
      · have heq : F (y.τ t) = F₀ := funext fun X => by rw [← h0, hctx.sol.initial_F X]
        unfold dSpace; rw [heq]
        exact (hF₀_C1.differentiable one_ne_zero ((y.state t).lam ρ * x)).hasDerivAt
      · exact ((hctx.sol.contDiffSpace_F (y.τ t) ⟨hpos, (hctx.τ_mem t ht).2⟩).differentiable (by simp) _).hasDerivAt
    have h1 := (hF_d.comp x ((hasDerivAt_id' x).const_mul ((y.state t).lam ρ))).const_mul ((y.state t).q * ν)
    refine h1.congr_deriv ?_; ring
  have hdT_has : ∀ t ∈ Icc s₀ s₁, ∀ x : ℝ,
      HasDerivAt (fun z => (y.state t).q * (T (y.τ t) ((y.state t).lam ρ * z) - (y.state t).Theta ρ))
        ((y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * x)) x := by
    intro t ht x
    have hT_d : HasDerivAt (T (y.τ t)) (dSpace T (y.τ t) ((y.state t).lam ρ * x)) ((y.state t).lam ρ * x) := by
      rcases (hctx.τ_mem t ht).1.eq_or_lt with h0 | hpos
      · have heq : T (y.τ t) = T₀ := funext fun X => by rw [← h0, hctx.sol.initial_T X]
        unfold dSpace; rw [heq]
        exact (hT₀_C1.differentiable one_ne_zero ((y.state t).lam ρ * x)).hasDerivAt
      · exact ((hctx.sol.contDiffSpace_T (y.τ t) ⟨hpos, (hctx.τ_mem t ht).2⟩).differentiable (by simp) _).hasDerivAt
    have h1 := ((hT_d.comp x ((hasDerivAt_id' x).const_mul ((y.state t).lam ρ))).sub_const ((y.state t).Theta ρ)).const_mul (y.state t).q
    refine h1.congr_deriv ?_; ring
  have hprof_d : ∀ t ∈ Icc s₀ s₁, ∀ x : ℝ,
      HasDerivAt (profF ν (y.β t)) (profF' ν (y.β t) x) x ∧ HasDerivAt (profW ν (y.β t)) (profW' ν (y.β t) x) x := by
    intro t ht x
    have h := (hsm ν hν (y.β t) (hβsm_all t ht)).1 x
    exact ⟨h.1, h.2.2.1⟩
  have hdu_has : ∀ t ∈ Icc s₀ s₁, ∀ x : ℝ,
      HasDerivAt (u t) ((y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * x) -
        profF' ν (y.β t) x) x := fun t ht x => (hdΦ_has t ht x).sub (hprof_d t ht x).1
  have hdv_has : ∀ t ∈ Icc s₀ s₁, ∀ x : ℝ,
      HasDerivAt (v t) ((y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * x) -
        profW' ν (y.β t) x) x := fun t ht x => ((hdT_has t ht x).sub (hprof_d t ht x).2).add_const _
  -- Joint continuity of `dSpace Φ, dSpace u, dSpace v` on `D`
  have hdΦ_c : ContinuousOn (Function.uncurry (dSpace Φ)) D := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * ν * (y.state p.1).lam ρ *
        dSpace F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) D :=
      (((hq_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1).mul continuousOn_const).mul
        (hlam_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1)).mul
        (continuousOn_uncurry_comp (g := dSpace F) hdF_c hmap_phys hmap_phys_mem)
    exact h1.congr fun p hp => (hdΦ_has p.1 hp.1 p.2).deriv
  have hdu_c : ContinuousOn (Function.uncurry (dSpace u)) D := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * ν * (y.state p.1).lam ρ *
        dSpace F (y.τ p.1) ((y.state p.1).lam ρ * p.2) - profF' ν (y.β p.1) p.2) D :=
      ((((hq_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1).mul continuousOn_const).mul
        (hlam_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1)).mul
        (continuousOn_uncurry_comp (g := dSpace F) hdF_c hmap_phys hmap_phys_mem)).sub
        (continuousOn_uncurry_comp (g := profF' ν) hJF' hmap_prof hmap_prof_mem)
    exact h1.congr fun p hp => (hdu_has p.1 hp.1 p.2).deriv
  have hdv_c : ContinuousOn (Function.uncurry (dSpace v)) D := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * (y.state p.1).lam ρ *
        dSpace T (y.τ p.1) ((y.state p.1).lam ρ * p.2) - profW' ν (y.β p.1) p.2) D :=
      (((hq_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1).mul
        (hlam_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1)).mul
        (continuousOn_uncurry_comp (g := dSpace T) hdT_c hmap_phys hmap_phys_mem)).sub
        (continuousOn_uncurry_comp (g := profW' ν) hJW' hmap_prof hmap_prof_mem)
    exact h1.congr fun p hp => (hdv_has p.1 hp.1 p.2).deriv
  -- Spatial `C²` on `Ioo 0 Xmax` for `t ∈ Ioo s₀ s₁`
  have hC2_all : ∀ t ∈ Ioo s₀ s₁, ContDiffOn ℝ 2 (v t) (Ioo 0 Xmax) ∧ ContDiffOn ℝ 2 (Φ t) (Ioo 0 Xmax) := by
    intro t ht
    have hτo := hctx.τ_mem_Ioo ht
    have hF2 : ContDiff ℝ 2 (F (y.τ t)) := hctx.sol.contDiffSpace_F (y.τ t) hτo
    have hT2 : ContDiff ℝ 2 (T (y.τ t)) := hctx.sol.contDiffSpace_T (y.τ t) hτo
    have hW2 : ContDiff ℝ 2 (profW ν (y.β t)) :=
      (hsm ν hν (y.β t) (hβsm_all t (Ioo_subset_Icc_self ht))).2.2.of_le (by simp)
    have hlin : ContDiff ℝ 2 (fun z : ℝ => (y.state t).lam ρ * z) := contDiff_const.mul contDiff_id
    constructor
    · exact (((contDiff_const.mul ((hT2.comp hlin).sub contDiff_const)).sub hW2).add contDiff_const).contDiffOn
    · exact (contDiff_const.mul (hF2.comp hlin)).contDiffOn
  -- `dSpace2 v, dSpace2 Φ` continuous on `Do`
  have hd2Φ_c : ContinuousOn (Function.uncurry (dSpace2 Φ)) Do := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * ν * (y.state p.1).lam ρ ^ 2 *
        dSpace2 F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) Do :=
      ((((hq_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Do) => (hDo_sub hp).1).mul continuousOn_const).mul
        ((hlam_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Do) => (hDo_sub hp).1).pow 2)).mul
        (continuousOn_uncurry_comp (g := dSpace2 F) hctx.sol.contDeriv_F.2.2 (hmap_phys.mono hDo_sub) hmap_phys_o))
    refine h1.congr fun p hp => ?_
    have ht_cc := (hDo_sub hp).1
    have hfun : deriv (Φ p.1) = fun z => (y.state p.1).q * ν * (y.state p.1).lam ρ *
        dSpace F (y.τ p.1) ((y.state p.1).lam ρ * z) := funext fun z => (hdΦ_has p.1 ht_cc z).deriv
    have hF2 := hctx.sol.contDiffSpace_F (y.τ p.1) (hctx.τ_mem_Ioo hp.1)
    have hdF_d : HasDerivAt (dSpace F (y.τ p.1)) (dSpace2 F (y.τ p.1) ((y.state p.1).lam ρ * p.2))
        ((y.state p.1).lam ρ * p.2) := by
      have h1' : ContDiff ℝ 1 (dSpace F (y.τ p.1)) := by
        have h' : dSpace F (y.τ p.1) = fun z => fderiv ℝ (F (y.τ p.1)) z 1 := funext fun z =>
          ((hF2.differentiable (by simp)).differentiableAt (x := z)).hasFDerivAt.hasDerivAt.deriv
        rw [h']
        exact (hF2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      exact (h1'.differentiable one_ne_zero _).hasDerivAt
    have hd : HasDerivAt (fun z => (y.state p.1).q * ν * (y.state p.1).lam ρ *
          dSpace F (y.τ p.1) ((y.state p.1).lam ρ * z))
        ((y.state p.1).q * ν * (y.state p.1).lam ρ ^ 2 *
          dSpace2 F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) p.2 := by
      have h := (hdF_d.comp p.2 ((hasDerivAt_id' p.2).const_mul ((y.state p.1).lam ρ))).const_mul
        ((y.state p.1).q * ν * (y.state p.1).lam ρ)
      refine h.congr_deriv ?_; ring
    change deriv (deriv (Φ p.1)) p.2 = _; rw [hfun, hd.deriv]
  have hd2v_c : ContinuousOn (Function.uncurry (dSpace2 v)) Do := by
    -- `w''(x) = a * x * w'(x) + 2 * a - profR` from `prof_physODE_and_smooth`!
    have hE_c : ContinuousOn (fun p : ℝ × ℝ => profEvalE ν (y.β p.1) p.2) D :=
      Real.continuous_exp.comp_continuousOn hw_c
    have hR_c : ContinuousOn (fun p : ℝ × ℝ => profR canonK canonK' ν (y.β p.1) p.2) D :=
      ((continuousOn_const (c := ν⁻¹).mul hE_c).mul hf_c).congr fun p hp => by
        simp only [Pi.mul_apply, Function.uncurry]; unfold profR profEvalE profW profF; rw [abs_of_nonneg hp.2.1, one_div]
    have hw''_c : ContinuousOn (fun p : ℝ × ℝ => refA ν (y.β p.1) * p.2 * profW' ν (y.β p.1) p.2 +
        2 * refA ν (y.β p.1) - profR canonK canonK' ν (y.β p.1) p.2) D :=
      (((ha_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1).mul continuousOn_snd).mul
        (continuousOn_uncurry_comp (g := profW' ν) hJW' hmap_prof hmap_prof_mem)).add
        (continuousOn_const.mul (ha_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1)) |>.sub hR_c
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * (y.state p.1).lam ρ ^ 2 *
        dSpace2 T (y.τ p.1) ((y.state p.1).lam ρ * p.2) -
        (refA ν (y.β p.1) * p.2 * profW' ν (y.β p.1) p.2 + 2 * refA ν (y.β p.1) -
          profR canonK canonK' ν (y.β p.1) p.2)) Do :=
      (((hq_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Do) => (hDo_sub hp).1).mul
        ((hlam_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Do) => (hDo_sub hp).1).pow 2)).mul
        (continuousOn_uncurry_comp (g := dSpace2 T) hctx.sol.contDeriv_T.2.2 (hmap_phys.mono hDo_sub) hmap_phys_o)).sub
        (hw''_c.mono hDo_sub)
    refine h1.congr fun p hp => ?_
    have ht_cc := (hDo_sub hp).1
    have hfun : deriv (v p.1) = fun z => (y.state p.1).q * (y.state p.1).lam ρ *
        dSpace T (y.τ p.1) ((y.state p.1).lam ρ * z) - profW' ν (y.β p.1) z :=
      funext fun z => (hdv_has p.1 ht_cc z).deriv
    have hT2 := hctx.sol.contDiffSpace_T (y.τ p.1) (hctx.τ_mem_Ioo hp.1)
    have hdT_d : HasDerivAt (dSpace T (y.τ p.1)) (dSpace2 T (y.τ p.1) ((y.state p.1).lam ρ * p.2))
        ((y.state p.1).lam ρ * p.2) := by
      have h1' : ContDiff ℝ 1 (dSpace T (y.τ p.1)) := by
        have h' : dSpace T (y.τ p.1) = fun z => fderiv ℝ (T (y.τ p.1)) z 1 := funext fun z =>
          ((hT2.differentiable (by simp)).differentiableAt (x := z)).hasFDerivAt.hasDerivAt.deriv
        rw [h']
        exact (hT2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      exact (h1'.differentiable one_ne_zero _).hasDerivAt
    have hd1 : HasDerivAt (fun z => (y.state p.1).q * (y.state p.1).lam ρ *
          dSpace T (y.τ p.1) ((y.state p.1).lam ρ * z))
        ((y.state p.1).q * (y.state p.1).lam ρ ^ 2 *
          dSpace2 T (y.τ p.1) ((y.state p.1).lam ρ * p.2)) p.2 := by
      have h := (hdT_d.comp p.2 ((hasDerivAt_id' p.2).const_mul ((y.state p.1).lam ρ))).const_mul
        ((y.state p.1).q * (y.state p.1).lam ρ)
      refine h.congr_deriv ?_; ring
    have hode := ((hsm ν hν (y.β p.1) (hβsm_all p.1 ht_cc)).1 p.2).2.2.2
    have hR_eq : profR canonK canonK' ν (y.β p.1) p.2 = ν⁻¹ * profEvalE ν (y.β p.1) p.2 * profF ν (y.β p.1) p.2 := by
      unfold profR profEvalE profW profF; rw [abs_of_nonneg (Ioo_subset_Icc_self hp.2).1, one_div]
    have hd2 : HasDerivAt (profW' ν (y.β p.1))
        (refA ν (y.β p.1) * p.2 * profW' ν (y.β p.1) p.2 + 2 * refA ν (y.β p.1) -
          profR canonK canonK' ν (y.β p.1) p.2) p.2 := by
      refine hode.congr_deriv ?_; rw [hR_eq]; unfold profEvalE; ring
    have hsub : HasDerivAt (fun z => (y.state p.1).q * (y.state p.1).lam ρ *
          dSpace T (y.τ p.1) ((y.state p.1).lam ρ * z) - profW' ν (y.β p.1) z)
        ((y.state p.1).q * (y.state p.1).lam ρ ^ 2 *
          dSpace2 T (y.τ p.1) ((y.state p.1).lam ρ * p.2) -
          (refA ν (y.β p.1) * p.2 * profW' ν (y.β p.1) p.2 + 2 * refA ν (y.β p.1) -
            profR canonK canonK' ν (y.β p.1) p.2)) p.2 := hd1.sub hd2
    change deriv (deriv (v p.1)) p.2 = _; rw [hfun, hsub.deriv]
  -- Exact PDEs on `Do` from `coldtraj_raw_of_chartCtx`, plus joint continuity of `dTime v, dTime Φ` on `Do`
  have hpde_raw : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 Xmax,
      HasDerivAt (fun r => v r x) (dTime v t x) t ∧ HasDerivAt (fun r => Φ r x) (dTime Φ t x) t ∧
      dTime v t x = dSpace2 v t x - y.aEffWithin ν s₀ s₁ t * x * dSpace v t x +
        ((y.state t).eps ν ρ * v t x +
          ν⁻¹ * (profEvalE ν (y.β t) x * Real.exp (lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x))) *
            Real.exp (v t x + QBf (ρ : ℝ) ((y.state t).B ρ) ((y.state t).yh ν x + v t x) -
              QBf (ρ : ℝ) ((y.state t).B ρ) ((y.state t).yh ν x)) * Φ t x +
          (-(profR canonK canonK' ν (y.β t) x) -
            (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
            (y.state t).eps ν ρ * (y.state t).yh ν x +
            y.cVelWithin ν s₀ s₁ t * refFaV ν (y.β t) x)) ∧
      dTime Φ t x = ν * dSpace2 Φ t x - y.aEffWithin ν s₀ s₁ t * x * dSpace Φ t x +
        ((y.state t).eps ν ρ -
          profEvalE ν (y.β t) x * Real.exp (v t x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + v t x))) *
          Φ t x := by
    intro t ht x hx
    have hR := hraw hν hρ hctx t ht (hβraw_all t (Ioo_subset_Icc_self ht)) x
    have hdtΦ : HasDerivAt (fun r => Φ r x) (dTime Φ t x) t := by
      have h := hR.1.2.2; unfold dTime; rw [h.deriv]; exact h
    have hdtv : HasDerivAt (fun r => v r x) (dTime v t x) t := by
      have h := hR.2.2.1.2.2; unfold dTime; rw [h.deriv]; exact h
    refine ⟨hdtv, hdtΦ, ?_, ?_⟩
    · have hv_eq := hR.2.2.1.2.2.deriv
      have hR_eq : profR canonK canonK' ν (y.β t) x = ν⁻¹ * profEvalE ν (y.β t) x * profF ν (y.β t) x := by
        unfold profR profEvalE profW profF; rw [abs_of_nonneg hx.1.le, one_div]
      have hℜ : rawReactRem ν ρ F T (y.state t) x =
          profEvalE ν (y.β t) x * Real.exp (v t x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + v t x)) * Φ t x -
          profEvalE ν (y.β t) x * profF ν (y.β t) x := by
        have hβeq : (y.state t).β = y.β t := rfl
        unfold rawReactRem ChartState.rawZu; dsimp only [v, Φ]; unfold ChartState.fullFuel
        rw [hβeq, add_comm ((y.state t).yh ν x)]; ring
      have hexp_cancel : Real.exp (lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x)) *
          Real.exp (v t x + QBf (ρ : ℝ) ((y.state t).B ρ) ((y.state t).yh ν x + v t x) -
            QBf (ρ : ℝ) ((y.state t).B ρ) ((y.state t).yh ν x)) =
          Real.exp (v t x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + v t x)) := by
        rw [← Real.exp_add, lawQB_eq_QBf, lawQB_eq_QBf]; congr 1; ring
      change deriv (fun r => v r x) t = _
      rw [hv_eq, hℜ, hR_eq]
      dsimp only [dSpace, dSpace2]
      calc deriv (deriv (v t)) x - y.aEffWithin ν s₀ s₁ t * x * deriv (v t) x + (y.state t).eps ν ρ * v t x +
              y.cVelWithin ν s₀ s₁ t * refFaV ν (y.β t) x + (y.state t).eps ν ρ * (y.state t).yh ν x -
              (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
              ν⁻¹ * (profEvalE ν (y.β t) x * Real.exp (v t x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + v t x)) * Φ t x -
                profEvalE ν (y.β t) x * profF ν (y.β t) x)
          = deriv (deriv (v t)) x - y.aEffWithin ν s₀ s₁ t * x * deriv (v t) x +
              ((y.state t).eps ν ρ * v t x +
                ν⁻¹ * profEvalE ν (y.β t) x *
                  Real.exp (v t x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + v t x)) * Φ t x +
                (-(ν⁻¹ * profEvalE ν (y.β t) x * profF ν (y.β t) x) -
                  (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
                  (y.state t).eps ν ρ * (y.state t).yh ν x +
                  y.cVelWithin ν s₀ s₁ t * refFaV ν (y.β t) x)) := by ring
        _ = _ := by rw [← hexp_cancel]; ring
    · exact hR.1.2.2.deriv
  -- Joint continuity of `dTime v` and `dTime Φ` on `Do` directly from the PDE RHS!
  have hQB_c : ContinuousOn (fun p : ℝ × ℝ => lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + v p.1 p.2)) D := by
    have hyh_c : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).yh ν p.2) D :=
      hw_c.sub (hWh_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1)
    have hB_D : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).B ρ) D :=
      hB_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1
    have harg_c : ContinuousOn (fun p : ℝ × ℝ => 1 + ((y.state p.1).yh ν p.2 + v p.1 p.2) /
        ((ρ : ℝ) * (y.state p.1).B ρ)) D :=
      continuousOn_const.add ((hyh_c.add hv_c).div (continuousOn_const.mul hB_D)
        fun p hp => (mul_pos hρ0 (B_pos_of_pos hρ (lt_trans zero_lt_one (hβ1_all p.1 hp.1)) (hK0_all p.1 hp.1))).ne')
    exact (hB_D.mul ((harg_c.pow ρ).sub continuousOn_const)).sub (hyh_c.add hv_c)
  have hE_c : ContinuousOn (fun p : ℝ × ℝ => profEvalE ν (y.β p.1) p.2) D :=
    Real.continuous_exp.comp_continuousOn hw_c
  have hAb_c : ContinuousOn (fun p : ℝ × ℝ => profEvalE ν (y.β p.1) p.2 *
      Real.exp (v p.1 p.2 + lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + v p.1 p.2))) D :=
    hE_c.mul (Real.continuous_exp.comp_continuousOn (hv_c.add hQB_c))
  have hdtΦ_c : ContinuousOn (Function.uncurry (dTime Φ)) Do := by
    have hrhs : ContinuousOn (fun p : ℝ × ℝ => ν * dSpace2 Φ p.1 p.2 -
        y.aEffWithin ν s₀ s₁ p.1 * p.2 * dSpace Φ p.1 p.2 +
        ((y.state p.1).eps ν ρ - profEvalE ν (y.β p.1) p.2 *
          Real.exp (v p.1 p.2 + lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + v p.1 p.2))) * Φ p.1 p.2) Do :=
      ((continuousOn_const.mul hd2Φ_c).sub
        (((haeff_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Do) => (hDo_sub hp).1).mul continuousOn_snd).mul
          (hdΦ_c.mono hDo_sub))).add
        (((hε_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Do) => (hDo_sub hp).1).sub
          (hAb_c.mono hDo_sub)).mul (hΦ_c.mono hDo_sub))
    exact hrhs.congr fun p hp => (hpde_raw p.1 hp.1 p.2 hp.2).2.2.2
  have hdtv_c : ContinuousOn (Function.uncurry (dTime v)) Do := by
    have hR_c : ContinuousOn (fun p : ℝ × ℝ => profR canonK canonK' ν (y.β p.1) p.2) D :=
      ((continuousOn_const (c := ν⁻¹).mul hE_c).mul hf_c).congr fun p hp => by
        simp only [Pi.mul_apply, Function.uncurry]; unfold profR profEvalE profW profF; rw [abs_of_nonneg hp.2.1, one_div]
    have hFaV_c : ContinuousOn (fun p : ℝ × ℝ => refFaV ν (y.β p.1) p.2) D :=
      ((continuousOn_snd.mul (continuousOn_uncurry_comp (g := profW' ν) hJW' hmap_prof hmap_prof_mem)).neg).sub
        continuousOn_const
    have hyh_c : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).yh ν p.2) D :=
      hw_c.sub (hWh_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ D) => hp.1)
    have hSdotV_c : ContinuousOn (fun p : ℝ × ℝ => refSdotV ν (y.β p.1) p.2) Do :=
      continuousOn_uncurry_comp (g := refSdotV ν) hJSV (hmap_prof.mono hDo_sub) hmap_prof_o
    have hrhs : ContinuousOn (fun p : ℝ × ℝ => dSpace2 v p.1 p.2 -
        y.aEffWithin ν s₀ s₁ p.1 * p.2 * dSpace v p.1 p.2 +
        ((y.state p.1).eps ν ρ * v p.1 p.2 +
          ν⁻¹ * (profEvalE ν (y.β p.1) p.2 *
            Real.exp (v p.1 p.2 + lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + v p.1 p.2))) * Φ p.1 p.2 +
          (-(profR canonK canonK' ν (y.β p.1) p.2) -
            (y.state p.1).speedE ν ρ * refSdotV ν (y.β p.1) p.2 +
            (y.state p.1).eps ν ρ * (y.state p.1).yh ν p.2 +
            y.cVelWithin ν s₀ s₁ p.1 * refFaV ν (y.β p.1) p.2))) Do :=
      (hd2v_c.sub (((haeff_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Do) => (hDo_sub hp).1).mul continuousOn_snd).mul
        (hdv_c.mono hDo_sub))).add
        ((((hε_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Do) => (hDo_sub hp).1).mul (hv_c.mono hDo_sub)).add
          ((continuousOn_const.mul (hAb_c.mono hDo_sub)).mul (hΦ_c.mono hDo_sub))).add
          ((((hR_c.mono hDo_sub).neg.sub
            ((he_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Do) => (hDo_sub hp).1).mul hSdotV_c)).add
            ((hε_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Do) => (hDo_sub hp).1).mul (hyh_c.mono hDo_sub))).add
            ((hc_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Do) => (hDo_sub hp).1).mul (hFaV_c.mono hDo_sub))))
    refine hrhs.congr fun p hp => ?_
    have h1 := (hpde_raw p.1 hp.1 p.2 hp.2).2.2.1
    have hexp_cancel : Real.exp (lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2)) *
        Real.exp (v p.1 p.2 + QBf (ρ : ℝ) ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + v p.1 p.2) -
          QBf (ρ : ℝ) ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2)) =
        Real.exp (v p.1 p.2 + lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + v p.1 p.2)) := by
      rw [← Real.exp_add, lawQB_eq_QBf, lawQB_eq_QBf]; congr 1; ring
    dsimp only [Function.uncurry]
    rw [h1]
    have hterm : ν⁻¹ * (profEvalE ν (y.β p.1) p.2 * Real.exp (lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2))) *
        Real.exp (v p.1 p.2 + QBf (ρ : ℝ) ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + v p.1 p.2) -
          QBf (ρ : ℝ) ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2)) * Φ p.1 p.2 =
        ν⁻¹ * (profEvalE ν (y.β p.1) p.2 *
          Real.exp (v p.1 p.2 + lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + v p.1 p.2))) * Φ p.1 p.2 := by
      rw [← hexp_cancel]; ring
    rw [hterm]
  exact ⟨haeff_c, hε_c, hlam_c, hWh_c, hB_c, hu_c, hv_c, hΦ_c, hdu_c, hdv_c, hdΦ_c, hd2v_c, hw_c,
    hC2_all,
    fun t ht x _ => ⟨by rw [(hdu_has t ht x).deriv]; exact hdu_has t ht x,
      by rw [(hdv_has t ht x).deriv]; exact hdv_has t ht x,
      by rw [(hdΦ_has t ht x).deriv]; exact hdΦ_has t ht x⟩,
    fun t ht x hx => ⟨(hpde_raw t ht x hx).1, (hpde_raw t ht x hx).2.1⟩,
    hdtv_c, hdtΦ_c,
    fun t ht x hx => ⟨(hpde_raw t ht x hx).2.2.1, (hpde_raw t ht x hx).2.2.2⟩⟩

/-! ### Section 3: Constructing `SlowChart` and `HotFuelChart` on subintervals `[s₀, t₁]` -/

set_option maxHeartbeats 1200000 in
/-- Instantiates `HotTempGradient.SlowChart` on any subinterval `[s₀, t₁]` (`t₁ ∈ Ioo s₀ s₁`)
for `δ_eff(t) := Q.eval (a t) * deltaScale M₀ ρ (a t) (y.β t)` and clamped `aeff_ext`. -/
lemma chart_to_slowChart {ν : ℝ} {ρ : ℕ} {Kminus Kplus R : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (hR : 0 < R) (M₀ Ng Q : PosPoly) :
    ∃ (Cl βslow : ℝ), 0 ≤ Cl ∧ 1 < βslow ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ t₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        βslow ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        t₁ ∈ Ioo s₀ s₁ →
        let a : ℝ → ℝ := fun t => (y.state t).a ν
        let P : ℝ → ℝ := fun t => (y.state t).P ν
        let δ_eff : ℝ → ℝ := fun t => Q.eval (a t) * deltaScale M₀ ρ (a t) (y.β t)
        let Ξ : ℝ → ℝ := fun t => (y.state t).Xi ρ R
        let aeff_ext : ℝ → ℝ := fun t => y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t))
        let e : ℝ → ℝ := fun t => (y.state t).speedE ν ρ
        SlowChart s₀ t₁ Cl a P δ_eff Ξ aeff_ext e ∧
        Continuous aeff_ext ∧
        (∀ t ∈ Icc s₀ t₁, aeff_ext t = y.aEffWithin ν s₀ s₁ t) ∧
        (∀ t ∈ Icc s₀ t₁, 4 ≤ Ξ t ∧ Real.exp ((y.state t).B ρ / 4) ≤ Ξ t) ∧
        (∀ t ∈ Icc s₀ t₁, P t ≤ 4 * √(a t) * Real.exp (a t / 2)) := by
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hp_lt2 : pExp ρ ≤ 2 := by
    unfold pExp
    have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨βe, hβe, he_sm⟩ := posPoly_refA_mul_rpow_neg_le Ng (show 0 < pExp ρ by linarith) one_pos
  obtain ⟨Q_c, hQc_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = Ng.eval a * M₀.eval a :=
    ⟨Ng.mul M₀, fun a => PosPoly.eval_mul _ _ _⟩
  obtain ⟨βc, hβc, hc_sm⟩ := posPoly_refA_mul_rpow_neg_le Q_c (show 0 < pExp ρ - 1 by linarith) one_pos
  -- Large `β` so `calW β + 2 - B ≤ -B / 2` and `exp(B / 4) ≥ max 4 (4 / R)` (i.e. `R / lam ≥ max 4 (exp(B/4))`)
  have hB_big : ∃ βB > 1, ∀ β ≥ βB, ∀ K ∈ Icc (Kminus / 2) Kplus,
      let B := chartB ρ β K
      calW β + 2 + 2 * |Real.log R| ≤ B / 2 ∧ 4 ≤ Real.exp (B / 4) := by
    have hcK : 0 < (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ := by
      have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
      have hKp0 : 0 < Kplus := lt_of_lt_of_le hKm hKmp
      positivity
    set cK := (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ
    obtain ⟨β1, hβ1, h1⟩ := posPoly_refA_mul_rpow_neg_le (PosPoly.const 1 one_pos)
      (show 0 < pExp ρ - 1 by linarith) (show 0 < cK / 16 by positivity)
    set βB := max (max β1 (Real.exp 20)) (max ((16 * (2 + 2 * |Real.log R| + 16) / cK) ^ (1 / pExp ρ) + 2) 100)
    refine ⟨βB, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 100) (le_trans (le_max_right _ _) (le_max_right _ _)),
      fun β hβ K hK => ?_⟩
    have hβ100 : 100 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
    have hβe20 : Real.exp 20 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
    have hB_lo : cK * β ^ pExp ρ ≤ chartB ρ β K := by
      have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
      have hKp0 : 0 < Kplus := lt_of_lt_of_le hKm hKmp
      have h1 := (chartB_bounds hρ hKm hK.1 hK.2 (by linarith : 0 < β)).1
      have hrew : (β / ((ρ : ℝ) * Kplus)) ^ pExp ρ = cK * β ^ pExp ρ := by
        rw [show β / ((ρ : ℝ) * Kplus) = (1 / ((ρ : ℝ) * Kplus)) * β by ring,
          Real.mul_rpow (by positivity) (by linarith)]
      rwa [hrew] at h1
    have hlogβ : 20 ≤ Real.log β := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) hβe20
    have hlog_le_β : Real.log β ≤ β := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hcalW : calW β ≤ 4 * Real.log β := by
      unfold calW
      have : Real.log (Real.log β) ≤ Real.log β :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      linarith
    have h16 : 16 * (2 + 2 * |Real.log R| + 16) ≤ cK * β ^ pExp ρ := by
      have hbase : (16 * (2 + 2 * |Real.log R| + 16) / cK) ^ (1 / pExp ρ) ≤ β := by
        have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ; linarith
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase (by linarith : 0 ≤ pExp ρ)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : pExp ρ ≠ 0), Real.rpow_one] at hpow
      have := mul_le_mul_of_nonneg_left hpow hcK.le
      rwa [mul_div_cancel₀ _ hcK.ne'] at this
    have hlog_bd : 4 * Real.log β ≤ cK * β ^ pExp ρ / 4 := by
      have hβ1' : β1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
      have hle := h1 ν hν β hβ1'
      simp only [PosPoly.eval_const, one_mul] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos (by linarith : 0 < β) (pExp ρ)).le
      rw [← Real.rpow_add (by linarith : 0 < β), show -(pExp ρ - 1) + pExp ρ = 1 by ring, Real.rpow_one] at hmul
      linarith
    have hB_ge : 16 ≤ chartB ρ β K := by
      have : 16 * 16 ≤ cK * β ^ pExp ρ := by linarith [abs_nonneg (Real.log R)]
      linarith
    constructor
    · linarith [abs_nonneg (Real.log R)]
    · have h4 : (4 : ℝ) ≤ Real.exp 4 := by
        have := Real.add_one_le_exp (4 : ℝ); linarith
      exact h4.trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨βB, hβB, hB_est⟩ := hB_big
  set Cl : ℝ := 4 * ((Q.deg : ℝ) + (M₀.deg : ℝ)) + 10
  set βslow : ℝ := max (max (max βS βCF) (max βe βc)) (max βB 100)
  have hβslow_gt1 : 1 < βslow := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 100) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Cl, βslow, by positivity, hβslow_gt1, fun F₀ T₀ F T τmax y s₀ s₁ t₁ hctx hβ₀ hH1 ht₁ => ?_⟩
  have hsub : Icc s₀ t₁ ⊆ Icc s₀ s₁ := Icc_subset_Icc_right ht₁.2.le
  have hsubO : Ioc s₀ t₁ ⊆ Ioo s₀ s₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
  -- Monotonicity `β(t) ≥ β(s₀) ≥ βslow`
  have hpath : ChartPathCtx ν ρ y s₀ s₁ :=
    ⟨hctx.s₀_lt_s₁, hctx.β_gt_one, hctx.K_pos, hctx.denom_pos, hctx.deriv_β, hctx.deriv_K, hctx.contDiff_h⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βslow ≤ y.β t := fun t ht =>
    hβ₀.trans (ChartPathCtx.β_ge_initial hpath (fun r hr => (hH1 r hr).2.2.1) ht)
  have hβS_all : ∀ t ∈ Icc s₀ s₁, βS ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (hβ_ge t ht)
  have hβCF_all : ∀ t ∈ Icc s₀ s₁, βCF ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (hβ_ge t ht)
  have hβe_all : ∀ t ∈ Icc s₀ s₁, βe ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (hβ_ge t ht)
  have hβc_all : ∀ t ∈ Icc s₀ s₁, βc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (hβ_ge t ht)
  have hβB_all : ∀ t ∈ Icc s₀ s₁, βB ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hβ_ge t ht)
  -- Continuity of chart functions on `Icc s₀ s₁`
  have hβ_c : ContinuousOn y.β (Icc s₀ s₁) := fun t ht => (hctx.deriv_β t ht).continuousWithinAt
  have hK_c : ContinuousOn y.K (Icc s₀ s₁) := fun t ht => (hctx.deriv_K t ht).continuousWithinAt
  have hh_c : ContinuousOn y.h (Icc s₀ s₁) := hctx.contDiff_h.continuousOn
  have hh'_c : ContinuousOn (derivWithin y.h (Icc s₀ s₁)) (Icc s₀ s₁) :=
    hctx.contDiff_h.continuousOn_derivWithin (uniqueDiffOn_Icc hctx.s₀_lt_s₁) le_rfl
  have ha_c : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ s₁) := fun t ht =>
    (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_c t ht)
  have hP_c : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s₁) := fun t ht =>
    (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_c t ht)
  have hA_c : ContinuousOn (fun t => (y.state t).A) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hh_c)
  have hb_c : ContinuousOn (fun t => (y.state t).b) (Icc s₀ s₁) :=
    (hA_c.sub continuousOn_const).div_const 2
  have haeff_c : ContinuousOn (y.aEffWithin ν s₀ s₁) (Icc s₀ s₁) :=
    ha_c.add (((continuousOn_const.mul ha_c).mul hb_c).sub hh'_c)
  have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) := by
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
    have h1 : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc s₀ s₁) :=
      hβ_c.div (continuousOn_const.mul hK_c) fun t ht => (mul_pos hρ0 (hctx.K_pos t ht)).ne'
    exact h1.rpow_const fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht)) (mul_pos hρ0 (hctx.K_pos t ht))).ne'
  have hcalW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) :=
    ContinuousOn.add (continuousOn_const.mul (hβ_c.log fun t ht => (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne'))
      (continuousOn_const.mul ((hβ_c.log fun t ht => (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne').log fun t ht =>
        (Real.log_pos (hctx.β_gt_one t ht)).ne'))
  have hlam_c : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (((hcalW_c.sub hB_c).div_const 2).add hh_c)
  have hΞ_c : ContinuousOn (fun t => (y.state t).Xi ρ R) (Icc s₀ s₁) :=
    continuousOn_const.div hlam_c fun t _ => (Real.exp_pos _).ne'
  have hδ_c : ContinuousOn (fun t => Q.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) (Icc s₀ s₁) :=
    (Q.continuous_eval.comp_continuousOn ha_c).mul
      ((M₀.continuous_eval.comp_continuousOn ha_c).mul
        (hβ_c.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne'))
  -- Clamped globally continuous `aeff_ext`
  have hclamp_map : MapsTo (fun t : ℝ => max s₀ (min s₁ t)) univ (Icc s₀ s₁) := fun t _ =>
    ⟨le_max_left _ _, max_le hctx.s₀_lt_s₁.le (min_le_left _ _)⟩
  have haeff_ext_c : Continuous (fun t => y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t))) :=
    continuousOn_univ.mp
      (haeff_c.comp (continuous_const.max (continuous_const.min continuous_id)).continuousOn hclamp_map)
  have haeff_ext_eq : ∀ t ∈ Icc s₀ t₁, y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t)) = y.aEffWithin ν s₀ s₁ t := by
    intro t ht
    have h1 := hsub ht
    rw [min_eq_right h1.2, max_eq_right h1.1]
  -- `SlowChart` verification on `[s₀, t₁]`
  have hSlow : SlowChart s₀ t₁ Cl (fun t => (y.state t).a ν) (fun t => (y.state t).P ν)
      (fun t => Q.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t))
      (fun t => (y.state t).Xi ρ R) (fun t => y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t)))
      (fun t => (y.state t).speedE ν ρ) := by
    refine ⟨hP_c.mono hsub, ?_, ha_c.mono hsub, ?_, hδ_c.mono hsub, ?_, hΞ_c.mono hsub, ?_, ?_⟩
    · -- `Pd`
      intro t ht
      have hto := hsubO ht
      have htc := Ioo_subset_Icc_self hto
      have hSt := hS ν hν (y.β t) (hβS_all t htc)
      have hdβ := hctx.hasDerivAt_β hto
      have hdP := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1.comp t hdβ
      refine ⟨deriv (refP ν) (y.β t) * ((y.state t).speedE ν ρ * y.β t), hdP, ?_⟩
      have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by linarith [hctx.β_gt_one t htc]) hSt.2.2.2.2.2.1
      have he0 : 0 ≤ (y.state t).speedE ν ρ := (hH1 t htc).2.2.1
      have hrew : deriv (refP ν) (y.β t) * ((y.state t).speedE ν ρ * y.β t) / (y.state t).P ν =
          (y.β t * deriv (refP ν) (y.β t) / (y.state t).P ν) * (y.state t).speedE ν ρ := by ring
      rw [hrew, abs_mul, abs_of_nonneg he0, abs_div, abs_of_pos hP0]
      have hle : |y.β t * deriv (refP ν) (y.β t)| / (y.state t).P ν ≤ 21 / 10 := by
        rw [div_le_iff₀ hP0]; exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact mul_le_mul_of_nonneg_right (hle.trans (by dsimp only [Cl]; linarith [Nat.cast_nonneg (α := ℝ) Q.deg, Nat.cast_nonneg (α := ℝ) M₀.deg])) he0
    · -- `ad`
      intro t ht
      have hto := hsubO ht
      have htc := Ioo_subset_Icc_self hto
      have hSt := hS ν hν (y.β t) (hβS_all t htc)
      have hda := hSt.2.2.2.2.2.2.2.2.1.comp t (hctx.hasDerivAt_β hto)
      refine ⟨deriv (refA ν) (y.β t) * ((y.state t).speedE ν ρ * y.β t), hda, ?_⟩
      have he0 : 0 ≤ (y.state t).speedE ν ρ := (hH1 t htc).2.2.1
      have hrew : deriv (refA ν) (y.β t) * ((y.state t).speedE ν ρ * y.β t) =
          (y.β t * deriv (refA ν) (y.β t)) * (y.state t).speedE ν ρ := by ring
      rw [hrew, abs_mul, abs_of_nonneg he0, abs_of_pos (by linarith [hSt.2.2.2.2.2.2.2.2.2.1])]
      exact mul_le_mul_of_nonneg_right (hSt.2.2.2.2.2.2.2.2.2.2.1.trans (by dsimp only [Cl]; linarith [Nat.cast_nonneg (α := ℝ) Q.deg, Nat.cast_nonneg (α := ℝ) M₀.deg])) he0
    · -- `δd`
      intro t ht
      have hto := hsubO ht
      have htc := Ioo_subset_Icc_self hto
      have hSt := hS ν hν (y.β t) (hβS_all t htc)
      have ha0 : 0 < (y.state t).a ν := by show 0 < refA ν (y.β t); linarith [hSt.1]
      have ha1 : 1 ≤ (y.state t).a ν := by show 1 ≤ refA ν (y.β t); linarith [hSt.1]
      have hβ0 : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t htc)
      have he0 : 0 ≤ (y.state t).speedE ν ρ := (hH1 t htc).2.2.1
      have hdβ := hctx.hasDerivAt_β hto
      have hda := hSt.2.2.2.2.2.2.2.2.1.comp t hdβ
      set a' := deriv (refA ν) (y.β t) * ((y.state t).speedE ν ρ * y.β t)
      have ha'_abs : |a'| ≤ 3 * (y.state t).speedE ν ρ := by
        have hrew : a' = (y.β t * deriv (refA ν) (y.β t)) * (y.state t).speedE ν ρ := by dsimp only [a']; ring
        rw [hrew, abs_mul, abs_of_nonneg he0, abs_of_pos (by linarith [hSt.2.2.2.2.2.2.2.2.2.1])]
        exact mul_le_mul_of_nonneg_right (by linarith [hSt.2.2.2.2.2.2.2.2.2.2.1]) he0
      have hdQ : HasDerivAt (fun r => Q.eval ((y.state r).a ν)) (Q.derivEval ((y.state t).a ν) * a') t :=
        (Q.hasDerivAt_eval _).comp t hda
      have hdM : HasDerivAt (fun r => M₀.eval ((y.state r).a ν)) (M₀.derivEval ((y.state t).a ν) * a') t :=
        (M₀.hasDerivAt_eval _).comp t hda
      have hdβp : HasDerivAt (fun r => (y.β r) ^ (1 - pExp ρ))
          ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ) * (y.state t).speedE ν ρ) t := by
        have h := hdβ.rpow_const (p := 1 - pExp ρ) (Or.inl hβ0.ne')
        refine h.congr_deriv ?_
        have hr : (y.β t) ^ (1 - pExp ρ - 1) * y.β t = (y.β t) ^ (1 - pExp ρ) := by
          rw [Real.rpow_sub_one hβ0.ne']; field_simp [hβ0.ne']
        calc ((y.state t).speedE ν ρ * y.β t) * (1 - pExp ρ) * y.β t ^ (1 - pExp ρ - 1)
            = (1 - pExp ρ) * (y.β t ^ (1 - pExp ρ - 1) * y.β t) * (y.state t).speedE ν ρ := by ring
          _ = (1 - pExp ρ) * y.β t ^ (1 - pExp ρ) * (y.state t).speedE ν ρ := by rw [hr]
      have hdΔ : HasDerivAt (fun r => deltaScale M₀ ρ ((y.state r).a ν) (y.β r))
          ((M₀.derivEval ((y.state t).a ν) * a') * (y.β t) ^ (1 - pExp ρ) +
            M₀.eval ((y.state t).a ν) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ) * (y.state t).speedE ν ρ)) t :=
        hdM.mul hdβp
      have hdδ := hdQ.mul hdΔ
      refine ⟨_, hdδ, ?_⟩
      have hQpos := Q.eval_pos ha0.le
      have hMpos := M₀.eval_pos ha0.le
      have hQder : Q.derivEval ((y.state t).a ν) ≤ (Q.deg : ℝ) * Q.eval ((y.state t).a ν) := by
        have h := Q.derivEval_div_eval_le ha0
        rw [div_le_iff₀ hQpos] at h
        exact h.trans (mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg _) ha1) hQpos.le)
      have hMder : M₀.derivEval ((y.state t).a ν) ≤ (M₀.deg : ℝ) * M₀.eval ((y.state t).a ν) := by
        have h := M₀.derivEval_div_eval_le ha0
        rw [div_le_iff₀ hMpos] at h
        exact h.trans (mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg _) ha1) hMpos.le)
      have hβp0 : 0 < (y.β t) ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
      have hrew : Q.derivEval ((y.state t).a ν) * a' * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) +
          Q.eval ((y.state t).a ν) * (M₀.derivEval ((y.state t).a ν) * a' * y.β t ^ (1 - pExp ρ) +
            M₀.eval ((y.state t).a ν) * ((1 - pExp ρ) * y.β t ^ (1 - pExp ρ) * (y.state t).speedE ν ρ)) =
          (Q.derivEval ((y.state t).a ν) * M₀.eval ((y.state t).a ν) +
            Q.eval ((y.state t).a ν) * M₀.derivEval ((y.state t).a ν)) * a' * y.β t ^ (1 - pExp ρ) +
          Q.eval ((y.state t).a ν) * M₀.eval ((y.state t).a ν) * y.β t ^ (1 - pExp ρ) *
            ((1 - pExp ρ) * (y.state t).speedE ν ρ) := by unfold deltaScale; ring
      rw [hrew]
      have h1 : |(Q.derivEval ((y.state t).a ν) * M₀.eval ((y.state t).a ν) +
            Q.eval ((y.state t).a ν) * M₀.derivEval ((y.state t).a ν)) * a' * y.β t ^ (1 - pExp ρ)| ≤
          3 * ((Q.deg : ℝ) + (M₀.deg : ℝ)) * (y.state t).speedE ν ρ *
            (Q.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) := by
        have hsum_nn : 0 ≤ Q.derivEval ((y.state t).a ν) * M₀.eval ((y.state t).a ν) +
            Q.eval ((y.state t).a ν) * M₀.derivEval ((y.state t).a ν) :=
          add_nonneg (mul_nonneg (Q.derivEval_nonneg ha0.le) hMpos.le) (mul_nonneg hQpos.le (M₀.derivEval_nonneg ha0.le))
        rw [abs_mul, abs_mul, abs_of_nonneg hsum_nn, abs_of_pos hβp0]
        have hsum_le : Q.derivEval ((y.state t).a ν) * M₀.eval ((y.state t).a ν) +
            Q.eval ((y.state t).a ν) * M₀.derivEval ((y.state t).a ν) ≤
            ((Q.deg : ℝ) + (M₀.deg : ℝ)) * (Q.eval ((y.state t).a ν) * M₀.eval ((y.state t).a ν)) := by
          have ha := mul_le_mul_of_nonneg_right hQder hMpos.le
          have hb := mul_le_mul_of_nonneg_left hMder hQpos.le
          linarith
        calc (Q.derivEval ((y.state t).a ν) * M₀.eval ((y.state t).a ν) +
                Q.eval ((y.state t).a ν) * M₀.derivEval ((y.state t).a ν)) * |a'| * y.β t ^ (1 - pExp ρ)
            ≤ (((Q.deg : ℝ) + (M₀.deg : ℝ)) * (Q.eval ((y.state t).a ν) * M₀.eval ((y.state t).a ν))) *
                (3 * (y.state t).speedE ν ρ) * y.β t ^ (1 - pExp ρ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hsum_le ha'_abs (abs_nonneg _) (by positivity)) hβp0.le
          _ = _ := by unfold deltaScale; ring
      have h2 : |Q.eval ((y.state t).a ν) * M₀.eval ((y.state t).a ν) * y.β t ^ (1 - pExp ρ) *
            ((1 - pExp ρ) * (y.state t).speedE ν ρ)| ≤
          1 * (y.state t).speedE ν ρ *
            (Q.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < Q.eval ((y.state t).a ν) * M₀.eval ((y.state t).a ν) * y.β t ^ (1 - pExp ρ)),
          abs_mul, abs_of_nonneg he0]
        have h1p : |1 - pExp ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1p he0)
          (by positivity : 0 ≤ Q.eval ((y.state t).a ν) * M₀.eval ((y.state t).a ν) * y.β t ^ (1 - pExp ρ))
        dsimp only [deltaScale]; linarith
      refine (abs_add_le _ _).trans ?_
      have hδ0 : 0 ≤ (y.state t).speedE ν ρ * (Q.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) := by
        unfold deltaScale; positivity
      have hCl_ge : 3 * ((Q.deg : ℝ) + (M₀.deg : ℝ)) + 1 ≤ Cl := by dsimp only [Cl]; linarith
      have := mul_le_mul_of_nonneg_right hCl_ge hδ0
      linarith
    · -- `Ξd`
      intro t ht
      have hto := hsubO ht
      have hdlam := hctx.hasDerivAt_lam hρ hto
      have hlam0 : (y.state t).lam ρ ≠ 0 := (Real.exp_pos _).ne'
      have hdΞ := (hdlam.inv hlam0).const_mul R
      have hfun : (fun r => (y.state r).Xi ρ R) = fun r => R * ((y.state r).lam ρ)⁻¹ := by
        funext r; unfold ChartState.Xi; rw [div_eq_mul_inv]
      rw [hfun, haeff_ext_eq t (Ioc_subset_Icc_self ht)]
      refine hdΞ.congr_deriv ?_
      unfold ChartState.Xi
      field_simp [hlam0]
    · -- `pos`
      intro t ht
      have htc := hsub ht
      have hSt := hS ν hν (y.β t) (hβS_all t htc)
      have hH1t := hH1 t htc
      have ha1 : 1 ≤ (y.state t).a ν := by show 1 ≤ refA ν (y.β t); linarith [hSt.1]
      have hP1 : 1 ≤ (y.state t).P ν := by show 1 ≤ refP ν (y.β t); linarith [hSt.2.2.2.2.2.1, hctx.β_gt_one t htc]
      have hδ0 : 0 < Q.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := by
        unfold deltaScale
        exact mul_pos (Q.eval_pos (by linarith)) (mul_pos (M₀.eval_pos (by linarith))
          (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hctx.β_gt_one t htc)) _))
      have hΞ0 : 0 < (y.state t).Xi ρ R := div_pos hR (Real.exp_pos _)
      have he1 : (y.state t).speedE ν ρ ≤ 1 :=
        hH1t.2.2.2.1.trans (he_sm ν hν (y.β t) (hβe_all t htc))
      have hc1 : |y.cVelWithin ν s₀ s₁ t| ≤ 1 := by
        have h1 : |y.cVelWithin ν s₀ s₁ t| ≤ Ng.eval ((y.state t).a ν) *
            deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := by
          linarith [hH1t.2.2.2.2, abs_nonneg (y.h t), abs_nonneg (y.state t).b]
        have h2 := hc_sm ν hν (y.β t) (hβc_all t htc)
        rw [hQc_eval, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h2
        have h3 : Ng.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ 1 := by
          rw [state_a_eq]; dsimp only [deltaScale]; linarith
        exact h1.trans h3
      have haeff_bd : |y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t))| ≤ 2 * (y.state t).a ν := by
        rw [haeff_ext_eq t ht]
        unfold ChartTraj.aEffWithin ChartTraj.aEffOn
        have h1 := abs_add_le (refA ν (y.β t)) (y.cVelWithin ν s₀ s₁ t)
        rw [abs_of_pos (by linarith [hSt.1] : 0 < refA ν (y.β t))] at h1
        have : refA ν (y.β t) = (y.state t).a ν := rfl
        linarith
      exact ⟨ha1, hP1, hδ0, hΞ0, hH1t.2.2.1, he1, haeff_bd⟩
  -- Remaining two bounds on `Icc s₀ t₁`: `4 ≤ Ξ ∧ exp(B / 4) ≤ Ξ` and `P ≤ 4 √a exp(a / 2)`
  refine ⟨hSlow, haeff_ext_c, haeff_ext_eq, ?_, ?_⟩
  · intro t ht
    have htc := hsub ht
    have hH1t := hH1 t htc
    have hh1 : |y.h t| ≤ 1 := by
      have h1 : |y.h t| ≤ Ng.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := by
        linarith [hH1t.2.2.2.2, abs_nonneg (y.state t).b, abs_nonneg (y.cVelWithin ν s₀ s₁ t)]
      have h2 := hc_sm ν hν (y.β t) (hβc_all t htc)
      rw [hQc_eval, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h2
      have h3 : Ng.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ 1 := by
        rw [state_a_eq]; dsimp only [deltaScale]; linarith
      exact h1.trans h3
    have hBe := hB_est (y.β t) (hβB_all t htc) (y.K t) ⟨hH1t.1, hH1t.2.1⟩
    have hΞ_eq : (y.state t).Xi ρ R = Real.exp (Real.log R - ((calW (y.β t) - (y.state t).B ρ) / 2 + y.h t)) := by
      unfold ChartState.Xi ChartState.lam ChartState.B
      rw [Real.exp_sub, Real.exp_log hR]; rfl
    have hexp_ge : (y.state t).B ρ / 4 ≤ Real.log R - ((calW (y.β t) - (y.state t).B ρ) / 2 + y.h t) := by
      have h1 := neg_abs_le (Real.log R)
      have h2 := (abs_le.mp hh1).2
      have h3 : (y.state t).B ρ = chartB ρ (y.β t) (y.K t) := rfl
      linarith [hBe.1]
    have hΞ_ge : Real.exp ((y.state t).B ρ / 4) ≤ (y.state t).Xi ρ R := by
      rw [hΞ_eq]; exact Real.exp_le_exp.mpr hexp_ge
    exact ⟨hBe.2.trans hΞ_ge, hΞ_ge⟩
  · intro t ht
    have htc := hsub ht
    have ha1 : 1 ≤ (y.state t).a ν := by rw [state_a_eq]; linarith [(hS ν hν (y.β t) (hβS_all t htc)).1]
    exact (Pstar_bounds ha1).2

/-! ### Section 4: Constructing `HotFuelChart` on subintervals `[s₀, t₁]` -/

set_option maxHeartbeats 1600000 in
/-- Instantiates `HotFuelGradient.HotFuelChart` with `Astar = 2`, `Re = 4`, `C₁ = 4`, `c₀ = innerC0`
on any subinterval `[s₀, t₁]` (`t₁ ∈ Ioo s₀ s₁`) for `K₀ ≥ 108`. -/
lemma chart_to_hotFuelChart {ν : ℝ} {ρ : ℕ} {Kminus Kplus R K₀ : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hνlt : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (hR : 0 < R) (hK₀ : 108 ≤ K₀) (M₀ Ng Q : PosPoly) :
    ∃ (Cl βhf C₀ : ℝ), 0 ≤ Cl ∧ 1 < βhf ∧ 0 ≤ C₀ ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ t₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        βhf ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        t₁ ∈ Ioo s₀ s₁ →
        let a : ℝ → ℝ := fun t => (y.state t).a ν
        let P : ℝ → ℝ := fun t => (y.state t).P ν
        let δ_eff : ℝ → ℝ := fun t => Q.eval (a t) * deltaScale M₀ ρ (a t) (y.β t)
        let Ξ : ℝ → ℝ := fun t => (y.state t).Xi ρ R
        let aeff_ext : ℝ → ℝ := fun t => y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t))
        let e : ℝ → ℝ := fun t => (y.state t).speedE ν ρ
        let W : ℝ → ℝ := fun t => (y.state t).Wh
        let B : ℝ → ℝ := fun t => (y.state t).B ρ
        let Wd : ℝ → ℝ := fun t => calWdot (y.β t) * e t + 2 * derivWithin y.h (Icc s₀ s₁) t
        let Bd : ℝ → ℝ := fun t => Wd t + 2 * aeff_ext t
        let w₀ : ℝ → ℝ → ℝ := fun t z => profW ν (y.β t) z
        let wt : ℝ → ℝ → ℝ := fun t z => e t * refSdotV ν (y.β t) z
        let w1 : ℝ → ℝ → ℝ := fun t z => profW' ν (y.β t) z
        HotFuelChart s₀ t₁ Cl K₀ innerC0 4 4 a P δ_eff Ξ aeff_ext e W B Wd Bd w₀ wt w1 ∧
        (∀ t ∈ Icc s₀ t₁, 4 ≤ Ξ t ∧ Real.exp (B t / 4) ≤ Ξ t ∧ P t ≤ 4 * √(a t) * Real.exp (a t / 2) ∧
          C₀ + 2 ≤ B t ∧ |(y.state t).eps ν ρ| ≤ 1 ∧
          ∀ z ∈ Icc (cutPoint K₀ (P t)) (4 * Ξ t),
            P t ^ 2 / (50 * z ^ 2) ≤ profEvalE ν (y.β t) z ∧
            profEvalE ν (y.β t) z ≤ 6 * P t ^ 2 / z ^ 2 ∧
            |(y.state t).yh ν z + 2 * Real.log z| ≤ C₀ ∧
            |refSdotV ν (y.β t) z| ≤ C₀ ∧
            0 ≤ profR canonK canonK' ν (y.β t) z ∧
            profR canonK canonK' ν (y.β t) z ≤ P t ^ (-2 : ℝ) * z ^ (-(7 / 4 : ℝ)) ∧
            |refFaV ν (y.β t) z| ≤ C₀ / (a t * z ^ 2) + P t ^ (-2 : ℝ) * z ^ (-(7 / 4 : ℝ)) ∧
            -B t ≤ (y.state t).yh ν z ∧ (y.state t).yh ν z ≤ B t ∧
            |z * profF' ν (y.β t) z| ≤ 5 * P t * profF ν (y.β t) z) := by
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  obtain ⟨Cl, βslow, hCl, hβslow, hSlowFn⟩ := chart_to_slowChart hν hρ hKm hKmp hR M₀ Ng Q
  obtain ⟨βHF, hHF⟩ := hot_fuel_profile_family canonColdFamily (Astar := 2) (by norm_num)
  obtain ⟨βForc, C₀, hC₀, hForc⟩ := hot_forcing_family canonColdFamily (Astar := 2) (by norm_num)
  obtain ⟨βHP, hHP⟩ := hot_profile_family canonColdFamily (B := 5) (by norm_num)
  obtain ⟨βJ, hβJ, hJoint⟩ := refProfile_joint_continuous
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βsm, hβsm, hsm⟩ := prof_physODE_and_smooth
  obtain ⟨βe, hβe, he_sm⟩ := posPoly_refA_mul_rpow_neg_le Ng (show 0 < pExp ρ by linarith) (show (0 : ℝ) < 1 / 1000 by norm_num)
  obtain ⟨Q_c, hQc_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = Ng.eval a * M₀.eval a :=
    ⟨Ng.mul M₀, fun a => PosPoly.eval_mul _ _ _⟩
  obtain ⟨βc, hβc, hc_sm⟩ := posPoly_refA_mul_rpow_neg_le Q_c (show 0 < pExp ρ - 1 by linarith) (show (0 : ℝ) < 1 / 100 by norm_num)
  -- Large `β` so `B ≥ C₀ + 10`, `calW β ≥ C₀ + 2 log(4 R) + 10`, `|2 a b - c| ≤ 1`, and `a μ ≤ 1/4`
  have hB_aux : ∃ βA > 1, ∀ β ≥ βA, ∀ K ∈ Icc (Kminus / 2) Kplus,
      C₀ + 10 ≤ chartB ρ β K ∧ C₀ + 2 * Real.log (4 * R) + 10 ≤ calW β := by
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
    have hKp0 : 0 < Kplus := lt_of_lt_of_le hKm hKmp
    set cK := (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ
    have hcK : 0 < cK := by positivity
    set βA := max (max (( (C₀ + 10) / cK ) ^ (1 / pExp ρ) + 2) (Real.exp (C₀ + 2 * |Real.log (4 * R)| + 20))) 100
    refine ⟨βA, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 100) (le_max_right _ _), fun β hβ K hK => ?_⟩
    have hβ100 : 100 ≤ β := le_trans (le_max_right _ _) hβ
    have hB_lo : cK * β ^ pExp ρ ≤ chartB ρ β K := by
      have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
      have hKp0 : 0 < Kplus := lt_of_lt_of_le hKm hKmp
      have h1 := (chartB_bounds hρ hKm hK.1 hK.2 (by linarith : 0 < β)).1
      have hrew : (β / ((ρ : ℝ) * Kplus)) ^ pExp ρ = cK * β ^ pExp ρ := by
        rw [show β / ((ρ : ℝ) * Kplus) = (1 / ((ρ : ℝ) * Kplus)) * β by ring,
          Real.mul_rpow (by positivity) (by linarith)]
      rwa [hrew] at h1
    have h1 : C₀ + 10 ≤ cK * β ^ pExp ρ := by
      have hbase : ((C₀ + 10) / cK) ^ (1 / pExp ρ) ≤ β := by
        have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ; linarith
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase (by linarith : 0 ≤ pExp ρ)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : pExp ρ ≠ 0), Real.rpow_one] at hpow
      have := mul_le_mul_of_nonneg_left hpow hcK.le
      rwa [mul_div_cancel₀ _ hcK.ne'] at this
    have h2 : C₀ + 2 * |Real.log (4 * R)| + 20 ≤ Real.log β := by
      have he : Real.exp (C₀ + 2 * |Real.log (4 * R)| + 20) ≤ β :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
      rw [← Real.log_exp (C₀ + 2 * |Real.log (4 * R)| + 20)]
      exact Real.log_le_log (Real.exp_pos _) he
    have hloglog : 0 ≤ Real.log (Real.log β) := Real.log_nonneg (by linarith [abs_nonneg (Real.log (4 * R))])
    have hcalW : 2 * Real.log β ≤ calW β := by unfold calW; linarith
    exact ⟨h1.trans hB_lo, by linarith [le_abs_self (Real.log (4 * R)), abs_nonneg (Real.log (4 * R))]⟩
  obtain ⟨βA, hβA, hA_est⟩ := hB_aux
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨βμ, hβμ, hμ_sm⟩ := posPoly_refA_mul_rpow_neg_le (PosPoly.oneAddPow 16 (by norm_num) 4)
    (show 0 < 1 / ν - 1 by
      have : 1 / ν = ν⁻¹ := one_div ν
      have : 1 < ν⁻¹ := one_lt_inv_iff₀.mpr ⟨by linarith [hν.1], hνlt⟩
      linarith)
    (show (0 : ℝ) < 1 / (64 * Real.exp 7) by positivity)
  set βhf := max (max (max βslow βHF) (max βForc βHP))
    (max (max (max (βJ + 1) βS) (max βsm βe)) (max (max βc βA) (max βCF (max βμ (Real.exp 20)))))
  have hβhf_gt1 : 1 < βhf := lt_of_lt_of_le hβslow
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨Cl, βhf, C₀, hCl, hβhf_gt1, hC₀, fun F₀ T₀ F T τmax y s₀ s₁ t₁ hctx hβ₀ hH1 ht₁ => ?_⟩
  have hsub : Icc s₀ t₁ ⊆ Icc s₀ s₁ := Icc_subset_Icc_right ht₁.2.le
  have hsubO : Ioc s₀ t₁ ⊆ Ioo s₀ s₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
  have hpath : ChartPathCtx ν ρ y s₀ s₁ :=
    ⟨hctx.s₀_lt_s₁, hctx.β_gt_one, hctx.K_pos, hctx.denom_pos, hctx.deriv_β, hctx.deriv_K, hctx.contDiff_h⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βhf ≤ y.β t := fun t ht =>
    hβ₀.trans (ChartPathCtx.β_ge_initial hpath (fun r hr => (hH1 r hr).2.2.1) ht)
  -- Unpack sub-thresholds
  have hL := le_max_left (max (max βslow βHF) (max βForc βHP))
    (max (max (max (βJ + 1) βS) (max βsm βe)) (max (max βc βA) (max βCF (max βμ (Real.exp 20)))))
  have hR' := le_max_right (max (max βslow βHF) (max βForc βHP))
    (max (max (max (βJ + 1) βS) (max βsm βe)) (max (max βc βA) (max βCF (max βμ (Real.exp 20)))))
  have hβslow_0 : βslow ≤ y.β s₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL) hβ₀
  have hβHF_all : ∀ t ∈ Icc s₀ s₁, βHF ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL) (hβ_ge t ht)
  have hβForc_all : ∀ t ∈ Icc s₀ s₁, βForc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL) (hβ_ge t ht)
  have hβHP_all : ∀ t ∈ Icc s₀ s₁, βHP ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL) (hβ_ge t ht)
  have hR1 := (le_max_left (max (max (βJ + 1) βS) (max βsm βe)) (max (max βc βA) (max βCF (max βμ (Real.exp 20))))).trans hR'
  have hR2 := (le_max_right (max (max (βJ + 1) βS) (max βsm βe)) (max (max βc βA) (max βCF (max βμ (Real.exp 20))))).trans hR'
  have hβJ_all : ∀ t ∈ Icc s₀ s₁, βJ ≤ y.β t := fun t ht => by
    have : βJ + 1 ≤ y.β t := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR1) (hβ_ge t ht)
    linarith
  have hβS_all : ∀ t ∈ Icc s₀ s₁, βS ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR1) (hβ_ge t ht)
  have hβsm_all : ∀ t ∈ Icc s₀ s₁, βsm ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR1) (hβ_ge t ht)
  have hβe_all : ∀ t ∈ Icc s₀ s₁, βe ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR1) (hβ_ge t ht)
  have hβc_all : ∀ t ∈ Icc s₀ s₁, βc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR2) (hβ_ge t ht)
  have hβA_all : ∀ t ∈ Icc s₀ s₁, βA ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR2) (hβ_ge t ht)
  have hβCF_all : ∀ t ∈ Icc s₀ s₁, βCF ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR2) (hβ_ge t ht)
  have hβμ_all : ∀ t ∈ Icc s₀ s₁, βμ ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hR2)) (hβ_ge t ht)
  have hβe20_all : ∀ t ∈ Icc s₀ s₁, Real.exp 20 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hR2)) (hβ_ge t ht)
  obtain ⟨hSlow, haeff_c, haeff_eq, hΞ_ge, hP_4⟩ := hSlowFn F₀ T₀ F T τmax y s₀ s₁ t₁ hctx hβslow_0 hH1 ht₁
  -- Upper bound on `4 * Ξ t` over compact `Icc s₀ t₁` so `refProfile_joint_continuous` gives `w₀c`
  obtain ⟨Xtop, hXtop⟩ := isCompact_Icc.exists_bound_of_continuousOn hSlow.Ξc
  set Xmax : ℝ := max (4 * max Xtop 0) 4
  have hXmax_pos : 0 < Xmax := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨_, _, hJW, _, _, _⟩ := hJoint ν hν Xmax hXmax_pos.le
  -- Continuity of `W` and `B` on `Icc s₀ t₁`
  have hβ_c : ContinuousOn y.β (Icc s₀ s₁) := fun t ht => (hctx.deriv_β t ht).continuousWithinAt
  have hK_c : ContinuousOn y.K (Icc s₀ s₁) := fun t ht => (hctx.deriv_K t ht).continuousWithinAt
  have hh_c : ContinuousOn y.h (Icc s₀ s₁) := hctx.contDiff_h.continuousOn
  have hcalW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) :=
    ContinuousOn.add (continuousOn_const.mul (hβ_c.log fun t ht => (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne'))
      (continuousOn_const.mul ((hβ_c.log fun t ht => (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne').log fun t ht =>
        (Real.log_pos (hctx.β_gt_one t ht)).ne'))
  have hW_c : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ t₁) :=
    (hcalW_c.add (continuousOn_const.mul hh_c)).mono hsub
  have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ t₁) := by
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
    have h1 : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc s₀ s₁) :=
      hβ_c.div (continuousOn_const.mul hK_c) fun t ht => (mul_pos hρ0 (hctx.K_pos t ht)).ne'
    exact (h1.rpow_const fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht)) (mul_pos hρ0 (hctx.K_pos t ht))).ne').mono hsub
  -- Key cut comparison: `aR + 20 * 5 * log P / P ≤ cutPoint K₀ P` (since `K₀ ≥ 108 ≥ 106`!)
  have hcut_ge : ∀ t ∈ Icc s₀ t₁,
      aR (y.β t) (mZero canonK canonK' (y.β t) ν) + 20 * (2 + 3) * Real.log ((y.state t).P ν) / (y.state t).P ν ≤
        cutPoint K₀ ((y.state t).P ν) := by
    intro t ht
    have htc := hsub ht
    have hSt := hS ν hν (y.β t) (hβS_all t htc)
    have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by linarith [hctx.β_gt_one t htc]) hSt.2.2.2.2.2.1
    have hlogβ_le : Real.log (y.β t) ≤ Real.log ((y.state t).P ν) :=
      Real.log_le_log (lt_trans zero_lt_one (hctx.β_gt_one t htc)) hSt.2.2.2.2.2.1
    have hlogP_nn : 0 ≤ Real.log ((y.state t).P ν) :=
      Real.log_nonneg (by show 1 ≤ refP ν (y.β t); linarith [hctx.β_gt_one t htc, hSt.2.2.2.2.2.1])
    unfold aR hotR cutZ cutPoint
    have hPeq : Pstar (mZero canonK canonK' (y.β t) ν).2.2.2.1 = (y.state t).P ν := rfl
    rw [hPeq, add_assoc, ← add_div]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hP0.le)
    have hKmul : 108 * Real.log ((y.state t).P ν) ≤ K₀ * Real.log ((y.state t).P ν) :=
      mul_le_mul_of_nonneg_right hK₀ hlogP_nn
    linarith
  -- Bound `|h|, |b|, |c| ≤ 1/100` and `e ≤ 1/1000`, `|ε| ≤ 1` on `Icc s₀ s₁`
  have hsmall_t : ∀ t ∈ Icc s₀ s₁,
      |y.h t| ≤ 1 / 100 ∧ |(y.state t).b| ≤ 1 / 100 ∧ |y.cVelWithin ν s₀ s₁ t| ≤ 1 / 100 ∧
      0 ≤ (y.state t).speedE ν ρ ∧ (y.state t).speedE ν ρ ≤ 1 / 1000 ∧
      |(y.state t).eps ν ρ| ≤ 1 := by
    intro t ht
    have hH1t := hH1 t ht
    have hSt := hS ν hν (y.β t) (hβS_all t ht)
    have hF := hCF (y.β t) (hβCF_all t ht) ν hν
    have hbhc : |y.h t| + |(y.state t).b| + |y.cVelWithin ν s₀ s₁ t| ≤ 1 / 100 := by
      have h2 := hc_sm ν hν (y.β t) (hβc_all t ht)
      rw [hQc_eval, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h2
      have h1 := hH1t.2.2.2.2
      rw [state_a_eq] at h1; dsimp only [deltaScale] at h1
      linarith
    have he1 : (y.state t).speedE ν ρ ≤ 1 / 1000 :=
      hH1t.2.2.2.1.trans (he_sm ν hν (y.β t) (hβe_all t ht))
    have hA_le : (y.state t).A ≤ 3 := by
      unfold ChartState.A
      have hh : 2 * y.h t ≤ 1 := by linarith [(abs_le.mp (by linarith [hbhc, abs_nonneg (y.state t).b, abs_nonneg (y.cVelWithin ν s₀ s₁ t)] : |y.h t| ≤ 1 / 100)).2]
      exact (Real.exp_le_exp.mpr hh).trans (by linarith [Real.exp_one_lt_d9])
    have hμ_le : (y.state t).mu ν ≤ 1 / 4 := by
      have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by linarith [hctx.β_gt_one t ht]) hSt.2.2.2.2.2.1
      have h1 : (y.state t).mu ν * (y.state t).P ν ≤ 16 * Real.exp 7 * (y.state t).a ν ^ 3 * y.β t ^ (1 - 1 / ν) := hF.hmuP
      have h2 : (y.state t).mu ν ≤ 16 * Real.exp 7 * (y.state t).a ν ^ 3 * y.β t ^ (-(1 / ν - 1)) := by
        have hP1 : 1 ≤ (y.state t).P ν := by show 1 ≤ refP ν (y.β t); linarith [hSt.2.2.2.2.2.1, hctx.β_gt_one t ht]
        have h3 : (y.state t).mu ν ≤ (y.state t).mu ν * (y.state t).P ν := le_mul_of_one_le_right hF.hmu.le hP1
        have hrew : (1 : ℝ) - 1 / ν = -(1 / ν - 1) := by ring
        rw [hrew] at h1; exact h3.trans h1
      have h3 := hμ_sm ν hν (y.β t) (hβμ_all t ht)
      rw [PosPoly.eval_oneAddPow] at h3
      have ha3 : (y.state t).a ν ^ 3 ≤ (1 + (y.state t).a ν) ^ 4 := by
        have ha0 : 0 ≤ (y.state t).a ν := by show 0 ≤ refA ν (y.β t); linarith [hSt.1]
        have h' : (y.state t).a ν ^ 3 ≤ (1 + (y.state t).a ν) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
        exact h'.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      have h4 : 16 * (y.state t).a ν ^ 3 * y.β t ^ (-(1 / ν - 1)) ≤ 1 / (64 * Real.exp 7) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha3 (by norm_num))
          (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht)) _).le).trans h3
      have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos 7).le
      have he7 : Real.exp 7 * (1 / (64 * Real.exp 7)) = 1 / 64 := by field_simp [(Real.exp_pos 7).ne']
      linarith
    have hε_abs : |(y.state t).eps ν ρ| ≤ 1 := by
      unfold ChartState.eps
      have hε_nn : 0 ≤ (y.state t).speedE ν ρ + (y.state t).A * (y.state t).mu ν :=
        add_nonneg hH1t.2.2.1 (mul_nonneg (Real.exp_pos _).le hF.hmu.le)
      rw [abs_of_nonneg hε_nn]
      have : (y.state t).A * (y.state t).mu ν ≤ 3 * (1 / 4) :=
        mul_le_mul hA_le hμ_le hF.hmu.le (by norm_num)
      linarith
    exact ⟨by linarith [hbhc, abs_nonneg (y.state t).b, abs_nonneg (y.cVelWithin ν s₀ s₁ t)],
      by linarith [hbhc, abs_nonneg (y.h t), abs_nonneg (y.cVelWithin ν s₀ s₁ t)],
      by linarith [hbhc, abs_nonneg (y.h t), abs_nonneg (y.state t).b],
      hH1t.2.2.1, he1, hε_abs⟩
  -- Pointwise hot profile estimates on `[cutPoint K₀ P, 4 Ξ]`
  have hprof_pt : ∀ t ∈ Icc s₀ t₁,
      C₀ + 2 ≤ (y.state t).B ρ ∧
      ∀ z ∈ Icc (cutPoint K₀ ((y.state t).P ν)) (4 * (y.state t).Xi ρ R),
        (y.state t).P ν ^ 2 / (50 * z ^ 2) ≤ profEvalE ν (y.β t) z ∧
        profEvalE ν (y.β t) z ≤ 6 * (y.state t).P ν ^ 2 / z ^ 2 ∧
        |(y.state t).yh ν z + 2 * Real.log z| ≤ C₀ ∧
        |refSdotV ν (y.β t) z| ≤ C₀ ∧
        0 ≤ profR canonK canonK' ν (y.β t) z ∧
        profR canonK canonK' ν (y.β t) z ≤ (y.state t).P ν ^ (-2 : ℝ) * z ^ (-(7 / 4 : ℝ)) ∧
        |refFaV ν (y.β t) z| ≤ C₀ / ((y.state t).a ν * z ^ 2) + (y.state t).P ν ^ (-2 : ℝ) * z ^ (-(7 / 4 : ℝ)) ∧
        -(y.state t).B ρ ≤ (y.state t).yh ν z ∧ (y.state t).yh ν z ≤ (y.state t).B ρ ∧
        |z * profF' ν (y.β t) z| ≤ 5 * (y.state t).P ν * profF ν (y.β t) z ∧
        |profW' ν (y.β t) z| ≤ 4 / z ∧
        |z * profW' ν (y.β t) z + 2| ≤ 2 / ((y.state t).a ν * z ^ 2) + (y.state t).P ν ^ (-2 : ℝ) * z ^ (-(7 / 4 : ℝ)) ∧
        HasDerivAt (fun β' => profW ν β' z) (deriv (fun β' => profW ν β' z) (y.β t)) (y.β t) := by
    intro t ht
    have htc := hsub ht
    have hH1t := hH1 t htc
    have hSt := hS ν hν (y.β t) (hβS_all t htc)
    have hAt := hA_est (y.β t) (hβA_all t htc) (y.K t) ⟨hH1t.1, hH1t.2.1⟩
    have hsm_t := hsmall_t t htc
    refine ⟨by rw [state_B_eq]; linarith [hAt.1], fun z hz => ?_⟩
    have hz_cut : aR (y.β t) (mZero canonK canonK' (y.β t) ν) +
        20 * (2 + 3) * Real.log ((y.state t).P ν) / (y.state t).P ν ≤ z :=
      (hcut_ge t ht).trans hz.1
    have hz1 : 1 ≤ z := by
      have hcut1 : 1 ≤ cutPoint K₀ ((y.state t).P ν) := by
        unfold cutPoint
        have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by linarith [hctx.β_gt_one t htc]) hSt.2.2.2.2.2.1
        have hlog : 20 ≤ Real.log ((y.state t).P ν) := by
          rw [← Real.log_exp 20]
          exact Real.log_le_log (Real.exp_pos _) ((hβe20_all t htc).trans hSt.2.2.2.2.2.1)
        have hnum : 0 ≤ K₀ * Real.log ((y.state t).P ν) - innerC0 := by
          have : 108 * 20 ≤ K₀ * Real.log ((y.state t).P ν) :=
            mul_le_mul hK₀ hlog (by norm_num) (by linarith)
          linarith [innerC0_bounds.2]
        have := div_nonneg hnum hP0.le
        linarith
      exact hcut1.trans hz.1
    have hz0 : 0 < z := by linarith
    obtain ⟨_, _, hHF_pt⟩ := hHF (y.β t) (hβHF_all t htc) ν hν
    obtain ⟨hE1, hE2, _, ⟨wd, hwd, hwd_bd⟩, _, _, _, _, _, hxw2, _⟩ := hHF_pt z hz_cut
    obtain ⟨_, hHP_pt⟩ := hHP (y.β t) (hβHP_all t htc) ν hν
    have hHP_z := hHP_pt z (by
      have h5 : (2 : ℝ) + 3 = 5 := by norm_num
      rw [h5] at hz_cut; exact hz_cut)
    have hForc_z := (hForc (y.β t) (hβForc_all t htc) ν hν (y.h t)
      ((y.state t).speedE ν ρ) ((y.state t).eps ν ρ) 0
      (by linarith [hsm_t.1]) hsm_t.2.2.2.1
      (by
        have hμ0 : 0 ≤ (y.state t).mu ν := (hCF (y.β t) (hβCF_all t htc) ν hν).hmu.le
        have hA0 : 0 ≤ (y.state t).A := (Real.exp_pos _).le
        unfold ChartState.eps
        linarith [mul_nonneg hA0 hμ0])
      z hz_cut).1
    have hprofE_eq : profEvalE ν (y.β t) z = Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) z) := by
      unfold profEvalE profW; rw [abs_of_nonneg hz0.le]
    have hprofF_eq : profF ν (y.β t) z = asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) z := by
      unfold profF; rw [abs_of_nonneg hz0.le]
    have hprofF'_eq : profF' ν (y.β t) z = asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) z :=
      profF'_eq_pc1 hz0.le
    have hprofW'_eq : profW' ν (y.β t) z = asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) z :=
      profW'_eq_pc1 hz0.le
    have hyh_eq : (y.state t).yh ν z = asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) z -
        calW (y.β t) - 2 * y.h t := by
      unfold ChartState.yh ChartState.Wh profW; rw [abs_of_nonneg hz0.le]; simp [ChartTraj.state]; ring
    have hSdotV_eq : refSdotV ν (y.β t) z =
        y.β t * deriv (fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) z) (y.β t) := by
      unfold refSdotV refDot
      have hfun : (fun β' => profW ν β' z) = fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) z := by
        funext β'; unfold profW; rw [abs_of_nonneg hz0.le]
      rw [hfun]
    have hFaV_eq : refFaV ν (y.β t) z = -(z * asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) z) - 2 := by
      unfold refFaV; rw [hprofW'_eq]
    have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg hz1
    have hyh_upper : (y.state t).yh ν z ≤ (y.state t).B ρ := by
      rw [hyh_eq, state_B_eq]; linarith [(abs_le.mp hForc_z.1).2, hAt.1]
    have hyh_lower : -(y.state t).B ρ ≤ (y.state t).yh ν z := by
      -- `2 log z ≤ 2 log(4 Ξ) = 2 log(4 R) - (calW β - B) - 2 h`
      have hlogz_le : 2 * Real.log z ≤ 2 * Real.log (4 * R) - (calW (y.β t) - (y.state t).B ρ) - 2 * y.h t := by
        have h1 : Real.log z ≤ Real.log (4 * (y.state t).Xi ρ R) := Real.log_le_log hz0 hz.2
        have h2 : 4 * (y.state t).Xi ρ R = (4 * R) / (y.state t).lam ρ := by unfold ChartState.Xi; ring
        have hlam_ne : (y.state t).lam ρ ≠ 0 := (Real.exp_pos _).ne'
        rw [h2, Real.log_div (by positivity) hlam_ne, log_lam_eq] at h1
        change Real.log z ≤ Real.log (4 * R) - ((calW (y.β t) - (y.state t).B ρ) / 2 + y.h t) at h1
        linarith
      rw [hyh_eq]; rw [state_B_eq] at hlogz_le ⊢
      linarith [(abs_le.mp hForc_z.1).1, hAt.2, (abs_le.mp hsm_t.1).1]
    have hw1_bd : |profW' ν (y.β t) z| ≤ 4 / z := by
      calc |profW' ν (y.β t) z| = |z * profW' ν (y.β t) z| / z := by
            rw [abs_mul, abs_of_pos hz0, mul_div_cancel_left₀ _ hz0.ne']
        _ ≤ 4 / z := by
            rw [hprofW'_eq]
            exact div_le_div_of_nonneg_right (hHP_z.2.2.1.trans (by norm_num : (3 : ℝ) ≤ 4)) hz0.le
    have hwd_prof : HasDerivAt (fun β' => profW ν β' z) (deriv (fun β' => profW ν β' z) (y.β t)) (y.β t) := by
      have hfun : (fun β' => profW ν β' z) = fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) z := by
        funext β'; unfold profW; rw [abs_of_nonneg hz0.le]
      rw [hfun, hwd.deriv]; exact hwd
    refine ⟨by rw [hprofE_eq]; exact hE1, by rw [hprofE_eq]; exact hE2,
      by rw [hyh_eq]; exact hForc_z.1, by rw [hSdotV_eq]; exact hForc_z.2.1,
      hForc_z.2.2.1, hForc_z.2.2.2.1, by rw [hFaV_eq]; exact hForc_z.2.2.2.2,
      hyh_lower, hyh_upper,
      by rw [hprofF'_eq, hprofF_eq]; exact hHP_z.2.1,
      hw1_bd, by rw [hprofW'_eq]; exact hxw2, hwd_prof⟩
  -- Build `HotFuelChart` on `[s₀, t₁]`
  refine ⟨?_, fun t ht => ⟨(hΞ_ge t ht).1, (hΞ_ge t ht).2, hP_4 t ht, (hprof_pt t ht).1,
    (hsmall_t t (hsub ht)).2.2.2.2.2, fun z hz => by
      have h := (hprof_pt t ht).2 z hz
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩⟩⟩
  refine ⟨hSlow, haeff_c, hW_c, hB_c, ?_, ?_, ?_, ?_, ?_⟩
  · -- `WBd`
    intro t ht
    have hto := hsubO ht
    have htc := Ioo_subset_Icc_self hto
    have hSt := hS ν hν (y.β t) (hβS_all t htc)
    have hsm_t := hsmall_t t htc
    have hdW : HasDerivAt (fun r => (y.state r).Wh)
        (calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * derivWithin y.h (Icc s₀ s₁) t) t :=
      ChartPathCtx.hasDerivAt_Wh hpath hto
    have hdB_sub : HasDerivAt (fun r => (y.state r).B ρ - calW (y.β r))
        (2 * (y.state t).a ν * (y.state t).A) t :=
      ChartPathCtx.hasDerivAt_B_sub_calW hpath hρ hto
    have hdB : HasDerivAt (fun r => (y.state r).B ρ)
        ((calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * derivWithin y.h (Icc s₀ s₁) t) +
          2 * y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t))) t := by
      have h := hdB_sub.add (ChartPathCtx.hasDerivAt_calW hpath hto)
      have hfun : (fun r => (y.state r).B ρ) = fun r => ((y.state r).B ρ - calW (y.β r)) + calW (y.β r) := by
        funext r; ring
      have hae_t : y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t)) = y.aEffWithin ν s₀ s₁ t :=
        haeff_eq t (Ioc_subset_Icc_self ht)
      rw [hfun, hae_t]
      refine h.congr_deriv ?_
      unfold ChartTraj.aEffWithin ChartTraj.aEffOn ChartTraj.cVelOn ChartState.a ChartState.A ChartState.b
      simp only [ChartTraj.state]; ring
    have hWd_bd : |calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * derivWithin y.h (Icc s₀ s₁) t| ≤
        (y.state t).a ν := by
      have h20 : Real.exp 1 ≤ Real.exp 20 := Real.exp_le_exp.mpr (by norm_num)
      have hcw := calWdot_bounds (β := y.β t) (by linarith [h20, hβe20_all t htc])
      have hcw_bd : |calWdot (y.β t) * (y.state t).speedE ν ρ| ≤ 4 := by
        rw [abs_mul, abs_of_pos (by linarith [hcw.1]), abs_of_nonneg hsm_t.2.2.2.1]
        have : calWdot (y.β t) * (y.state t).speedE ν ρ ≤ 4 * (1 / 1000) :=
          mul_le_mul hcw.2 hsm_t.2.2.2.2.1 hsm_t.2.2.2.1 (by norm_num)
        linarith
      -- `derivWithin y.h = 2 a b - c`, so `|2 h'| ≤ 4 a |b| + 2 |c| ≤ (4 / 100) a + 1 ≤ a / 2`!
      have ha5 : 50000 ≤ (y.state t).a ν := hSt.1
      have hh'_eq : derivWithin y.h (Icc s₀ s₁) t = 2 * (y.state t).a ν * (y.state t).b - y.cVelWithin ν s₀ s₁ t := by
        unfold ChartTraj.cVelWithin ChartTraj.cVelOn ChartState.a; simp only [ChartTraj.state]; ring
      have hh'_bd : |2 * derivWithin y.h (Icc s₀ s₁) t| ≤ (1 / 2) * (y.state t).a ν := by
        rw [hh'_eq]
        have h1 : |2 * (2 * (y.state t).a ν * (y.state t).b - y.cVelWithin ν s₀ s₁ t)| ≤
            4 * (y.state t).a ν * |(y.state t).b| + 2 * |y.cVelWithin ν s₀ s₁ t| := by
          rw [show 2 * (2 * (y.state t).a ν * (y.state t).b - y.cVelWithin ν s₀ s₁ t) =
            4 * (y.state t).a ν * (y.state t).b - 2 * y.cVelWithin ν s₀ s₁ t by ring]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
            abs_of_pos (by linarith : 0 < (y.state t).a ν), abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : 4 * (y.state t).a ν * |(y.state t).b| ≤ (4 / 100) * (y.state t).a ν := by
          have := mul_le_mul_of_nonneg_left hsm_t.2.1 (by linarith : 0 ≤ 4 * (y.state t).a ν)
          linarith
        linarith [hsm_t.2.2.1]
      exact (abs_add_le _ _).trans (by linarith)
    exact ⟨hdW, hdB, rfl, hWd_bd⟩
  · -- `B1`
    intro t ht; linarith [(hprof_pt t ht).1, hC₀]
  · -- `w₀c`
    have hmap : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ t₁ ∧ stripCut K₀ innerC0 ((y.state p.1).P ν) ≤ p.2 ∧ p.2 ≤ 4 * (y.state p.1).Xi ρ R}
        (Ici βJ ×ˢ Icc 0 Xmax) := by
      rintro ⟨t, z⟩ ⟨ht, hz1, hz2⟩
      have htc := hsub ht
      have hSt := hS ν hν (y.β t) (hβS_all t htc)
      have hcut0 : 0 ≤ stripCut K₀ innerC0 ((y.state t).P ν) := by
        unfold stripCut
        have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by linarith [hctx.β_gt_one t htc]) hSt.2.2.2.2.2.1
        have hlog : 20 ≤ Real.log ((y.state t).P ν) := by
          rw [← Real.log_exp 20]
          exact Real.log_le_log (Real.exp_pos _) ((hβe20_all t htc).trans hSt.2.2.2.2.2.1)
        have hnum : 0 ≤ K₀ * Real.log ((y.state t).P ν) - innerC0 := by
          have : 108 * 20 ≤ K₀ * Real.log ((y.state t).P ν) :=
            mul_le_mul hK₀ hlog (by norm_num) (by linarith)
          linarith [innerC0_bounds.2]
        have := div_nonneg hnum hP0.le
        linarith
      have hΞ_le : (y.state t).Xi ρ R ≤ max Xtop 0 :=
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hXtop t ht)).trans (le_max_left _ _)
      exact ⟨hβJ_all t htc, ⟨hcut0.trans hz1, hz2.trans (le_trans (by linarith) (le_max_left _ _))⟩⟩
    exact continuousOn_uncurry_comp (g := profW ν) hJW
      (((hβ_c.mono hsub).comp continuousOn_fst fun (p : ℝ × ℝ)
        (hp : p ∈ {p : ℝ × ℝ | p.1 ∈ Icc s₀ t₁ ∧ stripCut K₀ innerC0 ((y.state p.1).P ν) ≤ p.2 ∧ p.2 ≤ 4 * (y.state p.1).Xi ρ R}) =>
          hp.1).prodMk continuousOn_snd) hmap
  · -- `px`
    intro t ht z hz1 hz2
    have htc := hsub ht
    have hp := (hprof_pt t ht).2 z ⟨hz1.le, hz2.le⟩
    have hdw := ((hsm ν hν (y.β t) (hβsm_all t htc)).1 z).2.2.1
    exact ⟨hdw, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- `pt`
    intro t ht z hz1 hz2
    have hto := hsubO ht
    have htc := Ioo_subset_Icc_self hto
    have hSt := hS ν hν (y.β t) (hβS_all t htc)
    have hsm_t := hsmall_t t htc
    have hp := (hprof_pt t (Ioc_subset_Icc_self ht)).2 z ⟨hz1.le, hz2.le⟩
    have hwd := hp.2.2.2.2.2.2.2.2.2.2.2.2
    have hdt_w : HasDerivAt (fun r => profW ν (y.β r) z) ((y.state t).speedE ν ρ * refSdotV ν (y.β t) z) t := by
      have h := hwd.comp t (hctx.hasDerivAt_β hto)
      refine h.congr_deriv ?_; unfold refSdotV refDot; ring
    refine ⟨hdt_w, ?_⟩
    have hz1' : 1 ≤ z := by
      have hcut1 : 1 ≤ cutPoint K₀ ((y.state t).P ν) := by
        unfold cutPoint
        have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by linarith [hctx.β_gt_one t htc]) hSt.2.2.2.2.2.1
        have hlog : 20 ≤ Real.log ((y.state t).P ν) := by
          rw [← Real.log_exp 20]
          exact Real.log_le_log (Real.exp_pos _) ((hβe20_all t htc).trans hSt.2.2.2.2.2.1)
        have hnum : 0 ≤ K₀ * Real.log ((y.state t).P ν) - innerC0 := by
          have : 108 * 20 ≤ K₀ * Real.log ((y.state t).P ν) :=
            mul_le_mul hK₀ hlog (by norm_num) (by linarith)
          linarith [innerC0_bounds.2]
        have := div_nonneg hnum hP0.le
        linarith
      exact hcut1.trans hz1.le
    have hwt_bd : |(y.state t).speedE ν ρ * refSdotV ν (y.β t) z| ≤ C₀ := by
      rw [abs_mul, abs_of_nonneg hsm_t.2.2.2.1]
      exact (mul_le_mul hsm_t.2.2.2.2.1 hp.2.2.2.1 (abs_nonneg _) (by norm_num)).trans (by linarith)
    have haeff_bd : |y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t))| ≤ 2 * (y.state t).a ν :=
      (hSlow.pos t (Ioc_subset_Icc_self ht)).2.2.2.2.2.2
    have ha5 : 50000 ≤ (y.state t).a ν := hSt.1
    have hxw_bd : |z * profW' ν (y.β t) z + 2| ≤ 2 / (y.state t).a ν + 1 / (y.state t).P ν ^ 2 := by
      have h1 := hp.2.2.2.2.2.2.2.2.2.2.2.1
      have ha0 : 0 < (y.state t).a ν := by linarith
      have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by linarith [hctx.β_gt_one t htc]) hSt.2.2.2.2.2.1
      have h2a : 2 / ((y.state t).a ν * z ^ 2) ≤ 2 / (y.state t).a ν :=
        div_le_div_of_nonneg_left (by norm_num) ha0 (le_mul_of_one_le_right ha0.le (one_le_pow₀ hz1'))
      have hz_neg : z ^ (-(7 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1' (by norm_num)
      have hP2 : (y.state t).P ν ^ (-2 : ℝ) = 1 / (y.state t).P ν ^ 2 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast, one_div]
      have h2b : (y.state t).P ν ^ (-2 : ℝ) * z ^ (-(7 / 4 : ℝ)) ≤ 1 / (y.state t).P ν ^ 2 := by
        rw [hP2]; exact mul_le_of_le_one_right (by positivity) hz_neg
      linarith
    have hdrift_bd : |y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t)) * (z * profW' ν (y.β t) z + 2)| ≤ 6 := by
      rw [abs_mul]
      have ha0 : 0 < (y.state t).a ν := by linarith
      have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by linarith [hctx.β_gt_one t htc]) hSt.2.2.2.2.2.1
      have h1 := mul_le_mul haeff_bd hxw_bd (abs_nonneg _) (by positivity)
      have h2 : 2 * (y.state t).a ν * (2 / (y.state t).a ν + 1 / (y.state t).P ν ^ 2) =
          4 + 2 * (y.state t).a ν / (y.state t).P ν ^ 2 := by field_simp [ha0.ne', hP0.ne']; ring
      have h3 : (y.state t).a ν / (y.state t).P ν ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hP0)]
        have haP : (y.state t).a ν ≤ (y.state t).P ν := hSt.2.2.2.2.2.2.1
        have hP1 : 1 ≤ (y.state t).P ν := by show 1 ≤ refP ν (y.β t); linarith [hSt.2.2.2.2.2.1, hctx.β_gt_one t htc]
        calc (y.state t).a ν ≤ (y.state t).P ν := haP
          _ ≤ (y.state t).P ν * (y.state t).P ν := le_mul_of_one_le_right hP0.le hP1
          _ = (y.state t).P ν ^ 2 := (sq _).symm
      have h2' : 2 * (y.state t).a ν / (y.state t).P ν ^ 2 = 2 * ((y.state t).a ν / (y.state t).P ν ^ 2) := by ring
      linarith
    -- Note `C₀ ≤ 500`, `a ≥ 50000`, so `C₀ + 6 ≤ a`!
    -- Actually `C₀ = log 50 + 2 log 2 + 3 + 450` from `hot_forcing_family`, wait: `C₀` is existential!
    -- Even better: `e ≤ 1 / (1000 * (C₀ + 1))`? No, we already have `e ≤ 1 / 1000`, AND `|refSdotV| ≤ 450` from `hwd_bd`!
    have hwt_450 : |(y.state t).speedE ν ρ * refSdotV ν (y.β t) z| ≤ 450 := by
      have hSdot_450 : |refSdotV ν (y.β t) z| ≤ 450 := by
        -- From `hHF_pt`: `|β * wd| ≤ 450`!
        have hz_cut : aR (y.β t) (mZero canonK canonK' (y.β t) ν) +
            20 * (2 + 3) * Real.log ((y.state t).P ν) / (y.state t).P ν ≤ z :=
          (hcut_ge t (Ioc_subset_Icc_self ht)).trans hz1.le
        obtain ⟨_, _, hHF_pt⟩ := hHF (y.β t) (hβHF_all t htc) ν hν
        obtain ⟨_, _, _, ⟨wd', hwd', hwd'_bd⟩, _⟩ := hHF_pt z hz_cut
        have hfun : (fun β' => profW ν β' z) = fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) z := by
          funext β'; unfold profW; rw [abs_of_nonneg (by linarith)]
        unfold refSdotV refDot; rw [hfun, hwd'.deriv]; exact hwd'_bd
      rw [abs_mul, abs_of_nonneg hsm_t.2.2.2.1]
      exact (mul_le_mul hsm_t.2.2.2.2.1 hSdot_450 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)

/-! ### Section 5: Hot temperature cutoff gradient on `ChartCtx` (`HotTempCutoff.hot_temp_cutoff`) -/

private lemma limit_s1_Icc_moving {s₀ s₁ Xmax p : ℝ} (hs01 : s₀ < s₁)
    {G : ℝ → ℝ → ℝ} {lo hi R : ℝ → ℝ}
    (hG_c : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc s₀ s₁ ×ˢ Ioo 0 Xmax))
    (hlo_c : ContinuousOn lo (Icc s₀ s₁))
    (hhi_c : ContinuousOn hi (Icc s₀ s₁))
    (hR_c : ContinuousOn R (Icc s₀ s₁))
    (hlo0 : 0 < lo s₁) (hlohi : lo s₁ < hi s₁) (hhiX : hi s₁ < Xmax)
    (hopen : ∀ s ∈ Ico s₀ s₁, ∀ x ∈ Icc (lo s) (hi s), |G s x| ≤ R s * (1 + x) ^ p) :
    ∀ x ∈ Icc (lo s₁) (hi s₁), |G s₁ x| ≤ R s₁ * (1 + x) ^ p := by
  have hs1 : s₁ ∈ Icc s₀ s₁ := ⟨hs01.le, le_rfl⟩
  let sn : ℕ → ℝ := fun n => s₁ - (s₁ - s₀) / ((n : ℝ) + 2)
  have hsn_in : ∀ n, sn n ∈ Ico s₀ s₁ := fun n => by
    have hlen : 0 < s₁ - s₀ := sub_pos.mpr hs01
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_lt : (s₁ - s₀) / ((n : ℝ) + 2) < s₁ - s₀ := div_lt_self hlen (by linarith)
    exact ⟨by dsimp only [sn]; linarith,
      by dsimp only [sn]; linarith [div_pos hlen (by linarith : (0 : ℝ) < (n : ℝ) + 2)]⟩
  have hsn_t : Tendsto sn atTop (𝓝[Icc s₀ s₁] s₁) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sn ?_
      (Eventually.of_forall fun n => Ico_subset_Icc_self (hsn_in n))
    have h0 : Tendsto (fun n : ℕ => (s₁ - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [sn] using tendsto_const_nhds.sub h0
  have hInt : ∀ x ∈ Ioo (lo s₁) (hi s₁), |G s₁ x| ≤ R s₁ * (1 + x) ^ p := fun x hx => by
    have hx_in : x ∈ Ioo 0 Xmax := ⟨lt_trans hlo0 hx.1, lt_trans hx.2 hhiX⟩
    have hev1 : ∀ᶠ n in atTop, lo (sn n) ≤ x :=
      ((tendsto_order.mp ((hlo_c s₁ hs1).tendsto.comp hsn_t)).2 x hx.1).mono fun _ h => h.le
    have hev2 : ∀ᶠ n in atTop, x ≤ hi (sn n) :=
      ((tendsto_order.mp ((hhi_c s₁ hs1).tendsto.comp hsn_t)).1 x hx.2).mono fun _ h => h.le
    have hpair : Tendsto (fun n => (sn n, x)) atTop (𝓝[Icc s₀ s₁ ×ˢ Ioo 0 Xmax] (s₁, x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_nhds_of_tendsto_nhdsWithin hsn_t).prodMk_nhds tendsto_const_nhds)
        (Eventually.of_forall fun n => ⟨Ico_subset_Icc_self (hsn_in n), hx_in⟩)
    have hL : Tendsto (fun n => |G (sn n) x|) atTop (𝓝 |G s₁ x|) :=
      continuous_abs.continuousAt.tendsto.comp ((hG_c (s₁, x) ⟨hs1, hx_in⟩).tendsto.comp hpair)
    have hRt : Tendsto (fun n => R (sn n) * (1 + x) ^ p) atTop (𝓝 (R s₁ * (1 + x) ^ p)) :=
      ((hR_c s₁ hs1).tendsto.comp hsn_t).mul_const ((1 + x) ^ p)
    exact le_of_tendsto_of_tendsto hL hRt ((hev1.and hev2).mono fun n ⟨h1, h2⟩ =>
      hopen (sn n) (hsn_in n) x ⟨h1, h2⟩)
  have hGx_c : ContinuousOn (fun x => |G s₁ x|) (Ioo 0 Xmax) :=
    continuous_abs.comp_continuousOn
      (hG_c.comp (f := fun x : ℝ => (s₁, x)) (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs1, hx⟩)
  have h0d : Tendsto (fun m : ℕ => (hi s₁ - lo s₁) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hlo
  · let xm : ℕ → ℝ := fun m => lo s₁ + (hi s₁ - lo s₁) / ((m : ℝ) + 2)
    have hxm_t : Tendsto xm atTop (𝓝 (lo s₁)) := by simpa [xm] using tendsto_const_nhds.add h0d
    have hxm_in : ∀ m, xm m ∈ Ioo (lo s₁) (hi s₁) := fun m => by
      have hlen : 0 < hi s₁ - lo s₁ := sub_pos.mpr hlohi
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact ⟨by dsimp only [xm]; linarith [div_pos hlen (by linarith : (0 : ℝ) < (m : ℝ) + 2)],
        by dsimp only [xm]; linarith [div_lt_self hlen (by linarith : (1 : ℝ) < (m : ℝ) + 2)]⟩
    have hL := (hGx_c.continuousAt (Ioo_mem_nhds hlo0 (lt_trans hlohi hhiX))).tendsto.comp hxm_t
    have hRt : Tendsto (fun m => R s₁ * (1 + xm m) ^ p) atTop (𝓝 (R s₁ * (1 + lo s₁) ^ p)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add hxm_t).rpow_const (Or.inl (by linarith)))
    exact le_of_tendsto_of_tendsto hL hRt (Eventually.of_forall fun m => hInt (xm m) (hxm_in m))
  · rcases hx.2.eq_or_lt with rfl | hhi
    · let ym : ℕ → ℝ := fun m => hi s₁ - (hi s₁ - lo s₁) / ((m : ℝ) + 2)
      have hym_t : Tendsto ym atTop (𝓝 (hi s₁)) := by simpa [ym] using tendsto_const_nhds.sub h0d
      have hym_in : ∀ m, ym m ∈ Ioo (lo s₁) (hi s₁) := fun m => by
        have hlen : 0 < hi s₁ - lo s₁ := sub_pos.mpr hlohi
        have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        exact ⟨by dsimp only [ym]; linarith [div_lt_self hlen (by linarith : (1 : ℝ) < (m : ℝ) + 2)],
          by dsimp only [ym]; linarith [div_pos hlen (by linarith : (0 : ℝ) < (m : ℝ) + 2)]⟩
      have hL := (hGx_c.continuousAt (Ioo_mem_nhds (lt_trans hlo0 hlohi) hhiX)).tendsto.comp hym_t
      have hRt : Tendsto (fun m => R s₁ * (1 + ym m) ^ p) atTop (𝓝 (R s₁ * (1 + hi s₁) ^ p)) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.add hym_t).rpow_const (Or.inl (by linarith)))
      exact le_of_tendsto_of_tendsto hL hRt (Eventually.of_forall fun m => hInt (ym m) (hym_in m))
    · exact hInt x ⟨hlo, hhi⟩

private lemma limit_s1_Ici_zero {s₀ s₁ Xmax Xcut p : ℝ} (hs01 : s₀ < s₁)
    {G : ℝ → ℝ → ℝ} {lo R : ℝ → ℝ}
    (hG_c : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc s₀ s₁ ×ˢ Ioo 0 Xmax))
    (hlo_c : ContinuousOn lo (Icc s₀ s₁))
    (hR_c : ContinuousOn R (Icc s₀ s₁))
    (hG_zero : ∀ x, Xcut < x → G s₁ x = 0)
    (hlo0 : 0 < lo s₁) (hloX : lo s₁ < Xmax) (hXcut : Xcut < Xmax) (hR0 : 0 ≤ R s₁)
    (hopen : ∀ s ∈ Ico s₀ s₁, ∀ x ≥ lo s, |G s x| ≤ R s * (1 + x) ^ p) :
    ∀ x ≥ lo s₁, |G s₁ x| ≤ R s₁ * (1 + x) ^ p := by
  have hs1 : s₁ ∈ Icc s₀ s₁ := ⟨hs01.le, le_rfl⟩
  let sn : ℕ → ℝ := fun n => s₁ - (s₁ - s₀) / ((n : ℝ) + 2)
  have hsn_in : ∀ n, sn n ∈ Ico s₀ s₁ := fun n => by
    have hlen : 0 < s₁ - s₀ := sub_pos.mpr hs01
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_lt : (s₁ - s₀) / ((n : ℝ) + 2) < s₁ - s₀ := div_lt_self hlen (by linarith)
    exact ⟨by dsimp only [sn]; linarith,
      by dsimp only [sn]; linarith [div_pos hlen (by linarith : (0 : ℝ) < (n : ℝ) + 2)]⟩
  have hsn_t : Tendsto sn atTop (𝓝[Icc s₀ s₁] s₁) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sn ?_
      (Eventually.of_forall fun n => Ico_subset_Icc_self (hsn_in n))
    have h0 : Tendsto (fun n : ℕ => (s₁ - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [sn] using tendsto_const_nhds.sub h0
  have hGt : ∀ x, lo s₁ < x → |G s₁ x| ≤ R s₁ * (1 + x) ^ p := fun x hx => by
    by_cases hbig : Xcut < x
    · rw [hG_zero x hbig, abs_zero]
      exact mul_nonneg hR0 (Real.rpow_nonneg (by linarith) _)
    · push Not at hbig
      have hx_in : x ∈ Ioo 0 Xmax := ⟨lt_trans hlo0 hx, lt_of_le_of_lt hbig hXcut⟩
      have hev : ∀ᶠ n in atTop, lo (sn n) ≤ x :=
        ((tendsto_order.mp ((hlo_c s₁ hs1).tendsto.comp hsn_t)).2 x hx).mono fun _ h => h.le
      have hpair : Tendsto (fun n => (sn n, x)) atTop (𝓝[Icc s₀ s₁ ×ˢ Ioo 0 Xmax] (s₁, x)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((tendsto_nhds_of_tendsto_nhdsWithin hsn_t).prodMk_nhds tendsto_const_nhds)
          (Eventually.of_forall fun n => ⟨Ico_subset_Icc_self (hsn_in n), hx_in⟩)
      have hL : Tendsto (fun n => |G (sn n) x|) atTop (𝓝 |G s₁ x|) :=
        continuous_abs.continuousAt.tendsto.comp ((hG_c (s₁, x) ⟨hs1, hx_in⟩).tendsto.comp hpair)
      have hRt : Tendsto (fun n => R (sn n) * (1 + x) ^ p) atTop (𝓝 (R s₁ * (1 + x) ^ p)) :=
        ((hR_c s₁ hs1).tendsto.comp hsn_t).mul_const ((1 + x) ^ p)
      exact le_of_tendsto_of_tendsto hL hRt (hev.mono fun n hn => hopen (sn n) (hsn_in n) x hn)
  have hGx_c : ContinuousOn (fun x => |G s₁ x|) (Ioo 0 Xmax) :=
    continuous_abs.comp_continuousOn
      (hG_c.comp (f := fun x : ℝ => (s₁, x)) (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs1, hx⟩)
  intro x hx
  rcases hx.eq_or_lt with rfl | hgt
  · let xm : ℕ → ℝ := fun m => lo s₁ + (Xmax - lo s₁) / ((m : ℝ) + 2)
    have h0d : Tendsto (fun m : ℕ => (Xmax - lo s₁) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hxm_t : Tendsto xm atTop (𝓝 (lo s₁)) := by simpa [xm] using tendsto_const_nhds.add h0d
    have hL := (hGx_c.continuousAt (Ioo_mem_nhds hlo0 hloX)).tendsto.comp hxm_t
    have hRt : Tendsto (fun m => R s₁ * (1 + xm m) ^ p) atTop (𝓝 (R s₁ * (1 + lo s₁) ^ p)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add hxm_t).rpow_const (Or.inl (by linarith)))
    exact le_of_tendsto_of_tendsto hL hRt (Eventually.of_forall fun m =>
      hGt (xm m) (by dsimp only [xm]; linarith [div_pos (sub_pos.mpr hloX) (by linarith [Nat.cast_nonneg (α := ℝ) m] : (0 : ℝ) < (m : ℝ) + 2)]))
  · exact hGt x hgt

set_option maxHeartbeats 2800000 in
/-- Applies `HotTempCutoff.hot_temp_cutoff` (with `q = 0`) on `ChartCtx`, passing to `s = s₁`
by continuity, yielding uniform pointwise bounds on `Icc (cutPoint Kg' P) 3` and `Ici (cutPoint Kg' P)`
with `Kh' := max Kh 108` and `Kg' := max Kg 110`. -/
theorem hot_temp_cutoff_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus R Kh Kg Cstar Jf : ℝ} {χ : ℝ → ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hνlt : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (hR : 0 < R) (hχ : IsPhysCutoff R χ) (hKh_pos : 0 < Kh) (hKhg : Kh < Kg)
    (hCstar : 0 < Cstar) (hJf : 0 ≤ Jf)
    (M₀ Ng Nδ Nn Ngi : PosPoly) :
    let Kg' := max Kg 110
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let B := ys.B ρ
          let Δ := deltaScale M₀ ρ a (y.β s)
          let δ := Nδ.eval a * Δ
          let bh := cutPoint Kh P
          (∀ X : ℝ, 0 ≤ T (y.τ s) X ∧ 0 ≤ F (y.τ s) X) ∧
          (∀ x ∈ Icc bh (4 * ys.Xi ρ R),
            let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
            ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-Jf) * E0⁻¹ * √(bh / x) ∧
            -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
            ys.rawZv ν ρ T x ≤ 2 * δ)) →
        (let ys₀ := y.state s₀
         let a₀ := ys₀.a ν
         let P₀ := ys₀.P ν
         let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
         let δ₀ := Nδ.eval a₀ * Δ₀
         let bh₀ := cutPoint Kh P₀
         (∀ x ∈ Ioo bh₀ (bh₀ + 3 / a₀), |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * P₀ * δ₀) ∧
         (∀ x ∈ Ioo (bh₀ + 1 / a₀) (4 * ys₀.Xi ρ R),
           |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * δ₀ * (1 + x) ^ (3 / 2 : ℝ))) →
        ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          let DVv := dilOp (ys.cutVv ν ρ χ T)
          (∀ x ∈ Icc (cutPoint Kg' P) 3, |DVv x| ≤ N.eval a * P * Δ) ∧
          (∀ x ≥ cutPoint Kg' P, |DVv x| ≤ N.eval a * P * Δ * (1 + x) ^ (5 / 2 : ℝ)) := by
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  set Kh' : ℝ := max Kh 108
  set Kg' : ℝ := max Kg 110
  have hKh'_pos : 0 < Kh' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hKh'g' : Kh' < Kg' :=
    max_lt_iff.mpr ⟨lt_of_lt_of_le hKhg (le_max_left _ _), lt_of_lt_of_le (by norm_num) (le_max_right _ _)⟩
  -- Build `Qeff` so `δ_eff = Qeff(a) * Δ` absorbs `2 * δ`, `2 * Nn * δ`, `Ng * Δ`, and `1`
  obtain ⟨Qeff, hQeff_eval⟩ : ∃ Q : PosPoly, ∀ a,
      Q.eval a = 2 * (Nn.eval a + 2) * Nδ.eval a + Ng.eval a + 1 := by
    refine ⟨((PosPoly.const 2 (by norm_num)).mul ((Nn.add (PosPoly.const 2 (by norm_num))).mul Nδ)).add
      (Ng.add (PosPoly.const 1 one_pos)), fun a => ?_⟩
    simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]; ring
  obtain ⟨Kχ, hKχ_nn, hχ_d⟩ := physCutoff_deriv_bound hR hχ
  obtain ⟨Kin, hKin_pos, hNgi_le⟩ := posPoly_le_const_mul_pow Ngi
  obtain ⟨βreg, hβreg, hReg⟩ := hot_chart_regularity hν hρ
  obtain ⟨Cl, βhf, C₀, hCl, hβhf, hC₀, hHF_chart⟩ := chart_to_hotFuelChart hν hνlt hρ hKm hKmp hR (le_max_right Kh 108) M₀ Ng Qeff
  -- Instantiate `HotTempCutoff.hot_temp_cutoff` ONCE with `q = 0`, `Atail = 0`, `Cm = 1`, `Nc = 1`, `A = 2`
  obtain ⟨P₀, Np, _, _, _, _, hNp_nn, _, _, hHTC⟩ := hot_temp_cutoff (c₀ := innerC0)
    (Kh := Kh') (Kg := Kg') (Cl := Cl) (Cm := 1) (Kin := 8 * Kin) (m := (Ngi.deg : ℝ))
    (cP := 4) (q := 0) (ρ := (ρ : ℝ)) (C₀ := C₀) (CF := Cstar) (L := ν⁻¹) (Nc := 1)
    (A := 2) (J := Jf) (R := R) (Kχ := Kχ) (Atail := 0)
    (χ := χ) (χ' := deriv χ)
    hKh'_pos hKh'g' hCl zero_le_one (by positivity) (Nat.cast_nonneg _) (by norm_num) le_rfl
    hρ2 hC₀ hCstar.le (by positivity) zero_le_one hJf hR hKχ_nn le_rfl
    (fun X => (hχ_d X).1) hχ.2.2.1 (fun X => (hχ_d X).2)
    (fun X hX => hχ.2.2.2.2 X (by rw [abs_of_nonneg (by linarith)]; exact hX))
  set μdeg : ℕ := max 1 Ngi.deg
  obtain ⟨N, hN_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = (Np + 1) * (1 + a) ^ μdeg * Qeff.eval a :=
    ⟨(PosPoly.oneAddPow (Np + 1) (by positivity) μdeg).mul Qeff, fun a => by
      simp only [PosPoly.eval_mul, PosPoly.eval_oneAddPow]⟩
  obtain ⟨Q_big, hQbig_eval⟩ : ∃ Q : PosPoly, ∀ a, Q.eval a = (max P₀ 1 + Kg' + |Kh| + |innerC0| + 1) * (1 + a) ^ 3 :=
    ⟨PosPoly.oneAddPow (max P₀ 1 + Kg' + |Kh| + |innerC0| + 1) (by positivity) 3,
      fun a => by simp only [PosPoly.eval_oneAddPow]⟩
  obtain ⟨βbig, hβbig, hbig_sm⟩ := posPoly_refA_mul_rpow_neg_le Q_big one_pos (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨Q_δ1, hQδ1_eval⟩ : ∃ Q : PosPoly, ∀ a, Q.eval a = Qeff.eval a * M₀.eval a :=
    ⟨Qeff.mul M₀, fun a => PosPoly.eval_mul _ _ _⟩
  obtain ⟨βδ1, hβδ1, hδ1_sm⟩ := posPoly_refA_mul_rpow_neg_le Q_δ1 (show 0 < pExp ρ - 1 by linarith) one_pos
  obtain ⟨βP2, hβP2, hP2_sm⟩ := posPoly_refA_mul_rpow_neg_le (PosPoly.const 1 one_pos)
    (show 0 < 3 - pExp ρ by
      have : pExp ρ ≤ 2 := by unfold pExp; rw [div_le_iff₀ (by linarith)]; linarith
      linarith)
    (show 0 < M₀.coeff 0 by exact M₀.pos_zero)
  obtain ⟨βe, hβe, he_sm⟩ := posPoly_refA_mul_rpow_neg_le Ng one_pos
    (show 0 < M₀.coeff 0 / 2 by have := M₀.pos_zero; positivity)
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βμ, hβμ, hμ_sm⟩ := posPoly_refA_mul_rpow_neg_le (PosPoly.oneAddPow 16 (by norm_num) 3)
    (show 0 < 1 / ν - pExp ρ by rw [one_div]; linarith)
    (show 0 < M₀.coeff 0 / (16 * Real.exp 7) by have := M₀.pos_zero; positivity)
  set βstar := max (max (max βreg βhf) (max βbig βδ1)) (max (max βP2 βe) (max (max βCF βS) (max βμ (Real.exp 20))))
  have hβstar_gt1 : 1 < βstar := lt_of_lt_of_le hβreg (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨N, βstar, hβstar_gt1, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀_C1 hT₀_C1 hβ₀ hH1 hval hinit => ?_⟩
  have hpath : ChartPathCtx ν ρ y s₀ s₁ :=
    ⟨hctx.s₀_lt_s₁, hctx.β_gt_one, hctx.K_pos, hctx.denom_pos, hctx.deriv_β, hctx.deriv_K, hctx.contDiff_h⟩
  have hβ_all : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (ChartPathCtx.β_ge_initial hpath (fun r hr => (hH1 r hr).2.2.1) ht)
  have hL := le_max_left (max (max βreg βhf) (max βbig βδ1)) (max (max βP2 βe) (max (max βCF βS) (max βμ (Real.exp 20))))
  have hR' := le_max_right (max (max βreg βhf) (max βbig βδ1)) (max (max βP2 βe) (max (max βCF βS) (max βμ (Real.exp 20))))
  have hβreg_all : ∀ t ∈ Icc s₀ s₁, βreg ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL) (hβ_all t ht)
  have hβhf_0 : βhf ≤ y.β s₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL) hβ₀
  have hβbig_all : ∀ t ∈ Icc s₀ s₁, βbig ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL) (hβ_all t ht)
  have hβδ1_all : ∀ t ∈ Icc s₀ s₁, βδ1 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL) (hβ_all t ht)
  have hβP2_all : ∀ t ∈ Icc s₀ s₁, βP2 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR') (hβ_all t ht)
  have hβe_all : ∀ t ∈ Icc s₀ s₁, βe ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR') (hβ_all t ht)
  have hβCF_all : ∀ t ∈ Icc s₀ s₁, βCF ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hR')) (hβ_all t ht)
  have hβS_all : ∀ t ∈ Icc s₀ s₁, βS ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hR')) (hβ_all t ht)
  have hβμ_all : ∀ t ∈ Icc s₀ s₁, βμ ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hR')) (hβ_all t ht)
  have hβe20_all : ∀ t ∈ Icc s₀ s₁, Real.exp 20 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hR')) (hβ_all t ht)
  -- Global `Xmax` covering `4 * Ξ` and `3` on `Icc s₀ s₁`
  have hβ_c : ContinuousOn y.β (Icc s₀ s₁) := fun t ht => (hctx.deriv_β t ht).continuousWithinAt
  have hK_c : ContinuousOn y.K (Icc s₀ s₁) := fun t ht => (hctx.deriv_K t ht).continuousWithinAt
  have hh_c : ContinuousOn y.h (Icc s₀ s₁) := hctx.contDiff_h.continuousOn
  have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) :=
    (hβ_c.div (continuousOn_const.mul hK_c) fun t ht => (mul_pos hρ0 (hctx.K_pos t ht)).ne').rpow_const
      fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht)) (mul_pos hρ0 (hctx.K_pos t ht))).ne'
  have hcalW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) :=
    ContinuousOn.add (continuousOn_const.mul (hβ_c.log fun t ht => (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne'))
      (continuousOn_const.mul ((hβ_c.log fun t ht => (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne').log fun t ht =>
        (Real.log_pos (hctx.β_gt_one t ht)).ne'))
  have hlam_c : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (((hcalW_c.sub hB_c).div_const 2).add hh_c)
  have hΞ_c : ContinuousOn (fun t => (y.state t).Xi ρ R) (Icc s₀ s₁) :=
    continuousOn_const.div hlam_c fun t _ => (Real.exp_pos _).ne'
  obtain ⟨Xtop, hXtop⟩ := isCompact_Icc.exists_bound_of_continuousOn hΞ_c
  set Xmax : ℝ := max (4 * max Xtop 0 + 4) 8
  have hXmax_pos : 0 < Xmax := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h4Ξ_lt : ∀ t ∈ Icc s₀ s₁, 4 * (y.state t).Xi ρ R < Xmax := fun t ht => by
    have h1 : (y.state t).Xi ρ R ≤ max Xtop 0 :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hXtop t ht)).trans (le_max_left _ _)
    have h2 : 4 * max Xtop 0 + 4 ≤ Xmax := le_max_left _ _
    linarith
  obtain ⟨_, _, _, _, _, _, hv_reg, _, _, hdv_reg, _, hd2v_reg, _, hC2_reg, hd1_reg, hdt_reg,
    hdtv_reg, _, hpde_reg⟩ := hReg F₀ T₀ F T τmax y s₀ s₁ Xmax hctx hF₀_C1 hT₀_C1 hβreg_all hXmax_pos
  -- Step A: prove the conclusion on every subinterval `[s₀, t₁]` (`t₁ ∈ Ioo s₀ s₁`) via `hHTC`!
  have hopen_s : ∀ s ∈ Ico s₀ s₁,
      let ys := y.state s
      let a := ys.a ν
      let P := ys.P ν
      let Δ := deltaScale M₀ ρ a (y.β s)
      let DVv := dilOp (ys.cutVv ν ρ χ T)
      (∀ x ∈ Icc (cutPoint Kg' P) 3, |DVv x| ≤ N.eval a * P * Δ) ∧
      (∀ x ≥ cutPoint Kg' P, |DVv x| ≤ N.eval a * P * Δ * (1 + x) ^ (5 / 2 : ℝ)) := by
    intro s hs
    let t₁ : ℝ := (s + s₁) / 2
    have ht₁ : t₁ ∈ Ioo s₀ s₁ := ⟨by dsimp only [t₁]; linarith [hs.1, hs.2], by dsimp only [t₁]; linarith [hs.2]⟩
    have hs_in : s ∈ Icc s₀ t₁ := ⟨hs.1, by dsimp only [t₁]; linarith [hs.2]⟩
    have hsub : Icc s₀ t₁ ⊆ Icc s₀ s₁ := Icc_subset_Icc_right ht₁.2.le
    have hsubO : Ioo s₀ t₁ ⊆ Ioo s₀ s₁ := Ioo_subset_Ioo_right ht₁.2.le
    have hsubIoc : Ioc s₀ t₁ ⊆ Ioo s₀ s₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
    obtain ⟨hHFC, hHF_extra⟩ := hHF_chart F₀ T₀ F T τmax y s₀ s₁ t₁ hctx hβhf_0 hH1 ht₁
    let af : ℝ → ℝ := fun t => refA ν (y.β t)
    let Pf : ℝ → ℝ := fun t => refP ν (y.β t)
    let Δf : ℝ → ℝ := fun t => deltaScale M₀ ρ (af t) (y.β t)
    let δf : ℝ → ℝ := fun t => Qeff.eval (af t) * Δf t
    let Ξf : ℝ → ℝ := fun t => (y.state t).Xi ρ R
    let aeff_ext : ℝ → ℝ := fun t => y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t))
    let ef : ℝ → ℝ := fun t => (y.state t).speedE ν ρ
    let εf : ℝ → ℝ := fun t => (y.state t).eps ν ρ
    let cf : ℝ → ℝ := fun t => y.cVelWithin ν s₀ s₁ t
    let Bf : ℝ → ℝ := fun t => (y.state t).B ρ
    let vf : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZv ν ρ T z
    let Φf : ℝ → ℝ → ℝ := fun t z => (y.state t).fullFuel ν ρ F z
    let Hf : ℝ → ℝ → ℝ := fun t z => dTime vf t z - dSpace2 vf t z + aeff_ext t * z * dSpace vf t z
    let E₀f : ℝ → ℝ → ℝ := fun t z => profEvalE ν (y.β t) z * Real.exp (lawQB ρ (Bf t) ((y.state t).yh ν z))
    let yhf : ℝ → ℝ → ℝ := fun t z => (y.state t).yh ν z
    let w0dotf : ℝ → ℝ → ℝ := fun t z => refSdotV ν (y.β t) z
    let rf : ℝ → ℝ → ℝ := fun t z => profR canonK canonK' ν (y.β t) z
    let Favf : ℝ → ℝ → ℝ := fun t z => refFaV ν (y.β t) z
    have haeff_eq : ∀ t ∈ Icc s₀ t₁, aeff_ext t = y.aEffWithin ν s₀ s₁ t := fun t ht => by
      dsimp only [aeff_ext]; rw [min_eq_right (hsub ht).2, max_eq_right (hsub ht).1]
    -- Helper: `1 / 2 ≤ cutPoint Kh P ≤ cutPoint Kh' P ≤ 2`, `1 ≤ cutPoint Kh' P`, `bh' - bh < 1 / a`, `P ≥ P₀ * a^2`
    have hcut_bds : ∀ t ∈ Icc s₀ t₁,
        1 / 2 ≤ cutPoint Kh (Pf t) ∧ 1 ≤ cutPoint Kh' (Pf t) ∧
        cutPoint Kh (Pf t) ≤ cutPoint Kh' (Pf t) ∧ cutPoint Kh' (Pf t) ≤ 2 ∧
        cutPoint Kh' (Pf t) - cutPoint Kh (Pf t) < 1 / af t ∧
        P₀ * af t ^ 2 ≤ Pf t := by
      intro t ht
      have htc := hsub ht
      have hSt := hS ν hν (y.β t) (hβS_all t htc)
      have ha0 : 0 < af t := by linarith [hSt.1]
      have hβ0 : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t htc)
      have hP0 : 0 < Pf t := lt_of_lt_of_le hβ0 hSt.2.2.2.2.2.1
      have hP1 : 1 ≤ Pf t := by linarith [hctx.β_gt_one t htc, hSt.2.2.2.2.2.1]
      have hlog20 : 20 ≤ Real.log (Pf t) := by
        rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) ((hβe20_all t htc).trans hSt.2.2.2.2.2.1)
      have hlogP_le_a : Real.log (Pf t) ≤ af t := (hCF (y.β t) (hβCF_all t htc) ν hν).hlogP
      have hbig_t := hbig_sm ν hν (y.β t) (hβbig_all t htc)
      rw [hQbig_eval, Real.rpow_neg_one, ← div_eq_mul_inv] at hbig_t
      have hQ_P : (max P₀ 1 + Kg' + |Kh| + |innerC0| + 1) * (1 + af t) ^ 3 ≤ Pf t / 8 := by
        have h1 : (max P₀ 1 + Kg' + |Kh| + |innerC0| + 1) * (1 + af t) ^ 3 ≤ y.β t / 8 := by
          rw [div_le_iff₀ hβ0] at hbig_t; linarith
        linarith [hSt.2.2.2.2.2.1]
      have ha2_le3 : (1 + af t) ^ 2 ≤ (1 + af t) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have ha_le3 : 1 + af t ≤ (1 + af t) ^ 3 := by
        have h1 : (1 + af t) ^ 1 ≤ (1 + af t) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
        simpa using h1
      have hKh_lo : 1 / 2 ≤ cutPoint Kh (Pf t) := by
        unfold cutPoint
        have h1 : -|innerC0| / Pf t ≤ (Kh * Real.log (Pf t) - innerC0) / Pf t := by
          apply div_le_div_of_nonneg_right _ hP0.le
          have : 0 ≤ Kh * Real.log (Pf t) := by positivity
          linarith [le_abs_self innerC0]
        have h2 : |innerC0| / Pf t ≤ 1 / 8 := by
          rw [div_le_iff₀ hP0]
          have h3 : |innerC0| ≤ (max P₀ 1 + Kg' + |Kh| + |innerC0| + 1) * (1 + af t) ^ 3 := by
            have h1' : 1 ≤ (1 + af t) ^ 3 := one_le_pow₀ (by linarith)
            have h2' : |innerC0| ≤ max P₀ 1 + Kg' + |Kh| + |innerC0| + 1 := by
              linarith [le_max_right P₀ 1, hKh'_pos, hKh'g', abs_nonneg Kh]
            exact h2'.trans (le_mul_of_one_le_right (by linarith [le_max_right P₀ 1, hKh'_pos, hKh'g', abs_nonneg Kh, abs_nonneg innerC0]) h1')
          linarith
        linarith [show -|innerC0| / Pf t = -(|innerC0| / Pf t) by ring]
      have hKh'_ge1 : 1 ≤ cutPoint Kh' (Pf t) := by
        unfold cutPoint
        have hnum : 0 ≤ Kh' * Real.log (Pf t) - innerC0 := by
          have : 108 * 20 ≤ Kh' * Real.log (Pf t) := mul_le_mul (le_max_right Kh 108) hlog20 (by norm_num) (by linarith [hKh'_pos])
          linarith [innerC0_bounds.2]
        linarith [div_nonneg hnum hP0.le]
      have hKh'_le2 : cutPoint Kh' (Pf t) ≤ 2 := by
        unfold cutPoint
        have hnum : Kh' * Real.log (Pf t) - innerC0 ≤ (Kg' + |innerC0|) * (1 + af t) := by
          have h1 : Kh' * Real.log (Pf t) ≤ Kg' * (1 + af t) :=
            mul_le_mul hKh'g'.le (by linarith) (by linarith) (by linarith [hKh'_pos, hKh'g'])
          have h2 : -innerC0 ≤ |innerC0| * (1 + af t) :=
            (neg_le_abs innerC0).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
          linarith
        have h3 : (Kg' + |innerC0|) * (1 + af t) ≤ (max P₀ 1 + Kg' + |Kh| + |innerC0| + 1) * (1 + af t) ^ 3 :=
          mul_le_mul (by linarith [le_max_right P₀ 1, abs_nonneg Kh]) ha_le3 (by linarith) (by linarith [le_max_right P₀ 1, hKh'_pos, hKh'g', abs_nonneg Kh, abs_nonneg innerC0])
        have hdiv : (Kh' * Real.log (Pf t) - innerC0) / Pf t ≤ 1 := by
          rw [div_le_one hP0]; linarith
        linarith
      have hgap : cutPoint Kh' (Pf t) - cutPoint Kh (Pf t) < 1 / af t := by
        unfold cutPoint
        have hrew : 1 + (Kh' * Real.log (Pf t) - innerC0) / Pf t - (1 + (Kh * Real.log (Pf t) - innerC0) / Pf t) =
            (Kh' - Kh) * Real.log (Pf t) / Pf t := by ring
        rw [hrew, div_lt_div_iff₀ hP0 ha0, one_mul]
        have hKh_le : Kh' - Kh ≤ Kg' + |Kh| := by linarith [neg_abs_le Kh, hKh'g']
        have h1 : (Kh' - Kh) * Real.log (Pf t) * af t ≤ (Kg' + |Kh|) * (1 + af t) ^ 2 := by
          have hnn : 0 ≤ Real.log (Pf t) * af t := by positivity
          have ha2 : Real.log (Pf t) * af t ≤ (1 + af t) ^ 2 := by
            have h' : Real.log (Pf t) * af t ≤ (1 + af t) * (1 + af t) :=
              mul_le_mul (by linarith) (by linarith) ha0.le (by linarith)
            linarith [sq (1 + af t)]
          calc (Kh' - Kh) * Real.log (Pf t) * af t = (Kh' - Kh) * (Real.log (Pf t) * af t) := by ring
            _ ≤ (Kg' + |Kh|) * (1 + af t) ^ 2 := mul_le_mul hKh_le ha2 hnn (by linarith [hKh'_pos, hKh'g', abs_nonneg Kh])
        have h2 : (Kg' + |Kh|) * (1 + af t) ^ 2 ≤ (max P₀ 1 + Kg' + |Kh| + |innerC0| + 1) * (1 + af t) ^ 3 :=
          mul_le_mul (by linarith [le_max_right P₀ 1, abs_nonneg innerC0]) ha2_le3 (by positivity)
            (by linarith [le_max_right P₀ 1, hKh'_pos, hKh'g', abs_nonneg Kh, abs_nonneg innerC0])
        linarith
      have hP_ge : P₀ * af t ^ 2 ≤ Pf t := by
        have h1 : P₀ * af t ^ 2 ≤ max P₀ 1 * (1 + af t) ^ 3 := by
          have ha_sq : af t ^ 2 ≤ (1 + af t) ^ 3 :=
            (pow_le_pow_left₀ ha0.le (by linarith) 2).trans ha2_le3
          exact mul_le_mul (le_max_left P₀ 1) ha_sq (sq_nonneg _) (by linarith [le_max_right P₀ 1])
        have h2 : max P₀ 1 * (1 + af t) ^ 3 ≤ (max P₀ 1 + Kg' + |Kh| + |innerC0| + 1) * (1 + af t) ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith [hKh'_pos, hKh'g', abs_nonneg Kh, abs_nonneg innerC0]) (by positivity)
        linarith
      exact ⟨hKh_lo, hKh'_ge1, cutPoint_mono hP1 (le_max_left Kh 108), hKh'_le2, hgap, hP_ge⟩
    -- Domain subset maps into `Icc s₀ s₁ ×ˢ Icc 0 Xmax` and `Ioo s₀ s₁ ×ˢ Ioo 0 Xmax`
    have hdom_cc : {p : ℝ × ℝ | p.1 ∈ Icc s₀ t₁ ∧ stripCut Kh' innerC0 (Pf p.1) ≤ p.2 ∧ p.2 ≤ 4 * Ξf p.1} ⊆
        Icc s₀ s₁ ×ˢ Icc 0 Xmax := fun p hp =>
      ⟨hsub hp.1, ⟨by have h := hp.2.1; rw [stripCut_eq_cutPoint] at h; linarith [(hcut_bds p.1 hp.1).2.1],
        hp.2.2.trans (h4Ξ_lt p.1 (hsub hp.1)).le⟩⟩
    have hdom_oc : {p : ℝ × ℝ | p.1 ∈ Icc s₀ t₁ ∧ stripCut Kh' innerC0 (Pf p.1) < p.2 ∧ p.2 < 4 * Ξf p.1} ⊆
        Icc s₀ s₁ ×ˢ Icc 0 Xmax := fun p hp => hdom_cc ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
    have hdom_oo : {p : ℝ × ℝ | p.1 ∈ Ioo s₀ t₁ ∧ stripCut Kh' innerC0 (Pf p.1) < p.2 ∧ p.2 < 4 * Ξf p.1} ⊆
        Ioo s₀ s₁ ×ˢ Ioo 0 Xmax := fun p hp =>
      ⟨hsubO hp.1, ⟨by have h := hp.2.1; rw [stripCut_eq_cutPoint] at h; linarith [(hcut_bds p.1 (Ioo_subset_Icc_self hp.1)).2.1],
        lt_trans hp.2.2 (h4Ξ_lt p.1 (hsub (Ioo_subset_Icc_self hp.1)))⟩⟩
    have hHf_c : ContinuousOn (Function.uncurry Hf)
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ t₁ ∧ stripCut Kh' innerC0 (Pf p.1) < p.2 ∧ p.2 < 4 * Ξf p.1} := by
      have hdt_c := hdtv_reg.mono hdom_oo
      have hd2_c := hd2v_reg.mono hdom_oo
      have hdx_c := hdv_reg.mono (hdom_oo.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      exact (hdt_c.sub hd2_c).add
        (((hHFC.aeffc.comp continuous_fst).continuousOn.mul continuousOn_snd).mul hdx_c)
    -- Apply `hHTC` on `[s₀, t₁]`!
    have hres := hHTC hHFC.slow hHFC.aeffc
      (fun t ht => ⟨(hcut_bds t ht).2.2.2.2.2, (hHF_extra t ht).1⟩)
      (hv_reg.mono hdom_cc)
      (fun t ht => (hC2_reg t (hsubIoc ht)).1.mono
        (Ioo_subset_Ioo (by rw [stripCut_eq_cutPoint, state_P_eq]; linarith [(hcut_bds t (Ioc_subset_Icc_self ht)).2.1])
          (h4Ξ_lt t (hsub (Ioc_subset_Icc_self ht))).le))
      (hdv_reg.mono hdom_oc)
      (fun t ht z hz => (hdt_reg t (hsubO ht) z
        ⟨by have h := hz.1; rw [stripCut_eq_cutPoint, state_P_eq] at h; linarith [(hcut_bds t (Ioo_subset_Icc_self ht)).2.1],
         lt_trans hz.2 (h4Ξ_lt t (hsub (Ioo_subset_Icc_self ht)))⟩).1)
      (hdtv_reg.mono hdom_oo)
      hHf_c
      (fun t _ z _ => by dsimp only [Hf]; ring)
      -- Value bounds on `Icc (stripCut Kh' innerC0 (Pf t)) (4 * Ξf t)`
      (fun t ht z hz1 hz2 => by
        simp only [state_a_eq, state_P_eq, stripCut_eq_cutPoint] at hz1 ⊢
        have htc := hsub ht
        have hcb := hcut_bds t ht
        have hv_all := (hval t htc).2 z ⟨hcb.2.2.1.trans hz1, hz2⟩
        simp only [state_a_eq, state_P_eq] at hv_all
        have hSt := hS ν hν (y.β t) (hβS_all t htc)
        have ha0 : 0 ≤ af t := by linarith [hSt.1]
        have hΔ0 : 0 ≤ Δf t := mul_nonneg (M₀.eval_nonneg ha0)
          (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hctx.β_gt_one t htc)) _).le
        have hδ_le : Nδ.eval (af t) * Δf t ≤ δf t / 2 := by
          dsimp only [δf]; rw [hQeff_eval]
          have hNn0 := Nn.eval_nonneg ha0
          have hNδ0 := Nδ.eval_nonneg ha0
          have hNg0 := Ng.eval_nonneg ha0
          have h1 : 2 * Nδ.eval (af t) ≤ 2 * (Nn.eval (af t) + 2) * Nδ.eval (af t) + Ng.eval (af t) + 1 := by nlinarith
          have := mul_le_mul_of_nonneg_right h1 hΔ0; linarith
        have hNn_le : 2 * Nn.eval (af t) * (Nδ.eval (af t) * Δf t) ≤ δf t := by
          dsimp only [δf]; rw [hQeff_eval]
          have hNn0 := Nn.eval_nonneg ha0
          have hNδ0 := Nδ.eval_nonneg ha0
          have hNg0 := Ng.eval_nonneg ha0
          have h1 : 2 * Nn.eval (af t) * Nδ.eval (af t) ≤ 2 * (Nn.eval (af t) + 2) * Nδ.eval (af t) + Ng.eval (af t) + 1 := by nlinarith
          have := mul_le_mul_of_nonneg_right h1 hΔ0; linarith
        constructor
        · -- Lower bound: `-(1 * δf t * √(z / bh')) ≤ -(Nn * δ * √(z / bh)) ≤ v`
          have hratio : √(z / cutPoint Kh (Pf t)) ≤ 2 * √(z / cutPoint Kh' (Pf t)) := by
            have hbh0 : 0 < cutPoint Kh (Pf t) := by linarith [hcb.1]
            have hbh'0 : 0 < cutPoint Kh' (Pf t) := by linarith [hcb.2.1]
            have hdiv : z / cutPoint Kh (Pf t) ≤ 4 * (z / cutPoint Kh' (Pf t)) := by
              rw [show 4 * (z / cutPoint Kh' (Pf t)) = z * (4 / cutPoint Kh' (Pf t)) by ring, div_eq_mul_inv]
              refine mul_le_mul_of_nonneg_left ?_ (by linarith [hcb.2.1, hz1])
              rw [← one_div, div_le_div_iff₀ hbh0 hbh'0]
              linarith [hcb.1, hcb.2.2.2.1]
            calc √(z / cutPoint Kh (Pf t)) ≤ √(4 * (z / cutPoint Kh' (Pf t))) := Real.sqrt_le_sqrt hdiv
              _ = √4 * √(z / cutPoint Kh' (Pf t)) := Real.sqrt_mul (by norm_num) _
              _ = 2 * √(z / cutPoint Kh' (Pf t)) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hmul : Nn.eval (af t) * (Nδ.eval (af t) * Δf t) * √(z / cutPoint Kh (Pf t)) ≤
              1 * δf t * √(z / cutPoint Kh' (Pf t)) := by
            calc Nn.eval (af t) * (Nδ.eval (af t) * Δf t) * √(z / cutPoint Kh (Pf t))
                ≤ Nn.eval (af t) * (Nδ.eval (af t) * Δf t) * (2 * √(z / cutPoint Kh' (Pf t))) :=
                  mul_le_mul_of_nonneg_left hratio (mul_nonneg (Nn.eval_nonneg ha0) (mul_nonneg (Nδ.eval_nonneg ha0) hΔ0))
              _ = (2 * Nn.eval (af t) * (Nδ.eval (af t) * Δf t)) * √(z / cutPoint Kh' (Pf t)) := by ring
              _ ≤ 1 * δf t * √(z / cutPoint Kh' (Pf t)) := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_right hNn_le (Real.sqrt_nonneg _)
          dsimp only [af, Pf, Δf, δf] at hmul; linarith [hv_all.2.1]
        · -- Upper bound: `v ≤ 2 * δ ≤ δf t * 1 ≤ δf t * (2 - √(bh' / z))`
          have hsq1 : √(cutPoint Kh' (Pf t) / z) ≤ 1 := by
            rw [Real.sqrt_le_one, div_le_one (by linarith [hcb.2.1, hz1])]; exact hz1
          have hδf_nn : 0 ≤ δf t := mul_nonneg (Qeff.eval_nonneg ha0) hΔ0
          have h1 : δf t ≤ δf t * (2 - √(cutPoint Kh' (Pf t) / z)) :=
            le_mul_of_one_le_right hδf_nn (by linarith)
          dsimp only [af, Pf, Δf, δf] at h1 hδ_le; linarith [hv_all.2.2, hδ_le])
      -- Slow chart inequalities on `Ioo s₀ t₁`
      (fun t ht => by
        have htc := hsub (Ioo_subset_Icc_self ht)
        have hH1t := hH1 t htc
        have hSt := hS ν hν (y.β t) (hβS_all t htc)
        have hF := hCF (y.β t) (hβCF_all t htc) ν hν
        have ha0 : 0 < af t := by linarith [hSt.1]
        have hβ0 : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t htc)
        have hP0 : 0 < Pf t := lt_of_lt_of_le hβ0 hSt.2.2.2.2.2.1
        have hΔ0 : 0 < Δf t := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0 _)
        have hQge1 : 1 ≤ Qeff.eval (af t) := by
          rw [hQeff_eval]; have := Nn.eval_nonneg ha0.le; have := Nδ.eval_nonneg ha0.le; have := Ng.eval_nonneg ha0.le; nlinarith
        have hΔ_le_δ : Δf t ≤ δf t := le_mul_of_one_le_left hΔ0.le hQge1
        have hΔ_le_aδ : Δf t ≤ af t * δf t := hΔ_le_δ.trans (le_mul_of_one_le_left (hΔ0.le.trans hΔ_le_δ) (by linarith [hSt.1]))
        have he_le_ε : ef t ≤ εf t := by
          have hμ0 : 0 ≤ (y.state t).mu ν := hF.hmu.le
          have hA0 : 0 ≤ (y.state t).A := (Real.exp_pos _).le
          dsimp only [ef, εf]; unfold ChartState.eps
          linarith [mul_nonneg hA0 hμ0]
        have he_le_half : ef t ≤ (1 / 2) * Δf t := by
          have h1 := he_sm ν hν (y.β t) (hβe_all t htc)
          have h2 : ef t ≤ Ng.eval (af t) * y.β t ^ (-pExp ρ) := hH1t.2.2.2.1
          have h3 : Ng.eval (af t) * y.β t ^ (-pExp ρ) = (Ng.eval (af t) * y.β t ^ (-1 : ℝ)) * y.β t ^ (1 - pExp ρ) := by
            rw [mul_assoc, ← Real.rpow_add hβ0]; congr 2; ring
          have h4 : (M₀.coeff 0 / 2) * y.β t ^ (1 - pExp ρ) ≤ (1 / 2) * Δf t := by
            dsimp only [Δf, deltaScale]
            have := mul_le_mul_of_nonneg_right (M₀.eval_ge_const ha0.le) (Real.rpow_pos_of_pos hβ0 (1 - pExp ρ)).le
            linarith
          rw [h3] at h2
          exact h2.trans ((mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ0 _).le).trans h4)
        have hAμ_le_half : (y.state t).A * (y.state t).mu ν ≤ (1 / 2) * Δf t := by
          have hδ1 := hδ1_sm ν hν (y.β t) (hβδ1_all t htc)
          rw [hQδ1_eval, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at hδ1
          have hh1 : |y.h t| ≤ 1 := by
            have h1 : |y.h t| ≤ Ng.eval (af t) * Δf t := by
              have hH := hH1t.2.2.2.2; rw [state_a_eq] at hH
              linarith [hH, abs_nonneg (y.state t).b, abs_nonneg (cf t)]
            have hNgQ : Ng.eval (af t) ≤ Qeff.eval (af t) := by
              rw [hQeff_eval]; have := Nn.eval_nonneg ha0.le; have := Nδ.eval_nonneg ha0.le; nlinarith
            have h2 : Ng.eval (af t) * Δf t ≤ δf t := mul_le_mul_of_nonneg_right hNgQ hΔ0.le
            exact h1.trans (h2.trans (by dsimp only [δf, Δf, deltaScale]; linarith))
          have hA8 : (y.state t).A ≤ 8 := by
            unfold ChartState.A
            have h2h : 2 * y.h t ≤ 2 := by linarith [(abs_le.mp hh1).2]
            have he2 : Real.exp 2 ≤ 8 := by
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
              have := Real.exp_one_lt_d9; nlinarith [Real.exp_pos 1]
            exact (Real.exp_le_exp.mpr h2h).trans he2
          have hμ_bd : (y.state t).mu ν ≤ 16 * Real.exp 7 * af t ^ 3 * y.β t ^ (1 - 1 / ν) := by
            have hP1 : 1 ≤ Pf t := by linarith [hctx.β_gt_one t htc, hSt.2.2.2.2.2.1]
            exact (le_mul_of_one_le_right hF.hmu.le hP1).trans hF.hmuP
          have hμ_s := hμ_sm ν hν (y.β t) (hβμ_all t htc)
          rw [PosPoly.eval_oneAddPow] at hμ_s
          have ha3 : af t ^ 3 ≤ (1 + af t) ^ 3 := pow_le_pow_left₀ ha0.le (by linarith) 3
          have hsplit : y.β t ^ (1 - 1 / ν) = y.β t ^ (-(1 / ν - pExp ρ)) * y.β t ^ (1 - pExp ρ) := by
            rw [← Real.rpow_add hβ0]; congr 1; ring
          have h1 : 16 * Real.exp 7 * af t ^ 3 * y.β t ^ (1 - 1 / ν) ≤ (M₀.coeff 0 / 16) * y.β t ^ (1 - pExp ρ) := by
            rw [hsplit]
            have h2 : 16 * af t ^ 3 * y.β t ^ (-(1 / ν - pExp ρ)) ≤ M₀.coeff 0 / (16 * Real.exp 7) :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha3 (by norm_num))
                (Real.rpow_pos_of_pos hβ0 _).le).trans hμ_s
            have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 7).le
            have h4 : Real.exp 7 * (M₀.coeff 0 / (16 * Real.exp 7)) = M₀.coeff 0 / 16 := by
              field_simp [(Real.exp_pos 7).ne']
            have h5 : 16 * Real.exp 7 * af t ^ 3 * y.β t ^ (-(1 / ν - pExp ρ)) ≤ M₀.coeff 0 / 16 := by linarith
            calc 16 * Real.exp 7 * af t ^ 3 * (y.β t ^ (-(1 / ν - pExp ρ)) * y.β t ^ (1 - pExp ρ))
                = (16 * Real.exp 7 * af t ^ 3 * y.β t ^ (-(1 / ν - pExp ρ))) * y.β t ^ (1 - pExp ρ) := by ring
              _ ≤ (M₀.coeff 0 / 16) * y.β t ^ (1 - pExp ρ) := mul_le_mul_of_nonneg_right h5 (Real.rpow_pos_of_pos hβ0 _).le
          have h2 : (y.state t).A * (y.state t).mu ν ≤ 8 * ((M₀.coeff 0 / 16) * y.β t ^ (1 - pExp ρ)) :=
            mul_le_mul hA8 (hμ_bd.trans h1) hF.hmu.le (by norm_num)
          have h3 : M₀.coeff 0 * y.β t ^ (1 - pExp ρ) ≤ Δf t :=
            mul_le_mul_of_nonneg_right (M₀.eval_ge_const ha0.le) (Real.rpow_pos_of_pos hβ0 _).le
          linarith
        have hδ1 : δf t ≤ 1 := by
          have h := hδ1_sm ν hν (y.β t) (hβδ1_all t htc)
          rw [hQδ1_eval, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h
          dsimp only [δf, Δf, deltaScale]; linarith
        have hc1 : |cf t| ≤ 1 * δf t := by
          rw [one_mul]
          have h1 : |cf t| ≤ Ng.eval (af t) * Δf t := by
            have hH := hH1t.2.2.2.2; rw [state_a_eq] at hH
            linarith [hH, abs_nonneg (y.h t), abs_nonneg (y.state t).b]
          have hNgQ : Ng.eval (af t) ≤ Qeff.eval (af t) := by
            rw [hQeff_eval]; have := Nn.eval_nonneg ha0.le; have := Nδ.eval_nonneg ha0.le; nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_right hNgQ hΔ0.le)
        have hP2 : Pf t ^ (-2 : ℝ) ≤ af t * δf t := by
          have h1 : Pf t ^ (-2 : ℝ) ≤ y.β t ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hβ0 hSt.2.2.2.2.2.1 (by norm_num)
          have h2 : y.β t ^ (-2 : ℝ) = y.β t ^ (-(3 - pExp ρ)) * y.β t ^ (1 - pExp ρ) := by
            rw [← Real.rpow_add hβ0]; congr 1; ring
          have h3 := hP2_sm ν hν (y.β t) (hβP2_all t htc)
          simp only [PosPoly.eval_const, one_mul] at h3
          have h4 : y.β t ^ (-2 : ℝ) ≤ M₀.coeff 0 * y.β t ^ (1 - pExp ρ) := by
            rw [h2]; exact mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hβ0 _).le
          have h5 : M₀.coeff 0 * y.β t ^ (1 - pExp ρ) ≤ Δf t :=
            mul_le_mul_of_nonneg_right (M₀.eval_ge_const ha0.le) (Real.rpow_pos_of_pos hβ0 _).le
          exact (h1.trans h4).trans (h5.trans hΔ_le_aδ)
        refine ⟨he_le_ε, ?_, hδ1, hc1, hP2, (hHF_extra t (Ioo_subset_Icc_self ht)).2.2.2.1⟩
        have hε_eq : εf t = ef t + (y.state t).A * (y.state t).mu ν := rfl
        show εf t ≤ af t * δf t
        linarith)
      -- Pointwise raw forcing bounds on `Ioo s₀ t₁ × Ioo bh' (4 Ξ)`
      (fun t ht z hz => by
        simp only [state_a_eq, state_P_eq, stripCut_eq_cutPoint] at hz ⊢
        have hto := hsubO ht
        have htc := Ioo_subset_Icc_self hto
        have ht_cc := Ioo_subset_Icc_self ht
        have hcb := hcut_bds t ht_cc
        have hP_extra := (hHF_extra t ht_cc).2.2.2.2.2 z ⟨hz.1.le, hz.2.le⟩
        have hv_all := (hval t htc).2 z ⟨hcb.2.2.1.trans hz.1.le, hz.2.le⟩
        have hTF_nn := (hval t htc).1 ((y.state t).lam ρ * z)
        have hSt := hS ν hν (y.β t) (hβS_all t htc)
        have ha0 : 0 ≤ af t := by linarith [hSt.1]
        have hβ0 : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t htc)
        have hK0 : 0 < y.K t := hctx.K_pos t htc
        have hΔ0 : 0 ≤ Δf t := mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_pos_of_pos hβ0 _).le
        have hδ_le : Nδ.eval (af t) * Δf t ≤ δf t := by
          dsimp only [δf]; rw [hQeff_eval]
          have := Nn.eval_nonneg ha0; have := Nδ.eval_nonneg ha0; have := Ng.eval_nonneg ha0
          have h1 : Nδ.eval (af t) ≤ 2 * (Nn.eval (af t) + 2) * Nδ.eval (af t) + Ng.eval (af t) + 1 := by nlinarith
          exact mul_le_mul_of_nonneg_right h1 hΔ0
        have hE0_pos : 0 < E₀f t z := mul_pos (Real.exp_pos _) (Real.exp_pos _)
        have hpos_arg : 0 ≤ 1 + (yhf t z + vf t z) / ((ρ : ℝ) * Bf t) := by
          rw [show 1 + (yhf t z + vf t z) / ((ρ : ℝ) * Bf t) = T (y.τ t) ((y.state t).lam ρ * z) / (y.state t).Theta ρ from
            one_add_yh_add_v_div_eq hρ hβ0 hK0 z]
          exact div_nonneg hTF_nn.1 (Theta_pos_of_pos hρ hβ0 hK0).le
        have hΦ_nn : 0 ≤ Φf t z :=
          mul_nonneg (mul_nonneg (div_pos hβ0 hK0).le hν0.le) hTF_nn.2
        have hΦ_bd : Φf t z ≤ Cstar * af t * δf t ^ 2 * Pf t ^ (-Jf) / E₀f t z * √(cutPoint Kh' (Pf t) / z) := by
          have hz0 : 0 < z := by linarith [hcb.2.1, hz.1]
          have hsq : √(cutPoint Kh (Pf t) / z) ≤ √(cutPoint Kh' (Pf t) / z) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hcb.2.2.1 hz0.le)
          have hδ2 : (Nδ.eval (af t) * Δf t) ^ 2 ≤ δf t ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Nδ.eval_nonneg ha0) hΔ0) hδ_le 2
          have hP0 : 0 < Pf t := lt_of_lt_of_le hβ0 hSt.2.2.2.2.2.1
          have h1 : Cstar * af t * (Nδ.eval (af t) * Δf t) ^ 2 * Pf t ^ (-Jf) * (E₀f t z)⁻¹ * √(cutPoint Kh (Pf t) / z) ≤
              Cstar * af t * δf t ^ 2 * Pf t ^ (-Jf) / E₀f t z * √(cutPoint Kh' (Pf t) / z) := by
            rw [div_eq_mul_inv]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hδ2 (by positivity))
                (Real.rpow_pos_of_pos hP0 _).le) (inv_pos.mpr hE0_pos).le)
              hsq (Real.sqrt_nonneg _) (by positivity)
          exact hv_all.1.trans h1
        have hpde_v := (hpde_reg t hto z ⟨by linarith [hcb.2.1, hz.1], lt_trans hz.2 (h4Ξ_lt t htc)⟩).1
        have hH_eq : Hf t z = εf t * vf t z + ν⁻¹ * E₀f t z *
            Real.exp (vf t z + QBf (ρ : ℝ) (Bf t) (yhf t z + vf t z) - QBf (ρ : ℝ) (Bf t) (yhf t z)) * Φf t z +
            (-rf t z - ef t * w0dotf t z + εf t * yhf t z + cf t * Favf t z) := by
          dsimp only [Hf]; rw [haeff_eq t ht_cc, hpde_v]; ring
        exact ⟨hE0_pos, hP_extra.2.2.1, hP_extra.2.2.2.1, hP_extra.2.2.2.2.1, hP_extra.2.2.2.2.2.1,
          hP_extra.2.2.2.2.2.2.1, hP_extra.2.2.2.2.2.2.2.1, hpos_arg, hΦ_nn, hΦ_bd, hH_eq⟩)
      -- Initial near derivative bound at `s₀` for `Kh'`
      (fun z hz => by
        simp only [state_a_eq, state_P_eq, stripCut_eq_cutPoint] at hz ⊢
        have hs0_cc : s₀ ∈ Icc s₀ t₁ := ⟨le_rfl, ht₁.1.le⟩
        have hcb0 := hcut_bds s₀ hs0_cc
        have hSt0 := hS ν hν (y.β s₀) (hβS_all s₀ (hsub hs0_cc))
        have ha0 : 1 ≤ af s₀ := by linarith [hSt0.1]
        have ha0_pos : 0 < af s₀ := by linarith
        have hβ0 : 0 < y.β s₀ := lt_trans zero_lt_one (hctx.β_gt_one s₀ (hsub hs0_cc))
        have hP0 : 1 ≤ Pf s₀ := by linarith [hctx.β_gt_one s₀ (hsub hs0_cc), hSt0.2.2.2.2.2.1]
        have hP0_pos : 0 < Pf s₀ := by linarith
        have hΔ0 : 0 ≤ Δf s₀ := mul_nonneg (M₀.eval_nonneg ha0_pos.le) (Real.rpow_pos_of_pos hβ0 _).le
        have hδ_le : Nδ.eval (af s₀) * Δf s₀ ≤ δf s₀ := by
          dsimp only [δf]; rw [hQeff_eval]
          have := Nn.eval_nonneg ha0_pos.le; have := Nδ.eval_nonneg ha0_pos.le; have := Ng.eval_nonneg ha0_pos.le
          exact mul_le_mul_of_nonneg_right (by nlinarith) hΔ0
        have hz_in : z ∈ Ioo 0 Xmax := ⟨by linarith [hcb0.2.1, hz.1], by
          have h3a : 3 / af s₀ ≤ 1 := by rw [div_le_one ha0_pos]; linarith [hSt0.1]
          have hX8 : 8 ≤ Xmax := le_max_right _ _
          have hz2 : z < cutPoint Kh' (Pf s₀) + 3 / af s₀ := hz.2
          linarith [hcb0.2.2.2.1]⟩
        refine ⟨(hd1_reg s₀ (hsub hs0_cc) z hz_in).2.1, ?_⟩
        by_cases hnear : z < cutPoint Kh (Pf s₀) + 3 / af s₀
        · have h1 := hinit.1 z ⟨lt_of_le_of_lt hcb0.2.2.1 hz.1, hnear⟩
          have h2 : Ngi.eval (af s₀) ≤ (8 * Kin) * af s₀ ^ (Ngi.deg : ℝ) := by
            rw [Real.rpow_natCast]
            have h' := hNgi_le (af s₀) ha0
            have : 0 ≤ Kin * af s₀ ^ Ngi.deg := by positivity
            linarith
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right h2 hP0_pos.le) hδ_le
            (mul_nonneg (Nδ.eval_nonneg ha0_pos.le) hΔ0)
            (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ha0_pos.le _)) hP0_pos.le))
        · push Not at hnear
          have hfar_lo : cutPoint Kh (Pf s₀) + 1 / af s₀ < z := by
            have h1a : 0 < 1 / af s₀ := by positivity
            have h3a : 3 / af s₀ = 3 * (1 / af s₀) := by ring
            linarith
          have hfar_hi : z < 4 * Ξf s₀ := by
            have hΞ4 : 4 ≤ Ξf s₀ := (hHF_extra s₀ hs0_cc).1
            have h3a : 3 / af s₀ ≤ 1 := by rw [div_le_one ha0_pos]; linarith [hSt0.1]
            have hz2 : z < cutPoint Kh' (Pf s₀) + 3 / af s₀ := hz.2
            linarith [hcb0.2.2.2.1]
          have h1 := hinit.2 z ⟨hfar_lo, hfar_hi⟩
          have hz3 : 1 + z ≤ 4 := by
            have h3a : 3 / af s₀ ≤ 1 := by rw [div_le_one ha0_pos]; linarith [hSt0.1]
            have hz2 : z < cutPoint Kh' (Pf s₀) + 3 / af s₀ := hz.2
            linarith [hcb0.2.2.2.1]
          have hpow8 : (1 + z) ^ (3 / 2 : ℝ) ≤ 8 := by
            calc (1 + z) ^ (3 / 2 : ℝ) ≤ (4 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by linarith [hz_in.1]) hz3 (by norm_num)
              _ = 8 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2, ← Real.rpow_mul (by norm_num)]
                  norm_num
          have hNgi := hNgi_le (af s₀) ha0
          rw [← Real.rpow_natCast] at hNgi
          have hδf0 : 0 ≤ δf s₀ := mul_nonneg (Qeff.eval_nonneg ha0_pos.le) hΔ0
          calc |deriv (vf s₀) z| ≤ Ngi.eval (af s₀) * (Nδ.eval (af s₀) * Δf s₀) * (1 + z) ^ (3 / 2 : ℝ) := h1
            _ ≤ (Kin * af s₀ ^ (Ngi.deg : ℝ)) * δf s₀ * 8 :=
                mul_le_mul (mul_le_mul hNgi hδ_le (mul_nonneg (Nδ.eval_nonneg ha0_pos.le) hΔ0)
                  (mul_nonneg hKin_pos.le (Real.rpow_nonneg ha0_pos.le _)))
                  hpow8 (Real.rpow_nonneg (by linarith [hz_in.1]) _)
                  (mul_nonneg (mul_nonneg hKin_pos.le (Real.rpow_nonneg ha0_pos.le _)) hδf0)
            _ = (8 * Kin) * af s₀ ^ (Ngi.deg : ℝ) * 1 * δf s₀ := by ring
            _ ≤ (8 * Kin) * af s₀ ^ (Ngi.deg : ℝ) * Pf s₀ * δf s₀ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP0
                  (mul_nonneg (by positivity) (Real.rpow_nonneg ha0_pos.le _))) hδf0)
      -- Initial far derivative bound at `s₀` for `Kh'`
      (fun z hz => by
        simp only [state_a_eq, state_P_eq, stripCut_eq_cutPoint] at hz ⊢
        have hs0_cc : s₀ ∈ Icc s₀ t₁ := ⟨le_rfl, ht₁.1.le⟩
        have hcb0 := hcut_bds s₀ hs0_cc
        have hSt0 := hS ν hν (y.β s₀) (hβS_all s₀ (hsub hs0_cc))
        have ha0 : 1 ≤ af s₀ := by linarith [hSt0.1]
        have ha0_pos : 0 < af s₀ := by linarith
        have hβ0 : 0 < y.β s₀ := lt_trans zero_lt_one (hctx.β_gt_one s₀ (hsub hs0_cc))
        have hΔ0 : 0 ≤ Δf s₀ := mul_nonneg (M₀.eval_nonneg ha0_pos.le) (Real.rpow_pos_of_pos hβ0 _).le
        have hδ_le : Nδ.eval (af s₀) * Δf s₀ ≤ δf s₀ := by
          dsimp only [δf]; rw [hQeff_eval]
          have := Nn.eval_nonneg ha0_pos.le; have := Nδ.eval_nonneg ha0_pos.le; have := Ng.eval_nonneg ha0_pos.le
          exact mul_le_mul_of_nonneg_right (by nlinarith) hΔ0
        have hz1_lo : cutPoint Kh' (Pf s₀) + 1 / af s₀ < z := hz.1
        have hz_in : z ∈ Ioo 0 Xmax := ⟨by linarith [hcb0.2.1, show 0 < 1 / af s₀ by positivity],
          lt_trans hz.2 (h4Ξ_lt s₀ (hsub hs0_cc))⟩
        refine ⟨(hd1_reg s₀ (hsub hs0_cc) z hz_in).2.1, ?_⟩
        have h1 := hinit.2 z ⟨lt_of_le_of_lt (by simp only [state_a_eq, state_P_eq]; linarith [hcb0.2.2.1]) hz1_lo, hz.2⟩
        have hNgi : Ngi.eval (af s₀) ≤ (8 * Kin) * af s₀ ^ (Ngi.deg : ℝ) := by
          rw [Real.rpow_natCast]
          have h' := hNgi_le (af s₀) ha0
          have : 0 ≤ Kin * af s₀ ^ Ngi.deg := by positivity
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hNgi hδ_le
          (mul_nonneg (Nδ.eval_nonneg ha0_pos.le) hΔ0)
          (mul_nonneg (by positivity) (Real.rpow_nonneg ha0_pos.le _)))
          (Real.rpow_nonneg (by linarith [hz_in.1]) _)))
      (fun t ht => (hHF_extra t ht).2.2.1)
      (fun t ht => by show 2 ≤ refA ν (y.β t); linarith [(hS ν hν (y.β t) (hβS_all t (hsub ht))).1])
      s hs_in
    -- Convert `cutDil χ (vf s) (R / Ξf s) (Pf s) (δf s)` to `dilOp (ys.cutVv ν ρ χ T) / (Pf s * δf s)`
    have hP0 : 0 < Pf s := lt_of_lt_of_le (lt_trans zero_lt_one (hctx.β_gt_one s (hsub hs_in)))
      (hS ν hν (y.β s) (hβS_all s (hsub hs_in))).2.2.2.2.2.1
    have ha0 : 1 ≤ af s := by linarith [(hS ν hν (y.β s) (hβS_all s (hsub hs_in))).1]
    have hΔ0 : 0 < Δf s := mul_pos (M₀.eval_pos (by linarith)) (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hctx.β_gt_one s (hsub hs_in))) _)
    have hδ0 : 0 < δf s := mul_pos (Qeff.eval_pos (by linarith)) hΔ0
    have hlam_eq : R / Ξf s = (y.state s).lam ρ := by
      dsimp only [Ξf]; unfold ChartState.Xi; field_simp [hR.ne', (Real.exp_pos _).ne']
    have hcut_eq : ∀ x : ℝ, |dilOp ((y.state s).cutVv ν ρ χ T) x| =
        Pf s * δf s * |cutDil χ (vf s) (R / Ξf s) (Pf s) (δf s) x| := fun x => by
      unfold cutDil dilOp ChartState.cutVv
      rw [hlam_eq, abs_div, abs_of_pos (mul_pos hP0 hδ0)]
      exact (mul_div_cancel₀ _ (mul_pos hP0 hδ0).ne').symm
    have hNp_le : Np * af s ^ max 1 (Ngi.deg : ℝ) * Qeff.eval (af s) ≤ N.eval (af s) := by
      rw [hN_eval]
      have hpow : af s ^ max 1 (Ngi.deg : ℝ) ≤ (1 + af s) ^ μdeg := by
        have hcast : max (1 : ℝ) (Ngi.deg : ℝ) = (μdeg : ℝ) := by dsimp only [μdeg]; simp [Nat.cast_max]
        rw [hcast, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hpow (Real.rpow_nonneg (by linarith) _) (by positivity))
        (Qeff.eval_nonneg (by linarith))
    constructor
    · intro x hx
      rw [hcut_eq x]
      have h1 := hres.1 x hx
      calc Pf s * δf s * |cutDil χ (vf s) (R / Ξf s) (Pf s) (δf s) x|
          ≤ Pf s * δf s * (Np * af s ^ max 1 (Ngi.deg : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Np * af s ^ max 1 (Ngi.deg : ℝ) * Qeff.eval (af s)) * Pf s * Δf s := by dsimp only [δf]; ring
        _ ≤ N.eval (af s) * Pf s * Δf s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNp_le hP0.le) hΔ0.le
    · intro x hx
      rw [hcut_eq x]
      have h1 := hres.2.1 x hx
      calc Pf s * δf s * |cutDil χ (vf s) (R / Ξf s) (Pf s) (δf s) x|
          ≤ Pf s * δf s * (Np * af s ^ max 1 (Ngi.deg : ℝ) * (1 + x) ^ (5 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Np * af s ^ max 1 (Ngi.deg : ℝ) * Qeff.eval (af s)) * Pf s * Δf s * (1 + x) ^ (5 / 2 : ℝ) := by
            dsimp only [δf]; ring
        _ ≤ N.eval (af s) * Pf s * Δf s * (1 + x) ^ (5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNp_le hP0.le) hΔ0.le)
              (Real.rpow_nonneg (by
                have hcb := hcut_bds s hs_in
                have hle : cutPoint Kh' (Pf s) ≤ cutPoint Kg' (Pf s) :=
                  cutPoint_mono (by linarith [hctx.β_gt_one s (hsub hs_in), (hS ν hν (y.β s) (hβS_all s (hsub hs_in))).2.2.2.2.2.1]) hKh'g'.le
                rw [state_P_eq] at hx
                linarith [hcb.2.1, hx]) _)
  -- Step B: pass to `s = s₁` by continuity!
  intro s hs
  rcases hs.2.eq_or_lt with hs_eq | hslt
  · subst s
    -- `s = s₁`: first prove `|DVv s₁ x| ≤ RHS` for all `x > cutPoint Kg' (P s₁)` via `s_n ↑ s₁`, then at `x = cutPoint Kg' (P s₁)`!
    have hP_c : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s₁) := fun t ht =>
      (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_c t ht)
    have ha_c : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ s₁) := fun t ht =>
      (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_c t ht)
    have hΔ_c : ContinuousOn (fun t => deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) (Icc s₀ s₁) :=
      (M₀.continuous_eval.comp_continuousOn ha_c).mul
        (hβ_c.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne')
    have hcut_c : ContinuousOn (fun t => cutPoint Kg' ((y.state t).P ν)) (Icc s₀ s₁) := by
      unfold cutPoint
      have hP0_all : ∀ t ∈ Icc s₀ s₁, (y.state t).P ν ≠ 0 := fun t ht =>
        (lt_of_lt_of_le (lt_trans zero_lt_one (hctx.β_gt_one t ht)) (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.1).ne'
      exact continuousOn_const.add (((continuousOn_const.mul (hP_c.log hP0_all)).sub continuousOn_const).div hP_c hP0_all)
    -- Formula for `dilOp (cutVv)` on `Icc s₀ s₁ ×ˢ Ioo 0 Xmax` and vanishing for `x > 2 * Ξ`
    have hDVv_eq : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Ioo 0 Xmax,
        dilOp ((y.state t).cutVv ν ρ χ T) x =
          -(x * (deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ * (y.state t).rawZv ν ρ T x +
            χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x)) := fun t ht x hx => by
      have hdχ : HasDerivAt (fun z => χ ((y.state t).lam ρ * z)) (deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ) x := by
        have h := (hχ_d ((y.state t).lam ρ * x)).1.comp x ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))
        refine h.congr_deriv ?_; ring
      have hdv := (hd1_reg t ht x hx).2.1
      have hprod : HasDerivAt (fun z => χ ((y.state t).lam ρ * z) * (y.state t).rawZv ν ρ T z)
          ((deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ) * (y.state t).rawZv ν ρ T x +
            χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x) x := hdχ.mul hdv
      unfold dilOp ChartState.cutVv
      rw [hprod.deriv]
    have hDVv_zero : ∀ t ∈ Icc s₀ s₁, ∀ x : ℝ, 2 * (y.state t).Xi ρ R < x →
        dilOp ((y.state t).cutVv ν ρ χ T) x = 0 := fun t _ x hx => by
      have hlam0 : 0 < (y.state t).lam ρ := Real.exp_pos _
      have h2R : 2 * R < (y.state t).lam ρ * x := by
        unfold ChartState.Xi at hx
        have hlt : 2 * R / (y.state t).lam ρ < x := by rw [mul_div_assoc]; exact hx
        have := (div_lt_iff₀ hlam0).mp hlt
        linarith
      have hev : (y.state t).cutVv ν ρ χ T =ᶠ[𝓝 x] fun _ => 0 := by
        have hopen : IsOpen {z : ℝ | 2 * R < (y.state t).lam ρ * z} :=
          isOpen_lt continuous_const (continuous_const.mul continuous_id)
        refine Filter.eventually_of_mem (hopen.mem_nhds h2R) fun z hz => ?_
        have hz_gt : 2 * R < (y.state t).lam ρ * z := hz
        have hz_pos : 0 < (y.state t).lam ρ * z := lt_trans (by positivity) hz_gt
        unfold ChartState.cutVv
        rw [hχ.2.2.2.2 _ (by rw [abs_of_pos hz_pos]; exact hz_gt.le), zero_mul]
      unfold dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero]
    have hχ'_c : Continuous (deriv χ) := by
      have hcd2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
      have heq : deriv χ = fun X => fderiv ℝ χ X 1 := funext fun X =>
        ((hcd2.differentiable (by simp)).differentiableAt (x := X)).hasFDerivAt.hasDerivAt.deriv
      rw [heq]; exact (hcd2.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDVv_c : ContinuousOn (fun p : ℝ × ℝ => dilOp ((y.state p.1).cutVv ν ρ χ T) p.2) (Icc s₀ s₁ ×ˢ Ioo 0 Xmax) := by
      have hsubD : Icc s₀ s₁ ×ˢ Ioo 0 Xmax ⊆ Icc s₀ s₁ ×ˢ Icc 0 Xmax := prod_mono Subset.rfl Ioo_subset_Icc_self
      have h1 : ContinuousOn (fun p : ℝ × ℝ => -(p.2 * (deriv χ ((y.state p.1).lam ρ * p.2) * (y.state p.1).lam ρ *
          (y.state p.1).rawZv ν ρ T p.2 + χ ((y.state p.1).lam ρ * p.2) * dSpace (fun t z => (y.state t).rawZv ν ρ T z) p.1 p.2)))
          (Icc s₀ s₁ ×ˢ Ioo 0 Xmax) :=
        (continuousOn_snd.mul ((((hχ'_c.comp_continuousOn ((hlam_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Icc s₀ s₁ ×ˢ Ioo 0 Xmax) => hp.1).mul continuousOn_snd)).mul
          (hlam_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Icc s₀ s₁ ×ˢ Ioo 0 Xmax) => hp.1)).mul (hv_reg.mono hsubD)).add
          ((hχ.1.continuous.comp_continuousOn ((hlam_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Icc s₀ s₁ ×ˢ Ioo 0 Xmax) => hp.1).mul continuousOn_snd)).mul
            (hdv_reg.mono hsubD)))).neg
      exact h1.congr fun p hp => hDVv_eq p.1 hp.1 p.2 hp.2
    -- Pass to `s = s₁` using `limit_s1_Icc_moving` (with `p = 0`) and `limit_s1_Ici_zero` (with `p = 5/2`)
    have hcut_s1_ge1 : 1 ≤ cutPoint Kg' ((y.state s₁).P ν) := by
      unfold cutPoint
      have hSt1 := hS ν hν (y.β s₁) (hβS_all s₁ hs)
      have hP0 : 0 < (y.state s₁).P ν := lt_of_lt_of_le (lt_trans zero_lt_one (hctx.β_gt_one s₁ hs)) hSt1.2.2.2.2.2.1
      have hlog : 20 ≤ Real.log ((y.state s₁).P ν) := by
        rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) ((hβe20_all s₁ hs).trans hSt1.2.2.2.2.2.1)
      have hnum : 0 ≤ Kg' * Real.log ((y.state s₁).P ν) - innerC0 := by
        have : 110 * 20 ≤ Kg' * Real.log ((y.state s₁).P ν) :=
          mul_le_mul (le_max_right Kg 110) hlog (by norm_num) (by linarith [le_max_right Kg 110])
        linarith [innerC0_bounds.2]
      linarith [div_nonneg hnum hP0.le]
    have hcut_s1_le2 : cutPoint Kg' ((y.state s₁).P ν) ≤ 2 := by
      have hSt1 := hS ν hν (y.β s₁) (hβS_all s₁ hs)
      have ha0 : 0 < (y.state s₁).a ν := by show 0 < refA ν (y.β s₁); linarith [hSt1.1]
      have hβ0 : 0 < y.β s₁ := lt_trans zero_lt_one (hctx.β_gt_one s₁ hs)
      have hP0 : 0 < (y.state s₁).P ν := lt_of_lt_of_le hβ0 hSt1.2.2.2.2.2.1
      have hlogP_le_a : Real.log ((y.state s₁).P ν) ≤ (y.state s₁).a ν :=
        (hCF (y.β s₁) (hβCF_all s₁ hs) ν hν).hlogP
      have hbig_t := hbig_sm ν hν (y.β s₁) (hβbig_all s₁ hs)
      rw [hQbig_eval, Real.rpow_neg_one, ← div_eq_mul_inv] at hbig_t
      have hQ_P : (max P₀ 1 + Kg' + |Kh| + |innerC0| + 1) * (1 + (y.state s₁).a ν) ^ 3 ≤ (y.state s₁).P ν / 8 := by
        have h1 : (max P₀ 1 + Kg' + |Kh| + |innerC0| + 1) * (1 + (y.state s₁).a ν) ^ 3 ≤ y.β s₁ / 8 := by
          rw [state_a_eq]; rw [div_le_iff₀ hβ0] at hbig_t; linarith
        rw [state_P_eq]; linarith [hSt1.2.2.2.2.2.1]
      have ha_le3 : 1 + (y.state s₁).a ν ≤ (1 + (y.state s₁).a ν) ^ 3 := by
        have h1 : (1 + (y.state s₁).a ν) ^ 1 ≤ (1 + (y.state s₁).a ν) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
        simpa using h1
      unfold cutPoint
      have hnum : Kg' * Real.log ((y.state s₁).P ν) - innerC0 ≤ (Kg' + |innerC0|) * (1 + (y.state s₁).a ν) := by
        have h1 : Kg' * Real.log ((y.state s₁).P ν) ≤ Kg' * (1 + (y.state s₁).a ν) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith [hKh'_pos, hKh'g'])
        have h2 : -innerC0 ≤ |innerC0| * (1 + (y.state s₁).a ν) :=
          (neg_le_abs innerC0).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
        linarith
      have h3 : (Kg' + |innerC0|) * (1 + (y.state s₁).a ν) ≤
          (max P₀ 1 + Kg' + |Kh| + |innerC0| + 1) * (1 + (y.state s₁).a ν) ^ 3 :=
        mul_le_mul (by linarith [le_max_right P₀ 1, abs_nonneg Kh]) ha_le3 (by linarith)
          (by linarith [le_max_right P₀ 1, hKh'_pos, hKh'g', abs_nonneg Kh, abs_nonneg innerC0])
      have hdiv : (Kg' * Real.log ((y.state s₁).P ν) - innerC0) / (y.state s₁).P ν ≤ 1 := by
        rw [div_le_one hP0]; linarith
      linarith
    have hR_c : ContinuousOn (fun t => N.eval ((y.state t).a ν) * (y.state t).P ν *
        deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) (Icc s₀ s₁) :=
      ((N.continuous_eval.comp_continuousOn ha_c).mul hP_c).mul hΔ_c
    have hR0 : 0 ≤ N.eval ((y.state s₁).a ν) * (y.state s₁).P ν *
        deltaScale M₀ ρ ((y.state s₁).a ν) (y.β s₁) := by
      have ha0 : 0 ≤ (y.state s₁).a ν := by rw [state_a_eq]; linarith [(hS ν hν (y.β s₁) (hβS_all s₁ hs)).1]
      have hP0 : 0 ≤ (y.state s₁).P ν := (lt_of_lt_of_le (lt_trans zero_lt_one (hctx.β_gt_one s₁ hs))
        (hS ν hν (y.β s₁) (hβS_all s₁ hs)).2.2.2.2.2.1).le
      have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s₁).a ν) (y.β s₁) :=
        mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hctx.β_gt_one s₁ hs)) _).le
      exact mul_nonneg (mul_nonneg (N.eval_nonneg ha0) hP0) hΔ0
    have hX8 : (8 : ℝ) ≤ Xmax := le_max_right _ _
    have h2Ξ_lt : 2 * (y.state s₁).Xi ρ R < Xmax := by
      have := h4Ξ_lt s₁ hs; have hΞ0 : 0 < (y.state s₁).Xi ρ R := div_pos hR (Real.exp_pos _); linarith
    refine ⟨fun x hx => ?_, limit_s1_Ici_zero hctx.s₀_lt_s₁ hDVv_c hcut_c hR_c
      (hDVv_zero s₁ hs) (by linarith) (by linarith) h2Ξ_lt hR0 (fun t ht => (hopen_s t ht).2)⟩
    have h1 := limit_s1_Icc_moving (Xmax := Xmax) (p := (0 : ℝ)) (hi := fun _ => (3 : ℝ))
      hctx.s₀_lt_s₁ hDVv_c hcut_c continuousOn_const hR_c
      (by linarith) (by linarith) (by linarith)
      (fun t ht z hz => by simpa [Real.rpow_zero] using (hopen_s t ht).1 z hz) x hx
    simpa [Real.rpow_zero] using h1
  · exact hopen_s s ⟨hs.1, hslt⟩

/-! ### Section 6: Hot fuel & cutoff fuel gradient on `ChartCtx` (`HotFuelTheorem.hot_fuel_gradient`) -/

/-- Elementary potential bound `0 ≤ Ab ≤ 6 * exp (3 * C₀ + 4) * P ^ 2` on the hot region
whenever `0 ≤ T` (i.e. `0 ≤ 1 + (yh + v) / (ρ B)`), `yh + 2 log z ∈ [-C₀, C₀]`, `profEvalE ≤ 6 P² / z²`,
`z ≥ 1`, `v ≤ 2`, and `2 * (C₀ + 2) ≤ B`. -/
private lemma hot_potential_bound {ρ : ℕ} {C₀ P B Wh yh v z : ℝ}
    (hρ : 2 ≤ ρ) (hC₀ : 0 ≤ C₀) (hz1 : 1 ≤ z) (hB : 2 * (C₀ + 2) ≤ B)
    (hE_le : Real.exp (Wh + yh) ≤ 6 * P ^ 2 / z ^ 2)
    (hyh_abs : |yh + 2 * Real.log z| ≤ C₀)
    (hv_le : v ≤ 2) (hpos_arg : 0 ≤ 1 + (yh + v) / ((ρ : ℝ) * B)) :
    0 ≤ Real.exp (Wh + yh) * Real.exp (v + lawQB ρ B (yh + v)) ∧
    Real.exp (Wh + yh) * Real.exp (v + lawQB ρ B (yh + v)) ≤
      6 * Real.exp (3 * C₀ + 4) * P ^ 2 := by
  have hz0 : 0 < z := by linarith
  have hB0 : 0 < B := by linarith
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
  refine ⟨by positivity, ?_⟩
  -- Step 1: `exp Wh ≤ 6 * exp C₀ * P²` from `exp(Wh + yh) ≤ 6 P² / z²` and `yh ≥ -2 log z - C₀`
  have hWh_le : Real.exp Wh ≤ 6 * Real.exp C₀ * P ^ 2 := by
    have h1 : Real.exp (-2 * Real.log z - C₀) ≤ Real.exp yh :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hyh_abs).1])
    have h2 : Real.exp (-2 * Real.log z - C₀) = Real.exp (-C₀) / z ^ 2 := by
      rw [Real.exp_sub, show -2 * Real.log z = -(((2 : ℕ) : ℝ) * Real.log z) by norm_num,
        Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hz0 2), Real.exp_neg]
      field_simp [(pow_pos hz0 2).ne', (Real.exp_pos C₀).ne']
    rw [Real.exp_add] at hE_le
    have h3 : Real.exp Wh * (Real.exp (-C₀) / z ^ 2) ≤ 6 * P ^ 2 / z ^ 2 := by
      rw [← h2]; exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos Wh).le).trans hE_le
    have h4 : Real.exp Wh * Real.exp (-C₀) ≤ 6 * P ^ 2 := by
      have hz2 : 0 < z ^ 2 := pow_pos hz0 2
      have hmul := mul_le_mul_of_nonneg_right h3 hz2.le
      rw [mul_div_assoc', div_mul_cancel₀ _ hz2.ne', div_mul_cancel₀ _ hz2.ne'] at hmul
      exact hmul
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos C₀).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h5
    linarith
  -- Step 2: `B * ((1 + w / (ρ B))^ρ - 1) ≤ 2 * (C₀ + 2)` where `w = yh + v ≤ C₀ + 2`
  set w : ℝ := yh + v
  have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg hz1
  have hw_le : w ≤ C₀ + 2 := by dsimp only [w]; linarith [(abs_le.mp hyh_abs).2]
  have hQ_le : B * ((1 + w / ((ρ : ℝ) * B)) ^ ρ - 1) ≤ 2 * (C₀ + 2) := by
    by_cases hw : w ≤ 0
    · have hu_le1 : 1 + w / ((ρ : ℝ) * B) ≤ 1 := by
        have : w / ((ρ : ℝ) * B) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hw (by positivity)
        linarith
      have hpow : (1 + w / ((ρ : ℝ) * B)) ^ ρ ≤ 1 := pow_le_one₀ hpos_arg hu_le1
      have hnonpos : B * ((1 + w / ((ρ : ℝ) * B)) ^ ρ - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hB0.le (by linarith)
      linarith
    · push Not at hw
      have h1 : (1 + w / ((ρ : ℝ) * B)) ^ ρ ≤ Real.exp (w / B) := by
        have hbase : 1 + w / ((ρ : ℝ) * B) ≤ Real.exp (w / ((ρ : ℝ) * B)) := by
          linarith [Real.add_one_le_exp (w / ((ρ : ℝ) * B))]
        calc (1 + w / ((ρ : ℝ) * B)) ^ ρ
            ≤ Real.exp (w / ((ρ : ℝ) * B)) ^ ρ := pow_le_pow_left₀ hpos_arg hbase ρ
          _ = Real.exp ((ρ : ℝ) * (w / ((ρ : ℝ) * B))) := (Real.exp_nat_mul _ ρ).symm
          _ = Real.exp (w / B) := by congr 1; field_simp [hρ0.ne', hB0.ne']
      have hu_half : w / B ≤ 1 / 2 := by rw [div_le_iff₀ hB0]; linarith
      have hexp_lin : Real.exp (w / B) - 1 ≤ 2 * (w / B) := by
        have hneg : 1 - w / B ≤ Real.exp (-(w / B)) := by linarith [Real.add_one_le_exp (-(w / B))]
        have hpos1 : 0 < 1 - w / B := by linarith
        have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (w / B)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        have hle : Real.exp (w / B) ≤ 1 / (1 - w / B) := by
          rw [le_div_iff₀ hpos1]; linarith
        have hdiv : 1 / (1 - w / B) ≤ 1 + 2 * (w / B) := by
          rw [div_le_iff₀ hpos1]
          have hsq : 0 ≤ (w / B) * (1 - 2 * (w / B)) := mul_nonneg (div_nonneg hw.le hB0.le) (by linarith)
          linarith
        linarith
      have h2 : B * ((1 + w / ((ρ : ℝ) * B)) ^ ρ - 1) ≤ B * (2 * (w / B)) :=
        mul_le_mul_of_nonneg_left (by linarith) hB0.le
      have h3 : B * (2 * (w / B)) = 2 * w := by field_simp [hB0.ne']
      linarith
  -- Step 3: combine `exp(Wh + yh) * exp(v + lawQB ρ B (yh + v)) = exp Wh * exp(B * ((1 + w/(ρ B))^ρ - 1))`
  have hcombine : Real.exp (Wh + yh) * Real.exp (v + lawQB ρ B (yh + v)) =
      Real.exp Wh * Real.exp (B * ((1 + w / ((ρ : ℝ) * B)) ^ ρ - 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; unfold lawQB; dsimp only [w]; ring
  rw [hcombine]
  calc Real.exp Wh * Real.exp (B * ((1 + w / ((ρ : ℝ) * B)) ^ ρ - 1))
      ≤ (6 * Real.exp C₀ * P ^ 2) * Real.exp (2 * (C₀ + 2)) :=
        mul_le_mul hWh_le (Real.exp_le_exp.mpr hQ_le) (Real.exp_pos _).le (by positivity)
    _ = 6 * (Real.exp C₀ * Real.exp (2 * (C₀ + 2))) * P ^ 2 := by ring
    _ = 6 * Real.exp (3 * C₀ + 4) * P ^ 2 := by
        rw [← Real.exp_add, show C₀ + 2 * (C₀ + 2) = 3 * C₀ + 4 by ring]

set_option maxHeartbeats 2800000 in
/-- Applies `HotFuelTheorem.hot_fuel_gradient` on `ChartCtx` (passing to `s = s₁` by continuity)
and combines with the physical cutoff product rule, yielding pointwise bounds for BOTH uncut
`dilOp (rawZu)` on `[cutPoint K₁' P, 2 Ξ]` and cutoff `dilOp (cutVu)` on `[cutPoint K₁' P, ∞)`,
with `K₀' := max K₀ 108` and `K₁' := max K₁ 110`. -/
theorem hot_fuel_cutoff_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus R K₀ K₁ Cstar Jf : ℝ} {χ : ℝ → ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hνlt : ν < 1) (hρ : 2 ≤ ρ)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (hR : 0 < R) (hχ : IsPhysCutoff R χ) (hK₀ : 0 < K₀) (hK₀₁ : K₀ < K₁)
    (hCstar : 0 < Cstar) (hJf : 0 ≤ Jf)
    (M₀ Ng Nδ Ngi : PosPoly) :
    let K₁' := max K₁ 110
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let B := ys.B ρ
          let Δ := deltaScale M₀ ρ a (y.β s)
          let δ := Nδ.eval a * Δ
          let b₀ := cutPoint K₀ P
          (∀ X : ℝ, 0 ≤ T (y.τ s) X ∧ 0 ≤ F (y.τ s) X) ∧
          (∀ x ∈ Icc b₀ (4 * ys.Xi ρ R),
            let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
            ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-Jf) * E0⁻¹ * √(b₀ / x) ∧
            ys.rawZv ν ρ T x ≤ 2 * δ) ∧
          (∀ x ∈ Icc (cutPoint K₁ P) (2 * ys.Xi ρ R),
            let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
            profF ν (y.β s) x ≤ Cstar * a * δ ^ 2 * P ^ (-Jf) * E0⁻¹ * √(b₀ / x))) →
        (let ys₀ := y.state s₀
         let a₀ := ys₀.a ν
         let P₀ := ys₀.P ν
         let B₀ := ys₀.B ρ
         let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
         let δ₀ := Nδ.eval a₀ * Δ₀
         let b₀ := cutPoint K₀ P₀
         ∀ x ∈ Ioo b₀ (4 * ys₀.Xi ρ R),
           let E0 := profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ B₀ (ys₀.yh ν x))
           |deriv (ys₀.fullFuel ν ρ F) x| ≤
             Ngi.eval a₀ * (P₀ + a₀ * x) * (Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-Jf) * E0⁻¹ * √(b₀ / x))) →
        ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          let Du := dilOp (ys.rawZu ν ρ F)
          let DVu := dilOp (ys.cutVu ν ρ χ F)
          (∀ x ∈ Icc (cutPoint K₁' P) (2 * ys.Xi ρ R),
            |Du x| ≤ N.eval a * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ)) ∧
          (∀ x ≥ cutPoint K₁' P,
            |DVu x| ≤ N.eval a * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ)) := by
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  set K₀' : ℝ := max K₀ 108
  set K₁' : ℝ := max K₁ 110
  have hK₀'_pos : 0 < K₀' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hK₀'1' : K₀' < K₁' :=
    max_lt_iff.mpr ⟨lt_of_lt_of_le hK₀₁ (le_max_left _ _), lt_of_lt_of_le (by norm_num) (le_max_right _ _)⟩
  obtain ⟨Kχ, hKχ_nn, hχ_d⟩ := physCutoff_deriv_bound hR hχ
  obtain ⟨Kin, hKin_pos, hNgi_le⟩ := posPoly_le_const_mul_pow Ngi
  obtain ⟨βreg, hβreg, hReg⟩ := hot_chart_regularity hν hρ
  obtain ⟨Cl, βhf, C₀, hCl, hβhf, hC₀, hHF_chart⟩ := chart_to_hotFuelChart hν hνlt hρ hKm hKmp hR (le_max_right K₀ 108) M₀ Ng Nδ
  set Cp : ℝ := 6 * Real.exp (3 * C₀ + 4)
  have hCp_nn : 0 ≤ Cp := by positivity
  obtain ⟨P₀, Nhf, hNhf_nn, hHFG⟩ := hot_fuel_gradient (ρ := (ρ : ℝ)) (ν₀ := 1 / 2) (J := Jf)
    (Cst := Cstar) (K₀ := K₀') (K₁ := K₁') (c₀ := innerC0) (Cl := Cl) (C₁ := 4)
    (Rg := 2) (Re := 4) (Cp := Cp) (Nin := Kin) (CR := 5) (cE := 1 / 50) (kin := Ngi.deg)
    hρ2 (by norm_num) (by norm_num) hJf hCstar hK₀'_pos hK₀'1' hCl (by norm_num)
    (by norm_num) (by norm_num) hCp_nn hKin_pos.le (by norm_num) (by norm_num)
  -- Final polynomial `N` absorbing both `2 * Nhf * a^(kin+1) * Nδ(a)^2` and cutoff term `200 * R * Kχ * Cstar * a * Nδ(a)^2`
  set Ccut : ℝ := 2 * Nhf + 200 * R * Kχ * Cstar + 1
  have hCcut_pos : 0 < Ccut := by positivity
  obtain ⟨N, hN_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = Ccut * (1 + a) ^ (Ngi.deg + 1) * (Nδ.eval a) ^ 2 :=
    ⟨(PosPoly.oneAddPow Ccut hCcut_pos (Ngi.deg + 1)).mul (Nδ.mul Nδ), fun a => by
      simp only [PosPoly.eval_mul, PosPoly.eval_oneAddPow, sq]⟩
  -- Thresholds for `P ≥ P₀ a²`, `cutPoint K₁' P ≤ 2`, `δ ≤ 1`, `B ≥ 2 (C₀ + 2)`, `prof_physODE_and_smooth`, `ref_scale_bounds`
  obtain ⟨Q_big, hQbig_eval⟩ : ∃ Q : PosPoly, ∀ a, Q.eval a = (max P₀ 1 + K₁' + |K₀| + |innerC0| + 1) * (1 + a) ^ 3 :=
    ⟨PosPoly.oneAddPow (max P₀ 1 + K₁' + |K₀| + |innerC0| + 1) (by positivity) 3,
      fun a => by simp only [PosPoly.eval_oneAddPow]⟩
  obtain ⟨βbig, hβbig, hbig_sm⟩ := posPoly_refA_mul_rpow_neg_le Q_big one_pos (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨Q_δ1, hQδ1_eval⟩ : ∃ Q : PosPoly, ∀ a, Q.eval a = Nδ.eval a * M₀.eval a :=
    ⟨Nδ.mul M₀, fun a => PosPoly.eval_mul _ _ _⟩
  obtain ⟨βδ1, hβδ1, hδ1_sm⟩ := posPoly_refA_mul_rpow_neg_le Q_δ1 (show 0 < pExp ρ - 1 by linarith) one_pos
  obtain ⟨βsm, hβsm, hsm⟩ := prof_physODE_and_smooth
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  -- Threshold so `2 * (C₀ + 2) ≤ chartB ρ β K` for `K ∈ [Kminus / 2, Kplus]`
  have hB2_aux : ∃ βB > 1, ∀ β ≥ βB, ∀ K ∈ Icc (Kminus / 2) Kplus, 2 * (C₀ + 2) ≤ chartB ρ β K := by
    have hKp0 : 0 < Kplus := lt_of_lt_of_le hKm hKmp
    set cK := (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ
    have hcK : 0 < cK := by positivity
    set βB := max ((2 * (C₀ + 2) / cK) ^ (1 / pExp ρ) + 2) 100
    refine ⟨βB, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 100) (le_max_right _ _), fun β hβ K hK => ?_⟩
    have hB_lo : cK * β ^ pExp ρ ≤ chartB ρ β K := by
      have h1 := (chartB_bounds hρ hKm hK.1 hK.2 (by linarith [le_trans (le_max_right _ _) hβ] : 0 < β)).1
      have hrew : (β / ((ρ : ℝ) * Kplus)) ^ pExp ρ = cK * β ^ pExp ρ := by
        rw [show β / ((ρ : ℝ) * Kplus) = (1 / ((ρ : ℝ) * Kplus)) * β by ring,
          Real.mul_rpow (by positivity) (by linarith [le_trans (le_max_right _ _) hβ])]
      rwa [hrew] at h1
    have hbase : (2 * (C₀ + 2) / cK) ^ (1 / pExp ρ) ≤ β := by linarith [le_trans (le_max_left _ _) hβ]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase (by linarith : 0 ≤ pExp ρ)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : pExp ρ ≠ 0), Real.rpow_one] at hpow
    have h1 := mul_le_mul_of_nonneg_left hpow hcK.le
    rw [mul_div_cancel₀ _ hcK.ne'] at h1
    exact h1.trans hB_lo
  obtain ⟨βB, hβB, hB2⟩ := hB2_aux
  set βstar := max (max (max βreg βhf) (max βbig βδ1)) (max (max βsm βCF) (max (max βS βB) (Real.exp 20)))
  have hβstar_gt1 : 1 < βstar := lt_of_lt_of_le hβreg (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨N, βstar, hβstar_gt1, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀_C1 hT₀_C1 hβ₀ hH1 hval hinit => ?_⟩
  have hpath : ChartPathCtx ν ρ y s₀ s₁ :=
    ⟨hctx.s₀_lt_s₁, hctx.β_gt_one, hctx.K_pos, hctx.denom_pos, hctx.deriv_β, hctx.deriv_K, hctx.contDiff_h⟩
  have hβ_all : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (ChartPathCtx.β_ge_initial hpath (fun r hr => (hH1 r hr).2.2.1) ht)
  have hL := le_max_left (max (max βreg βhf) (max βbig βδ1)) (max (max βsm βCF) (max (max βS βB) (Real.exp 20)))
  have hR' := le_max_right (max (max βreg βhf) (max βbig βδ1)) (max (max βsm βCF) (max (max βS βB) (Real.exp 20)))
  have hβreg_all : ∀ t ∈ Icc s₀ s₁, βreg ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL) (hβ_all t ht)
  have hβhf_0 : βhf ≤ y.β s₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL) hβ₀
  have hβbig_all : ∀ t ∈ Icc s₀ s₁, βbig ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL) (hβ_all t ht)
  have hβδ1_all : ∀ t ∈ Icc s₀ s₁, βδ1 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL) (hβ_all t ht)
  have hβsm_all : ∀ t ∈ Icc s₀ s₁, βsm ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR') (hβ_all t ht)
  have hβCF_all : ∀ t ∈ Icc s₀ s₁, βCF ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR') (hβ_all t ht)
  have hβS_all : ∀ t ∈ Icc s₀ s₁, βS ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hR')) (hβ_all t ht)
  have hβB_all : ∀ t ∈ Icc s₀ s₁, βB ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hR')) (hβ_all t ht)
  have hβe20_all : ∀ t ∈ Icc s₀ s₁, Real.exp 20 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR')) (hβ_all t ht)
  -- Global `Xmax` covering `4 * Ξ` and `8` on `Icc s₀ s₁`
  have hβ_c : ContinuousOn y.β (Icc s₀ s₁) := fun t ht => (hctx.deriv_β t ht).continuousWithinAt
  have hK_c : ContinuousOn y.K (Icc s₀ s₁) := fun t ht => (hctx.deriv_K t ht).continuousWithinAt
  have hh_c : ContinuousOn y.h (Icc s₀ s₁) := hctx.contDiff_h.continuousOn
  have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) :=
    (hβ_c.div (continuousOn_const.mul hK_c) fun t ht => (mul_pos hρ0 (hctx.K_pos t ht)).ne').rpow_const
      fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht)) (mul_pos hρ0 (hctx.K_pos t ht))).ne'
  have hcalW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) :=
    ContinuousOn.add (continuousOn_const.mul (hβ_c.log fun t ht => (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne'))
      (continuousOn_const.mul ((hβ_c.log fun t ht => (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne').log fun t ht =>
        (Real.log_pos (hctx.β_gt_one t ht)).ne'))
  have hlam_c : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (((hcalW_c.sub hB_c).div_const 2).add hh_c)
  have hΞ_c : ContinuousOn (fun t => (y.state t).Xi ρ R) (Icc s₀ s₁) :=
    continuousOn_const.div hlam_c fun t _ => (Real.exp_pos _).ne'
  obtain ⟨Xtop, hXtop⟩ := isCompact_Icc.exists_bound_of_continuousOn hΞ_c
  set Xmax : ℝ := max (4 * max Xtop 0 + 4) 8
  have hXmax_pos : 0 < Xmax := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h4Ξ_lt : ∀ t ∈ Icc s₀ s₁, 4 * (y.state t).Xi ρ R < Xmax := fun t ht => by
    have h1 : (y.state t).Xi ρ R ≤ max Xtop 0 :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hXtop t ht)).trans (le_max_left _ _)
    have h2 : 4 * max Xtop 0 + 4 ≤ Xmax := le_max_left _ _
    linarith
  obtain ⟨_, hε_reg, _, hWh_reg, hB_reg, hu_reg, hv_reg, hΦ_reg,
    hdu_reg, _, hdΦ_reg, _, hw_reg, hC2_reg, hd1_reg, hdt_reg,
    _, hdtΦ_reg, hpde_reg⟩ := hReg F₀ T₀ F T τmax y s₀ s₁ Xmax hctx hF₀_C1 hT₀_C1 hβreg_all hXmax_pos
  -- Reusable cut bounds on all `t ∈ Icc s₀ s₁`
  have hcut_all : ∀ t ∈ Icc s₀ s₁,
      1 ≤ cutPoint K₀' ((y.state t).P ν) ∧ cutPoint K₀ ((y.state t).P ν) ≤ cutPoint K₀' ((y.state t).P ν) ∧
      cutPoint K₀' ((y.state t).P ν) ≤ cutPoint K₁' ((y.state t).P ν) ∧
      cutPoint K₁ ((y.state t).P ν) ≤ cutPoint K₁' ((y.state t).P ν) ∧
      cutPoint K₁' ((y.state t).P ν) ≤ 2 ∧
      P₀ * (y.state t).a ν ^ 2 ≤ (y.state t).P ν := by
    intro t ht
    have hSt := hS ν hν (y.β t) (hβS_all t ht)
    have ha0 : 0 < (y.state t).a ν := by show 0 < refA ν (y.β t); linarith [hSt.1]
    have hβ0 : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t ht)
    have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le hβ0 hSt.2.2.2.2.2.1
    have hP1 : 1 ≤ (y.state t).P ν := by show 1 ≤ refP ν (y.β t); linarith [hctx.β_gt_one t ht, hSt.2.2.2.2.2.1]
    have hlog20 : 20 ≤ Real.log ((y.state t).P ν) := by
      rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) ((hβe20_all t ht).trans hSt.2.2.2.2.2.1)
    have hlogP_le_a : Real.log ((y.state t).P ν) ≤ (y.state t).a ν :=
      (hCF (y.β t) (hβCF_all t ht) ν hν).hlogP
    have hbig_t := hbig_sm ν hν (y.β t) (hβbig_all t ht)
    rw [hQbig_eval, Real.rpow_neg_one, ← div_eq_mul_inv] at hbig_t
    have hQ_P : (max P₀ 1 + K₁' + |K₀| + |innerC0| + 1) * (1 + (y.state t).a ν) ^ 3 ≤ (y.state t).P ν / 8 := by
      have h1 : (max P₀ 1 + K₁' + |K₀| + |innerC0| + 1) * (1 + (y.state t).a ν) ^ 3 ≤ y.β t / 8 := by
        rw [div_le_iff₀ hβ0] at hbig_t; rw [state_a_eq]; linarith
      rw [state_P_eq]; linarith [hSt.2.2.2.2.2.1]
    have ha_le3 : 1 + (y.state t).a ν ≤ (1 + (y.state t).a ν) ^ 3 := by
      have h1 : (1 + (y.state t).a ν) ^ 1 ≤ (1 + (y.state t).a ν) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      simpa using h1
    have ha2_le3 : (1 + (y.state t).a ν) ^ 2 ≤ (1 + (y.state t).a ν) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hK0_ge1 : 1 ≤ cutPoint K₀' ((y.state t).P ν) := by
      unfold cutPoint
      have hnum : 0 ≤ K₀' * Real.log ((y.state t).P ν) - innerC0 := by
        have : 108 * 20 ≤ K₀' * Real.log ((y.state t).P ν) :=
          mul_le_mul (le_max_right K₀ 108) hlog20 (by norm_num) (by linarith [hK₀'_pos])
        linarith [innerC0_bounds.2]
      linarith [div_nonneg hnum hP0.le]
    have hK1_le2 : cutPoint K₁' ((y.state t).P ν) ≤ 2 := by
      unfold cutPoint
      have hnum : K₁' * Real.log ((y.state t).P ν) - innerC0 ≤ (K₁' + |innerC0|) * (1 + (y.state t).a ν) := by
        have h1 : K₁' * Real.log ((y.state t).P ν) ≤ K₁' * (1 + (y.state t).a ν) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith [hK₀'_pos, hK₀'1'])
        have h2 : -innerC0 ≤ |innerC0| * (1 + (y.state t).a ν) :=
          (neg_le_abs innerC0).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
        linarith
      have h3 : (K₁' + |innerC0|) * (1 + (y.state t).a ν) ≤
          (max P₀ 1 + K₁' + |K₀| + |innerC0| + 1) * (1 + (y.state t).a ν) ^ 3 :=
        mul_le_mul (by linarith [le_max_right P₀ 1, abs_nonneg K₀]) ha_le3 (by linarith)
          (by linarith [le_max_right P₀ 1, hK₀'_pos, hK₀'1', abs_nonneg K₀, abs_nonneg innerC0])
      have hdiv : (K₁' * Real.log ((y.state t).P ν) - innerC0) / (y.state t).P ν ≤ 1 := by
        rw [div_le_one hP0]; linarith
      linarith
    have hP_ge : P₀ * (y.state t).a ν ^ 2 ≤ (y.state t).P ν := by
      have h1 : P₀ * (y.state t).a ν ^ 2 ≤ max P₀ 1 * (1 + (y.state t).a ν) ^ 3 := by
        have ha_sq : (y.state t).a ν ^ 2 ≤ (1 + (y.state t).a ν) ^ 3 :=
          (pow_le_pow_left₀ ha0.le (by linarith) 2).trans ha2_le3
        exact mul_le_mul (le_max_left P₀ 1) ha_sq (sq_nonneg _) (by linarith [le_max_right P₀ 1])
      have h2 : max P₀ 1 * (1 + (y.state t).a ν) ^ 3 ≤
          (max P₀ 1 + K₁' + |K₀| + |innerC0| + 1) * (1 + (y.state t).a ν) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith [hK₀'_pos, hK₀'1', abs_nonneg K₀, abs_nonneg innerC0]) (by positivity)
      linarith
    exact ⟨hK0_ge1, cutPoint_mono hP1 (le_max_left K₀ 108), cutPoint_mono hP1 hK₀'1'.le,
      cutPoint_mono hP1 (le_max_left K₁ 110), hK1_le2, hP_ge⟩
  -- Step A: prove BOTH uncut and cutoff bounds on every `s ∈ Ico s₀ s₁` via `hHFG`!
  have hopen_s : ∀ s ∈ Ico s₀ s₁,
      let ys := y.state s
      let a := ys.a ν
      let P := ys.P ν
      let Δ := deltaScale M₀ ρ a (y.β s)
      let Du := dilOp (ys.rawZu ν ρ F)
      let DVu := dilOp (ys.cutVu ν ρ χ F)
      4 ≤ ys.Xi ρ R ∧
      (∀ x ∈ Icc (cutPoint K₁' P) (2 * ys.Xi ρ R),
        |Du x| ≤ N.eval a * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ)) ∧
      (∀ x ≥ cutPoint K₁' P,
        |DVu x| ≤ N.eval a * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ)) := by
    intro s hs
    let t₁ : ℝ := (s + s₁) / 2
    have ht₁ : t₁ ∈ Ioo s₀ s₁ := ⟨by dsimp only [t₁]; linarith [hs.1, hs.2], by dsimp only [t₁]; linarith [hs.2]⟩
    have hs_in : s ∈ Icc s₀ t₁ := ⟨hs.1, by dsimp only [t₁]; linarith [hs.2]⟩
    have hsub : Icc s₀ t₁ ⊆ Icc s₀ s₁ := Icc_subset_Icc_right ht₁.2.le
    have hsubO : Ioo s₀ t₁ ⊆ Ioo s₀ s₁ := Ioo_subset_Ioo_right ht₁.2.le
    have hsubIoc : Ioc s₀ t₁ ⊆ Ioo s₀ s₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
    obtain ⟨hHFC, hHF_extra⟩ := hHF_chart F₀ T₀ F T τmax y s₀ s₁ t₁ hctx hβhf_0 hH1 ht₁
    let af : ℝ → ℝ := fun t => refA ν (y.β t)
    let Pf : ℝ → ℝ := fun t => refP ν (y.β t)
    let Δf : ℝ → ℝ := fun t => deltaScale M₀ ρ (af t) (y.β t)
    let δf : ℝ → ℝ := fun t => Nδ.eval (af t) * Δf t
    let Ξf : ℝ → ℝ := fun t => (y.state t).Xi ρ R
    let aeff_ext : ℝ → ℝ := fun t => y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t))
    let εf : ℝ → ℝ := fun t => (y.state t).eps ν ρ
    let Wf : ℝ → ℝ := fun t => (y.state t).Wh
    let Bf : ℝ → ℝ := fun t => (y.state t).B ρ
    let w0f : ℝ → ℝ → ℝ := fun t z => profW ν (y.β t) z
    let Φf : ℝ → ℝ → ℝ := fun t z => (y.state t).fullFuel ν ρ F z
    let vf : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZv ν ρ T z
    let Abf : ℝ → ℝ → ℝ := fun t z =>
      profEvalE ν (y.β t) z * Real.exp (vf t z + lawQB ρ (Bf t) ((y.state t).yh ν z + vf t z))
    have haeff_eq : ∀ t ∈ Icc s₀ t₁, aeff_ext t = y.aEffWithin ν s₀ s₁ t := fun t ht => by
      dsimp only [aeff_ext]; rw [min_eq_right (hsub ht).2, max_eq_right (hsub ht).1]
    have hdom_cc : {p : ℝ × ℝ | p.1 ∈ Icc s₀ t₁ ∧ stripCut K₀' innerC0 (Pf p.1) ≤ p.2 ∧ p.2 ≤ 4 * Ξf p.1} ⊆
        Icc s₀ s₁ ×ˢ Icc 0 Xmax := fun p hp =>
      ⟨hsub hp.1, ⟨by have h := hp.2.1; rw [stripCut_eq_cutPoint] at h; have h1 := (hcut_all p.1 (hsub hp.1)).1; rw [state_P_eq] at h1; linarith,
        hp.2.2.trans (h4Ξ_lt p.1 (hsub hp.1)).le⟩⟩
    have hdom_oc : {p : ℝ × ℝ | p.1 ∈ Icc s₀ t₁ ∧ stripCut K₀' innerC0 (Pf p.1) < p.2 ∧ p.2 < 4 * Ξf p.1} ⊆
        Icc s₀ s₁ ×ˢ Icc 0 Xmax := fun p hp => hdom_cc ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
    have hdom_oo : {p : ℝ × ℝ | p.1 ∈ Ioo s₀ t₁ ∧ stripCut K₀' innerC0 (Pf p.1) < p.2 ∧ p.2 < 4 * Ξf p.1} ⊆
        Ioo s₀ s₁ ×ˢ Ioo 0 Xmax := fun p hp =>
      ⟨hsubO hp.1, ⟨by have h := hp.2.1; rw [stripCut_eq_cutPoint] at h; have h1 := (hcut_all p.1 (hsub (Ioo_subset_Icc_self hp.1))).1; rw [state_P_eq] at h1; linarith,
        lt_trans hp.2.2 (h4Ξ_lt p.1 (hsub (Ioo_subset_Icc_self hp.1)))⟩⟩
    -- Joint continuity of `ε t - Abf t z` on `dom_oo`
    have hεAb_c : ContinuousOn (Function.uncurry fun t z => εf t - Abf t z)
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ t₁ ∧ stripCut K₀' innerC0 (Pf p.1) < p.2 ∧ p.2 < 4 * Ξf p.1} := by
      have hdom_sub : {p : ℝ × ℝ | p.1 ∈ Ioo s₀ t₁ ∧ stripCut K₀' innerC0 (Pf p.1) < p.2 ∧ p.2 < 4 * Ξf p.1} ⊆
          Icc s₀ s₁ ×ˢ Icc 0 Xmax := hdom_oo.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      have hε_c : ContinuousOn (fun p : ℝ × ℝ => εf p.1) _ :=
        (hε_reg.comp continuousOn_fst fun p hp => (hdom_sub hp).1)
      have hW_c : ContinuousOn (fun p : ℝ × ℝ => Wf p.1) _ :=
        (hWh_reg.comp continuousOn_fst fun p hp => (hdom_sub hp).1)
      have hB_c' : ContinuousOn (fun p : ℝ × ℝ => Bf p.1) _ :=
        (hB_reg.comp continuousOn_fst fun p hp => (hdom_sub hp).1)
      have hw_c : ContinuousOn (fun p : ℝ × ℝ => w0f p.1 p.2) _ :=
        hw_reg.mono hdom_sub
      have hv_c : ContinuousOn (fun p : ℝ × ℝ => vf p.1 p.2) _ :=
        hv_reg.mono hdom_sub
      have hyhv_c : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).yh ν p.2 + vf p.1 p.2) _ :=
        (hw_c.sub hW_c).add hv_c
      have hB_ne : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo s₀ t₁ ∧ stripCut K₀' innerC0 (Pf p.1) < p.2 ∧ p.2 < 4 * Ξf p.1},
          (ρ : ℝ) * Bf p.1 ≠ 0 := fun p hp =>
        (mul_pos hρ0 (B_pos_of_pos hρ (lt_trans zero_lt_one (hctx.β_gt_one p.1 (hdom_sub hp).1))
          (hctx.K_pos p.1 (hdom_sub hp).1))).ne'
      have hQ_c : ContinuousOn (fun p : ℝ × ℝ => lawQB ρ (Bf p.1) ((y.state p.1).yh ν p.2 + vf p.1 p.2))
          {p : ℝ × ℝ | p.1 ∈ Ioo s₀ t₁ ∧ stripCut K₀' innerC0 (Pf p.1) < p.2 ∧ p.2 < 4 * Ξf p.1} := by
        unfold lawQB
        exact (hB_c'.mul ((((continuousOn_const.add (hyhv_c.div (continuousOn_const.mul hB_c') hB_ne)).pow ρ).sub
          continuousOn_const))).sub hyhv_c
      have hAb_c : ContinuousOn (Function.uncurry Abf) _ :=
        (Real.continuous_exp.comp_continuousOn hw_c).mul (Real.continuous_exp.comp_continuousOn (hv_c.add hQ_c))
      exact hε_c.sub hAb_c
    -- Barrier bridge helper: `Cstar * a * δ² * P^(-Jf) * E0⁻¹ * √(b₀ / z) ≤ fuelBar K₀'`
    have hbar_le : ∀ t ∈ Icc s₀ t₁, ∀ z : ℝ, stripCut K₀' innerC0 (Pf t) ≤ z →
        let E0 := profEvalE ν (y.β t) z * Real.exp (lawQB ρ (Bf t) ((y.state t).yh ν z))
        Cstar * af t * δf t ^ 2 * Pf t ^ (-Jf) * E0⁻¹ * √(cutPoint K₀ (Pf t) / z) ≤
          fuelBar (ρ : ℝ) Jf Cstar K₀' innerC0 af Pf δf Wf Bf w0f t z := by
      intro t ht z hz
      dsimp only
      have htc := hsub ht
      have hcb := hcut_all t htc
      simp only [state_P_eq] at hcb
      have hb'_pos : 0 < stripCut K₀' innerC0 (Pf t) := by rw [stripCut_eq_cutPoint]; linarith [hcb.1]
      have hz0 : 0 < z := by linarith
      rw [fuelBar_eq hb'_pos hz0]
      have hE_eq : (profEvalE ν (y.β t) z * Real.exp (lawQB ρ (Bf t) ((y.state t).yh ν z)))⁻¹ =
          Real.exp (-(w0f t z + QBf (ρ : ℝ) (Bf t) (w0f t z - Wf t))) := by
        unfold profEvalE; rw [← Real.exp_add, ← Real.exp_neg, lawQB_eq_QBf]; rfl
      have hsq_eq : √(stripCut K₀' innerC0 (Pf t)) / √z = √(stripCut K₀' innerC0 (Pf t) / z) :=
        (Real.sqrt_div hb'_pos.le z).symm
      rw [hE_eq, hsq_eq]
      have hsq_le : √(cutPoint K₀ (Pf t) / z) ≤ √(stripCut K₀' innerC0 (Pf t) / z) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hcb.2.1 hz0.le)
      have hP0 : 0 < Pf t := lt_of_lt_of_le (lt_trans zero_lt_one (hctx.β_gt_one t htc)) (hS ν hν (y.β t) (hβS_all t htc)).2.2.2.2.2.1
      have ha0 : 0 ≤ af t := by linarith [(hS ν hν (y.β t) (hβS_all t htc)).1]
      exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
    -- Apply `hHFG` on `[s₀, t₁]`!
    have hfg := hHFG hν.1 hν.2 hHFC
      (fun t ht => (hcut_all t (hsub ht)).2.2.2.2.2)
      (hΦ_reg.mono hdom_cc)
      (fun t ht => (hC2_reg t (hsubIoc ht)).2.mono
        (Ioo_subset_Ioo (by rw [stripCut_eq_cutPoint]; linarith [(hcut_all t (hsub (Ioc_subset_Icc_self ht))).1])
          (h4Ξ_lt t (hsub (Ioc_subset_Icc_self ht))).le))
      (hdΦ_reg.mono hdom_oc)
      (fun t ht z hz => (hdt_reg t (hsubO ht) z
        ⟨by have h := hz.1; rw [stripCut_eq_cutPoint] at h; linarith [(hcut_all t (hsub (Ioo_subset_Icc_self ht))).1],
         lt_trans hz.2 (h4Ξ_lt t (hsub (Ioo_subset_Icc_self ht)))⟩).2)
      (hdtΦ_reg.mono hdom_oo)
      hεAb_c
      (fun t ht z hz => by
        have hto := hsubO ht
        have htc := Ioo_subset_Icc_self hto
        have hpde_Φ := (hpde_reg t hto z
          ⟨by have h := hz.1; rw [stripCut_eq_cutPoint] at h; linarith [(hcut_all t htc).1], lt_trans hz.2 (h4Ξ_lt t htc)⟩).2
        have hae_t : y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t)) = y.aEffWithin ν s₀ s₁ t :=
          haeff_eq t (Ioo_subset_Icc_self ht)
        rw [hae_t]; exact hpde_Φ)
      (fun t ht => (hHF_extra t ht).2.2.2.2.1)
      -- Value barrier `0 ≤ Φ ≤ fuelBar` on `Icc b₀' (4 Ξ)`
      (fun t ht z hz1 hz2 => by
        have htc := hsub ht
        have hcb := hcut_all t htc
        have hβ0 : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t htc)
        have hK0 : 0 < y.K t := hctx.K_pos t htc
        have hTF := (hval t htc).1 ((y.state t).lam ρ * z)
        have hv_z := (hval t htc).2.1 z ⟨hcb.2.1.trans hz1, hz2⟩
        exact ⟨mul_nonneg (mul_nonneg (div_pos hβ0 hK0).le hν0.le) hTF.2,
          hv_z.1.trans (hbar_le t ht z hz1)⟩)
      -- Potential bound `0 ≤ Ab ≤ Cp * P²` on `Ioo b₀' (4 Ξ)`
      (fun t ht z hz => by
        rw [stripCut_eq_cutPoint] at hz
        have ht_cc := Ioo_subset_Icc_self ht
        have htc := hsub ht_cc
        have hcb := hcut_all t htc
        have hH1t := hH1 t htc
        have hβ0 : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t htc)
        have hK0 : 0 < y.K t := hctx.K_pos t htc
        have hTF := (hval t htc).1 ((y.state t).lam ρ * z)
        have hv_z := (hval t htc).2.1 z ⟨hcb.2.1.trans hz.1.le, hz.2.le⟩
        have hPe := (hHF_extra t ht_cc).2.2.2.2.2 z ⟨hz.1.le, hz.2.le⟩
        have hδ1 : δf t ≤ 1 := by
          have h := hδ1_sm ν hν (y.β t) (hβδ1_all t htc)
          rw [hQδ1_eval, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h
          dsimp only [δf, Δf, deltaScale]; linarith
        have hB2_t : 2 * (C₀ + 2) ≤ Bf t := hB2 (y.β t) (hβB_all t htc) (y.K t) ⟨hH1t.1, hH1t.2.1⟩
        have hpos_arg : 0 ≤ 1 + ((y.state t).yh ν z + vf t z) / ((ρ : ℝ) * Bf t) := by
          rw [one_add_yh_add_v_div_eq hρ hβ0 hK0 z]
          exact div_nonneg hTF.1 (Theta_pos_of_pos hρ hβ0 hK0).le
        have hE_eq : profEvalE ν (y.β t) z = Real.exp (Wf t + (y.state t).yh ν z) := by
          unfold profEvalE ChartState.yh; dsimp only [Wf]; simp only [ChartTraj.state]; congr 1; ring
        have hE_le : Real.exp (Wf t + (y.state t).yh ν z) ≤ 6 * Pf t ^ 2 / z ^ 2 := by
          rw [← hE_eq]; exact hPe.2.1
        have hv_le2 : vf t z ≤ 2 := by
          have hv2 : vf t z ≤ 2 * δf t := hv_z.2
          linarith
        have hpot := hot_potential_bound hρ hC₀ (by linarith [hcb.1, hz.1]) hB2_t hE_le hPe.2.2.1 hv_le2 hpos_arg
        dsimp only [Abf]; rw [hE_eq]; exact hpot)
      -- Initial gradient bound at `s₀`
      (fun z hz => by
        rw [stripCut_eq_cutPoint] at hz
        have hs0_cc : s₀ ∈ Icc s₀ t₁ := ⟨le_rfl, ht₁.1.le⟩
        have hcb0 := hcut_all s₀ (hsub hs0_cc)
        have hz0 : 0 < z := by linarith [hcb0.1, hz.1]
        have hz_in : z ∈ Ioo 0 Xmax := ⟨hz0, lt_trans hz.2 (h4Ξ_lt s₀ (hsub hs0_cc))⟩
        refine ⟨(hd1_reg s₀ (hsub hs0_cc) z hz_in).2.2, ?_⟩
        have h1 := hinit z ⟨lt_of_le_of_lt hcb0.2.1 hz.1, hz.2⟩
        have ha0 : 1 ≤ af s₀ := by linarith [(hS ν hν (y.β s₀) (hβS_all s₀ (hsub hs0_cc))).1]
        have hNgi := hNgi_le (af s₀) ha0
        have hβ0 : 0 < y.β s₀ := lt_trans zero_lt_one (hctx.β_gt_one s₀ (hsub hs0_cc))
        have hP0 : 0 < Pf s₀ := lt_of_lt_of_le hβ0 (hS ν hν (y.β s₀) (hβS_all s₀ (hsub hs0_cc))).2.2.2.2.2.1
        have hPa_nn : 0 ≤ Pf s₀ + af s₀ * z := by positivity
        have hδ0 : 0 ≤ δf s₀ := mul_nonneg (Nδ.eval_nonneg (by linarith))
          (mul_nonneg (M₀.eval_nonneg (by linarith)) (Real.rpow_pos_of_pos hβ0 _).le)
        have hE0_pos : 0 < profEvalE ν (y.β s₀) z * Real.exp (lawQB ρ (Bf s₀) ((y.state s₀).yh ν z)) :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
        have hb0_nn : 0 ≤ Cstar * af s₀ * δf s₀ ^ 2 * Pf s₀ ^ (-Jf) *
            (profEvalE ν (y.β s₀) z * Real.exp (lawQB ρ (Bf s₀) ((y.state s₀).yh ν z)))⁻¹ *
            √(cutPoint K₀ (Pf s₀) / z) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCstar.le (by linarith)) (sq_nonneg _))
            (Real.rpow_pos_of_pos hP0 _).le) (inv_pos.mpr hE0_pos).le) (Real.sqrt_nonneg _)
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hNgi hPa_nn)
          (hbar_le s₀ hs0_cc z hz.1.le) hb0_nn
          (mul_nonneg (mul_nonneg hKin_pos.le (pow_nonneg (show 0 ≤ af s₀ by linarith) _)) hPa_nn)))
      -- Reference profile facts on `Icc (stripCut K₁' innerC0 (Pf t)) (2 * Ξf t)`
      (f := fun t z => profF ν (y.β t) z) (f1 := fun t z => profF' ν (y.β t) z)
      (fun t ht z hz1 hz2 => by
        rw [stripCut_eq_cutPoint] at hz1
        have htc := hsub ht
        have hcb := hcut_all t htc
        have hz0 : 0 < z := by linarith [hcb.1, hcb.2.2.1]
        have hPe := (hHF_extra t ht).2.2.2.2.2 z ⟨hcb.2.2.1.trans hz1, by
          have hΞ0 : 0 < Ξf t := div_pos hR (Real.exp_pos _)
          linarith⟩
        have hsm_t := hsm ν hν (y.β t) (hβsm_all t htc)
        have hf_bar := (hval t htc).2.2 z ⟨hcb.2.2.2.1.trans hz1, hz2⟩
        have hRnn : 0 ≤ ν⁻¹ * profEvalE ν (y.β t) z * profF ν (y.β t) z := by
          simpa only [profR, profEvalE, profW, profF, abs_of_nonneg hz0.le, one_div] using hPe.2.2.2.2.1
        have hf_nn : 0 ≤ profF ν (y.β t) z := nonneg_of_mul_nonneg_right hRnn (mul_pos (inv_pos.mpr hν0) (Real.exp_pos _))
        refine ⟨(hsm_t.1 z).1, hf_nn, hf_bar.trans (hbar_le t ht z (hcb.2.2.1.trans hz1)),
          hPe.2.2.2.2.2.2.2.2.2, ?_⟩
        have hE1 : Pf t ^ 2 / (50 * z ^ 2) ≤ profEvalE ν (y.β t) z := hPe.1
        have hrew : (1 / 50 : ℝ) * Pf t ^ 2 / z ^ 2 = Pf t ^ 2 / (50 * z ^ 2) := by ring
        show (1 / 50 : ℝ) * Pf t ^ 2 / z ^ 2 ≤ profEvalE ν (y.β t) z
        rw [hrew]; exact hE1)
      s hs_in
    -- Now extract both `|Du x|` on `Icc b₁' (2 Ξ)` and `|DVu x|` on `Ici b₁'` at time `s`!
    have hsc := hsub hs_in
    have hcb := hcut_all s hsc
    have hSt := hS ν hν (y.β s) (hβS_all s hsc)
    have ha1 : 1 ≤ af s := by linarith [hSt.1]
    have hβ0 : 0 < y.β s := lt_trans zero_lt_one (hctx.β_gt_one s hsc)
    have hP0 : 0 < Pf s := lt_of_lt_of_le hβ0 hSt.2.2.2.2.2.1
    have hP1 : 1 ≤ Pf s := by linarith [hctx.β_gt_one s hsc, hSt.2.2.2.2.2.1]
    have ha_le_P : af s ≤ Pf s := hSt.2.2.2.2.2.2.1
    have hΔ0 : 0 < Δf s := mul_pos (M₀.eval_pos (by linarith)) (Real.rpow_pos_of_pos hβ0 _)
    have hDu_bd : ∀ x ∈ Icc (cutPoint K₁' (Pf s)) (2 * Ξf s),
        |dilOp ((y.state s).rawZu ν ρ F) x| ≤
          (2 * Nhf) * (1 + af s) ^ (Ngi.deg + 1) * (Nδ.eval (af s)) ^ 2 *
            Δf s ^ 2 * Pf s ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) := by
      intro x hx
      have hx1 : 1 ≤ x := hcb.1.trans (hcb.2.2.1.trans hx.1)
      have hpoly := (hfg x hx.1 hx.2).2.1
      have hDu_eq : |dilOp ((y.state s).rawZu ν ρ F) x| = |x * deriv (fun z => Φf s z - profF ν (y.β s) z) x| := by
        unfold dilOp ChartState.rawZu; rw [abs_neg]; rfl
      rw [hDu_eq]
      have haP1 : af s / Pf s ≤ 1 := (div_le_one hP0).mpr ha_le_P
      have hx57 : x ^ (5 / 2 : ℝ) + af s / Pf s * x ^ (7 / 2 : ℝ) ≤ 2 * (1 + x) ^ (7 / 2 : ℝ) := by
        have h1 : x ^ (5 / 2 : ℝ) ≤ (1 + x) ^ (7 / 2 : ℝ) :=
          (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        have h2 : af s / Pf s * x ^ (7 / 2 : ℝ) ≤ 1 * (1 + x) ^ (7 / 2 : ℝ) :=
          mul_le_mul haP1 (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
            (Real.rpow_nonneg (by linarith) _) zero_le_one
        linarith
      have ha_pow : af s ^ (Ngi.deg + 1) ≤ (1 + af s) ^ (Ngi.deg + 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
      have hδsq : δf s ^ 2 = (Nδ.eval (af s)) ^ 2 * Δf s ^ 2 := by dsimp only [δf]; ring
      calc |x * deriv (fun z => Φf s z - profF ν (y.β s) z) x|
          ≤ Nhf * af s ^ (Ngi.deg + 1) * δf s ^ 2 * Pf s ^ (-Jf - 1) *
              (x ^ (5 / 2 : ℝ) + af s / Pf s * x ^ (7 / 2 : ℝ)) := hpoly
        _ ≤ Nhf * (1 + af s) ^ (Ngi.deg + 1) * ((Nδ.eval (af s)) ^ 2 * Δf s ^ 2) * Pf s ^ (-Jf - 1) *
              (2 * (1 + x) ^ (7 / 2 : ℝ)) := by
            rw [hδsq]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ha_pow hNhf_nn) (by positivity))
                (Real.rpow_pos_of_pos hP0 _).le)
              hx57 (by positivity) (by positivity)
        _ = _ := by ring
    refine ⟨(hHF_extra s hs_in).1, fun x hx => ?_, fun x hx => ?_⟩
    · have h1 := hDu_bd x hx
      have hC : 2 * Nhf ≤ Ccut := by
        dsimp only [Ccut]
        have hnn : 0 ≤ 200 * R * Kχ * Cstar := by positivity
        linarith
      rw [hN_eval]
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (sq_nonneg _)) (sq_nonneg _))
        (Real.rpow_pos_of_pos hP0 _).le) (Real.rpow_nonneg (by linarith [hcb.1, hcb.2.2.1, hx.1]) _))
    · by_cases hx2 : 2 * Ξf s < x
      · -- Vanishes identically for `x > 2 * Ξ`
        have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
        have h2R : 2 * R < (y.state s).lam ρ * x := by
          dsimp only [Ξf] at hx2; unfold ChartState.Xi at hx2
          have hlt : 2 * R / (y.state s).lam ρ < x := by rw [mul_div_assoc]; exact hx2
          have := (div_lt_iff₀ hlam0).mp hlt
          linarith
        have hev : (y.state s).cutVu ν ρ χ F =ᶠ[𝓝 x] fun _ => 0 := by
          refine Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds h2R)
            fun z hz => ?_
          have hz_gt : 2 * R < (y.state s).lam ρ * z := hz
          have hz_pos : 0 < (y.state s).lam ρ * z := lt_trans (by positivity) hz_gt
          unfold ChartState.cutVu
          rw [hχ.2.2.2.2 _ (by rw [abs_of_pos hz_pos]; exact hz_gt.le), zero_mul]
        unfold dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero, abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (N.eval_nonneg (by rw [state_a_eq]; linarith)) (sq_nonneg _))
          (Real.rpow_pos_of_pos hP0 _).le) (Real.rpow_nonneg (by linarith [hcb.1, hcb.2.2.1, hx]) _)
      · push Not at hx2
        have hx1 : 1 ≤ x := hcb.1.trans (hcb.2.2.1.trans hx)
        have hx0 : 0 < x := by linarith
        have hx_in : x ∈ Ioo 0 Xmax := ⟨hx0, lt_of_le_of_lt hx2 (by
          have := h4Ξ_lt s hsc; have hΞ0 : 0 < Ξf s := div_pos hR (Real.exp_pos _); linarith)⟩
        have hdχ : HasDerivAt (fun z => χ ((y.state s).lam ρ * z))
            (deriv χ ((y.state s).lam ρ * x) * (y.state s).lam ρ) x := by
          have h := (hχ_d ((y.state s).lam ρ * x)).1.comp x ((hasDerivAt_id x).const_mul ((y.state s).lam ρ))
          refine h.congr_deriv ?_; ring
        have hdu := (hd1_reg s hsc x hx_in).1
        have hDVu_eq : dilOp ((y.state s).cutVu ν ρ χ F) x =
            χ ((y.state s).lam ρ * x) * dilOp ((y.state s).rawZu ν ρ F) x -
              ((y.state s).lam ρ * x) * deriv χ ((y.state s).lam ρ * x) * (y.state s).rawZu ν ρ F x := by
          have hprod : HasDerivAt (fun z => χ ((y.state s).lam ρ * z) * (y.state s).rawZu ν ρ F z)
              ((deriv χ ((y.state s).lam ρ * x) * (y.state s).lam ρ) * (y.state s).rawZu ν ρ F x +
                χ ((y.state s).lam ρ * x) * deriv ((y.state s).rawZu ν ρ F) x) x := hdχ.mul hdu
          unfold dilOp ChartState.cutVu; rw [hprod.deriv]; ring
        have hχ_bd : |χ ((y.state s).lam ρ * x)| ≤ 1 := by
          have h := hχ.2.2.1 ((y.state s).lam ρ * x)
          rw [abs_of_nonneg h.1]; exact h.2
        have hlamx_le : (y.state s).lam ρ * x ≤ 2 * R := by
          have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
          dsimp only [Ξf] at hx2; unfold ChartState.Xi at hx2
          have := mul_le_mul_of_nonneg_left hx2 hlam0.le
          rw [show (y.state s).lam ρ * (2 * (R / (y.state s).lam ρ)) = 2 * R by field_simp [hlam0.ne']] at this
          exact this
        have hu_abs : |(y.state s).rawZu ν ρ F x| ≤
            100 * Cstar * af s * (Nδ.eval (af s)) ^ 2 * Δf s ^ 2 * Pf s ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) := by
          have hPe := (hHF_extra s hs_in).2.2.2.2.2 x ⟨hcb.2.2.1.trans hx, by
            have hΞ0 : 0 < Ξf s := div_pos hR (Real.exp_pos _); linarith⟩
          have hTF := (hval s hsc).1 ((y.state s).lam ρ * x)
          have hΦ_nn : 0 ≤ Φf s x := mul_nonneg (mul_nonneg (div_pos hβ0 (hctx.K_pos s hsc)).le hν0.le) hTF.2
          have hΦ_le := ((hval s hsc).2.1 x ⟨hcb.2.1.trans (hcb.2.2.1.trans hx), by
            have hΞ0 : 0 < Ξf s := div_pos hR (Real.exp_pos _); linarith⟩).1.trans
            (hbar_le s hs_in x (hcb.2.2.1.trans hx))
          have hRnn : 0 ≤ ν⁻¹ * profEvalE ν (y.β s) x * profF ν (y.β s) x := by
            simpa only [profR, profEvalE, profW, profF, abs_of_nonneg hx0.le, one_div] using hPe.2.2.2.2.1
          have hf_nn : 0 ≤ profF ν (y.β s) x :=
            nonneg_of_mul_nonneg_right hRnn (mul_pos (inv_pos.mpr hν0) (Real.exp_pos _))
          have hf_le := ((hval s hsc).2.2 x ⟨hcb.2.2.2.1.trans hx, hx2⟩).trans
            (hbar_le s hs_in x (hcb.2.2.1.trans hx))
          have hu_le_bar : |(y.state s).rawZu ν ρ F x| ≤
              fuelBar (ρ : ℝ) Jf Cstar K₀' innerC0 af Pf δf Wf Bf w0f s x := by
            show |Φf s x - profF ν (y.β s) x| ≤ _
            rw [abs_le]; constructor <;> linarith
          -- Bound `fuelBar` using `QBf ≥ 0`, `profEvalE ≥ P²/(50 x²)`, `stripCut K₀' ≤ 2`
          have hcb' := hcb; simp only [state_P_eq] at hcb'
          have hb'_pos : 0 < stripCut K₀' innerC0 (Pf s) := by rw [stripCut_eq_cutPoint]; linarith [hcb'.1]
          rw [fuelBar_eq hb'_pos hx0] at hu_le_bar
          have hQnn : 0 ≤ QBf (ρ : ℝ) (Bf s) (w0f s x - Wf s) := by
            have hB1 : 1 ≤ Bf s := by linarith [(hHF_extra s hs_in).2.2.2.1, hC₀]
            exact QBf_nonneg (by linarith : (1 : ℝ) ≤ (ρ : ℝ)) (by linarith) (by
              have hyh_lo : -Bf s ≤ w0f s x - Wf s := hPe.2.2.2.2.2.2.2.1
              nlinarith)
          have hexp_le : Real.exp (-(w0f s x + QBf (ρ : ℝ) (Bf s) (w0f s x - Wf s))) ≤ 50 * x ^ 2 / Pf s ^ 2 := by
            have h1 : Real.exp (-(w0f s x + QBf (ρ : ℝ) (Bf s) (w0f s x - Wf s))) ≤ Real.exp (-(w0f s x)) :=
              Real.exp_le_exp.mpr (by linarith)
            have h2 : Real.exp (-(w0f s x)) = 1 / profEvalE ν (y.β s) x := by
              unfold profEvalE; rw [Real.exp_neg, one_div]
            have h3 : 1 / profEvalE ν (y.β s) x ≤ 1 / (Pf s ^ 2 / (50 * x ^ 2)) :=
              one_div_le_one_div_of_le (by positivity) hPe.1
            have h4 : 1 / (Pf s ^ 2 / (50 * x ^ 2)) = 50 * x ^ 2 / Pf s ^ 2 := by field_simp
            linarith
          have hsb : √(stripCut K₀' innerC0 (Pf s)) / √x ≤ 2 := by
            have h1 : √(stripCut K₀' innerC0 (Pf s)) ≤ 2 := by
              rw [Real.sqrt_le_left (by norm_num), stripCut_eq_cutPoint]; linarith [hcb'.2.2.1, hcb'.2.2.2.2.1]
            have h2 : 1 ≤ √x := by rw [Real.le_sqrt zero_le_one hx0.le]; linarith
            exact (div_le_self (Real.sqrt_nonneg _) h2).trans h1
          have hP_rpow : Pf s ^ (-Jf) / Pf s ^ 2 ≤ Pf s ^ (-Jf - 1) := by
            rw [Real.rpow_sub_one hP0.ne', div_le_div_iff₀ (sq_pos_of_pos hP0) hP0]
            have h1 : Pf s ^ (-Jf) * Pf s ≤ Pf s ^ (-Jf) * Pf s ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_pos_of_pos hP0 _).le
            linarith
          have hx2_le : x ^ 2 ≤ (1 + x) ^ (7 / 2 : ℝ) := by
            calc x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0.le (by linarith) 2
              _ = (1 + x) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
              _ ≤ (1 + x) ^ (7 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have hPi : 0 ≤ Cstar * af s * δf s ^ 2 * Pf s ^ (-Jf) := by positivity
          calc |(y.state s).rawZu ν ρ F x|
              ≤ Cstar * af s * δf s ^ 2 * Pf s ^ (-Jf) * (50 * x ^ 2 / Pf s ^ 2) * 2 :=
                hu_le_bar.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hPi) hsb (by positivity) (by positivity))
            _ = 100 * Cstar * af s * (Nδ.eval (af s)) ^ 2 * Δf s ^ 2 * (Pf s ^ (-Jf) / Pf s ^ 2) * x ^ 2 := by
                dsimp only [δf]; ring
            _ ≤ 100 * Cstar * af s * (Nδ.eval (af s)) ^ 2 * Δf s ^ 2 * Pf s ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hP_rpow (by positivity)) hx2_le (sq_nonneg _) (by positivity)
        have hterm1 : |χ ((y.state s).lam ρ * x) * dilOp ((y.state s).rawZu ν ρ F) x| ≤
            (2 * Nhf) * (1 + af s) ^ (Ngi.deg + 1) * (Nδ.eval (af s)) ^ 2 *
              Δf s ^ 2 * Pf s ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hχ_bd).trans (hDu_bd x ⟨hx, hx2⟩)
        have hterm2 : |((y.state s).lam ρ * x) * deriv χ ((y.state s).lam ρ * x) * (y.state s).rawZu ν ρ F x| ≤
            (200 * R * Kχ * Cstar) * (1 + af s) ^ (Ngi.deg + 1) * (Nδ.eval (af s)) ^ 2 *
              Δf s ^ 2 * Pf s ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) := by
          have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
          rw [abs_mul, abs_mul, abs_of_pos (mul_pos hlam0 hx0)]
          have h1 : (y.state s).lam ρ * x * |deriv χ ((y.state s).lam ρ * x)| ≤ 2 * R * Kχ :=
            mul_le_mul hlamx_le (hχ_d _).2 (abs_nonneg _) (by positivity)
          have ha_le_pow : af s ≤ (1 + af s) ^ (Ngi.deg + 1) := by
            have h' : (1 + af s) ^ 1 ≤ (1 + af s) ^ (Ngi.deg + 1) := pow_le_pow_right₀ (by linarith) (Nat.succ_pos _)
            linarith [pow_one (1 + af s)]
          calc (y.state s).lam ρ * x * |deriv χ ((y.state s).lam ρ * x)| * |(y.state s).rawZu ν ρ F x|
              ≤ (2 * R * Kχ) * (100 * Cstar * af s * (Nδ.eval (af s)) ^ 2 * Δf s ^ 2 *
                  Pf s ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ)) :=
                mul_le_mul h1 hu_abs (abs_nonneg _) (by positivity)
            _ = (200 * R * Kχ * Cstar) * af s * (Nδ.eval (af s)) ^ 2 * Δf s ^ 2 *
                  Pf s ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le_pow (by positivity))
                  (sq_nonneg _)) (sq_nonneg _)) (Real.rpow_pos_of_pos hP0 _).le)
                (Real.rpow_nonneg (by linarith) _)
        rw [hDVu_eq, hN_eval]
        refine (abs_sub _ _).trans ?_
        have hsum_eq : (2 * Nhf + 200 * R * Kχ * Cstar) * (1 + af s) ^ (Ngi.deg + 1) * (Nδ.eval (af s)) ^ 2 *
              Δf s ^ 2 * Pf s ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) ≤
            Ccut * (1 + af s) ^ (Ngi.deg + 1) * (Nδ.eval (af s)) ^ 2 *
              Δf s ^ 2 * Pf s ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [Ccut]; linarith) (by positivity))
              (sq_nonneg _)) (sq_nonneg _)) (Real.rpow_pos_of_pos hP0 _).le) (Real.rpow_nonneg (by linarith) _)
        simp only [state_a_eq, state_P_eq]
        dsimp only [af, Pf, Δf] at hterm1 hterm2 hsum_eq
        linarith
  -- Step B: pass to `s = s₁` by continuity!
  intro s hs
  rcases hs.2.eq_or_lt with hs_eq | hslt
  · subst s
    have hP_c : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s₁) := fun t ht =>
      (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_c t ht)
    have ha_c : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ s₁) := fun t ht =>
      (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_c t ht)
    have hΔ_c : ContinuousOn (fun t => deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) (Icc s₀ s₁) :=
      (M₀.continuous_eval.comp_continuousOn ha_c).mul
        (hβ_c.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne')
    have hP0_all : ∀ t ∈ Icc s₀ s₁, (y.state t).P ν ≠ 0 := fun t ht =>
      (lt_of_lt_of_le (lt_trans zero_lt_one (hctx.β_gt_one t ht)) (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.1).ne'
    have hcut_c : ContinuousOn (fun t => cutPoint K₁' ((y.state t).P ν)) (Icc s₀ s₁) := by
      unfold cutPoint
      exact continuousOn_const.add (((continuousOn_const.mul (hP_c.log hP0_all)).sub continuousOn_const).div hP_c hP0_all)
    have hχ'_c : Continuous (deriv χ) := by
      have hcd2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
      have heq : deriv χ = fun X => fderiv ℝ χ X 1 := funext fun X =>
        ((hcd2.differentiable (by simp)).differentiableAt (x := X)).hasFDerivAt.hasDerivAt.deriv
      rw [heq]; exact (hcd2.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDu_c : ContinuousOn (fun p : ℝ × ℝ => dilOp ((y.state p.1).rawZu ν ρ F) p.2) (Icc s₀ s₁ ×ˢ Ioo 0 Xmax) := by
      have hsubD : Icc s₀ s₁ ×ˢ Ioo 0 Xmax ⊆ Icc s₀ s₁ ×ˢ Icc 0 Xmax := prod_mono Subset.rfl Ioo_subset_Icc_self
      exact (continuousOn_snd.mul (hdu_reg.mono hsubD)).neg
    have hDVu_eq : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Ioo 0 Xmax,
        dilOp ((y.state t).cutVu ν ρ χ F) x =
          -(x * (deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ * (y.state t).rawZu ν ρ F x +
            χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)) := fun t ht x hx => by
      have hdχ : HasDerivAt (fun z => χ ((y.state t).lam ρ * z)) (deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ) x := by
        have h := (hχ_d ((y.state t).lam ρ * x)).1.comp x ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))
        refine h.congr_deriv ?_; ring
      have hdu := (hd1_reg t ht x hx).1
      have hprod : HasDerivAt (fun z => χ ((y.state t).lam ρ * z) * (y.state t).rawZu ν ρ F z)
          ((deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ) * (y.state t).rawZu ν ρ F x +
            χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x) x := hdχ.mul hdu
      unfold dilOp ChartState.cutVu; rw [hprod.deriv]
    have hDVu_c : ContinuousOn (fun p : ℝ × ℝ => dilOp ((y.state p.1).cutVu ν ρ χ F) p.2) (Icc s₀ s₁ ×ˢ Ioo 0 Xmax) := by
      have hsubD : Icc s₀ s₁ ×ˢ Ioo 0 Xmax ⊆ Icc s₀ s₁ ×ˢ Icc 0 Xmax := prod_mono Subset.rfl Ioo_subset_Icc_self
      have h1 : ContinuousOn (fun p : ℝ × ℝ => -(p.2 * (deriv χ ((y.state p.1).lam ρ * p.2) * (y.state p.1).lam ρ *
          (y.state p.1).rawZu ν ρ F p.2 + χ ((y.state p.1).lam ρ * p.2) * dSpace (fun t z => (y.state t).rawZu ν ρ F z) p.1 p.2)))
          (Icc s₀ s₁ ×ˢ Ioo 0 Xmax) :=
        (continuousOn_snd.mul ((((hχ'_c.comp_continuousOn ((hlam_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Icc s₀ s₁ ×ˢ Ioo 0 Xmax) => hp.1).mul continuousOn_snd)).mul
          (hlam_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Icc s₀ s₁ ×ˢ Ioo 0 Xmax) => hp.1)).mul (hu_reg.mono hsubD)).add
          ((hχ.1.continuous.comp_continuousOn ((hlam_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Icc s₀ s₁ ×ˢ Ioo 0 Xmax) => hp.1).mul continuousOn_snd)).mul
            (hdu_reg.mono hsubD)))).neg
      exact h1.congr fun p hp => hDVu_eq p.1 hp.1 p.2 hp.2
    have hDVu_zero : ∀ x : ℝ, 2 * (y.state s₁).Xi ρ R < x → dilOp ((y.state s₁).cutVu ν ρ χ F) x = 0 := fun x hx => by
      have hlam0 : 0 < (y.state s₁).lam ρ := Real.exp_pos _
      have h2R : 2 * R < (y.state s₁).lam ρ * x := by
        unfold ChartState.Xi at hx
        have hlt : 2 * R / (y.state s₁).lam ρ < x := by rw [mul_div_assoc]; exact hx
        have := (div_lt_iff₀ hlam0).mp hlt
        linarith
      have hev : (y.state s₁).cutVu ν ρ χ F =ᶠ[𝓝 x] fun _ => 0 := by
        refine Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds h2R)
          fun z hz => ?_
        have hz_gt : 2 * R < (y.state s₁).lam ρ * z := hz
        have hz_pos : 0 < (y.state s₁).lam ρ * z := lt_trans (by positivity) hz_gt
        unfold ChartState.cutVu
        rw [hχ.2.2.2.2 _ (by rw [abs_of_pos hz_pos]; exact hz_gt.le), zero_mul]
      unfold dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero]
    -- Pass to `s = s₁` using `limit_s1_Icc_moving` and `limit_s1_Ici_zero`
    have hΞ_s1_ge4 : 4 ≤ (y.state s₁).Xi ρ R := by
      let sn : ℕ → ℝ := fun n => s₁ - (s₁ - s₀) / ((n : ℝ) + 2)
      have hsn_in : ∀ n, sn n ∈ Ico s₀ s₁ := fun n => by
        have hlen : 0 < s₁ - s₀ := sub_pos.mpr hctx.s₀_lt_s₁
        have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨by dsimp only [sn]; linarith [div_lt_self hlen (by linarith : (1 : ℝ) < (n : ℝ) + 2)],
          by dsimp only [sn]; linarith [div_pos hlen (by linarith : (0 : ℝ) < (n : ℝ) + 2)]⟩
      have hsn_t : Tendsto sn atTop (𝓝[Icc s₀ s₁] s₁) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sn ?_
          (Eventually.of_forall fun n => Ico_subset_Icc_self (hsn_in n))
        have h0 : Tendsto (fun n : ℕ => (s₁ - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [sn] using tendsto_const_nhds.sub h0
      exact ge_of_tendsto ((hΞ_c s₁ hs).tendsto.comp hsn_t) (Eventually.of_forall fun n => (hopen_s (sn n) (hsn_in n)).1)
    have hcb1 := hcut_all s₁ hs
    have hRHS_c : ContinuousOn (fun t => N.eval ((y.state t).a ν) *
        deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ^ 2 * (y.state t).P ν ^ (-Jf - 1)) (Icc s₀ s₁) :=
      ((N.continuous_eval.comp_continuousOn ha_c).mul (hΔ_c.pow 2)).mul
        (hP_c.rpow_const fun t ht => Or.inl (hP0_all t ht))
    have hRHS0 : 0 ≤ N.eval ((y.state s₁).a ν) *
        deltaScale M₀ ρ ((y.state s₁).a ν) (y.β s₁) ^ 2 * (y.state s₁).P ν ^ (-Jf - 1) := by
      have ha0 : 0 ≤ (y.state s₁).a ν := by rw [state_a_eq]; linarith [(hS ν hν (y.β s₁) (hβS_all s₁ hs)).1]
      have hP0 : 0 < (y.state s₁).P ν := lt_of_lt_of_le (lt_trans zero_lt_one (hctx.β_gt_one s₁ hs))
        (hS ν hν (y.β s₁) (hβS_all s₁ hs)).2.2.2.2.2.1
      exact mul_nonneg (mul_nonneg (N.eval_nonneg ha0) (sq_nonneg _)) (Real.rpow_pos_of_pos hP0 _).le
    have hX8 : (8 : ℝ) ≤ Xmax := le_max_right _ _
    have h2Ξ_lt : 2 * (y.state s₁).Xi ρ R < Xmax := by have := h4Ξ_lt s₁ hs; linarith
    exact ⟨limit_s1_Icc_moving (hi := fun t => 2 * (y.state t).Xi ρ R)
        hctx.s₀_lt_s₁ hDu_c hcut_c (continuousOn_const.mul hΞ_c) hRHS_c
        (by linarith [hcb1.1, hcb1.2.2.1]) (by linarith [hcb1.2.2.2.2.1]) h2Ξ_lt
        (fun t ht => (hopen_s t ht).2.1),
      limit_s1_Ici_zero hctx.s₀_lt_s₁ hDVu_c hcut_c hRHS_c hDVu_zero
        (by linarith [hcb1.1, hcb1.2.2.1]) (by linarith [hcb1.2.2.2.2.1]) h2Ξ_lt hRHS0
        (fun t ht => (hopen_s t ht).2.2)⟩
  · exact ⟨(hopen_s s ⟨hs.1, hslt⟩).2.1, (hopen_s s ⟨hs.1, hslt⟩).2.2⟩

end ThermoBlowup.Dyn.V


