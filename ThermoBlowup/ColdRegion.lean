/-
# The cold-region boundary problem (Theorem `coldregv3:theorem`): first steps

Theorem `coldregv3:theorem` constructs the cold part of the reference profile by a contraction
argument and proves first-derivative estimates. Its proof has six steps. This file formalizes
two self-contained ingredients:

* **Step 3, the fuel comparison.** If `U_K` solves the Kummer equation `νU_K'' - aξU_K' + μU_K = 0`
  and `U` solves the fuel equation `νU'' - aξU' + (μ - E)U = 0` with `E ≥ 0`, both with data
  `(1, 0)` at `0`, and `U_K > 0` on `[0, X]`, then `U ≥ U_K > 0` there, `ψ = ρ_K - ρ ≥ 0`, and
  `m_ν(U_K U' - U_K'U) = ν⁻¹∫₀^ξ m_ν E U_K U` with `m_ν = e^{-aξ²/(2ν)}`
  (`fuel_comparison`). This is the exact identity behind `coldregv3:psi-exact`.
* **Step 5, the scaled edge problem.** For `y'' = -(κ₁ - κ₂t)y' - δy`, `y(0) = 0`, `y'(0) = 1`,
  with `ε = κ₁T + κ₂T² + δT² ≤ 1/4`: `|y' - 1| ≤ 2(κ₁t + κ₂t² + δt²)`, `|y - t| ≤ 2t(…)` and
  `|ty' - y| ≤ 2(κ₁t² + κ₂t³ + δt³)` on `[0, T]` (`edge_ivp`); hence the edge errors
  `e₁⁰ = log(y(h)/h)` and `e₂⁰ = hy'(h)/y(h) - 1` are `O(ε)` (`edge_errors`).
-/
import ThermoBlowup.ColdExistence

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### Step 3: the fuel comparison -/

/-- The weighted Wronskian of the Kummer solution and the fuel solution. -/
lemma hasDerivAt_fuel_wronskian {ν a μ ξ : ℝ} (hν : 0 < ν) {E UK UK' U U' : ℝ → ℝ}
    (hUK : HasDerivAt UK (UK' ξ) ξ) (hUK' : HasDerivAt UK' ((a * ξ * UK' ξ - μ * UK ξ) / ν) ξ)
    (hU : HasDerivAt U (U' ξ) ξ) (hU' : HasDerivAt U' ((a * ξ * U' ξ - (μ - E ξ) * U ξ) / ν) ξ) :
    HasDerivAt (fun ξ => exp (-(a * ξ ^ 2) / (2 * ν)) * (UK ξ * U' ξ - UK' ξ * U ξ))
      (exp (-(a * ξ ^ 2) / (2 * ν)) * E ξ * UK ξ * U ξ / ν) ξ := by
  have hm : HasDerivAt (fun ξ => exp (-(a * ξ ^ 2) / (2 * ν)))
      (exp (-(a * ξ ^ 2) / (2 * ν)) * (-(a * (2 * ξ)) / (2 * ν))) ξ := by
    have h := ((((hasDerivAt_pow 2 ξ).const_mul a).fun_neg).div_const (2 * ν)).exp
    refine h.congr_deriv ?_
    push_cast; ring
  have h := hm.fun_mul ((hUK.fun_mul hU').fun_sub (hUK'.fun_mul hU))
  refine h.congr_deriv ?_
  field_simp
  ring

/-- **The fuel comparison** (Step 3 of `coldregv3:theorem`). -/
theorem fuel_comparison {ν a μ X : ℝ} (hν : 0 < ν) {E UK UK' U U' : ℝ → ℝ}
    (hE : ContinuousOn E (Icc 0 X)) (hE0 : ∀ ξ ∈ Icc 0 X, 0 ≤ E ξ)
    (hUK : ∀ ξ ∈ Icc 0 X, HasDerivAt UK (UK' ξ) ξ)
    (hUK' : ∀ ξ ∈ Icc 0 X, HasDerivAt UK' ((a * ξ * UK' ξ - μ * UK ξ) / ν) ξ)
    (hUK0 : UK 0 = 1) (hUK0' : UK' 0 = 0) (hUKpos : ∀ ξ ∈ Icc 0 X, 0 < UK ξ)
    (hU : ∀ ξ ∈ Icc 0 X, HasDerivAt U (U' ξ) ξ)
    (hU' : ∀ ξ ∈ Icc 0 X, HasDerivAt U' ((a * ξ * U' ξ - (μ - E ξ) * U ξ) / ν) ξ)
    (hU0 : U 0 = 1) (hU0' : U' 0 = 0) :
    (∀ ξ ∈ Icc 0 X, 0 < U ξ ∧ UK ξ ≤ U ξ ∧ 0 ≤ U' ξ / U ξ - UK' ξ / UK ξ) ∧
      ∀ ξ ∈ Icc 0 X, exp (-(a * ξ ^ 2) / (2 * ν)) * (UK ξ * U' ξ - UK' ξ * U ξ) =
        ∫ t in (0 : ℝ)..ξ, exp (-(a * t ^ 2) / (2 * ν)) * E t * UK t * U t / ν := by
  set m := fun ξ : ℝ => exp (-(a * ξ ^ 2) / (2 * ν)) with hm
  set Wf := fun ξ => m ξ * (UK ξ * U' ξ - UK' ξ * U ξ) with hWf
  have hW : ∀ ξ ∈ Icc 0 X, HasDerivAt Wf (m ξ * E ξ * UK ξ * U ξ / ν) ξ := fun ξ hξ =>
    hasDerivAt_fuel_wronskian hν (hUK ξ hξ) (hUK' ξ hξ) (hU ξ hξ) (hU' ξ hξ)
  have hW0 : Wf 0 = 0 := by simp [hWf, hUK0, hUK0', hU0, hU0']
  -- `W ≥ 0` at `ξ` as long as `U > 0` on `[0, ξ]`
  have hWnn : ∀ ξ ∈ Icc 0 X, (∀ t ∈ Icc 0 ξ, 0 < U t) → 0 ≤ Wf ξ := by
    intro ξ hξ hpos
    have hc := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0) hξ.1
      (fun t _ => hasDerivAt_const t 0) (fun t ht => hW t ⟨ht.1, ht.2.trans hξ.2⟩)
      (fun t ht => by
        have h1 := hE0 t ⟨ht.1, ht.2.trans hξ.2⟩
        have h2 := hUKpos t ⟨ht.1, ht.2.trans hξ.2⟩
        have h3 := hpos t ht
        have h4 := exp_pos (-(a * t ^ 2) / (2 * ν))
        simp only [hm]
        positivity)
    rw [hW0] at hc
    linarith
  -- the quotient `U/U_K` and its derivative `W/(m U_K²)`
  have hq : ∀ ξ ∈ Icc 0 X, HasDerivAt (fun ξ => U ξ / UK ξ) (Wf ξ / (m ξ * UK ξ ^ 2)) ξ := by
    intro ξ hξ
    have h := (hU ξ hξ).div (hUK ξ hξ) (hUKpos ξ hξ).ne'
    refine h.congr_deriv ?_
    have hmpos : 0 < m ξ := exp_pos _
    have hK := (hUKpos ξ hξ).ne'
    simp only [hWf]
    field_simp
  -- monotonicity of `U/U_K` on `[0, ξ₀]` when `U > 0` on `[0, ξ₀)`
  have hmono : ∀ ξ₀ ∈ Icc 0 X, (∀ t ∈ Ico 0 ξ₀, 0 < U t) → 1 ≤ U ξ₀ / UK ξ₀ := by
    intro ξ₀ hξ₀ hpos
    have hsub : Icc 0 ξ₀ ⊆ Icc 0 X := Icc_subset_Icc le_rfl hξ₀.2
    have hmon : MonotoneOn (fun ξ => U ξ / UK ξ) (Icc 0 ξ₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ξ₀)
      · exact fun t ht => (hq t (hsub ht)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hq t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' := hsub (Ioo_subset_Icc_self ht)
        rw [(hq t ht').deriv]
        have hWt := hWnn t ht' (fun s hs => hpos s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
        have hmpos : 0 < m t := exp_pos _
        have hK := hUKpos t ht'
        positivity
    have := hmon ⟨le_rfl, hξ₀.1⟩ ⟨hξ₀.1, le_rfl⟩ hξ₀.1
    simp only [hU0, hUK0, div_one] at this
    exact this
  -- positivity of `U`, by the first nonpositive point
  have hUpos : ∀ ξ ∈ Icc 0 X, 0 < U ξ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ξ₁, hξ₁, hUξ₁⟩ := hcon
    set S := {ξ | ξ ∈ Icc 0 X ∧ U ξ ≤ 0} with hS
    have hSne : S.Nonempty := ⟨ξ₁, hξ₁, hUξ₁⟩
    have hcontU : ContinuousOn U (Icc 0 X) := fun ξ hξ =>
      (hU ξ hξ).continuousAt.continuousWithinAt
    have hSc : IsClosed S := by
      have : S = Icc 0 X ∩ U ⁻¹' Iic 0 := by ext; simp [hS]
      rw [this]
      exact hcontU.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hSb : BddBelow S := ⟨0, fun ξ hξ => hξ.1.1⟩
    set ξ₀ := sInf S with hξ₀
    have hξ₀S : ξ₀ ∈ S := hSc.csInf_mem hSne hSb
    have hbefore : ∀ t ∈ Ico 0 ξ₀, 0 < U t := by
      intro t ht
      by_contra hle
      push Not at hle
      have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hξ₀S.1.2⟩, hle⟩
      have := csInf_le hSb htS
      linarith [ht.2]
    have h1 := hmono ξ₀ hξ₀S.1 hbefore
    have hK := hUKpos ξ₀ hξ₀S.1
    rw [le_div_iff₀ hK, one_mul] at h1
    linarith [hξ₀S.2]
  refine ⟨fun ξ hξ => ⟨hUpos ξ hξ, ?_, ?_⟩, fun ξ hξ => ?_⟩
  · have h1 := hmono ξ hξ (fun t ht => hUpos t ⟨ht.1, ht.2.le.trans hξ.2⟩)
    rwa [le_div_iff₀ (hUKpos ξ hξ), one_mul] at h1
  · have hWt := hWnn ξ hξ (fun t ht => hUpos t ⟨ht.1, ht.2.trans hξ.2⟩)
    have hmpos : 0 < m ξ := exp_pos _
    have hK := hUKpos ξ hξ
    have hUξ := hUpos ξ hξ
    have e : U' ξ / U ξ - UK' ξ / UK ξ = Wf ξ / (m ξ * UK ξ * U ξ) := by
      simp only [hWf]; field_simp
    rw [e]; positivity
  · -- the integral identity
    have hint : IntervalIntegrable (fun t => m t * E t * UK t * U t / ν) volume 0 ξ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hξ.1]
      have hsub : Icc 0 ξ ⊆ Icc 0 X := Icc_subset_Icc le_rfl hξ.2
      have hcm : ContinuousOn m (Icc 0 ξ) := by simp only [hm]; fun_prop
      have hcK : ContinuousOn UK (Icc 0 ξ) := fun t ht =>
        (hUK t (hsub ht)).continuousAt.continuousWithinAt
      have hcU : ContinuousOn U (Icc 0 ξ) := fun t ht =>
        (hU t (hsub ht)).continuousAt.continuousWithinAt
      exact (((hcm.mul (hE.mono hsub)).mul hcK).mul hcU).div_const ν
    have hFTC := integral_eq_sub_of_hasDerivAt (fun t ht => by
      rw [uIcc_of_le hξ.1] at ht
      exact hW t ⟨ht.1, ht.2.trans hξ.2⟩) hint
    rw [hFTC, hW0, sub_zero]

/-! ### Step 5: the scaled edge problem -/

/-- **The scaled edge problem.** If `y'' = -(κ₁ - κ₂t)y' - δy`, `y(0) = 0`, `y'(0) = 1` on `[0, T]`
with `κ₁, κ₂, δ ≥ 0` and `κ₁T + κ₂T² + δT² ≤ 1/4`, then on `[0, T]`
`|y' - 1| ≤ 2(κ₁t + κ₂t² + δt²)`, `|y - t| ≤ 2t(κ₁t + κ₂t² + δt²)`, and
`|ty' - y| ≤ 2(κ₁t² + κ₂t³ + δt³)`. -/
theorem edge_ivp {κ₁ κ₂ δ T : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    {y y' : ℝ → ℝ} (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Icc 0 T, HasDerivAt y' (-(κ₁ - κ₂ * t) * y' t - δ * y t) t)
    (hy0 : y 0 = 0) (hy0' : y' 0 = 1) (hsmall : κ₁ * T + κ₂ * T ^ 2 + δ * T ^ 2 ≤ 1 / 4) :
    ∀ t ∈ Icc 0 T, |y' t - 1| ≤ 2 * (κ₁ * t + κ₂ * t ^ 2 + δ * t ^ 2) ∧
      |y t - t| ≤ 2 * t * (κ₁ * t + κ₂ * t ^ 2 + δ * t ^ 2) ∧
      |t * y' t - y t| ≤ 2 * (κ₁ * t ^ 2 + κ₂ * t ^ 3 + δ * t ^ 3) := by
  -- the maximum `M` of `|y'|` on `[0, T]`
  have hcont : ContinuousOn (fun t => |y' t|) (Icc 0 T) := fun t ht =>
    (hy' t ht).continuousAt.continuousWithinAt.abs
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩ hcont
  set M := |y' s₀| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  have hle : ∀ t ∈ Icc 0 T, |y' t| ≤ M := fun t ht => hmax ht
  -- `|y(t)| ≤ M t`
  have hyb : ∀ t ∈ Icc 0 T, |y t| ≤ M * t := by
    intro t ht
    have h1 := sub_le_sub_of_hasDerivAt_le (φ := y) (φ' := y') (ψ := fun s => M * s)
      (ψ' := fun _ => M) ht.1 (fun s hs => hy s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s _ => (hasDerivAt_id' s).const_mul M |>.congr_deriv (mul_one M))
      (fun s hs => (le_abs_self _).trans (hle s ⟨hs.1, hs.2.trans ht.2⟩))
    have h2 := sub_le_sub_of_hasDerivAt_le (φ := fun s => -y s) (φ' := fun s => -y' s)
      (ψ := fun s => M * s) (ψ' := fun _ => M) ht.1
      (fun s hs => (hy s ⟨hs.1, hs.2.trans ht.2⟩).neg)
      (fun s _ => (hasDerivAt_id' s).const_mul M |>.congr_deriv (mul_one M))
      (fun s hs => (neg_le_abs _).trans (hle s ⟨hs.1, hs.2.trans ht.2⟩))
    simp only [hy0, neg_zero, sub_zero, mul_zero] at h1 h2
    rw [abs_le]; constructor <;> linarith
  -- `|y'(t) - 1| ≤ M (κ₁t + κ₂t²/2 + δt²/2)`
  have hy'b : ∀ t ∈ Icc 0 T, |y' t - 1| ≤ M * (κ₁ * t + κ₂ * t ^ 2 / 2 + δ * t ^ 2 / 2) := by
    intro t ht
    have hF : ∀ s, HasDerivAt (fun s => M * (κ₁ * s + κ₂ * s ^ 2 / 2 + δ * s ^ 2 / 2))
        (M * (κ₁ + κ₂ * s + δ * s)) s := by
      intro s
      have := ((((hasDerivAt_id' s).const_mul κ₁).fun_add
        (((hasDerivAt_pow 2 s).const_mul κ₂).div_const 2)).fun_add
        (((hasDerivAt_pow 2 s).const_mul δ).div_const 2)).const_mul M
      refine this.congr_deriv ?_
      push_cast; ring
    have hbound : ∀ s ∈ Icc 0 t, |-(κ₁ - κ₂ * s) * y' s - δ * y s| ≤ M * (κ₁ + κ₂ * s + δ * s) := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have h1 := hle s hsT
      have h2 := hyb s hsT
      have h3 : |κ₁ - κ₂ * s| ≤ κ₁ + κ₂ * s := by
        rw [abs_le]; constructor <;> nlinarith [hs.1]
      calc |-(κ₁ - κ₂ * s) * y' s - δ * y s| ≤ |-(κ₁ - κ₂ * s) * y' s| + |δ * y s| :=
            abs_sub _ _
        _ = |κ₁ - κ₂ * s| * |y' s| + δ * |y s| := by
            rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hδ]
        _ ≤ (κ₁ + κ₂ * s) * M + δ * (M * s) := by
            apply add_le_add
            · exact mul_le_mul h3 h1 (abs_nonneg _) (by nlinarith [hs.1])
            · exact mul_le_mul_of_nonneg_left h2 hδ
        _ = M * (κ₁ + κ₂ * s + δ * s) := by ring
    have h1 := sub_le_sub_of_hasDerivAt_le (φ := y') ht.1
      (fun s hs => hy' s ⟨hs.1, hs.2.trans ht.2⟩) (fun s _ => hF s)
      (fun s hs => (le_abs_self _).trans (hbound s hs))
    have h2 := sub_le_sub_of_hasDerivAt_le (φ := fun s => -y' s) ht.1
      (fun s hs => (hy' s ⟨hs.1, hs.2.trans ht.2⟩).neg) (fun s _ => hF s)
      (fun s hs => (neg_le_abs _).trans (hbound s hs))
    simp only [hy0', mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero, sub_zero] at h1 h2
    rw [abs_le]; constructor <;> linarith
  -- `M ≤ 4/3`
  have hε : ∀ t ∈ Icc 0 T, κ₁ * t + κ₂ * t ^ 2 / 2 + δ * t ^ 2 / 2 ≤ 1 / 4 := by
    intro t ht
    have h1 : κ₁ * t ≤ κ₁ * T := mul_le_mul_of_nonneg_left ht.2 hκ₁
    have h2 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    have h3 : κ₂ * t ^ 2 ≤ κ₂ * T ^ 2 := mul_le_mul_of_nonneg_left h2 hκ₂
    have h4 : δ * t ^ 2 ≤ δ * T ^ 2 := mul_le_mul_of_nonneg_left h2 hδ
    have h5 : 0 ≤ κ₂ * t ^ 2 := by positivity
    have h6 : 0 ≤ δ * t ^ 2 := by positivity
    linarith
  have hM43 : M ≤ 4 / 3 := by
    have h1 := hy'b s₀ hs₀
    have h2 : M * (κ₁ * s₀ + κ₂ * s₀ ^ 2 / 2 + δ * s₀ ^ 2 / 2) ≤ M * (1 / 4) :=
      mul_le_mul_of_nonneg_left (hε s₀ hs₀) hM0
    have h3 : M ≤ 1 + |y' s₀ - 1| := by
      rw [hM]
      calc |y' s₀| = |(y' s₀ - 1) + 1| := by ring_nf
        _ ≤ |y' s₀ - 1| + |1| := abs_add_le _ _
        _ = 1 + |y' s₀ - 1| := by rw [abs_one]; ring
    linarith
  intro t ht
  have hA : 0 ≤ κ₁ * t + κ₂ * t ^ 2 + δ * t ^ 2 := by have := ht.1; positivity
  have hB : 0 ≤ κ₁ * t + κ₂ * t ^ 2 / 2 + δ * t ^ 2 / 2 := by have := ht.1; positivity
  -- the first bound
  have hd1 : ∀ s ∈ Icc 0 T, |y' s - 1| ≤ 2 * (κ₁ * s + κ₂ * s ^ 2 + δ * s ^ 2) := by
    intro s hs
    have hB' : 0 ≤ κ₁ * s + κ₂ * s ^ 2 / 2 + δ * s ^ 2 / 2 := by have := hs.1; positivity
    have h1 := hy'b s hs
    have h2 : M * (κ₁ * s + κ₂ * s ^ 2 / 2 + δ * s ^ 2 / 2) ≤
        4 / 3 * (κ₁ * s + κ₂ * s ^ 2 / 2 + δ * s ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hM43 hB'
    have h3 : 0 ≤ κ₂ * s ^ 2 := by have := hs.1; positivity
    have h4 : 0 ≤ δ * s ^ 2 := by have := hs.1; positivity
    have h5 : 0 ≤ κ₁ * s := mul_nonneg hκ₁ hs.1
    linarith
  refine ⟨hd1 t ht, ?_, ?_⟩
  · -- `|y - t| ≤ 2t(κ₁t + κ₂t² + δt²)`, from the first bound and monotonicity in `s`
    have hG : ∀ s, HasDerivAt (fun s => s * (2 * (κ₁ * t + κ₂ * t ^ 2 + δ * t ^ 2)))
        (2 * (κ₁ * t + κ₂ * t ^ 2 + δ * t ^ 2)) s := fun s =>
      ((hasDerivAt_id' s).mul_const _).congr_deriv (one_mul _)
    have hmono : ∀ s ∈ Icc 0 t, |y' s - 1| ≤ 2 * (κ₁ * t + κ₂ * t ^ 2 + δ * t ^ 2) := by
      intro s hs
      refine (hd1 s ⟨hs.1, hs.2.trans ht.2⟩).trans ?_
      have h1 : κ₁ * s ≤ κ₁ * t := mul_le_mul_of_nonneg_left hs.2 hκ₁
      have h2 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
      have h3 : κ₂ * s ^ 2 ≤ κ₂ * t ^ 2 := mul_le_mul_of_nonneg_left h2 hκ₂
      have h4 : δ * s ^ 2 ≤ δ * t ^ 2 := mul_le_mul_of_nonneg_left h2 hδ
      linarith
    have h1 := sub_le_sub_of_hasDerivAt_le (φ := fun s => y s - s) (φ' := fun s => y' s - 1)
      ht.1 (fun s hs => (hy s ⟨hs.1, hs.2.trans ht.2⟩).sub (hasDerivAt_id' s)) (fun s _ => hG s)
      (fun s hs => (le_abs_self _).trans (hmono s hs))
    have h2 := sub_le_sub_of_hasDerivAt_le (φ := fun s => -(y s - s))
      (φ' := fun s => -(y' s - 1)) ht.1
      (fun s hs => ((hy s ⟨hs.1, hs.2.trans ht.2⟩).sub (hasDerivAt_id' s)).neg)
      (fun s _ => hG s) (fun s hs => (neg_le_abs _).trans (hmono s hs))
    simp only [hy0, sub_zero, neg_zero, zero_mul] at h1 h2
    rw [abs_le]; constructor <;> nlinarith
  · -- `|ty' - y| ≤ 2(κ₁t² + κ₂t³ + δt³)`: `(ty' - y)' = ty''`
    have hH : ∀ s, HasDerivAt (fun s => 2 * (κ₁ * s ^ 2 / 2 + κ₂ * s ^ 3 / 3 + δ * s ^ 3 / 3))
        (2 * (κ₁ * s + κ₂ * s ^ 2 + δ * s ^ 2)) s := by
      intro s
      have := (((((hasDerivAt_pow 2 s).const_mul κ₁).div_const 2).fun_add
        (((hasDerivAt_pow 3 s).const_mul κ₂).div_const 3)).fun_add
        (((hasDerivAt_pow 3 s).const_mul δ).div_const 3)).const_mul 2
      refine this.congr_deriv ?_
      push_cast; ring
    have hbound : ∀ s ∈ Icc 0 t, |s * (-(κ₁ - κ₂ * s) * y' s - δ * y s)| ≤
        2 * (κ₁ * s + κ₂ * s ^ 2 + δ * s ^ 2) := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have h1 := hle s hsT
      have h2 := hyb s hsT
      have h3 : |κ₁ - κ₂ * s| ≤ κ₁ + κ₂ * s := by
        rw [abs_le]; constructor <;> nlinarith [hs.1]
      have h4 : |-(κ₁ - κ₂ * s) * y' s - δ * y s| ≤ M * (κ₁ + κ₂ * s + δ * s) := by
        calc |-(κ₁ - κ₂ * s) * y' s - δ * y s| ≤ |-(κ₁ - κ₂ * s) * y' s| + |δ * y s| :=
              abs_sub _ _
          _ = |κ₁ - κ₂ * s| * |y' s| + δ * |y s| := by
              rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hδ]
          _ ≤ (κ₁ + κ₂ * s) * M + δ * (M * s) := by
              apply add_le_add
              · exact mul_le_mul h3 h1 (abs_nonneg _) (by nlinarith [hs.1])
              · exact mul_le_mul_of_nonneg_left h2 hδ
          _ = M * (κ₁ + κ₂ * s + δ * s) := by ring
      have h5 : 0 ≤ κ₁ + κ₂ * s + δ * s := by have := hs.1; positivity
      rw [abs_mul, abs_of_nonneg hs.1]
      calc s * |-(κ₁ - κ₂ * s) * y' s - δ * y s| ≤ s * (M * (κ₁ + κ₂ * s + δ * s)) :=
            mul_le_mul_of_nonneg_left h4 hs.1
        _ ≤ s * (4 / 3 * (κ₁ + κ₂ * s + δ * s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM43 h5) hs.1
        _ ≤ 2 * (κ₁ * s + κ₂ * s ^ 2 + δ * s ^ 2) := by
            have : 0 ≤ s * (κ₁ + κ₂ * s + δ * s) := mul_nonneg hs.1 h5
            nlinarith
    have hP : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => s * y' s - y s)
        (s * (-(κ₁ - κ₂ * s) * y' s - δ * y s)) s := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have := ((hasDerivAt_id' s).fun_mul (hy' s hsT)).fun_sub (hy s hsT)
      refine this.congr_deriv ?_
      ring
    have h1 := sub_le_sub_of_hasDerivAt_le ht.1 hP (fun s _ => hH s)
      (fun s hs => (le_abs_self _).trans (hbound s hs))
    have h2 := sub_le_sub_of_hasDerivAt_le (φ := fun s => -(s * y' s - y s)) ht.1
      (fun s hs => (hP s hs).neg) (fun s _ => hH s) (fun s hs => (neg_le_abs _).trans (hbound s hs))
    simp only [hy0, hy0', zero_mul, sub_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, add_zero, mul_zero] at h1 h2
    have h3 : 0 ≤ κ₂ * t ^ 3 := by have := ht.1; positivity
    have h4 : 0 ≤ δ * t ^ 3 := by have := ht.1; positivity
    have h5 : 2 * (κ₁ * t ^ 2 / 2 + κ₂ * t ^ 3 / 3 + δ * t ^ 3 / 3) ≤
        2 * (κ₁ * t ^ 2 + κ₂ * t ^ 3 + δ * t ^ 3) := by
      have : 0 ≤ κ₁ * t ^ 2 := by have := ht.1; positivity
      linarith
    rw [abs_le]; constructor <;> linarith

/-- **The edge errors** `e₁⁰ = log(y(h)/h)` and `e₂⁰ = hy'(h)/y(h) - 1` are `O(ε)` with
`ε = κ₁h + κ₂h² + δh² ≤ 1/4`: `|e₁⁰| ≤ 4ε` and `|e₂⁰| ≤ 4ε`. -/
theorem edge_errors {κ₁ κ₂ δ h : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hδ : 0 ≤ δ) (hh : 0 < h)
    {y y' : ℝ → ℝ} (hy : ∀ t ∈ Icc 0 h, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Icc 0 h, HasDerivAt y' (-(κ₁ - κ₂ * t) * y' t - δ * y t) t)
    (hy0 : y 0 = 0) (hy0' : y' 0 = 1) (hsmall : κ₁ * h + κ₂ * h ^ 2 + δ * h ^ 2 ≤ 1 / 4) :
    0 < y h ∧ |log (y h / h)| ≤ 4 * (κ₁ * h + κ₂ * h ^ 2 + δ * h ^ 2) ∧
      |h * y' h / y h - 1| ≤ 4 * (κ₁ * h + κ₂ * h ^ 2 + δ * h ^ 2) := by
  obtain ⟨-, h2, h3⟩ := edge_ivp hκ₁ hκ₂ hδ hh.le hy hy' hy0 hy0' hsmall h ⟨hh.le, le_rfl⟩
  set ε := κ₁ * h + κ₂ * h ^ 2 + δ * h ^ 2 with hε
  have hε0 : 0 ≤ ε := by positivity
  -- `|y(h)/h - 1| ≤ 2ε ≤ 1/2`
  have hq : |y h / h - 1| ≤ 2 * ε := by
    rw [show y h / h - 1 = (y h - h) / h by field_simp, abs_div, abs_of_pos hh,
      div_le_iff₀ hh]
    linarith
  have hq' := abs_le.mp hq
  have hyh : 0 < y h / h := by linarith
  have hy0h : 0 < y h := by
    have := mul_pos hyh hh
    rwa [div_mul_cancel₀ _ hh.ne'] at this
  refine ⟨hy0h, ?_, ?_⟩
  · -- `|log x| ≤ 2|x - 1|` for `x ≥ 1/2`
    set x := y h / h
    have hx12 : 1 / 2 ≤ x := by linarith
    rw [abs_le]; constructor
    · have h1 : log x ≥ 1 - 1 / x := by
        have := log_le_sub_one_of_pos (inv_pos.mpr hyh)
        rw [log_inv] at this; rw [one_div]; linarith
      have h2 : 1 - 1 / x ≥ -(2 * (2 * ε)) := by
        have : 1 - 1 / x = (x - 1) / x := by field_simp
        rw [this, ge_iff_le, le_div_iff₀ hyh]
        nlinarith
      linarith
    · have := log_le_sub_one_of_pos hyh
      linarith
  · -- `|hy' - y| ≤ 2(κ₁h² + κ₂h³ + δh³) = 2hε` and `y(h) ≥ h/2`
    have hyh2 : h / 2 ≤ y h := by
      have := hq'.1
      have h1 : 1 / 2 ≤ y h / h := by linarith
      rwa [le_div_iff₀ hh, show 1 / 2 * h = h / 2 by ring] at h1
    have e : h * y' h / y h - 1 = (h * y' h - y h) / y h := by field_simp
    rw [e, abs_div, abs_of_pos hy0h, div_le_iff₀ hy0h]
    have h4 : 2 * (κ₁ * h ^ 2 + κ₂ * h ^ 3 + δ * h ^ 3) = 2 * h * ε := by rw [hε]; ring
    rw [h4] at h3
    calc |h * y' h - y h| ≤ 2 * h * ε := h3
      _ = 4 * ε * (h / 2) := by ring
      _ ≤ 4 * ε * y h := mul_le_mul_of_nonneg_left hyh2 (by positivity)

/-! ### The Kummer solution near its zero (`coldregv3:Kedge`) -/

/-- The Kummer solution in physical variables: `U_K(ξ) = K(ξ√(a/ν))` solves
`νU_K'' = aξU_K' - aσU_K`. -/
lemma kummer_physical {σ a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) {K K' : ℝ → ℝ}
    (h : ColdSol σ K K') {ξ : ℝ} (hξ : 0 ≤ ξ) :
    HasDerivAt (fun ξ => K (ξ * √(a / ν))) (√(a / ν) * K' (ξ * √(a / ν))) ξ ∧
      HasDerivAt (fun ξ => √(a / ν) * K' (ξ * √(a / ν)))
        ((a * ξ * (√(a / ν) * K' (ξ * √(a / ν))) - a * σ * K (ξ * √(a / ν))) / ν) ξ := by
  set r := √(a / ν) with hr
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr2 : r ^ 2 = a / ν := sq_sqrt (div_pos ha hν).le
  have hx : 0 ≤ ξ * r := mul_nonneg hξ hr0
  have hlin : HasDerivAt (fun ξ : ℝ => ξ * r) r ξ := (hasDerivAt_id' ξ).mul_const r |>.congr_deriv
    (one_mul r)
  constructor
  · exact ((h.hK _ hx).comp ξ hlin).congr_deriv (mul_comm _ _)
  · have h2 := ((h.hK' _ hx).comp ξ hlin).const_mul r
    refine h2.congr_deriv ?_
    field_simp
    rw [hr2]
    field_simp

/-- **The edge expansion of the Kummer solution** (`coldregv3:Kedge`, via Step 5): if `U_K`
solves `νU_K'' = aξU_K' - μU_K` on `[ζ - h/P, ζ]`, `U_K(ζ) = 0` and `k = -U_K'(ζ) > 0`, then
with `ε = κ₁h + κ₂h² + δh²`, `κ₁ = aζ/(νP)`, `κ₂ = a/(νP²)`, `δ = μ/(νP²)`:
`U_K(ℓ) = (kh/P) e^{e₁⁰}` and `ρ_K(ℓ) = (P/h)(1 + e₂⁰)` at `ℓ = ζ - h/P`, with
`|e₁⁰|, |e₂⁰| ≤ 4ε`. -/
theorem kummer_edge {a ν μ P ζ h k : ℝ} (hν : 0 < ν) (hP : 0 < P) (hh : 0 < h) (hk : 0 < k)
    {UK UK' : ℝ → ℝ}
    (hUK : ∀ ξ ∈ Icc (ζ - h / P) ζ, HasDerivAt UK (UK' ξ) ξ)
    (hUK' : ∀ ξ ∈ Icc (ζ - h / P) ζ, HasDerivAt UK' ((a * ξ * UK' ξ - μ * UK ξ) / ν) ξ)
    (hζ : UK ζ = 0) (hkdef : UK' ζ = -k)
    (hκ₁ : 0 ≤ a * ζ / (ν * P)) (hκ₂ : 0 ≤ a / (ν * P ^ 2)) (hδ : 0 ≤ μ / (ν * P ^ 2))
    (hsmall : a * ζ / (ν * P) * h + a / (ν * P ^ 2) * h ^ 2 + μ / (ν * P ^ 2) * h ^ 2 ≤ 1 / 4) :
    0 < UK (ζ - h / P) ∧
      |log (UK (ζ - h / P) / (k * h / P))| ≤
        4 * (a * ζ / (ν * P) * h + a / (ν * P ^ 2) * h ^ 2 + μ / (ν * P ^ 2) * h ^ 2) ∧
      |(-UK' (ζ - h / P) / UK (ζ - h / P)) / (P / h) - 1| ≤
        4 * (a * ζ / (ν * P) * h + a / (ν * P ^ 2) * h ^ 2 + μ / (ν * P ^ 2) * h ^ 2) := by
  set y := fun t => P / k * UK (ζ - t / P) with hy
  set y' := fun t => -(1 / k) * UK' (ζ - t / P) with hy'
  have hmem : ∀ t ∈ Icc 0 h, ζ - t / P ∈ Icc (ζ - h / P) ζ := by
    intro t ht
    constructor
    · have : t / P ≤ h / P := div_le_div_of_nonneg_right ht.2 hP.le
      linarith
    · have : 0 ≤ t / P := div_nonneg ht.1 hP.le
      linarith
  have hlin : ∀ t, HasDerivAt (fun t => ζ - t / P) (-(1 / P)) t := fun t =>
    ((hasDerivAt_id' t).div_const P).const_sub ζ |>.congr_deriv (by ring)
  have hyd : ∀ t ∈ Icc 0 h, HasDerivAt y (y' t) t := by
    intro t ht
    have := ((hUK _ (hmem t ht)).comp t (hlin t)).const_mul (P / k)
    refine this.congr_deriv ?_
    simp only [hy']
    field_simp
  have hy'd : ∀ t ∈ Icc 0 h, HasDerivAt y'
      (-(a * ζ / (ν * P) - a / (ν * P ^ 2) * t) * y' t - μ / (ν * P ^ 2) * y t) t := by
    intro t ht
    have := ((hUK' _ (hmem t ht)).comp t (hlin t)).const_mul (-(1 / k))
    refine this.congr_deriv ?_
    simp only [hy, hy']
    field_simp
  have hy0 : y 0 = 0 := by simp [hy, hζ]
  have hy0' : y' 0 = 1 := by simp only [hy', zero_div, sub_zero, hkdef]; field_simp
  obtain ⟨hpos, h1, h2⟩ := edge_errors hκ₁ hκ₂ hδ hh hyd hy'd hy0 hy0' hsmall
  have e1 : y h / h = UK (ζ - h / P) / (k * h / P) := by simp only [hy]; field_simp
  have e2 : h * y' h / y h = (-UK' (ζ - h / P) / UK (ζ - h / P)) / (P / h) := by
    simp only [hy, hy']; field_simp
  refine ⟨?_, by rw [← e1]; exact h1, by rw [← e2]; exact h2⟩
  have : y h = P / k * UK (ζ - h / P) := rfl
  rw [this] at hpos
  exact (pos_iff_pos_of_mul_pos (by positivity : 0 < P / k * UK (ζ - h / P)) |>.mp
    (div_pos hP hk))

/-! ### The temperature edge error `e₃⁰` -/

/-- `W'(ξ) = 2a e^{aξ²/2} ∫₀^ξ e^{-at²/2}`; at `ξ = 1` this is `P_*(a)`. -/
noncomputable def Wd (a ξ : ℝ) : ℝ := 2 * a * exp (a * ξ ^ 2 / 2) * ∫ t in (0 : ℝ)..ξ, exp (-(a * t ^ 2) / 2)

/-- The closed form `W'(ξ) = 2√a e^{aξ²/2} F(ξ√a)`. -/
lemma Wd_eq {a ξ : ℝ} (ha : 0 < a) : Wd a ξ = 2 * √a * exp (a * ξ ^ 2 / 2) * gaussF (ξ * √a) := by
  have hs : 0 < √a := sqrt_pos.mpr ha
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := ξ)
    (fun s : ℝ => exp (-s ^ 2 / 2)) hs.ne'
  simp only [mul_zero, smul_eq_mul] at h
  have e : ∀ t : ℝ, exp (-(√a * t) ^ 2 / 2) = exp (-(a * t ^ 2) / 2) := by
    intro t; congr 1; rw [mul_pow, sq_sqrt ha.le]
  simp only [e] at h
  have key : a * (√a)⁻¹ = √a := by
    rw [← div_eq_mul_inv, div_eq_iff hs.ne', mul_self_sqrt ha.le]
  unfold Wd gaussF
  rw [h, mul_comm √a ξ]
  calc 2 * a * exp (a * ξ ^ 2 / 2) * ((√a)⁻¹ * ∫ x in (0 : ℝ)..ξ * √a, exp (-x ^ 2 / 2)) =
      2 * (a * (√a)⁻¹) * exp (a * ξ ^ 2 / 2) * ∫ x in (0 : ℝ)..ξ * √a, exp (-x ^ 2 / 2) := by ring
    _ = 2 * √a * exp (a * ξ ^ 2 / 2) * ∫ x in (0 : ℝ)..ξ * √a, exp (-x ^ 2 / 2) := by rw [key]

lemma Wd_one {a : ℝ} (ha : 0 < a) : Wd a 1 = Pstar a := by
  rw [Wd_eq ha, Pstar_eq ha]; ring_nf

/-- **The temperature edge error, size** (`coldregv3:edge-az` for `e₃⁰`, without derivatives):
for `a ≥ 1` and `0 ≤ 1 - ℓ ≤ 1/(4a)`, `|W'(ℓ)/P_* - 1| ≤ 3a(1 - ℓ)`. With `ℓ = 1 - (Z + c₀)/P_*`
this is `|e₃⁰| ≤ 3a(Z + c₀)/P_*`. -/
theorem e3_bound {a ℓ : ℝ} (ha : 1 ≤ a) (hℓ1 : ℓ ≤ 1) (hℓ : a * (1 - ℓ) ≤ 1 / 4) :
    |Wd a ℓ / Pstar a - 1| ≤ 3 * a * (1 - ℓ) := by
  have ha0 : 0 < a := by linarith
  have hs : 0 < √a := sqrt_pos.mpr ha0
  have hs1 : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt ha
  have hsa : √a ≤ a := by
    calc √a = √a * 1 := (mul_one _).symm
      _ ≤ √a * √a := mul_le_mul_of_nonneg_left hs1 hs.le
      _ = a := mul_self_sqrt ha0.le
  have hℓ0 : 0 ≤ 1 - ℓ := by linarith
  have hℓpos : 0 < ℓ := by
    have : 1 - ℓ ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_right ha hℓ0
      linarith
    linarith
  have hF1 : 1 / 2 ≤ gaussF √a := gaussF_one_ge.trans (monotone_gaussF hs1)
  have hFle : gaussF (ℓ * √a) ≤ gaussF √a :=
    monotone_gaussF (by nlinarith)
  -- `F(√a) - F(ℓ√a) ≤ (1-ℓ)√a`
  have hFdiff : gaussF √a - gaussF (ℓ * √a) ≤ (1 - ℓ) * √a := by
    have h := sub_le_sub_of_hasDerivAt_le (φ := gaussF) (φ' := fun s => exp (-s ^ 2 / 2))
      (ψ := fun s => s) (ψ' := fun _ => 1) (by nlinarith : ℓ * √a ≤ √a)
      (fun s _ => hasDerivAt_gaussF s) (fun s _ => hasDerivAt_id' s)
      (fun s _ => by
        have := exp_le_one_iff.mpr (show -s ^ 2 / 2 ≤ 0 by have := sq_nonneg s; linarith)
        exact this)
    linarith
  rw [Wd_eq ha0, Pstar_eq ha0]
  have hP0 : 0 < 2 * √a * exp (a / 2) * gaussF √a := by positivity
  have e : 2 * √a * exp (a * ℓ ^ 2 / 2) * gaussF (ℓ * √a) / (2 * √a * exp (a / 2) * gaussF √a) =
      exp (-(a * (1 - ℓ ^ 2) / 2)) * (gaussF (ℓ * √a) / gaussF √a) := by
    have h1 : exp (a * ℓ ^ 2 / 2) = exp (-(a * (1 - ℓ ^ 2) / 2)) * exp (a / 2) := by
      rw [← exp_add]; ring_nf
    rw [h1]; field_simp
  rw [e]
  set E := exp (-(a * (1 - ℓ ^ 2) / 2)) with hE
  set Q := gaussF (ℓ * √a) / gaussF √a with hQ
  have hE1 : E ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hE0 : 1 - a * (1 - ℓ) ≤ E := by
    have h1 := add_one_le_exp (-(a * (1 - ℓ ^ 2) / 2))
    have h2 : a * (1 - ℓ ^ 2) / 2 ≤ a * (1 - ℓ) := by nlinarith
    linarith
  have hQ1 : Q ≤ 1 := by rw [hQ, div_le_one (by linarith)]; exact hFle
  have hQ0 : 1 - 2 * √a * (1 - ℓ) ≤ Q := by
    rw [hQ, le_div_iff₀ (by linarith)]
    have h1 : 2 * √a * (1 - ℓ) * (1 / 2) ≤ 2 * √a * (1 - ℓ) * gaussF √a :=
      mul_le_mul_of_nonneg_left hF1 (by positivity)
    have h2 : (1 - 2 * √a * (1 - ℓ)) * gaussF √a =
        gaussF √a - 2 * √a * (1 - ℓ) * gaussF √a := by ring
    rw [h2]
    have h3 : 2 * √a * (1 - ℓ) * (1 / 2) = (1 - ℓ) * √a := by ring
    linarith
  have hEpos : 0 ≤ 1 - a * (1 - ℓ) := by linarith
  have hQpos : 0 ≤ 1 - 2 * √a * (1 - ℓ) := by nlinarith
  rw [abs_le]; constructor
  · have h1 : (1 - a * (1 - ℓ)) * (1 - 2 * √a * (1 - ℓ)) ≤ E * Q :=
      mul_le_mul hE0 hQ0 hQpos (by linarith)
    nlinarith
  · have : E * Q ≤ 1 * 1 := mul_le_mul hE1 hQ1 (by linarith) zero_le_one
    nlinarith

end ThermoBlowup
