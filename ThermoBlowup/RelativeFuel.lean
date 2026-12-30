/-
# The relative fuel bound (Proposition `rc9:rel`)

> **Proposition `rc9:rel`.** Let `η₀` be as in Lemma `rc9:riccati` (c), `η_e ≥ η₀ + 1` with
> `η_e ≤ K₁ log P`, and `η₁ = η₀ + 4(η_e - η₀)`. Let `λ ≥ 0` and let `χ` satisfy `(rc9:chiu)` on
> `η₀ ≤ η ≤ η₁`, with `|χ_u| ≤ M_u` and `|χ_v| ≤ M_v` there. Then for large `β`
> `|χ_u(η)| ≤ 2Λ(1 + η - η₀) f_β(η)` for `η₀ ≤ η ≤ η_e`, where
> `Λ = max{M_u/f_β(η₀), M_v + 2|c||2a-λ|/(νP) + 2|c|μ/(νP²)}`.

By Lemma `rc9:fuelid` (formalized as `fuelid`) and the change of variables
`η = c₀ + P(x - 1)`, `w = χ_u/f` solves `(rc9:weq)`:
`𝔐w := -w_ηη + (b₀ + 2g)w_η + (λ/(νP²))w = ϱ`,
`ϱ = -q_βχ_v + c[(2a-λ)xg/(νP) + 2μ/(νP²)]`, with `g = -∂_η log f_β`. That equation is the
hypothesis here, together with what "for large `β`" provides through Lemma `rc9:riccati` (a), (c):
`0.6 ≤ g ≤ ḡ ≤ 0.708`, `0 ≤ q_β ≤ ḡ² ≤ 0.51`, `0 ≤ x ≤ 2` and `b₀ ≥ 0` on `[η₀, η₁]`.

The proof is the paper's barrier argument: `ω₁ = 1 + η - η₀` and `ω₂ = e^{1.1(η-η₁)}` satisfy
`𝔐ω₁ ≥ 1.2` and `𝔐ω₂ ≥ 0.11ω₂`; `f(η₁) ≥ f(η₀)e^{-0.71(η₁-η₀)}`; the comparison of `w` with
`Λω₁ + Λ₂ω₂`, `Λ₂ = (M_u/f(η₀))e^{0.71(η₁-η₀)}`, uses a strict minimum principle (the zeroth
order coefficient `λ/(νP²)` may vanish); finally `Λ₂ω₂ ≤ Λ` for `η ≤ η_e`. The decimal constants
appear as fractions: `0.6 = 3/5`, `0.708 = 177/250`, `0.51 = 51/100`, `0.71 = 71/100`.
-/
import ThermoBlowup.ODEComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Real Set Filter Topology

namespace ThermoBlowup

/-- **Strict minimum principle.** If `d ≥ 0`, `κ ≥ 0`, `𝔏Y > 0` on `(α, β)` and `Y ≥ 0` at both
ends, then `Y ≥ 0` on `[α, β]`. -/
theorem ode_min_principle_strict {α β d : ℝ} {b κ Y : ℝ → ℝ} (hd : 0 ≤ d)
    (hY : ContinuousOn Y (Icc α β)) (hκ : ∀ x ∈ Ioo α β, 0 ≤ κ x)
    (hL : ∀ x ∈ Ioo α β, 0 < odeOp d b κ Y x)
    (hα : 0 ≤ Y α) (hβ : 0 ≤ Y β) : ∀ x ∈ Icc α β, 0 ≤ Y x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, hx₁, hneg⟩ := hcon
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x₁, hx₁⟩ hY
  have hmin' := hmin
  rw [isMinOn_iff] at hmin'
  have hY0 : Y x₀ < 0 := lt_of_le_of_lt (hmin' x₁ hx₁) hneg
  have h1 : α < x₀ := lt_of_le_of_ne hx₀.1 (fun h => by rw [← h] at hY0; linarith)
  have h2 : x₀ < β := lt_of_le_of_ne hx₀.2 (fun h => by rw [h] at hY0; linarith)
  have hnhds : Icc α β ∈ 𝓝 x₀ := Icc_mem_nhds h1 h2
  have hloc : IsLocalMin Y x₀ := hmin.isLocalMin hnhds
  have hd1 : deriv Y x₀ = 0 := hloc.deriv_eq_zero
  have hd2 : 0 ≤ deriv (deriv Y) x₀ :=
    deriv_deriv_nonneg_of_isLocalMin hloc (hY.continuousAt hnhds)
  have hLx := hL x₀ ⟨h1, h2⟩
  unfold odeOp at hLx
  rw [hd1] at hLx
  have hκ0 := hκ x₀ ⟨h1, h2⟩
  nlinarith [mul_nonneg hd hd2, mul_nonpos_of_nonneg_of_nonpos hκ0 hY0.le]

/-- **Strict comparison on an interval.** If `|𝔏y| < 𝔏Ω` on `(α, β)`, `κ ≥ 0`, and `|y| ≤ Ω` at
both ends, then `|y| ≤ Ω` on `[α, β]`. -/
theorem interval_comparison_strict {α β d : ℝ} {b κ y Ω : ℝ → ℝ} {U : Set ℝ} (hd : 0 ≤ d)
    (hU : IsOpen U) (hIU : Icc α β ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv y) x)
    (hΩ1 : ∀ x ∈ U, DifferentiableAt ℝ Ω x) (hΩ2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv Ω) x)
    (hκ : ∀ x ∈ Ioo α β, 0 ≤ κ x)
    (hsuper : ∀ x ∈ Ioo α β, |odeOp d b κ y x| < odeOp d b κ Ω x)
    (hα : |y α| ≤ Ω α) (hβ : |y β| ≤ Ω β) : ∀ x ∈ Icc α β, |y x| ≤ Ω x := by
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ x ∈ Icc α β, s * y x ≤ Ω x := by
    intro s hs
    have hsabs : ∀ t : ℝ, s * t ≤ |t| := fun t => by
      rcases hs with rfl | rfl
      · simpa using le_abs_self t
      · simpa using neg_le_abs t
    have hcont : ContinuousOn (fun z => Ω z - s * y z) (Icc α β) := fun z hz =>
      ((hΩ1 z (hIU hz)).sub ((hy1 z (hIU hz)).const_mul s)).continuousAt.continuousWithinAt
    have hmin := ode_min_principle_strict (α := α) (β := β) (d := d) (b := b) (κ := κ)
      (Y := fun z => Ω z - s * y z) hd hcont hκ ?_ ?_ ?_
    · intro x hx
      have := hmin x hx
      beta_reduce at this
      linarith
    · intro x hx
      rw [odeOp_sub_smul hU (hIU (Ioo_subset_Icc_self hx)) hΩ1 hy1 (hΩ2 x hx) (hy2 x hx)]
      have h1 := hsuper x hx
      have h2 := hsabs (odeOp d b κ y x)
      linarith
    · linarith [hsabs (y α)]
    · linarith [hsabs (y β)]
  intro x hx
  rw [abs_le]
  constructor
  · have := key (-1) (Or.inr rfl) x hx; linarith
  · have := key 1 (Or.inl rfl) x hx; linarith

/-- The barrier `Λ(1 + η - η₀) + Λ₂e^{1.1(η-η₁)}` and its derivatives. -/
lemma relBarrier_hasDerivAt (Λ Λ₂ η₀ η₁ η : ℝ) :
    HasDerivAt (fun η => Λ * (1 + η - η₀) + Λ₂ * exp (11 / 10 * (η - η₁)))
      (Λ + Λ₂ * (11 / 10 * exp (11 / 10 * (η - η₁)))) η := by
  have h1 : HasDerivAt (fun η : ℝ => Λ * (1 + η - η₀)) Λ η := by
    have := ((hasDerivAt_id' η).const_add 1).sub_const η₀ |>.const_mul Λ
    simpa using this
  have h2 : HasDerivAt (fun η : ℝ => exp (11 / 10 * (η - η₁)))
      (exp (11 / 10 * (η - η₁)) * (11 / 10)) η := by
    have := ((hasDerivAt_id' η).sub_const η₁).const_mul (11 / 10 : ℝ)
    simpa using this.exp
  convert h1.add (h2.const_mul Λ₂) using 1
  ring

lemma relBarrier_deriv (Λ Λ₂ η₀ η₁ : ℝ) :
    deriv (fun η => Λ * (1 + η - η₀) + Λ₂ * exp (11 / 10 * (η - η₁))) =
      fun η => Λ + Λ₂ * (11 / 10 * exp (11 / 10 * (η - η₁))) :=
  funext fun η => (relBarrier_hasDerivAt Λ Λ₂ η₀ η₁ η).deriv

lemma relBarrier_hasDerivAt' (Λ Λ₂ η₁ η : ℝ) :
    HasDerivAt (fun η => Λ + Λ₂ * (11 / 10 * exp (11 / 10 * (η - η₁))))
      (Λ₂ * (11 / 10 * (11 / 10 * exp (11 / 10 * (η - η₁))))) η := by
  have h2 : HasDerivAt (fun η : ℝ => exp (11 / 10 * (η - η₁)))
      (exp (11 / 10 * (η - η₁)) * (11 / 10)) η := by
    have := ((hasDerivAt_id' η).sub_const η₁).const_mul (11 / 10 : ℝ)
    simpa using this.exp
  convert ((h2.const_mul (11 / 10 : ℝ)).const_mul Λ₂).const_add Λ using 1
  ring

/-- **Proposition `rc9:rel` (relative fuel bound).** -/
theorem relative_fuel_bound {η₀ ηe ν P a lam μ c Mu Mv : ℝ} {f g b₀ q xη χu χv w : ℝ → ℝ}
    {U : Set ℝ} (hηe : η₀ + 1 ≤ ηe) (hν : 0 < ν) (hP : 0 < P) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hU : IsOpen U) (hIU : Icc η₀ (η₀ + 4 * (ηe - η₀)) ⊆ U)
    (hf : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), 0 < f η)
    (hfd : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), HasDerivAt f (-(g η) * f η) η)
    (hg : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), 3 / 5 ≤ g η ∧ g η ≤ 177 / 250)
    (hb₀ : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), 0 ≤ b₀ η)
    (hq : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), 0 ≤ q η ∧ q η ≤ 51 / 100)
    (hx : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), 0 ≤ xη η ∧ xη η ≤ 2)
    (hu : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), |χu η| ≤ Mu)
    (hv : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), |χv η| ≤ Mv)
    (hwdef : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), χu η = f η * w η)
    (hw1 : ∀ η ∈ U, DifferentiableAt ℝ w η)
    (hw2 : ∀ η ∈ Ioo η₀ (η₀ + 4 * (ηe - η₀)), DifferentiableAt ℝ (deriv w) η)
    (hweq : ∀ η ∈ Ioo η₀ (η₀ + 4 * (ηe - η₀)),
      odeOp 1 (fun η => b₀ η + 2 * g η) (fun _ => lam / (ν * P ^ 2)) w η =
        -(q η * χv η) + c * ((2 * a - lam) * xη η * g η / (ν * P) + 2 * μ / (ν * P ^ 2))) :
    ∀ η ∈ Icc η₀ ηe, |χu η| ≤
      2 * max (Mu / f η₀) (Mv + 2 * |c| * |2 * a - lam| / (ν * P) + 2 * |c| * μ / (ν * P ^ 2)) *
        (1 + η - η₀) * f η := by
  set η₁ := η₀ + 4 * (ηe - η₀) with hη₁
  have hη01 : η₀ < η₁ := by rw [hη₁]; linarith
  have h0mem : η₀ ∈ Icc η₀ η₁ := ⟨le_rfl, hη01.le⟩
  have h1mem : η₁ ∈ Icc η₀ η₁ := ⟨hη01.le, le_rfl⟩
  set S := Mv + 2 * |c| * |2 * a - lam| / (ν * P) + 2 * |c| * μ / (ν * P ^ 2) with hS
  set Λ := max (Mu / f η₀) S with hΛ
  have hf0 := hf η₀ h0mem
  have hMu : 0 ≤ Mu := (abs_nonneg _).trans (hu η₀ h0mem)
  have hMv : 0 ≤ Mv := (abs_nonneg _).trans (hv η₀ h0mem)
  have hΛ1 : Mu / f η₀ ≤ Λ := le_max_left _ _
  have hΛS : S ≤ Λ := le_max_right _ _
  have hΛ0 : 0 ≤ Λ := (div_nonneg hMu hf0.le).trans hΛ1
  have hνP : 0 < ν * P := mul_pos hν hP
  have hνP2 : 0 < ν * P ^ 2 := by positivity
  -- the source is at most `Λ`
  have hρ : ∀ η ∈ Icc η₀ η₁, |-(q η * χv η) + c * ((2 * a - lam) * xη η * g η / (ν * P) +
      2 * μ / (ν * P ^ 2))| ≤ S := by
    intro η hη
    obtain ⟨hq0, hq1⟩ := hq η hη
    obtain ⟨hg0, hg1⟩ := hg η hη
    obtain ⟨hx0, hx1⟩ := hx η hη
    have hxg : xη η * g η ≤ 3 / 2 := by nlinarith
    have hxg0 : 0 ≤ xη η * g η := mul_nonneg hx0 (by linarith)
    have t1 : |q η * χv η| ≤ Mv := by
      rw [abs_mul, abs_of_nonneg hq0]
      calc q η * |χv η| ≤ 1 * Mv := mul_le_mul (by linarith) (hv η hη) (abs_nonneg _) zero_le_one
        _ = Mv := one_mul _
    have t2 : |(2 * a - lam) * xη η * g η / (ν * P)| ≤ 2 * |2 * a - lam| / (ν * P) := by
      rw [abs_div, abs_of_pos hνP, mul_assoc, abs_mul, abs_of_nonneg hxg0]
      apply div_le_div_of_nonneg_right _ hνP.le
      nlinarith [abs_nonneg (2 * a - lam)]
    have t3 : |2 * μ / (ν * P ^ 2)| = 2 * μ / (ν * P ^ 2) := abs_of_nonneg (by positivity)
    calc |-(q η * χv η) + c * ((2 * a - lam) * xη η * g η / (ν * P) + 2 * μ / (ν * P ^ 2))|
        ≤ |q η * χv η| + |c| * (|(2 * a - lam) * xη η * g η / (ν * P)| +
            |2 * μ / (ν * P ^ 2)|) := by
          have e1 := abs_add_le (-(q η * χv η))
            (c * ((2 * a - lam) * xη η * g η / (ν * P) + 2 * μ / (ν * P ^ 2)))
          have e2 := abs_add_le ((2 * a - lam) * xη η * g η / (ν * P)) (2 * μ / (ν * P ^ 2))
          rw [abs_neg, abs_mul c] at e1
          have e3 := mul_le_mul_of_nonneg_left e2 (abs_nonneg c)
          linarith
      _ ≤ Mv + |c| * (2 * |2 * a - lam| / (ν * P) + 2 * μ / (ν * P ^ 2)) := by
          rw [t3]
          gcongr
      _ = S := by rw [hS]; ring
  -- the decay of `f`
  have hfη₁ : f η₀ * exp (-(71 / 100) * (η₁ - η₀)) ≤ f η₁ := by
    set F := fun η => f η * exp (71 / 100 * η) with hF
    have hFd : ∀ η ∈ Icc η₀ η₁, HasDerivAt F (f η * exp (71 / 100 * η) * (71 / 100 - g η)) η := by
      intro η hη
      have he : HasDerivAt (fun η : ℝ => exp (71 / 100 * η)) (exp (71 / 100 * η) * (71 / 100)) η :=
        by simpa using ((hasDerivAt_id' η).const_mul (71 / 100 : ℝ)).exp
      convert (hfd η hη).mul he using 1
      ring
    have hmono : MonotoneOn F (Icc η₀ η₁) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc η₀ η₁)
      · exact fun η hη => (hFd η hη).continuousAt.continuousWithinAt
      · intro η hη
        rw [interior_Icc] at hη
        exact (hFd η (Ioo_subset_Icc_self hη)).differentiableAt.differentiableWithinAt
      · intro η hη
        rw [interior_Icc] at hη
        rw [(hFd η (Ioo_subset_Icc_self hη)).deriv]
        have := (hg η (Ioo_subset_Icc_self hη)).2
        have := hf η (Ioo_subset_Icc_self hη)
        apply mul_nonneg (mul_nonneg this.le (exp_pos _).le)
        linarith
    have h := hmono h0mem h1mem hη01.le
    simp only [hF] at h
    have e : f η₀ * exp (-(71 / 100) * (η₁ - η₀)) * exp (71 / 100 * η₁) =
        f η₀ * exp (71 / 100 * η₀) := by
      rw [mul_assoc, ← exp_add]; congr 2; ring
    have hpos := exp_pos (71 / 100 * η₁)
    nlinarith
  set Λ₂ := Mu / f η₀ * exp (71 / 100 * (η₁ - η₀)) with hΛ₂
  have hΛ₂0 : 0 ≤ Λ₂ := by positivity
  -- the bound for `w`
  have hwη : ∀ η ∈ Icc η₀ η₁, |w η| ≤ |χu η| / f η := by
    intro η hη
    rw [hwdef η hη, abs_mul, abs_of_pos (hf η hη), mul_div_cancel_left₀ _ (hf η hη).ne']
  have hwb : ∀ η ∈ Icc η₀ η₁, |w η| ≤ Λ * (1 + η - η₀) + Λ₂ * exp (11 / 10 * (η - η₁)) := by
    rcases eq_or_lt_of_le hΛ0 with hΛz | hΛpos
    · -- `Λ = 0` forces `χ_u = 0`
      intro η hη
      have hMu0 : Mu = 0 := by
        have h1 : Mu / f η₀ ≤ 0 := hΛz ▸ hΛ1
        have := div_nonneg hMu hf0.le
        have h2 : Mu / f η₀ = 0 := le_antisymm h1 this
        rcases div_eq_zero_iff.mp h2 with h | h
        · exact h
        · exact absurd h hf0.ne'
      have hχ : |χu η| = 0 := le_antisymm (hMu0 ▸ hu η hη) (abs_nonneg _)
      have := hwη η hη
      rw [hχ, zero_div] at this
      have : 0 ≤ Λ * (1 + η - η₀) + Λ₂ * exp (11 / 10 * (η - η₁)) := by
        rw [← hΛz, zero_mul, zero_add]
        exact mul_nonneg hΛ₂0 (exp_pos _).le
      linarith
    · refine interval_comparison_strict (d := 1) (b := fun η => b₀ η + 2 * g η)
        (κ := fun _ => lam / (ν * P ^ 2)) (U := U) zero_le_one hU hIU hw1 hw2
        (fun η _ => (relBarrier_hasDerivAt Λ Λ₂ η₀ η₁ η).differentiableAt)
        (fun η _ => by
          rw [relBarrier_deriv]
          exact (relBarrier_hasDerivAt' Λ Λ₂ η₁ η).differentiableAt)
        (fun _ _ => by positivity) ?_ ?_ ?_
      · intro η hη
        have hηI := Ioo_subset_Icc_self hη
        rw [hweq η hη]
        refine lt_of_le_of_lt ((hρ η hηI).trans hΛS) ?_
        unfold odeOp
        rw [relBarrier_deriv, (relBarrier_hasDerivAt' Λ Λ₂ η₁ η).deriv]
        have hE := exp_pos (11 / 10 * (η - η₁))
        obtain ⟨hg0, -⟩ := hg η hηI
        have hb := hb₀ η hηI
        have t1 : 6 / 5 * Λ ≤ (b₀ η + 2 * g η) * Λ :=
          mul_le_mul_of_nonneg_right (by linarith) hΛ0
        have t2 : 6 / 5 * (11 / 10 * (Λ₂ * exp (11 / 10 * (η - η₁)))) ≤
            (b₀ η + 2 * g η) * (11 / 10 * (Λ₂ * exp (11 / 10 * (η - η₁)))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have t3 : 0 ≤ lam / (ν * P ^ 2) *
            (Λ * (1 + η - η₀) + Λ₂ * exp (11 / 10 * (η - η₁))) := by
          have : 0 ≤ 1 + η - η₀ := by linarith [hη.1]
          positivity
        have t4 : 0 ≤ Λ₂ * exp (11 / 10 * (η - η₁)) := by positivity
        nlinarith
      · -- left end
        have h1 := hwη η₀ h0mem
        have h2 : |χu η₀| / f η₀ ≤ Mu / f η₀ := div_le_div_of_nonneg_right (hu η₀ h0mem) hf0.le
        have h3 : 0 ≤ Λ₂ * exp (11 / 10 * (η₀ - η₁)) := by positivity
        have : Λ * (1 + η₀ - η₀) = Λ := by ring
        linarith
      · -- right end
        have h1 := hwη η₁ h1mem
        have hf1 := hf η₁ h1mem
        have h2 : |χu η₁| / f η₁ ≤ Mu / f η₁ := div_le_div_of_nonneg_right (hu η₁ h1mem) hf1.le
        have h3 : Mu / f η₁ ≤ Λ₂ := by
          rw [hΛ₂, div_le_iff₀ hf1]
          have he : 0 < exp (71 / 100 * (η₁ - η₀)) := exp_pos _
          have hinv : exp (71 / 100 * (η₁ - η₀)) * exp (-(71 / 100) * (η₁ - η₀)) = 1 := by
            rw [← exp_add]; ring_nf; exact exp_zero
          calc Mu = (Mu / f η₀ * f η₀) *
                (exp (71 / 100 * (η₁ - η₀)) * exp (-(71 / 100) * (η₁ - η₀))) := by
                rw [div_mul_cancel₀ _ hf0.ne', hinv, mul_one]
            _ = Mu / f η₀ * exp (71 / 100 * (η₁ - η₀)) *
                (f η₀ * exp (-(71 / 100) * (η₁ - η₀))) := by ring
            _ ≤ Mu / f η₀ * exp (71 / 100 * (η₁ - η₀)) * f η₁ :=
                mul_le_mul_of_nonneg_left hfη₁ (by positivity)
        have h4 : 0 ≤ Λ * (1 + η₁ - η₀) := mul_nonneg hΛ0 (by linarith)
        show |w η₁| ≤ Λ * (1 + η₁ - η₀) + Λ₂ * exp (11 / 10 * (η₁ - η₁))
        rw [sub_self, mul_zero, exp_zero, mul_one]
        linarith
  -- conclusion on `[η₀, η_e]`
  intro η hη
  have hηI : η ∈ Icc η₀ η₁ := ⟨hη.1, hη.2.trans (by rw [hη₁]; linarith)⟩
  have hw := hwb η hηI
  have hdecay : Λ₂ * exp (11 / 10 * (η - η₁)) ≤ Λ := by
    have e : Λ₂ * exp (11 / 10 * (η - η₁)) =
        Mu / f η₀ * exp (71 / 100 * (η₁ - η₀) + 11 / 10 * (η - η₁)) := by
      rw [hΛ₂, mul_assoc, ← exp_add]
    rw [e]
    have hexp : exp (71 / 100 * (η₁ - η₀) + 11 / 10 * (η - η₁)) ≤ 1 := by
      apply exp_le_one_iff.mpr
      have := hη.2
      rw [hη₁]
      nlinarith
    calc Mu / f η₀ * exp (71 / 100 * (η₁ - η₀) + 11 / 10 * (η - η₁))
        ≤ Mu / f η₀ * 1 := mul_le_mul_of_nonneg_left hexp (div_nonneg hMu hf0.le)
      _ ≤ Λ := by rw [mul_one]; exact hΛ1
  have hfη := hf η hηI
  have hone : 1 ≤ 1 + η - η₀ := by linarith [hη.1]
  have hwfinal : |w η| ≤ 2 * Λ * (1 + η - η₀) := by nlinarith
  rw [hwdef η hηI, abs_mul, abs_of_pos hfη]
  calc f η * |w η| ≤ f η * (2 * Λ * (1 + η - η₀)) := mul_le_mul_of_nonneg_left hwfinal hfη.le
    _ = 2 * Λ * (1 + η - η₀) * f η := by ring

end ThermoBlowup
