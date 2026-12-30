/-
Copyright (c) 2026. All rights reserved.

# Removing an outer temperature boundary condition (`hotflatv5:comparison`)

The physical temperature equation `T_τ = T_XX + F e^{T^ρ}` compared, in chart time `s` (the
physical clock `τ(s)` with `τ_s = λ²`), with a barrier `T̄(s, X)` on the moving half-line
`X ≥ ℓ(s)` (`chart_temperature_comparison`): if `λ²(T̄_XX + F_*e^{T̄^ρ}) ≤ T̄_s` there,
`0 ≤ F ≤ F_*`, and `T ≤ T̄` initially and at the moving endpoint, then `T(τ(s), X) ≤ T̄(s, X)`.
The proof is the semilinear comparison on a moving half-line (`semilinear_comparison_halfline`,
which subtracts `εe^{C(s - s₀)}(1 + X²)` as in the paper), with diffusion `d = λ(s)²` and the
reaction `λ²Fe^{y^ρ}`, Lipschitz on the bounded ranges of the solution and the barrier.
-/
import ThermoBlowup.ParabolicComparison
import ThermoBlowup.HotFlatTheorem

open Real Set Filter Topology

namespace ThermoBlowup

section ChartComparison

variable {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

/-- The chain rule for the solution read in chart time: `∂_s T(τ(s), X) = λ²T_τ(τ(s), X)`. -/
lemma chart_time_deriv (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T)
    {τc lam : ℝ → ℝ} {s X : ℝ} (hτ : HasDerivAt τc (lam s ^ 2) s) (hpos : τc s ∈ Ioo 0 τmax) :
    HasDerivAt (fun σ => T (τc σ) X) (deriv (fun t => T t X) (τc s) * lam s ^ 2) s :=
  (hsol.diffTime_T (τc s) hpos X).hasDerivAt.comp s hτ

/-- **The physical temperature comparison in chart time.** Let `(F, T)` be a classical solution
of the thermo-diffusive system with `g(T) = e^{T^ρ}` on `[0, τmax)`, and let the chart clock `τ`
satisfy `τ_s = λ(s)² > 0` on `[s₀, s₁]` (`λ` continuous), `0 ≤ τ(s₀)`, `τ(s₁) < τmax`. Let the
barrier `T̄` be continuous and bounded on the moving half-line `{s ∈ [s₀, s₁], X ≥ ℓ(s)}`
(`ℓ` continuous), `C^{1,2}` in its interior, with `λ²(T̄_XX + F_*e^{T̄^ρ}) ≤ T̄_s` there, and let
`0 ≤ F ≤ F_*` on the half-line. If `T(τ(s₀), ·) ≤ T̄(s₀, ·)` on `X ≥ ℓ(s₀)` and
`T(τ(s), ℓ(s)) ≤ T̄(s, ℓ(s))`, then `T(τ(s), X) ≤ T̄(s, X)` on the whole moving half-line. -/
theorem chart_temperature_comparison
    (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T) {s₀ s₁ Fs : ℝ}
    {τc lam ℓ : ℝ → ℝ} {Tb : ℝ → ℝ → ℝ}
    (hτd : ∀ s ∈ Icc s₀ s₁, HasDerivAt τc (lam s ^ 2) s)
    (hlampos : ∀ s ∈ Icc s₀ s₁, 0 < lam s) (hlamc : ContinuousOn lam (Icc s₀ s₁))
    (hτ0 : 0 ≤ τc s₀) (hτm : τc s₁ < τmax)
    (hℓ : Continuous ℓ)
    (hF : ∀ s ∈ Icc s₀ s₁, ∀ X, ℓ s ≤ X → 0 ≤ F (τc s) X ∧ F (τc s) X ≤ Fs)
    (hcb : ContinuousOn (Function.uncurry Tb) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ ℓ p.1 ≤ p.2})
    (hbb : ∃ M, ∀ s ∈ Icc s₀ s₁, ∀ X, ℓ s ≤ X → |Tb s X| ≤ M)
    (hbt : ∀ s ∈ Ioc s₀ s₁, ∀ X, ℓ s < X → DifferentiableAt ℝ (fun σ => Tb σ X) s)
    (hbx : ∀ s ∈ Ioc s₀ s₁, ∀ X, ℓ s < X → DifferentiableAt ℝ (Tb s) X)
    (hbxx : ∀ s ∈ Ioc s₀ s₁, ∀ X, ℓ s < X → DifferentiableAt ℝ (deriv (Tb s)) X)
    (hsuper : ∀ s ∈ Ioc s₀ s₁, ∀ X, ℓ s < X →
      lam s ^ 2 * (deriv (deriv (Tb s)) X + Fs * expPow ρ (Tb s X)) ≤
        deriv (fun σ => Tb σ X) s)
    (hinit : ∀ X, ℓ s₀ ≤ X → T (τc s₀) X ≤ Tb s₀ X)
    (hbdry : ∀ s ∈ Icc s₀ s₁, T (τc s) (ℓ s) ≤ Tb s (ℓ s)) :
    ∀ s ∈ Icc s₀ s₁, ∀ X, ℓ s ≤ X → T (τc s) X ≤ Tb s X := by
  rcases lt_or_ge s₁ s₀ with h01 | h01
  · intro s hs; exact absurd (le_trans hs.1 hs.2) (not_le.mpr h01)
  -- the clock is continuous and strictly increasing
  have hτc : ContinuousOn τc (Icc s₀ s₁) := fun s hs =>
    (hτd s hs).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn τc (Icc s₀ s₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hτc fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hτd s ⟨hs.1.le, hs.2.le⟩).deriv]
    exact pow_pos (hlampos s ⟨hs.1.le, hs.2.le⟩) 2
  have hrange : ∀ s ∈ Icc s₀ s₁, τc s ∈ Icc 0 (τc s₁) := fun s hs =>
    ⟨le_trans hτ0 (hmono.monotoneOn ⟨le_rfl, h01⟩ hs hs.1),
      hmono.monotoneOn hs ⟨h01, le_rfl⟩ hs.2⟩
  have hpos : ∀ s ∈ Ioc s₀ s₁, τc s ∈ Ioo 0 τmax := fun s hs =>
    ⟨lt_of_le_of_lt hτ0 (hmono ⟨le_rfl, h01⟩ ⟨hs.1.le, hs.2⟩ hs.1),
      lt_of_le_of_lt (hrange s ⟨hs.1.le, hs.2⟩).2 hτm⟩
  have hτ1 : τc s₁ ∈ Ico 0 τmax := ⟨(hrange s₁ ⟨h01, le_rfl⟩).1, hτm⟩
  -- bounds
  obtain ⟨MT, hMT⟩ := hsol.bounded (τc s₁) hτ1
  obtain ⟨Mb, hMb⟩ := hbb
  set M : ℝ := max MT Mb with hMdef
  obtain ⟨Λ, hΛ⟩ := (isCompact_Icc (a := s₀) (b := s₁)).exists_bound_of_continuousOn hlamc
  have hΛ0 : 0 ≤ Λ := le_trans (norm_nonneg _) (hΛ s₀ ⟨le_rfl, h01⟩)
  have hlam2 : ∀ s ∈ Icc s₀ s₁, lam s ^ 2 ≤ Λ ^ 2 := fun s hs => by
    have h := hΛ s hs
    rw [Real.norm_eq_abs] at h
    have := sq_abs (lam s)
    nlinarith [abs_nonneg (lam s)]
  have hFs0 : 0 ≤ Fs := le_trans (hF s₀ ⟨le_rfl, h01⟩ (ℓ s₀) le_rfl).1
    (hF s₀ ⟨le_rfl, h01⟩ (ℓ s₀) le_rfl).2
  set K : ℝ := ρ * M ^ (ρ - 1) * Real.exp (M ^ ρ) with hKdef
  have hslab : ∀ s ∈ Icc s₀ s₁, τc s ∈ Icc 0 (τc s₁) := hrange
  -- continuity of the solution read in chart time
  have hcT : ContinuousOn (Function.uncurry fun s X => T (τc s) X)
      {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ ℓ p.1 ≤ p.2} := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (τc p.1, p.2))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ ℓ p.1 ≤ p.2} :=
      (hτc.comp continuous_fst.continuousOn
        (fun (p : ℝ × ℝ) (hp : p ∈ {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ ℓ p.1 ≤ p.2}) => hp.1)).prodMk
        continuous_snd.continuousOn
    exact hsol.cont_T.comp hmap fun p hp =>
      ⟨⟨(hrange p.1 hp.1).1, lt_of_le_of_lt (hrange p.1 hp.1).2 hτm⟩, mem_univ _⟩
  refine semilinear_comparison_halfline (t₀ := s₀) (t₁ := s₁)
    (L := Λ ^ 2 * Fs * K) (D := Λ ^ 2) (B := 0) hℓ
    (w₁ := fun s X => T (τc s) X) (w₂ := Tb) (d := fun s _ => lam s ^ 2) (b := fun _ _ => 0)
    (f := fun s X y => lam s ^ 2 * F (τc s) X * expPow ρ y) hcT hcb ?_ ?_ ?_ hbt ?_ hbx ?_ hbxx
    ?_ ?_ ?_ ?_ ?_ hinit hbdry
  · exact ⟨MT, fun s hs X _ => le_trans (le_abs_self _) (hMT (τc s) (hslab s hs) X).2⟩
  · exact ⟨-Mb, fun s hs X hX => by have := hMb s hs X hX; rw [abs_le] at this; linarith⟩
  · intro s hs X _
    exact (chart_time_deriv hsol (hτd s ⟨hs.1.le, hs.2⟩) (hpos s hs)).differentiableAt
  · intro s hs X _
    exact (differentiable_and_deriv_of_contDiff_two
      (hsol.contDiffSpace_T (τc s) (hpos s hs))).1 X
  · intro s hs X _
    exact (differentiable_and_deriv_of_contDiff_two
      (hsol.contDiffSpace_T (τc s) (hpos s hs))).2 X
  · intro s hs X _
    exact ⟨sq_nonneg _, hlam2 s ⟨hs.1.le, hs.2⟩⟩
  · intro s _ X _; simp
  · -- the solution is an exact solution
    intro s hs X _
    have hd := (chart_time_deriv (X := X) hsol (hτd s ⟨hs.1.le, hs.2⟩) (hpos s hs)).deriv
    have h := hsol.pde_T (τc s) (hpos s hs) X
    unfold dTime dSpace2 at h
    simp only [zero_mul, add_zero]
    rw [hd, h]
    nlinarith
  · -- the barrier is a supersolution of the chart equation with the actual fuel
    intro s hs X hX
    have h := hsuper s hs X hX
    have hF' := hF s ⟨hs.1.le, hs.2⟩ X hX.le
    have hE := expPow_pos ρ (Tb s X)
    have hl2 : 0 ≤ lam s ^ 2 := sq_nonneg _
    have h1 : lam s ^ 2 * F (τc s) X * expPow ρ (Tb s X) ≤ lam s ^ 2 * Fs * expPow ρ (Tb s X) := by
      have := mul_le_mul_of_nonneg_left hF'.2 hl2
      exact mul_le_mul_of_nonneg_right this hE.le
    simp only [zero_mul, add_zero]
    nlinarith
  · -- the reaction is Lipschitz on the bounded ranges
    intro s hs X hX _
    have hs' : s ∈ Icc s₀ s₁ := ⟨hs.1.le, hs.2⟩
    have hT := hMT (τc s) (hslab s hs') X
    have hTb := hMb s hs' X hX.le
    have hTM : |T (τc s) X| ≤ M := le_trans hT.2 (le_max_left _ _)
    have hTbM : |Tb s X| ≤ M := le_trans hTb (le_max_right _ _)
    have hlip := expPow_lipschitz ρ hTM hTbM
    have hF' := hF s hs' X hX.le
    have hK : 0 ≤ K := by
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hTM
      positivity
    have hcoef : lam s ^ 2 * F (τc s) X ≤ Λ ^ 2 * Fs :=
      mul_le_mul (hlam2 s hs') hF'.2 hF'.1 (sq_nonneg _)
    have hcoef0 : 0 ≤ lam s ^ 2 * F (τc s) X := mul_nonneg (sq_nonneg _) hF'.1
    have e : lam s ^ 2 * F (τc s) X * expPow ρ (T (τc s) X) -
        lam s ^ 2 * F (τc s) X * expPow ρ (Tb s X) =
        lam s ^ 2 * F (τc s) X * (expPow ρ (T (τc s) X) - expPow ρ (Tb s X)) := by ring
    show lam s ^ 2 * F (τc s) X * expPow ρ (T (τc s) X) -
        lam s ^ 2 * F (τc s) X * expPow ρ (Tb s X) ≤ Λ ^ 2 * Fs * K * (T (τc s) X - Tb s X)
    rw [e]
    have h1 : lam s ^ 2 * F (τc s) X * (expPow ρ (T (τc s) X) - expPow ρ (Tb s X)) ≤
        lam s ^ 2 * F (τc s) X * |expPow ρ (T (τc s) X) - expPow ρ (Tb s X)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hcoef0
    have h2 : lam s ^ 2 * F (τc s) X * |expPow ρ (T (τc s) X) - expPow ρ (Tb s X)| ≤
        Λ ^ 2 * Fs * (K * |T (τc s) X - Tb s X|) :=
      mul_le_mul hcoef hlip (abs_nonneg _) (by positivity)
    have h3 : |T (τc s) X - Tb s X| = T (τc s) X - Tb s X := abs_of_nonneg (by linarith)
    rw [h3] at h2
    nlinarith

end ChartComparison

section FlatComparison

/-- The hypotheses of Theorem `hotflatv5:theorem` (`hot_flat_theorem`) at the chart time `s`, for
the chart data `Θ, 𝒲, h, λ, δ, b_h` (with their derivatives `Θ_s, 𝒲_s, h_s, δ_s, (b_h)_s` given as
functions of `s`) and the reference profile `w₀` with `w₀', w₀''` and `ẇ₀`. -/
structure FlatHyp (ρ R Cd Cw η : ℝ) (Θ Θs W Ws h hs lam δ δs bh bhs a aeff e Pb : ℝ → ℝ)
    (w₀ w1 w2 w0dot : ℝ → ℝ → ℝ) (s : ℝ) : Prop where
  hΘ0 : 0 < Θ s
  hΘ : HasDerivAt Θ (Θs s) s
  hlam0 : 0 < lam s
  hlam : HasDerivAt lam (-(aeff s * lam s)) s
  hchart : ∀ᶠ σ in 𝓝 s, lam σ ^ 2 = exp (W σ - Θ σ ^ ρ + 2 * h σ)
  hW : HasDerivAt W (Ws s) s
  hh : HasDerivAt h (hs s) s
  hδ : HasDerivAt δ (δs s) s
  hbh : HasDerivAt bh (bhs s) s
  hbh0 : 0 < bh s
  hlb : lam s * bh s ≤ 2 * R
  hw : ∀ y, bh s < y → HasDerivAt (w₀ s) (w1 s y) y ∧ HasDerivAt (w1 s) (w2 s y) y
  href : ∀ z, 4 * R / lam s ≤ z → z ≤ 6 * R / lam s →
    HasFDerivAt (fun p : ℝ × ℝ => w₀ p.1 p.2)
      ((e s * w0dot s z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        w1 s z • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, z) ∧
    |w₀ s z - W s - 2 * h s + Θ s ^ ρ - 2 * log (Pb s) + 2 * log (lam s * z)| ≤ Cd ∧
    |w1 s z| + z * |w2 s z| ≤ Cw / z ∧ |z * w1 s z + 2| ≤ η / 4 ∧
    |e s * w0dot s z| ≤ η * a s / 2
  ha : 1 ≤ a s
  haeff : |aeff s - a s| ≤ η * a s
  hWh : |Ws s + 2 * hs s| ≤ η * a s
  hδ0 : 0 ≤ δ s
  hδ1 : δ s ≤ 1
  hδs : |δs s| ≤ η * a s / 2
  hbs : |bhs s / bh s| ≤ η * a s
  hlarge : 2 * |log (Pb s)| + 2 * |log R| + 4 + Cd + 2 ≤ η * Θ s ^ ρ
  hlam2 : lam s ^ 2 ≤ η * a s * R ^ 2
  hexp : ρ * Θ s ^ (ρ - 1) * exp (W s + 2 * h s - (1 - (1 - 1 / (2 * ρ)) ^ ρ) * Θ s ^ ρ) ≤
    η * a s

/-- **Corollary `hotflatv5:comparison`** (removing an outer temperature boundary condition). Fix
`ρ ≥ 2` (an integer, as in the physical rate `e^{T^ρ}`), `R > 0`, the fuel cap `F_*` and the
reference constants `C_d`, `C_w`; let `η` be the constant of Theorem `hotflatv5:theorem`. Let
`(F, T)` be a classical physical solution on `[0, τmax)` (bounded on compact time slabs) with
`0 ≤ F ≤ F_*` on the moving exterior, and let the chart (clock `τ_s = λ²`, data satisfying the
hypotheses of Theorem `hotflatv5:theorem` at every `s ∈ [s₀, s₁]`) be valid. Suppose the physical
reconstruction of `V` (the barrier `T̄` for `X ≤ 4R`) is a supersolution of
`T_τ = T_XX + F_*e^{T^ρ}` on `λb_h < X ≤ 4R`, with the inner boundary inequality at
`X = λb_h`, and that `T ≤ T̄` initially on the inner interval and for `X ≥ 4R`. If the flattened
barrier is continuous and bounded on the moving exterior, then `T ≤ T̄` on the entire moving
exterior half-line `X ≥ λ(s)b_h(s)`, `s ∈ [s₀, s₁]`. -/
theorem hot_flat_comparison {ρ : ℕ} {R Fs Cd Cw : ℝ} (hρ : 2 ≤ ρ) (hR : 0 < R) (hFs : 0 ≤ Fs)
    (hCw : 0 ≤ Cw) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {ν τmax : ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ},
      IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T →
      ∀ {s₀ s₁ : ℝ} {τc Θ Θs W Ws h hsd lam δ δs bh bhs a aeff e Pb : ℝ → ℝ}
        {w₀ w1 w2 w0dot : ℝ → ℝ → ℝ},
      (∀ s ∈ Icc s₀ s₁, HasDerivAt τc (lam s ^ 2) s) → 0 ≤ τc s₀ → τc s₁ < τmax →
      ContinuousOn lam (Icc s₀ s₁) → Continuous (fun s => lam s * bh s) →
      (∀ s ∈ Icc s₀ s₁, ∀ X, lam s * bh s ≤ X → 0 ≤ F (τc s) X ∧ F (τc s) X ≤ Fs) →
      (∀ s ∈ Icc s₀ s₁, FlatHyp ρ R Cd Cw η Θ Θs W Ws h hsd lam δ δs bh bhs a aeff e Pb
        w₀ w1 w2 w0dot s) →
      ContinuousOn (Function.uncurry (flatBar R ρ Θ W h lam δ bh w₀))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ lam p.1 * bh p.1 ≤ p.2} →
      (∃ M, ∀ s ∈ Icc s₀ s₁, ∀ X, lam s * bh s ≤ X →
        |flatBar R ρ Θ W h lam δ bh w₀ s X| ≤ M) →
      (∀ s ∈ Ioc s₀ s₁, ∀ X, lam s * bh s < X → X ≤ 4 * R →
        DifferentiableAt ℝ (fun σ => flatBar R ρ Θ W h lam δ bh w₀ σ X) s ∧
        DifferentiableAt ℝ (flatBar R ρ Θ W h lam δ bh w₀ s) X ∧
        DifferentiableAt ℝ (deriv (flatBar R ρ Θ W h lam δ bh w₀ s)) X ∧
        lam s ^ 2 * (deriv (deriv (flatBar R ρ Θ W h lam δ bh w₀ s)) X +
          Fs * expPow ρ (flatBar R ρ Θ W h lam δ bh w₀ s X)) ≤
          deriv (fun σ => flatBar R ρ Θ W h lam δ bh w₀ σ X) s) →
      (∀ s ∈ Icc s₀ s₁, T (τc s) (lam s * bh s) ≤
        flatBar R ρ Θ W h lam δ bh w₀ s (lam s * bh s)) →
      (∀ X, lam s₀ * bh s₀ ≤ X → T (τc s₀) X ≤ flatBar R ρ Θ W h lam δ bh w₀ s₀ X) →
      ∀ s ∈ Icc s₀ s₁, ∀ X, lam s * bh s ≤ X →
        T (τc s) X ≤ flatBar R ρ Θ W h lam δ bh w₀ s X := by
  have hρr : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  obtain ⟨η, C, hη0, -, -, -, -, -, -, hflat⟩ := hot_flat_theorem (Cd := Cd) hρr hR hFs hCw
  refine ⟨η, hη0, ?_⟩
  intro ν τmax F₀ T₀ F T hsol s₀ s₁ τc Θ Θs W Ws h hsd lam δ δs bh bhs a aeff e Pb w₀ w1 w2 w0dot
    hτd hτ0 hτm hlamc hℓ hF hH hcb hbb hin hbdry hinit
  -- the flattened barrier on `X ≥ 4R`, from Theorem `hotflatv5:theorem`
  have hout : ∀ s ∈ Icc s₀ s₁, ∀ X, 4 * R ≤ X → ∃ Ts : ℝ, ∃ TX : ℝ → ℝ, ∃ TXX : ℝ,
      HasDerivAt (fun σ => flatBar R ρ Θ W h lam δ bh w₀ σ X) Ts s ∧
      (∀ᶠ X' in 𝓝 X, HasDerivAt (flatBar R ρ Θ W h lam δ bh w₀ s) (TX X') X') ∧
      HasDerivAt TX TXX X ∧
      0 < Ts / lam s ^ 2 - TXX - Fs * exp (flatBar R ρ Θ W h lam δ bh w₀ s X ^ (ρ : ℝ)) := by
    intro s hs X hX
    have H := hH s hs
    obtain ⟨-, hX'⟩ := @hflat s (Θs s) (Ws s) (hsd s) (δs s) (bhs s) Θ W h lam δ bh a aeff e Pb
      w₀ w1 w2 w0dot H.hΘ0 H.hΘ H.hlam0 H.hlam H.hchart H.hW H.hh H.hδ H.hbh H.hbh0 H.hlb H.hw
      H.href H.ha H.haeff H.hWh H.hδ0 H.hδ1 H.hδs H.hbs H.hlarge H.hlam2 H.hexp
    obtain ⟨-, -, Ts, TX, TXX, h1, h2, h3, -, -, h4⟩ := hX' X hX
    exact ⟨Ts, TX, TXX, h1, h2, h3, h4⟩
  -- the derivative facts on `X > 4R`
  have hder : ∀ s ∈ Ioc s₀ s₁, ∀ X, 4 * R < X →
      DifferentiableAt ℝ (fun σ => flatBar R ρ Θ W h lam δ bh w₀ σ X) s ∧
      DifferentiableAt ℝ (flatBar R ρ Θ W h lam δ bh w₀ s) X ∧
      DifferentiableAt ℝ (deriv (flatBar R ρ Θ W h lam δ bh w₀ s)) X ∧
      lam s ^ 2 * (deriv (deriv (flatBar R ρ Θ W h lam δ bh w₀ s)) X +
        Fs * expPow ρ (flatBar R ρ Θ W h lam δ bh w₀ s X)) ≤
        deriv (fun σ => flatBar R ρ Θ W h lam δ bh w₀ σ X) s := by
    intro s hs X hX
    have hs' : s ∈ Icc s₀ s₁ := ⟨hs.1.le, hs.2⟩
    obtain ⟨Ts, TX, TXX, h1, h2, h3, h4⟩ := hout s hs' X hX.le
    have hEq : deriv (flatBar R ρ Θ W h lam δ bh w₀ s) =ᶠ[𝓝 X] TX := h2.mono fun X' h => h.deriv
    have h3' : HasDerivAt (deriv (flatBar R ρ Θ W h lam δ bh w₀ s)) TXX X :=
      h3.congr_of_eventuallyEq hEq
    refine ⟨h1.differentiableAt, h2.self_of_nhds.differentiableAt, h3'.differentiableAt, ?_⟩
    rw [h1.deriv, h3'.deriv]
    have hl2 : 0 < lam s ^ 2 := pow_pos (hH s hs').hlam0 2
    have hE : expPow ρ (flatBar R ρ Θ W h lam δ bh w₀ s X) =
        exp (flatBar R ρ Θ W h lam δ bh w₀ s X ^ (ρ : ℝ)) := by
      rw [Real.rpow_natCast]; rfl
    rw [hE]
    have key := mul_pos hl2 h4
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hl2.ne'] at key
    nlinarith
  refine chart_temperature_comparison hsol (Fs := Fs) (ℓ := fun s => lam s * bh s)
    (Tb := flatBar R ρ Θ W h lam δ bh w₀) hτd (fun s hs => (hH s hs).hlam0) hlamc hτ0 hτm hℓ hF
    hcb hbb ?_ ?_ ?_ ?_ hinit hbdry
  · intro s hs X hX
    rcases le_or_gt X (4 * R) with h4 | h4
    · exact (hin s hs X hX h4).1
    · exact (hder s hs X h4).1
  · intro s hs X hX
    rcases le_or_gt X (4 * R) with h4 | h4
    · exact (hin s hs X hX h4).2.1
    · exact (hder s hs X h4).2.1
  · intro s hs X hX
    rcases le_or_gt X (4 * R) with h4 | h4
    · exact (hin s hs X hX h4).2.2.1
    · exact (hder s hs X h4).2.2.1
  · intro s hs X hX
    rcases le_or_gt X (4 * R) with h4 | h4
    · exact (hin s hs X hX h4).2.2.2
    · exact (hder s hs X h4).2.2.2

/-- **Corollary `hotflatv5:comparison`, the chart conclusion and the sufficient far-initial
condition.** (i) Where `T ≤ T̄` holds on `λb_h ≤ X ≤ 4R`, the raw chart perturbation `v`
(`T(τ, λx) = Θ + (y_h + v)/q`, `y_h = w₀ - 𝒲_h`, `q = ρΘ^{ρ-1}`) satisfies
`v ≤ V = δ(2 - (b_h/x)^{1/2}) ≤ 2δ` on `b_h ≤ x ≤ 4R/λ`. (ii) Under the hypotheses of Theorem
`hotflatv5:theorem` at `s₀`, the explicit condition `sup_{X ≥ 4R} T(τ(s₀), X) ≤ σ₋Θ(s₀)`,
`σ₋ = (1 - 1/ρ)/2`, implies the initial domination `T ≤ T̄` on `X ≥ 4R`; in particular so does
any bound `T(τ(s₀), ·) ≤ K` on `X ≥ 4R` once `Θ(s₀) ≥ K/σ₋`. -/
theorem hot_flat_comparison_chart {ρ R Fs Cd Cw : ℝ} (hρ : 2 ≤ ρ) (hR : 0 < R) (hFs : 0 ≤ Fs)
    (hCw : 0 ≤ Cw) :
    ∃ η : ℝ, 0 < η ∧
      (∀ {s : ℝ} {Θ W h lam δ bh : ℝ → ℝ} {w₀ v : ℝ → ℝ → ℝ} {Tc : ℝ → ℝ},
        0 < Θ s → 0 < lam s → 0 ≤ δ s → 0 < bh s →
        (∀ x, 0 < x → Tc (lam s * x) = Θ s +
          ((w₀ s x - W s - 2 * h s) + v s x) / (ρ * Θ s ^ (ρ - 1))) →
        (∀ X, lam s * bh s ≤ X → X ≤ 4 * R → Tc X ≤ flatBar R ρ Θ W h lam δ bh w₀ s X) →
        ∀ x, bh s ≤ x → x ≤ 4 * R / lam s → 0 < x →
          v s x ≤ δ s * (2 - (bh s / x) ^ (1 / 2 : ℝ)) ∧
          δ s * (2 - (bh s / x) ^ (1 / 2 : ℝ)) ≤ 2 * δ s) ∧
      ∀ {s Θs Ws hs δs bhs K : ℝ} {Θ W h lam δ bh a aeff e Pb : ℝ → ℝ}
        {w₀ w1 w2 w0dot : ℝ → ℝ → ℝ} {Tc : ℝ → ℝ},
      FlatHyp ρ R Cd Cw η Θ (fun _ => Θs) W (fun _ => Ws) h (fun _ => hs) lam δ (fun _ => δs)
        bh (fun _ => bhs) a aeff e Pb w₀ w1 w2 w0dot s →
      ((∀ X, 4 * R ≤ X → Tc X ≤ (1 - 1 / ρ) / 2 * Θ s) →
        ∀ X, 4 * R ≤ X → Tc X ≤ flatBar R ρ Θ W h lam δ bh w₀ s X) ∧
      ((∀ X, 4 * R ≤ X → Tc X ≤ K) → K ≤ (1 - 1 / ρ) / 2 * Θ s →
        ∀ X, 4 * R ≤ X → Tc X ≤ flatBar R ρ Θ W h lam δ bh w₀ s X) := by
  obtain ⟨η, C, hη0, -, -, -, -, -, -, hflat⟩ := hot_flat_theorem (Cd := Cd) hρ hR hFs hCw
  refine ⟨η, hη0, ?_, ?_⟩
  · intro s Θ W h lam δ bh w₀ v Tc hΘ0 hlam0 hδ0 hbh0 hrel hle x hx1 hx2 hx0
    have hρ0 : (0 : ℝ) < ρ := by linarith
    have hq : 0 < ρ * Θ s ^ (ρ - 1) := mul_pos hρ0 (Real.rpow_pos_of_pos hΘ0 _)
    have hX4 : lam s * x ≤ 4 * R := by
      rw [le_div_iff₀ hlam0] at hx2; linarith
    have hXb : lam s * bh s ≤ lam s * x := mul_le_mul_of_nonneg_left hx1 hlam0.le
    have hT := hle (lam s * x) hXb hX4
    rw [hrel x hx0] at hT
    have hfb : flatBar R ρ Θ W h lam δ bh w₀ s (lam s * x) = Θ s +
        ((w₀ s x - W s - 2 * h s) + δ s * (2 - (bh s / x) ^ (1 / 2 : ℝ))) /
          (ρ * Θ s ^ (ρ - 1)) := by
      simp only [flatBar, flatEll_of_le hR hX4]
      rw [mul_div_cancel_left₀ _ hlam0.ne']
    rw [hfb] at hT
    have h1 : ((w₀ s x - W s - 2 * h s) + v s x) / (ρ * Θ s ^ (ρ - 1)) ≤
        ((w₀ s x - W s - 2 * h s) + δ s * (2 - (bh s / x) ^ (1 / 2 : ℝ))) /
          (ρ * Θ s ^ (ρ - 1)) := by linarith
    rw [div_le_div_iff_of_pos_right hq] at h1
    refine ⟨by linarith, ?_⟩
    have : 0 ≤ (bh s / x) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (div_nonneg hbh0.le hx0.le) _
    nlinarith
  · intro s Θs Ws hs δs bhs K Θ W h lam δ bh a aeff e Pb w₀ w1 w2 w0dot Tc H
    obtain ⟨-, hX'⟩ := @hflat s Θs Ws hs δs bhs Θ W h lam δ bh a aeff e Pb w₀ w1 w2 w0dot
      H.hΘ0 H.hΘ H.hlam0 H.hlam H.hchart H.hW H.hh H.hδ H.hbh H.hbh0 H.hlb H.hw H.href H.ha
      H.haeff H.hWh H.hδ0 H.hδ1 H.hδs H.hbs H.hlarge H.hlam2 H.hexp
    have hfar : (∀ X, 4 * R ≤ X → Tc X ≤ (1 - 1 / ρ) / 2 * Θ s) →
        ∀ X, 4 * R ≤ X → Tc X ≤ flatBar R ρ Θ W h lam δ bh w₀ s X := fun hT X hX =>
      (hT X hX).trans (hX' X hX).1
    exact ⟨hfar, fun hK hKΘ => hfar fun X hX => (hK X hX).trans hKΘ⟩

end FlatComparison

end ThermoBlowup
