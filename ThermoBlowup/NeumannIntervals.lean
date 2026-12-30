/-
# Proposition `ct20:intervals`: Neumann problems on large intervals

**Proposition.** Let `(F₀, T₀)` be data supported in `[-r, r]` whose solution `(F, T)` on
the line blows up. For `R > r`, let `(F^R, T^R)` be the maximal classical solution on
`(-R, R)` with homogeneous Neumann conditions, defined on `[0, τ_R)`. Then
`sup_{τ < τ_R} ‖T^R(τ)‖_∞ → ∞` as `R → ∞`.

**Proof structure in this file.**

* The paper reflects the Neumann solution to the whole line and compares it with `(F, T)`,
  using Duhamel's formula and Gronwall's inequality. We use a comparison argument instead,
  which needs no heat kernel.
* `NeumannReflection.lean` reflects the solution once in each endpoint. Here the differences
  `φ = F^R ∘ refl - F` and `ψ = T^R ∘ refl - T` are compared on `[-3R, 3R]` with the barrier
  `Z = A e^{μτ} cosh X`.
* The comparison is a first-touching-time argument (`coupled_comparison`, with the one-point
  contradiction `touch_contra`). It gives `|ψ| ≤ C e^{-R}` on `[0, τ₁] × [-R, R]` for every
  fixed `τ₁` before the blowup time (`neumann_stability`).
* The bootstrap `T^R ≤ M + 1` is built into the comparison. It uses the reflection structure:
  the values of `T^R` at the touching time are read off on `[-R, R]`, where `Z` is small.
* The continuation step ("a solution that remains bounded can be continued") is a
  well-posedness fact. It enters as the blowup-alternative hypothesis `halt` of
  `neumann_intervals`.

The existence time `τ_R ∈ (0, ∞]` is an extended real number `τR R : EReal`.
-/
import ThermoBlowup.NeumannReflection
import ThermoBlowup.MaxPrinciple
import ThermoBlowup.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Data.EReal.Basic

open Set Filter Topology Real

namespace ThermoBlowup

/-! ### The comparison argument -/

lemma s_mul_le_abs {s : ℝ} (hs : s = 1 ∨ s = -1) (a : ℝ) : s * a ≤ |a| := by
  rcases hs with rfl | rfl
  · simpa using le_abs_self a
  · simpa using neg_le_abs a

/-- **The touching point.** Suppose `s u = Z := A e^{μt} cosh x` at `(t₀, x₀)`, where
`s = ±1`. Suppose also `s u ≤ Z` near `x₀` at time `t₀` and on `(a, t₀]` at `x₀`. Then
`u_t - d u_xx` cannot be bounded by `Λ Z` there when `0 ≤ d ≤ 1` and `μ > 1 + Λ`. -/
lemma touch_contra {a t₀ x₀ d μ Λ A s M : ℝ} {u : ℝ → ℝ → ℝ} (ha : a < t₀) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (hA : 0 < A) (hμ : 1 + Λ < μ) (hs : s = 1 ∨ s = -1)
    (hut : DifferentiableAt ℝ (fun t => u t x₀) t₀)
    (hux : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ (u t₀) y)
    (huxx : DifferentiableAt ℝ (deriv (u t₀)) x₀)
    (hpde : deriv (fun t => u t x₀) t₀ - d * deriv (deriv (u t₀)) x₀ = M)
    (hM : |M| ≤ Λ * (A * exp (μ * t₀) * cosh x₀))
    (hzero : s * u t₀ x₀ = A * exp (μ * t₀) * cosh x₀)
    (hspace : ∀ᶠ y in 𝓝 x₀, s * u t₀ y ≤ A * exp (μ * t₀) * cosh y)
    (htime : ∀ t ∈ Ioc a t₀, s * u t x₀ ≤ A * exp (μ * t) * cosh x₀) : False := by
  have hZ₀pos : 0 < A * exp (μ * t₀) * cosh x₀ := by
    have := cosh_pos x₀; positivity
  -- the time derivative of `Z - s u` at `(t₀, x₀)` is `≤ 0`
  have h1 : HasDerivAt (fun t => exp (μ * t)) (exp (μ * t₀) * μ) t₀ := by
    simpa using ((hasDerivAt_id' t₀).const_mul μ).exp
  have hwt : HasDerivAt (fun t => A * exp (μ * t) * cosh x₀ - s * u t x₀)
      (A * (exp (μ * t₀) * μ) * cosh x₀ - s * deriv (fun t => u t x₀) t₀) t₀ :=
    ((h1.const_mul A).mul_const (cosh x₀)).fun_sub (hut.hasDerivAt.const_mul s)
  have hwt_le : deriv (fun t => A * exp (μ * t) * cosh x₀ - s * u t x₀) t₀ ≤ 0 := by
    apply deriv_nonpos_of_left_min ha
    intro t ht
    have := htime t ht
    linarith
  rw [hwt.deriv] at hwt_le
  -- the second space derivative of `Z - s u` at `(t₀, x₀)` is `≥ 0`
  set w : ℝ → ℝ := fun y => A * exp (μ * t₀) * cosh y - s * u t₀ y with hw
  have hwmin : IsLocalMin w x₀ := by
    filter_upwards [hspace] with y hy
    simp only [hw]
    linarith
  have hwcont : ContinuousAt w x₀ :=
    (continuous_const.mul continuous_cosh).continuousAt.sub
      (hux.self_of_nhds.continuousAt.const_mul s)
  have hwxx := deriv_deriv_nonneg_of_isLocalMin hwmin hwcont
  have hev : deriv w =ᶠ[𝓝 x₀] fun y => A * exp (μ * t₀) * sinh y - s * deriv (u t₀) y := by
    filter_upwards [hux] with y hy
    exact (((hasDerivAt_cosh y).const_mul (A * exp (μ * t₀))).fun_sub
      (hy.hasDerivAt.const_mul s)).deriv
  have hw2 : deriv (deriv w) x₀ = A * exp (μ * t₀) * cosh x₀ - s * deriv (deriv (u t₀)) x₀ := by
    rw [hev.deriv_eq]
    exact (((hasDerivAt_sinh x₀).const_mul _).fun_sub (huxx.hasDerivAt.const_mul s)).deriv
  rw [hw2] at hwxx
  -- combine with the equation
  have hsM := s_mul_le_abs hs M
  have e1 : s * deriv (fun t => u t x₀) t₀ = d * (s * deriv (deriv (u t₀)) x₀) + s * M := by
    rw [← hpde]; ring
  have h3 : d * (s * deriv (deriv (u t₀)) x₀) ≤ d * (A * exp (μ * t₀) * cosh x₀) :=
    mul_le_mul_of_nonneg_left (by linarith) hd0
  have h4 : d * (A * exp (μ * t₀) * cosh x₀) ≤ A * exp (μ * t₀) * cosh x₀ := by nlinarith
  have h5 : 0 < (μ - 1 - Λ) * (A * exp (μ * t₀) * cosh x₀) := mul_pos (by linarith) hZ₀pos
  nlinarith

/-- **Comparison for the coupled differences.** Let `φ`, `ψ` satisfy
`φ_t - ν φ_xx = -N` and `ψ_t - ψ_xx = N` on `(0, τ₂] × (-L, L)`, with `0 ≤ ν ≤ 1`. Put
`Z = A e^{μt} cosh x` with `μ > 1 + Λ`, and assume the following.
* Initially `|φ|, |ψ| < Z`.
* `|N| ≤ Λ Z` holds at interior points, at every time when `|φ|, |ψ| ≤ Z` hold on all of
  `[-L, L]`.
* The strict bounds hold at `x = ±L` at every such time.

Then `|φ|, |ψ| < Z` on `[0, τ₂] × [-L, L]`. The proof is a first-touching-time argument. -/
theorem coupled_comparison {L τ₂ A μ ν Λ : ℝ} {φ ψ N : ℝ → ℝ → ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hA : 0 < A) (hμ : 1 + Λ < μ)
    (hcφ : ContinuousOn (Function.uncurry φ) (Icc 0 τ₂ ×ˢ Icc (-L) L))
    (hcψ : ContinuousOn (Function.uncurry ψ) (Icc 0 τ₂ ×ˢ Icc (-L) L))
    (hφt : ∀ t ∈ Ioc 0 τ₂, ∀ x ∈ Ioo (-L) L, DifferentiableAt ℝ (fun s => φ s x) t)
    (hψt : ∀ t ∈ Ioc 0 τ₂, ∀ x ∈ Ioo (-L) L, DifferentiableAt ℝ (fun s => ψ s x) t)
    (hφx : ∀ t ∈ Ioc 0 τ₂, ∀ x ∈ Ioo (-L) L, DifferentiableAt ℝ (φ t) x)
    (hψx : ∀ t ∈ Ioc 0 τ₂, ∀ x ∈ Ioo (-L) L, DifferentiableAt ℝ (ψ t) x)
    (hφxx : ∀ t ∈ Ioc 0 τ₂, ∀ x ∈ Ioo (-L) L, DifferentiableAt ℝ (deriv (φ t)) x)
    (hψxx : ∀ t ∈ Ioc 0 τ₂, ∀ x ∈ Ioo (-L) L, DifferentiableAt ℝ (deriv (ψ t)) x)
    (hφpde : ∀ t ∈ Ioc 0 τ₂, ∀ x ∈ Ioo (-L) L,
      deriv (fun s => φ s x) t - ν * deriv (deriv (φ t)) x = -N t x)
    (hψpde : ∀ t ∈ Ioc 0 τ₂, ∀ x ∈ Ioo (-L) L,
      deriv (fun s => ψ s x) t - 1 * deriv (deriv (ψ t)) x = N t x)
    (hN : ∀ t ∈ Ioc 0 τ₂, (∀ y ∈ Icc (-L) L, |φ t y| ≤ A * exp (μ * t) * cosh y ∧
        |ψ t y| ≤ A * exp (μ * t) * cosh y) →
      ∀ x ∈ Ioo (-L) L, |N t x| ≤ Λ * (A * exp (μ * t) * cosh x))
    (hbd : ∀ t ∈ Ioc 0 τ₂, (∀ y ∈ Icc (-L) L, |φ t y| ≤ A * exp (μ * t) * cosh y ∧
        |ψ t y| ≤ A * exp (μ * t) * cosh y) →
      ∀ x, (x = -L ∨ x = L) → |φ t x| < A * exp (μ * t) * cosh x ∧
        |ψ t x| < A * exp (μ * t) * cosh x)
    (h0 : ∀ x ∈ Icc (-L) L, |φ 0 x| < A * cosh x ∧ |ψ 0 x| < A * cosh x) :
    ∀ t ∈ Icc 0 τ₂, ∀ x ∈ Icc (-L) L,
      |φ t x| < A * exp (μ * t) * cosh x ∧ |ψ t x| < A * exp (μ * t) * cosh x := by
  set Z : ℝ → ℝ → ℝ := fun t x => A * exp (μ * t) * cosh x with hZ
  set K : Set (ℝ × ℝ) := Icc 0 τ₂ ×ˢ Icc (-L) L with hK
  set f : ℝ × ℝ → ℝ := fun p => Z p.1 p.2 - max |φ p.1 p.2| |ψ p.1 p.2| with hf
  have hZc : Continuous (fun p : ℝ × ℝ => Z p.1 p.2) := by
    simp only [hZ]; fun_prop
  have hfc : ContinuousOn f K :=
    hZc.continuousOn.sub (continuous_max.comp_continuousOn (hcφ.abs.prodMk hcψ.abs))
  have hiff : ∀ t x, (|φ t x| < Z t x ∧ |ψ t x| < Z t x) ↔ 0 < f (t, x) := by
    intro t x
    simp only [hf, sub_pos, max_lt_iff]
  have hZ0 : ∀ x, Z 0 x = A * cosh x := fun x => by simp [hZ]
  suffices hmain : ∀ p ∈ K, 0 < f p by
    intro t ht x hx
    exact (hiff t x).mpr (hmain (t, x) ⟨ht, hx⟩)
  by_contra hcon
  push Not at hcon
  obtain ⟨p₁, hp₁K, hp₁⟩ := hcon
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hSc : IsCompact (K ∩ f ⁻¹' Iic 0) :=
    hKc.of_isClosed_subset (hfc.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Iic)
      inter_subset_left
  obtain ⟨⟨t₀, x₀⟩, ⟨⟨ht₀I, hx₀I⟩, hf₀⟩, hp₀min⟩ :=
    hSc.exists_isMinOn ⟨p₁, hp₁K, hp₁⟩ continuous_fst.continuousOn
  have hf₀' : f (t₀, x₀) ≤ 0 := hf₀
  -- before `t₀`, the strict bounds hold
  have hbefore : ∀ t ∈ Ico 0 t₀, ∀ x ∈ Icc (-L) L, 0 < f (t, x) := by
    intro t ht x hx
    by_contra hneg
    push Not at hneg
    have hmem : (t, x) ∈ K ∩ f ⁻¹' Iic 0 := ⟨⟨⟨ht.1, le_trans ht.2.le ht₀I.2⟩, hx⟩, hneg⟩
    have := isMinOn_iff.mp hp₀min (t, x) hmem
    simp only at this
    linarith [ht.2]
  -- `t₀ > 0`
  have ht₀pos : 0 < t₀ := by
    rcases ht₀I.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := h0 x₀ hx₀I
      rw [← hZ0] at h1
      have := (hiff 0 x₀).mp h1
      rw [h] at this
      linarith
  have ht₀I' : t₀ ∈ Ioc 0 τ₂ := ⟨ht₀pos, ht₀I.2⟩
  -- at `t₀`, the bounds hold
  have hat : ∀ x ∈ Icc (-L) L, 0 ≤ f (t₀, x) := by
    intro x hx
    have hcont : ContinuousOn (fun t => f (t, x)) (Icc 0 τ₂) :=
      hfc.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, hx⟩)
    have h1 := (hcont t₀ ht₀I).mono
      (show Ioo 0 t₀ ⊆ Icc 0 τ₂ from fun t ht => ⟨ht.1.le, ht.2.le.trans ht₀I.2⟩)
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT ht₀pos] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀pos] with t ht
    exact (hbefore t ⟨ht.1.le, ht.2⟩ x hx).le
  have hbound : ∀ y ∈ Icc (-L) L, |φ t₀ y| ≤ Z t₀ y ∧ |ψ t₀ y| ≤ Z t₀ y := by
    intro y hy
    have := hat y hy
    simp only [hf, sub_nonneg, max_le_iff] at this
    exact this
  have hf₀eq : f (t₀, x₀) = 0 := le_antisymm hf₀' (hat x₀ hx₀I)
  -- `x₀` is interior
  have hx₀int : x₀ ∈ Ioo (-L) L := by
    have hb := hbd t₀ ht₀I' hbound
    refine ⟨lt_of_le_of_ne hx₀I.1 ?_, lt_of_le_of_ne hx₀I.2 ?_⟩
    · intro heq
      have := (hiff t₀ x₀).mp (by rw [← heq]; exact hb (-L) (Or.inl rfl))
      linarith
    · intro heq
      have := (hiff t₀ x₀).mp (by rw [heq]; exact hb L (Or.inr rfl))
      linarith
  have hmaxeq : max |φ t₀ x₀| |ψ t₀ x₀| = Z t₀ x₀ := by
    simp only [hf] at hf₀eq; linarith
  have hNb := hN t₀ ht₀I' hbound x₀ hx₀int
  have hopen : ∀ᶠ y in 𝓝 x₀, y ∈ Ioo (-L) L := Ioo_mem_nhds hx₀int.1 hx₀int.2
  have hIcc : ∀ᶠ y in 𝓝 x₀, y ∈ Icc (-L) L := Icc_mem_nhds hx₀int.1 hx₀int.2
  have hbef' : ∀ t ∈ Ioc 0 t₀, t < t₀ → |φ t x₀| < Z t x₀ ∧ |ψ t x₀| < Z t x₀ :=
    fun t ht hlt => (hiff t x₀).mpr (hbefore t ⟨ht.1.le, hlt⟩ x₀ hx₀I)
  rcases le_total |φ t₀ x₀| |ψ t₀ x₀| with hle | hle
  · -- `ψ` touches
    have hψeq : |ψ t₀ x₀| = Z t₀ x₀ := by rw [max_eq_right hle] at hmaxeq; exact hmaxeq
    obtain ⟨s, hs, hsψ⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * ψ t₀ x₀ = Z t₀ x₀ := by
      rcases abs_choice (ψ t₀ x₀) with h | h
      · exact ⟨1, Or.inl rfl, by rw [one_mul, ← h, hψeq]⟩
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, ← h, hψeq]⟩
    refine touch_contra (u := ψ) (d := 1) (M := N t₀ x₀) ht₀pos zero_le_one le_rfl hA hμ hs
      (hψt t₀ ht₀I' x₀ hx₀int) (hopen.mono fun y hy => hψx t₀ ht₀I' y hy)
      (hψxx t₀ ht₀I' x₀ hx₀int) (hψpde t₀ ht₀I' x₀ hx₀int) hNb hsψ ?_ ?_
    · filter_upwards [hIcc] with y hy
      exact (s_mul_le_abs hs _).trans (hbound y hy).2
    · intro t ht
      rcases ht.2.lt_or_eq with h | h
      · exact (s_mul_le_abs hs _).trans (hbef' t ht h).2.le
      · rw [h]; exact hsψ.le
  · -- `φ` touches
    have hφeq : |φ t₀ x₀| = Z t₀ x₀ := by rw [max_eq_left hle] at hmaxeq; exact hmaxeq
    obtain ⟨s, hs, hsφ⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * φ t₀ x₀ = Z t₀ x₀ := by
      rcases abs_choice (φ t₀ x₀) with h | h
      · exact ⟨1, Or.inl rfl, by rw [one_mul, ← h, hφeq]⟩
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, ← h, hφeq]⟩
    refine touch_contra (u := φ) (d := ν) (M := -N t₀ x₀) ht₀pos hν0 hν1 hA hμ hs
      (hφt t₀ ht₀I' x₀ hx₀int) (hopen.mono fun y hy => hφx t₀ ht₀I' y hy)
      (hφxx t₀ ht₀I' x₀ hx₀int) (hφpde t₀ ht₀I' x₀ hx₀int) (by rw [abs_neg]; exact hNb) hsφ ?_ ?_
    · filter_upwards [hIcc] with y hy
      exact (s_mul_le_abs hs _).trans (hbound y hy).1
    · intro t ht
      rcases ht.2.lt_or_eq with h | h
      · exact (s_mul_le_abs hs _).trans (hbef' t ht h).1.le
      · rw [h]; exact hsφ.le

/-! ### Elementary estimates -/

lemma cosh_le_exp_abs (x : ℝ) : cosh x ≤ exp |x| := by
  rw [cosh_eq]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    have : exp (-x) ≤ exp x := exp_le_exp.mpr (by linarith)
    linarith
  · rw [abs_of_nonpos h]
    have : exp x ≤ exp (-x) := exp_le_exp.mpr (by linarith)
    linarith

lemma exp_abs_le_two_cosh (x : ℝ) : exp |x| ≤ 2 * cosh x := by
  rw [cosh_eq]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; have := exp_pos (-x); linarith
  · rw [abs_of_nonpos h]; have := exp_pos x; linarith

/-- The barrier `Z = K e^{μt} cosh X / cosh(2R - r)` is at most `2K e^{μτ₁ + r} e^{-R}` on
`[0, τ₁] × [-R, R]`. -/
lemma barrier_small {R r μ τ₁ t y K : ℝ} (hK : 0 < K) (hrR : r ≤ R) (hμ : 0 ≤ μ)
    (ht : t ≤ τ₁) (hy : |y| ≤ R) :
    K / cosh (2 * R - r) * exp (μ * t) * cosh y ≤ 2 * K * exp (μ * τ₁ + r) * exp (-R) := by
  have hR : 0 ≤ R := le_trans (abs_nonneg y) hy
  have hD := cosh_pos (2 * R - r)
  have h1 : exp (μ * t) ≤ exp (μ * τ₁) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hμ)
  have h2 : cosh y ≤ exp R := (cosh_le_exp_abs y).trans (exp_le_exp.mpr hy)
  have h3 : exp (2 * R - r) ≤ 2 * cosh (2 * R - r) := by
    have := exp_abs_le_two_cosh (2 * R - r)
    rwa [abs_of_nonneg (by linarith)] at this
  have h4 : exp R = exp (2 * R - r) * exp (r - R) := by
    rw [← exp_add]; congr 1; ring
  have h5 : exp (μ * τ₁ + r) * exp (-R) = exp (μ * τ₁) * exp (r - R) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have hKD : 0 < K / cosh (2 * R - r) := div_pos hK hD
  calc K / cosh (2 * R - r) * exp (μ * t) * cosh y
      ≤ K / cosh (2 * R - r) * exp (μ * τ₁) * exp R :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hKD.le) h2 (cosh_pos y).le (by positivity)
    _ = K / cosh (2 * R - r) * exp (μ * τ₁) * (exp (2 * R - r) * exp (r - R)) := by rw [h4]
    _ ≤ K / cosh (2 * R - r) * exp (μ * τ₁) * (2 * cosh (2 * R - r) * exp (r - R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (exp_pos _).le) (by positivity)
    _ = 2 * K * (exp (μ * τ₁) * exp (r - R)) := by field_simp
    _ = 2 * K * exp (μ * τ₁ + r) * exp (-R) := by rw [mul_assoc (2 * K), h5]

/-- The same barrier is at least `e^R/2` at `X = ±3R`. -/
lemma barrier_large {R r μ t K : ℝ} (hK : 1 ≤ K) (hr : 0 ≤ r) (hrR : r ≤ 2 * R)
    (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    exp R / 2 ≤ K / cosh (2 * R - r) * exp (μ * t) * cosh (3 * R) := by
  have hR : 0 ≤ R := by linarith
  have hD := cosh_pos (2 * R - r)
  have h1 : 1 ≤ exp (μ * t) := one_le_exp (mul_nonneg hμ ht)
  have h2 : exp (3 * R) ≤ 2 * cosh (3 * R) := by
    have := exp_abs_le_two_cosh (3 * R); rwa [abs_of_nonneg (by linarith)] at this
  have h3 : cosh (2 * R - r) ≤ exp (2 * R) :=
    (cosh_le_exp_abs _).trans (exp_le_exp.mpr (by rw [abs_of_nonneg (by linarith)]; linarith))
  have h4 : exp (3 * R) = exp (2 * R) * exp R := by
    rw [← exp_add]; congr 1; ring
  have h5 : exp R / 2 ≤ cosh (3 * R) / cosh (2 * R - r) := by
    rw [le_div_iff₀ hD]
    have h9 : exp R / 2 * cosh (2 * R - r) ≤ exp R / 2 * exp (2 * R) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h10 : exp R / 2 * exp (2 * R) = exp (3 * R) / 2 := by rw [h4]; ring
    linarith
  have h6 : K / cosh (2 * R - r) * exp (μ * t) * cosh (3 * R) =
      (K * exp (μ * t)) * (cosh (3 * R) / cosh (2 * R - r)) := by ring
  rw [h6]
  have h7 : 1 ≤ K * exp (μ * t) := by nlinarith
  have h8 : 0 ≤ cosh (3 * R) / cosh (2 * R - r) := div_nonneg (cosh_pos _).le hD.le
  nlinarith

/-- Second derivative of a difference. -/
lemma deriv2_sub {f₁ f₂ : ℝ → ℝ} {x : ℝ} (h1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f₁ y)
    (h2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f₂ y) (h1' : DifferentiableAt ℝ (deriv f₁) x)
    (h2' : DifferentiableAt ℝ (deriv f₂) x) :
    DifferentiableAt ℝ (deriv (fun y => f₁ y - f₂ y)) x ∧
      deriv (deriv (fun y => f₁ y - f₂ y)) x = deriv (deriv f₁) x - deriv (deriv f₂) x := by
  have hev : deriv (fun y => f₁ y - f₂ y) =ᶠ[𝓝 x] fun y => deriv f₁ y - deriv f₂ y := by
    filter_upwards [h1, h2] with y hy1 hy2
    exact deriv_fun_sub hy1 hy2
  refine ⟨(h1'.fun_sub h2').congr_of_eventuallyEq hev, ?_⟩
  rw [hev.deriv_eq]
  exact deriv_fun_sub h1' h2'

/-- Space regularity of `u ∘ refl R - w`, with `u` a `C²` Neumann profile on `[-R, R]` and
`w` a `C²` function on the line. -/
lemma reflected_sub_space {R x : ℝ} {u w : ℝ → ℝ} (hR : 0 < R)
    (hu : ContDiffOn ℝ 2 u (Icc (-R) R))
    (hL : derivWithin u (Icc (-R) R) (-R) = 0) (hRR : derivWithin u (Icc (-R) R) R = 0)
    (hw : ContDiff ℝ 2 w) (hx : x ∈ Ioo (-(3 * R)) (3 * R)) :
    DifferentiableAt ℝ (fun y => u (refl R y) - w y) x ∧
      DifferentiableAt ℝ (deriv (fun y => u (refl R y) - w y)) x ∧
      deriv (deriv (fun y => u (refl R y) - w y)) x =
        derivWithin (derivWithin u (Icc (-R) R)) (Icc (-R) R) (refl R x) - deriv (deriv w) x := by
  obtain ⟨h1, h1', h1''⟩ := reflect_C2 hR hu hL hRR hx
  obtain ⟨hw1, hw2⟩ := differentiable_and_deriv_of_contDiff_two hw
  obtain ⟨hd, hdd⟩ := deriv2_sub h1 (Eventually.of_forall fun y => hw1 y) h1' (hw2 x)
  refine ⟨h1.self_of_nhds.fun_sub (hw1 x), hd, ?_⟩
  rw [hdd, h1'']

/-! ### Stability of the Neumann problems on large intervals -/

/-- **Stability estimate (the core of Proposition `ct20:intervals`).** Let `(F, T)` be a
classical solution on the line with data supported in `[-r, r]`, `0 ≤ F₀ ≤ K₁`,
`0 ≤ T₀ ≤ K₂`. Fix `τ₁` in its existence interval. There are `C` and `R₀ > r` such that,
for `R ≥ R₀`, every classical Neumann solution `(F^R, T^R)` on `[0, τ') × [-R, R]` with the
same data satisfies `|F^R - F|, |T^R - T| ≤ C e^{-R} < 1` on `[0, min(τ', τ₁)] × [-R, R]`.
Here `g ≥ 0` is any `C¹` rate, for instance `g(T) = e^{T^ρ}`. -/
theorem neumann_stability {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) {g : ℝ → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hgc : ContDiff ℝ 1 g)
    {F₀ T₀ : ℝ → ℝ} {r K₁ K₂ : ℝ} (hr : 0 ≤ r)
    (hF₀ : ∀ X, 0 ≤ F₀ X ∧ F₀ X ≤ K₁) (hT₀ : ∀ X, 0 ≤ T₀ X ∧ T₀ X ≤ K₂)
    (hF₀s : ∀ X, r < |X| → F₀ X = 0) (hT₀s : ∀ X, r < |X| → T₀ X = 0)
    {τinf : ℝ} {F T : ℝ → ℝ → ℝ} (hline : IsClassicalSolution ν g F₀ T₀ τinf F T)
    {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Ico 0 τinf) :
    ∃ C R₀ : ℝ, r < R₀ ∧ ∀ R ≥ R₀, C * exp (-R) < 1 ∧
      ∀ (τ' : ℝ) (FR TR : ℝ → ℝ → ℝ), IsNeumannSolution ν g F₀ T₀ R τ' FR TR →
        ∀ τ ∈ Ico 0 τ', τ ≤ τ₁ → ∀ X ∈ Icc (-R) R,
          |FR τ X - F τ X| ≤ C * exp (-R) ∧ |TR τ X - T τ X| ≤ C * exp (-R) := by
  have hgcont : Continuous g := hgc.continuous
  have hK₁ : 0 ≤ K₁ := le_trans (hF₀ 0).1 (hF₀ 0).2
  have hK₂ : 0 ≤ K₂ := le_trans (hT₀ 0).1 (hT₀ 0).2
  have hFnn := hline.fuel_nonneg hν0.le hg0 (fun X => (hF₀ X).1)
  have hFle := hline.fuel_le hν0.le hg0 (fun X => (hF₀ X).1) (fun X => (hF₀ X).2)
  have hTnn := hline.temp_nonneg hν0.le hg0 (fun X => (hF₀ X).1) (fun X => (hT₀ X).1)
  obtain ⟨M₀, hM₀⟩ := hline.bounded τ₁ hτ₁
  set M := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hTM : ∀ t ∈ Icc 0 τ₁, ∀ X, T t X ≤ M := fun t ht X =>
    le_trans (le_abs_self _) (le_trans (hM₀ t ht X).2 (le_max_left _ _))
  have hIco : ∀ t ∈ Icc 0 τ₁, t ∈ Ico 0 τinf := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hτ₁.2⟩
  -- bounds for `g` on `[-1, M + 1]`
  obtain ⟨G₁, hG₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hgcont.continuousOn (s := Icc (-1) (M + 1)))
  obtain ⟨Lg, hLg⟩ := (hgc.contDiffOn (s := Icc (-1) (M + 1))).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  set G := max G₁ 0 with hG
  have hG0 : 0 ≤ G := le_max_right _ _
  set Λ : ℝ := G + K₁ * Lg with hΛ
  have hΛ0 : 0 ≤ Λ := add_nonneg hG0 (mul_nonneg hK₁ Lg.2)
  set μ : ℝ := 2 + Λ with hμ
  have hμ0 : 0 < μ := by linarith
  set K : ℝ := K₁ + K₂ + 1 with hKdef
  have hK1 : 1 ≤ K := by linarith
  set C : ℝ := 2 * K * exp (μ * τ₁ + r) with hC
  have hC0 : 0 < C := by positivity
  have hM4 : 0 < 4 * (K₁ + M + 1) := by positivity
  refine ⟨C, max (r + 1) (max (log C + 1) (log (4 * (K₁ + M + 1)) + 1)),
    lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro R hR
  have hRr : r < R := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hR)
  have hR0 : 0 < R := lt_of_le_of_lt hr hRr
  have hRC : log C < R := lt_of_lt_of_le (by linarith)
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR)
  have hRM : log (4 * (K₁ + M + 1)) < R := lt_of_lt_of_le (by linarith)
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR)
  have hCR : C * exp (-R) < 1 := by
    have h := exp_lt_exp.mpr hRC
    rw [exp_log hC0] at h
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos R)]
    exact h
  have hexpR : 4 * (K₁ + M + 1) < exp R := by
    have h := exp_lt_exp.mpr hRM
    rwa [exp_log hM4] at h
  refine ⟨hCR, ?_⟩
  intro τ' FR TR hsol τ hτ hττ₁ X hX
  -- the barrier
  set D := cosh (2 * R - r) with hD
  have hDpos : 0 < D := cosh_pos _
  set A : ℝ := K / D with hA
  have hA0 : 0 < A := div_pos (by linarith) hDpos
  have hsmall : ∀ t ∈ Icc 0 τ, ∀ y, |y| ≤ R → A * exp (μ * t) * cosh y ≤ C * exp (-R) :=
    fun t ht y hy => barrier_small (by linarith) hRr.le hμ0.le (ht.2.trans hττ₁) hy
  have hlarge : ∀ t ∈ Icc 0 τ, exp R / 2 ≤ A * exp (μ * t) * cosh (3 * R) :=
    fun t ht => barrier_large hK1 hr (by linarith) hμ0.le ht.1
  -- the differences and the coupling term
  set φ : ℝ → ℝ → ℝ := fun t x => FR t (refl R x) - F t x with hφ
  set ψ : ℝ → ℝ → ℝ := fun t x => TR t (refl R x) - T t x with hψ
  set N : ℝ → ℝ → ℝ := fun t x =>
    FR t (refl R x) * g (TR t (refl R x)) - F t x * g (T t x) with hN
  have hτ' : ∀ t ∈ Ioc 0 τ, t ∈ Ioo 0 τ' := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hτ.2⟩
  have hτinf : ∀ t ∈ Ioc 0 τ, t ∈ Ioo 0 τinf :=
    fun t ht => ⟨ht.1, lt_of_le_of_lt (ht.2.trans hττ₁) hτ₁.2⟩
  have hτ₁' : ∀ t ∈ Ioc 0 τ, t ∈ Icc 0 τ₁ := fun t ht => ⟨ht.1.le, ht.2.trans hττ₁⟩
  have hrefl : ∀ x ∈ Icc (-(3 * R)) (3 * R), refl R x ∈ Icc (-R) R :=
    fun x hx => refl_mem hR0.le hx
  have hsub : ∀ y ∈ Icc (-R) R, y ∈ Icc (-(3 * R)) (3 * R) :=
    fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- continuity
  have hcont_refl : ∀ U : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry U) (Ico 0 τ' ×ˢ Icc (-R) R) →
      ContinuousOn (fun p : ℝ × ℝ => U p.1 (refl R p.2)) (Icc 0 τ ×ˢ Icc (-(3 * R)) (3 * R)) := by
    intro U hU
    refine hU.comp (continuous_fst.prodMk ((continuous_refl R).comp continuous_snd)).continuousOn ?_
    intro p hp
    exact ⟨⟨hp.1.1, lt_of_le_of_lt hp.1.2 hτ.2⟩, hrefl _ hp.2⟩
  have hcont_line : ∀ U : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry U) (Ico 0 τinf ×ˢ univ) →
      ContinuousOn (Function.uncurry U) (Icc 0 τ ×ˢ Icc (-(3 * R)) (3 * R)) := fun U hU =>
    hU.mono (prod_mono (fun t ht => ⟨ht.1, lt_of_le_of_lt (ht.2.trans hττ₁) hτ₁.2⟩)
      (subset_univ _))
  have hcφ : ContinuousOn (Function.uncurry φ) (Icc 0 τ ×ˢ Icc (-(3 * R)) (3 * R)) :=
    (hcont_refl FR hsol.cont_F).sub (hcont_line F hline.cont_F)
  have hcψ : ContinuousOn (Function.uncurry ψ) (Icc 0 τ ×ˢ Icc (-(3 * R)) (3 * R)) :=
    (hcont_refl TR hsol.cont_T).sub (hcont_line T hline.cont_T)
  -- time derivatives
  have hφt : ∀ t ∈ Ioc 0 τ, ∀ x ∈ Ioo (-(3 * R)) (3 * R),
      DifferentiableAt ℝ (fun s => φ s x) t := fun t ht x hx =>
    (hsol.diffTime_F t (hτ' t ht) _ (hrefl x (Ioo_subset_Icc_self hx))).fun_sub
      (hline.diffTime_F t (hτinf t ht) x)
  have hψt : ∀ t ∈ Ioc 0 τ, ∀ x ∈ Ioo (-(3 * R)) (3 * R),
      DifferentiableAt ℝ (fun s => ψ s x) t := fun t ht x hx =>
    (hsol.diffTime_T t (hτ' t ht) _ (hrefl x (Ioo_subset_Icc_self hx))).fun_sub
      (hline.diffTime_T t (hτinf t ht) x)
  -- space derivatives
  have hspφ := fun t (ht : t ∈ Ioc 0 τ) x (hx : x ∈ Ioo (-(3 * R)) (3 * R)) =>
    reflected_sub_space hR0 (hsol.contDiffSpace_F t (hτ' t ht)) (hsol.neumann_F t (hτ' t ht)).1
      (hsol.neumann_F t (hτ' t ht)).2 (hline.contDiffSpace_F t (hτinf t ht)) hx
  have hspψ := fun t (ht : t ∈ Ioc 0 τ) x (hx : x ∈ Ioo (-(3 * R)) (3 * R)) =>
    reflected_sub_space hR0 (hsol.contDiffSpace_T t (hτ' t ht)) (hsol.neumann_T t (hτ' t ht)).1
      (hsol.neumann_T t (hτ' t ht)).2 (hline.contDiffSpace_T t (hτinf t ht)) hx
  -- the equations
  have hφpde : ∀ t ∈ Ioc 0 τ, ∀ x ∈ Ioo (-(3 * R)) (3 * R),
      deriv (fun s => φ s x) t - ν * deriv (deriv (φ t)) x = -N t x := by
    intro t ht x hx
    have hy := hrefl x (Ioo_subset_Icc_self hx)
    have h1 : deriv (fun s => φ s x) t = dTime FR t (refl R x) - dTime F t x :=
      deriv_fun_sub (hsol.diffTime_F t (hτ' t ht) _ hy) (hline.diffTime_F t (hτinf t ht) x)
    rw [h1, (hspφ t ht x hx).2.2, hsol.pde_F_Icc hgcont t (hτ' t ht) _ hy,
      hline.pde_F t (hτinf t ht) x]
    simp only [hN, dSpace2]
    ring
  have hψpde : ∀ t ∈ Ioc 0 τ, ∀ x ∈ Ioo (-(3 * R)) (3 * R),
      deriv (fun s => ψ s x) t - 1 * deriv (deriv (ψ t)) x = N t x := by
    intro t ht x hx
    have hy := hrefl x (Ioo_subset_Icc_self hx)
    have h1 : deriv (fun s => ψ s x) t = dTime TR t (refl R x) - dTime T t x :=
      deriv_fun_sub (hsol.diffTime_T t (hτ' t ht) _ hy) (hline.diffTime_T t (hτinf t ht) x)
    rw [h1, (hspψ t ht x hx).2.2, hsol.pde_T_Icc hgcont t (hτ' t ht) _ hy,
      hline.pde_T t (hτinf t ht) x]
    simp only [hN, dSpace2]
    ring
  -- values at the reflected point are close to the line solution
  have hnear : ∀ t ∈ Ioc 0 τ, (∀ y ∈ Icc (-(3 * R)) (3 * R),
      |φ t y| ≤ A * exp (μ * t) * cosh y ∧ |ψ t y| ≤ A * exp (μ * t) * cosh y) →
      ∀ y ∈ Icc (-R) R, |FR t y - F t y| < 1 ∧ |TR t y - T t y| < 1 := by
    intro t ht hb y hy
    have hsm := hsmall t ⟨ht.1.le, ht.2⟩ y (abs_le.mpr hy)
    have h1 := hb y (hsub y hy)
    have e1 : φ t y = FR t y - F t y := by simp only [hφ, refl_of_mem hy]
    have e2 : ψ t y = TR t y - T t y := by simp only [hψ, refl_of_mem hy]
    rw [e1, e2] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  -- the coupling term
  have hNb : ∀ t ∈ Ioc 0 τ, (∀ y ∈ Icc (-(3 * R)) (3 * R),
      |φ t y| ≤ A * exp (μ * t) * cosh y ∧ |ψ t y| ≤ A * exp (μ * t) * cosh y) →
      ∀ x ∈ Ioo (-(3 * R)) (3 * R), |N t x| ≤ Λ * (A * exp (μ * t) * cosh x) := by
    intro t ht hb x hx
    have htI := hτ₁' t ht
    have hxI := Ioo_subset_Icc_self hx
    have hy₀ := hrefl x hxI
    have hψy₀ := (hnear t ht hb _ hy₀).2
    have hTy₀ := hTM t htI (refl R x)
    have hTy₀' := hTnn t (hIco t htI) (refl R x)
    have hbm : TR t (refl R x) ∈ Icc (-1) (M + 1) := by
      rw [abs_lt] at hψy₀; constructor <;> linarith
    have hTx : T t x ∈ Icc (-1) (M + 1) :=
      ⟨by linarith [hTnn t (hIco t htI) x], by linarith [hTM t htI x]⟩
    have hgb : |g (TR t (refl R x))| ≤ G :=
      le_trans (by simpa using hG₁ _ hbm) (le_max_left _ _)
    have hLip : |g (TR t (refl R x)) - g (T t x)| ≤ Lg * |TR t (refl R x) - T t x| := by
      have := hLg.dist_le_mul _ hbm _ hTx
      simpa [Real.dist_eq] using this
    have hFx0 := hFnn t (hIco t htI) x
    have hFx1 := hFle t (hIco t htI) x
    have hφx : |FR t (refl R x) - F t x| ≤ A * exp (μ * t) * cosh x := (hb x hxI).1
    have hψx : |TR t (refl R x) - T t x| ≤ A * exp (μ * t) * cosh x := (hb x hxI).2
    have hZ0 : 0 ≤ A * exp (μ * t) * cosh x := by have := cosh_pos x; positivity
    have e : N t x = g (TR t (refl R x)) * (FR t (refl R x) - F t x) +
        F t x * (g (TR t (refl R x)) - g (T t x)) := by
      simp only [hN]; ring
    have h1 : |g (TR t (refl R x)) * (FR t (refl R x) - F t x)| ≤
        G * (A * exp (μ * t) * cosh x) := by
      rw [abs_mul]; exact mul_le_mul hgb hφx (abs_nonneg _) hG0
    have h2 : |F t x * (g (TR t (refl R x)) - g (T t x))| ≤
        K₁ * (Lg * (A * exp (μ * t) * cosh x)) := by
      rw [abs_mul, abs_of_nonneg hFx0]
      exact mul_le_mul hFx1 (hLip.trans (mul_le_mul_of_nonneg_left hψx Lg.2))
        (abs_nonneg _) hK₁
    rw [e]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ G * (A * exp (μ * t) * cosh x) + K₁ * (Lg * (A * exp (μ * t) * cosh x)) :=
          add_le_add h1 h2
      _ = Λ * (A * exp (μ * t) * cosh x) := by simp only [hΛ]; ring
  -- strict bounds at `X = ±3R`
  have hbd : ∀ t ∈ Ioc 0 τ, (∀ y ∈ Icc (-(3 * R)) (3 * R),
      |φ t y| ≤ A * exp (μ * t) * cosh y ∧ |ψ t y| ≤ A * exp (μ * t) * cosh y) →
      ∀ x, (x = -(3 * R) ∨ x = 3 * R) → |φ t x| < A * exp (μ * t) * cosh x ∧
        |ψ t x| < A * exp (μ * t) * cosh x := by
    intro t ht hb x hx
    have htI := hτ₁' t ht
    have hxI : x ∈ Icc (-(3 * R)) (3 * R) := by
      rcases hx with rfl | rfl <;> constructor <;> linarith
    have hy₀ := hrefl x hxI
    obtain ⟨hφy₀, hψy₀⟩ := hnear t ht hb _ hy₀
    have hZx : exp R / 2 ≤ A * exp (μ * t) * cosh x := by
      have hc : cosh x = cosh (3 * R) := by
        rcases hx with rfl | rfl
        · rw [cosh_neg]
        · rfl
      rw [hc]; exact hlarge t ⟨ht.1.le, ht.2⟩
    have hFy₀ := hFle t (hIco t htI) (refl R x)
    have hFy₀' := hFnn t (hIco t htI) (refl R x)
    have hFx := hFle t (hIco t htI) x
    have hFx' := hFnn t (hIco t htI) x
    have hTy₀ := hTM t htI (refl R x)
    have hTy₀' := hTnn t (hIco t htI) (refl R x)
    have hTx := hTM t htI x
    have hTx' := hTnn t (hIco t htI) x
    show |FR t (refl R x) - F t x| < _ ∧ |TR t (refl R x) - T t x| < _
    rw [abs_lt] at hφy₀ hψy₀
    constructor
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  -- the initial strict bounds
  have h0 : ∀ x ∈ Icc (-(3 * R)) (3 * R), |φ 0 x| < A * cosh x ∧ |ψ 0 x| < A * cosh x := by
    intro x hx
    have hy₀ := hrefl x hx
    have hφ0 : φ 0 x = F₀ (refl R x) - F₀ x := by
      simp only [hφ]; rw [hsol.initial_F _ hy₀, hline.initial_F]
    have hψ0 : ψ 0 x = T₀ (refl R x) - T₀ x := by
      simp only [hψ]; rw [hsol.initial_T _ hy₀, hline.initial_T]
    rw [hφ0, hψ0]
    have hcx : 0 < cosh x := cosh_pos x
    by_cases hxs : |x| < 2 * R - r
    · have heq : ∀ U : ℝ → ℝ, (∀ X, r < |X| → U X = 0) → U (refl R x) = U x := by
        intro U hU
        rcases le_or_gt |x| R with h1 | h1
        · rw [refl_of_mem (abs_le.mp h1)]
        · rw [hU x (by linarith), hU (refl R x) ?_]
          rcases le_or_gt x 0 with h2 | h2
          · rw [abs_of_nonpos h2] at h1 hxs
            rw [refl_of_le hR0.le (by linarith)]
            exact lt_abs.mpr (Or.inr (by linarith))
          · rw [abs_of_pos h2] at h1 hxs
            rw [refl_of_ge hR0.le h1.le]
            exact lt_abs.mpr (Or.inl (by linarith))
      rw [heq F₀ hF₀s, heq T₀ hT₀s]
      simp only [sub_self, abs_zero]
      exact ⟨mul_pos hA0 hcx, mul_pos hA0 hcx⟩
    · push Not at hxs
      have hx0 : F₀ x = 0 := hF₀s x (by linarith)
      have hTx0 : T₀ x = 0 := hT₀s x (by linarith)
      have hcosh : D ≤ cosh x :=
        cosh_le_cosh.mpr (by rw [abs_of_nonneg (by linarith : 0 ≤ 2 * R - r)]; exact hxs)
      have hAc : K ≤ A * cosh x := by
        rw [hA, div_mul_eq_mul_div, le_div_iff₀ hDpos]
        exact mul_le_mul_of_nonneg_left hcosh (by linarith)
      rw [hx0, hTx0, sub_zero, sub_zero, abs_of_nonneg (hF₀ _).1, abs_of_nonneg (hT₀ _).1]
      constructor <;> linarith [(hF₀ (refl R x)).2, (hT₀ (refl R x)).2]
  -- the comparison
  have hcmp := coupled_comparison (L := 3 * R) (τ₂ := τ) (A := A) (μ := μ) (ν := ν) (Λ := Λ)
    (φ := φ) (ψ := ψ) (N := N) hν0.le hν1 hA0 (by linarith) hcφ hcψ hφt hψt
    (fun t ht x hx => (hspφ t ht x hx).1) (fun t ht x hx => (hspψ t ht x hx).1)
    (fun t ht x hx => (hspφ t ht x hx).2.1) (fun t ht x hx => (hspψ t ht x hx).2.1)
    hφpde hψpde hNb hbd h0
  have hres := hcmp τ ⟨hτ.1, le_rfl⟩ X (hsub X hX)
  have hφX : φ τ X = FR τ X - F τ X := by simp only [hφ, refl_of_mem hX]
  have hψX : ψ τ X = TR τ X - T τ X := by simp only [hψ, refl_of_mem hX]
  have hZX := hsmall τ ⟨hτ.1, le_rfl⟩ X (abs_le.mpr hX)
  rw [hφX, hψX] at hres
  exact ⟨by linarith [hres.1], by linarith [hres.2]⟩

/-! ### Proposition `ct20:intervals` -/

/-- **Proposition `ct20:intervals` (bounded intervals).**

Setting:
* `(F, T)` is a classical solution on the line, on `[0, τ∞)`.
* Its temperature is unbounded (it blows up at `τ∞`).
* Its data satisfy `0 ≤ F₀ ≤ K₁` and `0 ≤ T₀ ≤ K₂` and are supported in `[-r, r]`.
* For each `R > r`, `(F^R, T^R)` is a classical solution of the Neumann problem on `(-R, R)`
  with the same data. It exists on `[0, τ_R)`, where `τ_R ∈ (0, ∞]`.
* Each `(F^R, T^R)` satisfies the blowup alternative: if `τ_R < ∞`, then `T^R` is unbounded
  on `[0, τ_R) × [-R, R]`. This is the standard continuation property of maximal solutions;
  the paper uses it in the form "a solution that remains bounded can be continued".

Conclusion: `sup_{τ < τ_R} ‖T^R(τ)‖_∞ → ∞` as `R → ∞`. That is, for every `N`, if `R` is
large enough then `T^R(τ, X) ≥ N` at some point. -/
theorem neumann_intervals {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) {g : ℝ → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hgc : ContDiff ℝ 1 g)
    {F₀ T₀ : ℝ → ℝ} {r K₁ K₂ : ℝ} (hr : 0 ≤ r)
    (hF₀ : ∀ X, 0 ≤ F₀ X ∧ F₀ X ≤ K₁) (hT₀ : ∀ X, 0 ≤ T₀ X ∧ T₀ X ≤ K₂)
    (hF₀s : ∀ X, r < |X| → F₀ X = 0) (hT₀s : ∀ X, r < |X| → T₀ X = 0)
    {τinf : ℝ} {F T : ℝ → ℝ → ℝ} (hline : IsClassicalSolution ν g F₀ T₀ τinf F T)
    (hblow : ∀ N : ℝ, ∃ τ ∈ Ico 0 τinf, ∃ X, N ≤ T τ X)
    (τR : ℝ → EReal) (FR TR : ℝ → ℝ → ℝ → ℝ)
    (hsol : ∀ R > r, ∀ τ' : ℝ, 0 < τ' → (τ' : EReal) ≤ τR R →
      IsNeumannSolution ν g F₀ T₀ R τ' (FR R) (TR R))
    (halt : ∀ R > r, τR R ≠ ⊤ → ∀ M : ℝ,
      ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, M < TR R τ X) :
    ∀ N : ℝ, ∃ R₀, ∀ R ≥ R₀,
      ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, N ≤ TR R τ X := by
  intro N
  obtain ⟨τ₁, hτ₁, X₁, hX₁⟩ := hblow (N + 1)
  obtain ⟨C, R₀, hR₀r, hR₀⟩ :=
    neumann_stability hν0 hν1 hg0 hgc hr hF₀ hT₀ hF₀s hT₀s hline hτ₁
  obtain ⟨M₀, hM₀⟩ := hline.bounded τ₁ hτ₁
  refine ⟨max R₀ |X₁|, fun R hR => ?_⟩
  have hRR₀ : R₀ ≤ R := le_trans (le_max_left _ _) hR
  have hRr : r < R := lt_of_lt_of_le hR₀r hRR₀
  have hX₁R : X₁ ∈ Icc (-R) R := abs_le.mp (le_trans (le_max_right _ _) hR)
  obtain ⟨hCR, hstab⟩ := hR₀ R hRR₀
  -- once the Neumann solution lives past `τ₁`, it is large at `(τ₁, X₁)`
  have key : ∀ τ' : ℝ, τ₁ < τ' → (τ' : EReal) ≤ τR R →
      ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, N ≤ TR R τ X := by
    intro τ' hτ' hτ'R
    have hs := hsol R hRr τ' (lt_of_le_of_lt hτ₁.1 hτ') hτ'R
    have h := (hstab τ' (FR R) (TR R) hs τ₁ ⟨hτ₁.1, hτ'⟩ le_rfl X₁ hX₁R).2
    refine ⟨τ₁, hτ₁.1, lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hτ') hτ'R, X₁, hX₁R, ?_⟩
    rw [abs_le] at h
    linarith [h.1]
  by_cases htop : τR R = ⊤
  · exact key (τ₁ + 1) (by linarith) (by rw [htop]; exact le_top)
  · -- a finite existence time cannot end before `τ₁`, by the blowup alternative
    obtain ⟨τa, -, hτa, -⟩ := halt R hRr htop 0
    have hbot : τR R ≠ ⊥ := ne_bot_of_gt hτa
    set tR := (τR R).toReal with htR
    have htReq : (tR : EReal) = τR R := EReal.coe_toReal htop hbot
    by_cases hlt : τ₁ < tR
    · exact key tR hlt htReq.le
    · push Not at hlt
      exfalso
      obtain ⟨τ, hτ0, hτlt, X, hX, hbig⟩ := halt R hRr htop (max M₀ 0 + 1)
      rw [← htReq] at hτlt
      have hτlt' : τ < tR := EReal.coe_lt_coe_iff.mp hτlt
      have hs := hsol R hRr tR (lt_of_le_of_lt hτ0 hτlt') htReq.le
      have h := (hstab tR (FR R) (TR R) hs τ ⟨hτ0, hτlt'⟩ (by linarith) X hX).2
      have hT := (hM₀ τ ⟨hτ0, by linarith⟩ X).2
      rw [abs_le] at h hT
      linarith [le_max_left M₀ 0]

/-- `g(T) = e^{T^ρ}` is a nonnegative `C¹` rate. -/
lemma contDiff_expPow (ρ : ℕ) : ContDiff ℝ 1 (expPow ρ) := by
  unfold expPow
  exact Real.contDiff_exp.comp (contDiff_id.pow ρ)

/-- **Proposition `ct20:intervals` for the data of Theorem A.** Assuming Theorem A, take its
blowup data for admissible `ν` and `ρ`. These data are supported in some `[-r, r]`. For them,
every family of Neumann solutions on `(-R, R)` that satisfies the blowup alternative has
`sup_{τ < τ_R} ‖T^R(τ)‖_∞ → ∞` as `R → ∞`. -/
theorem intervals_of_theoremA (hA : TheoremA) : ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (ν : ℝ) (ρ : ℕ), 1 < ν⁻¹ → ν⁻¹ < min (3 / 2) (1 + εstar) → 1 / (1 - ν) < (ρ : ℝ) →
      ∃ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
        ∃ r : ℝ, 0 ≤ r ∧ (∀ X, r < |X| → F₀ X = 0 ∧ T₀ X = 0) ∧
        ∀ (τR : ℝ → EReal) (FR TR : ℝ → ℝ → ℝ → ℝ),
          (∀ R > r, ∀ τ' : ℝ, 0 < τ' → (τ' : EReal) ≤ τR R →
            IsNeumannSolution ν (expPow ρ) F₀ T₀ R τ' (FR R) (TR R)) →
          (∀ R > r, τR R ≠ ⊤ → ∀ M : ℝ,
            ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, M < TR R τ X) →
          ∀ N : ℝ, ∃ R₀, ∀ R ≥ R₀,
            ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, N ≤ TR R τ X := by
  obtain ⟨εstar, hε, hmain⟩ := hA
  refine ⟨εstar, hε, fun ν ρ hν hνε hρ => ?_⟩
  obtain ⟨F₀, T₀, hF₀, hT₀, τstar, F, T, hmax, -, hlim, -⟩ := hmain ν ρ hν hνε hρ
  have hν0 : 0 < ν := by
    by_contra h
    push Not at h
    have : ν⁻¹ ≤ 0 := inv_nonpos.mpr h
    linarith
  have hν1 : ν ≤ 1 := by
    by_contra h
    push Not at h
    have : ν⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
    linarith
  -- supports
  have hsupp : ∀ u : ℝ → ℝ, HasCompactSupport u → ∃ r, 0 ≤ r ∧ ∀ X, r < |X| → u X = 0 := by
    intro u hu
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hu.isCompact.isBounded
    refine ⟨max r 0, le_max_right _ _, fun X hX => image_eq_zero_of_notMem_tsupport ?_⟩
    intro hmem
    have := hr hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith [le_max_left r 0]
  obtain ⟨r₁, hr₁, hs₁⟩ := hsupp F₀ hF₀.compactSupport
  obtain ⟨r₂, hr₂, hs₂⟩ := hsupp T₀ hT₀.compactSupport
  -- bounds
  have hbdd : ∀ u : ℝ → ℝ, IsAdmissibleDatum u → ∃ K, ∀ X, 0 ≤ u X ∧ u X ≤ K := by
    intro u hu
    have hb := hu.smooth.continuous.bddAbove_range_of_hasCompactSupport hu.compactSupport
    exact ⟨⨆ x, u x, fun X => ⟨hu.nonneg X, le_ciSup hb X⟩⟩
  obtain ⟨K₁, hK₁⟩ := hbdd F₀ hF₀
  obtain ⟨K₂, hK₂⟩ := hbdd T₀ hT₀
  refine ⟨F₀, T₀, hF₀, hT₀, max r₁ r₂, le_max_of_le_left hr₁, fun X hX =>
    ⟨hs₁ X (lt_of_le_of_lt (le_max_left _ _) hX), hs₂ X (lt_of_le_of_lt (le_max_right _ _) hX)⟩,
    fun τR FR TR hsol halt => ?_⟩
  -- the temperature of the line solution is unbounded
  have hpos := hmax.1.pos_time
  have hblow : ∀ N : ℝ, ∃ τ ∈ Ico 0 τstar, ∃ X, N ≤ T τ X := by
    intro N
    obtain ⟨τ, hτ1, hτ2⟩ :=
      ((hlim.eventually (eventually_ge_atTop N)).and (Ioo_mem_nhdsLT hpos)).exists
    exact ⟨τ, ⟨hτ2.1.le, hτ2.2⟩, 0, hτ1⟩
  exact neumann_intervals hν0 hν1 (fun y => (expPow_pos ρ y).le) (contDiff_expPow ρ)
    (le_max_of_le_left hr₁) hK₁ hK₂
    (fun X hX => hs₁ X (lt_of_le_of_lt (le_max_left _ _) hX))
    (fun X hX => hs₂ X (lt_of_le_of_lt (le_max_right _ _) hX))
    hmax.1 hblow τR FR TR hsol halt

end ThermoBlowup
