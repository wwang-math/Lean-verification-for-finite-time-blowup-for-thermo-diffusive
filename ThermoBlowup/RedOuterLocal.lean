/-
Copyright (c) 2026. All rights reserved.

# Local outer facts for the low-annulus reduction (`lowv4:reduction`)

On the analysis cut `x_c ≤ x ≤ 1` (`x_c ≥ 1/2`) the even logarithmic derivatives
`V_ν = g_ν'/g_ν`, `V₁ = g₁'/g₁` (series solutions, `λ_ν = z - a - μ`, `λ₁ = z - a`) are bounded,
and the recessive one `U = g₋'/g₋` satisfies `|U + ax| ≤ M` (Lemma `lowv4:outer`, equations
`lowv4:Uexp` and `lowv4:Vexp`). From the Riccati equations `dV' = λ - axV - dV²` the cut
coefficient `ĉ(x) = (V_ν - V₁)/(V₁ - U)(x)` is Lipschitz with constant `100M²/ν`, so
`|ĉ(x_c) - c_out(z)| ≤ 100M²(1 - x_c)/ν` (equation `transv4:chatcompare`). Finally a
logarithmic-derivative bound gives `|g(x₁)/g(x₀) - 1| ≤ 2L(x₁ - x₀)` (Grönwall).
-/
import ThermoBlowup.LowOuterCoefficient
import Mathlib.Analysis.ODE.Gronwall

open Real Set Filter Topology Metric
open scoped ComplexConjugate

namespace ThermoBlowup

/-- **The ratio of a nonvanishing solution with a bounded logarithmic derivative**:
`|g(x)/g(x₀) - 1| ≤ e^{L(x - x₀)} - 1`. -/
theorem ratio_sub_one_le {g g1 : ℝ → ℂ} {x₀ x₁ L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ t ∈ Icc x₀ x₁, HasDerivAt g (g1 t) t) (hnz : ∀ t ∈ Icc x₀ x₁, g t ≠ 0)
    (hb : ∀ t ∈ Icc x₀ x₁, ‖g1 t / g t‖ ≤ L) {x : ℝ} (hx : x ∈ Icc x₀ x₁) :
    ‖g x / g x₀ - 1‖ ≤ Real.exp (L * (x - x₀)) - 1 := by
  have hx₀ : x₀ ∈ Icc x₀ x₁ := ⟨le_rfl, hx.1.trans hx.2⟩
  have hg0 := hnz x₀ hx₀
  set r : ℝ → ℂ := fun t => g t / g x₀ - 1 with hr
  have hrd : ∀ t ∈ Icc x₀ x₁, HasDerivAt r (g1 t / g x₀) t := by
    intro t ht
    have := ((hg t ht).div_const (g x₀)).sub_const 1
    exact this
  have hrc : ContinuousOn r (Icc x₀ x₁) := fun t ht => (hrd t ht).continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Ico x₀ x₁, ‖g1 t / g x₀‖ ≤ L * ‖r t‖ + L := by
    intro t ht
    have htI : t ∈ Icc x₀ x₁ := Ico_subset_Icc_self ht
    have e : g1 t / g x₀ = (g1 t / g t) * (r t + 1) := by
      rw [hr]; field_simp [hnz t htI]; ring
    rw [e, norm_mul]
    calc ‖g1 t / g t‖ * ‖r t + 1‖ ≤ L * (‖r t‖ + 1) :=
          mul_le_mul (hb t htI) ((norm_add_le _ _).trans (by rw [norm_one])) (norm_nonneg _) hL
      _ = L * ‖r t‖ + L := by ring
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hrc
    (fun t ht => (hrd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (δ := 0)
    (by simp [hr, div_self hg0]) hbound x hx
  rcases eq_or_lt_of_le hL with h0 | hpos
  · subst h0
    rw [gronwallBound_K0] at h
    simp only [zero_mul, add_zero] at h
    simp only [zero_mul, Real.exp_zero, sub_self]
    exact h
  · rw [gronwallBound_of_K_ne_0 hpos.ne'] at h
    simp only [zero_mul, zero_add, div_self hpos.ne', one_mul] at h
    exact h

/-- `e^s - 1 ≤ 2s` for `0 ≤ s ≤ 1`. -/
lemma exp_sub_one_le_two_mul {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Real.exp s - 1 ≤ 2 * s := by
  have := Real.abs_exp_sub_one_le (x := s) (by rw [abs_of_nonneg hs0]; exact hs1)
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp s]), abs_of_nonneg hs0] at this
  exact this

/-- **The ratio near one**: `|g(x)/g(x₀) - 1| ≤ 2L(x - x₀)` when `L(x₁ - x₀) ≤ 1`. -/
theorem ratio_near_one {g g1 : ℝ → ℂ} {x₀ x₁ L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ t ∈ Icc x₀ x₁, HasDerivAt g (g1 t) t) (hnz : ∀ t ∈ Icc x₀ x₁, g t ≠ 0)
    (hb : ∀ t ∈ Icc x₀ x₁, ‖g1 t / g t‖ ≤ L) (hsmall : L * (x₁ - x₀) ≤ 1) {x : ℝ}
    (hx : x ∈ Icc x₀ x₁) : ‖g x / g x₀ - 1‖ ≤ 2 * L * (x - x₀) := by
  have h := ratio_sub_one_le hL hg hnz hb hx
  have h1 : L * (x - x₀) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hL) hsmall
  have h2 := exp_sub_one_le_two_mul (mul_nonneg hL (by linarith [hx.1])) h1
  linarith

section Outer

variable {ν μ₀ : ℝ}

set_option maxHeartbeats 2000000 in
/-- **The local outer bounds** (Lemma `lowv4:outer` on `x ≥ 1/2`): for `b` in a compact set
avoiding `0` with `Re b > -1` and `0 ≤ μ ≤ μ₀`, for all large `a`: the even series solutions do
not vanish on `[1/2, ∞)`, their logarithmic derivatives are bounded by `M`, and there is a
recessive thermal solution `g₋ ≠ 0` with `recU1 = g₋'(1)/g₋(1)` and `|g₋'/g₋ + ax| ≤ M`. -/
theorem local_outer (hν : 0 < ν) (hμ₀ : 0 ≤ μ₀) {Kb : Set ℂ} (hK : IsCompact Kb)
    (hK0 : ∀ b ∈ Kb, b ≠ 0) (hKre : ∀ b ∈ Kb, -1 < b.re) :
    ∃ A₀ M : ℝ, 0 < A₀ ∧ 1 ≤ M ∧ ∀ a, A₀ ≤ a → ∀ b ∈ Kb, ∀ μ ∈ Icc 0 μ₀,
      (∀ x, 1 / 2 ≤ x → serSol ν a 0 (2 * a * b - a - μ) x ≠ 0 ∧
        serSol 1 a 0 (2 * a * b - a) x ≠ 0 ∧
        ‖serSol1 ν a 0 (2 * a * b - a - μ) x / serSol ν a 0 (2 * a * b - a - μ) x‖ ≤ M ∧
        ‖serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x‖ ≤ M) ∧
      ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (2 * a * b - a) * gm x) ∧
        (∀ x, gm x ≠ 0) ∧ recU1 a (2 * a * b - a) = gm1 1 / gm 1 ∧
        (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M) := by
  -- the enlarged compact set for the shifted parameter
  have hpos : ∀ b ∈ Kb, 0 < min ‖b‖ (b.re + 1) := fun b hb =>
    lt_min (norm_pos_iff.mpr (hK0 b hb)) (by linarith [hKre b hb])
  obtain ⟨ρ₀, hρ₀, hρ₀b⟩ := hK.exists_forall_le'
    ((continuous_norm.min (Complex.continuous_re.add continuous_const)).continuousOn) hpos
  set ρ' := ρ₀ with hρ'
  have hρ'pos : 0 < ρ' := hρ₀
  set ρ := ρ' / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  set K' := cthickening ρ Kb with hK'def
  have hK'c : IsCompact K' := hK.cthickening
  have hK'mem : ∀ b' ∈ K', ∃ b ∈ Kb, dist b' b ≤ ρ := by
    intro b' hb'
    rw [hK'def, cthickening_eq_biUnion_closedBall Kb hρ.le, hK.isClosed.closure_eq] at hb'
    simp only [mem_iUnion, mem_closedBall] at hb'
    obtain ⟨b, hb, hd⟩ := hb'
    exact ⟨b, hb, hd⟩
  have hmin : ∀ b ∈ Kb, ρ' ≤ min ‖b‖ (b.re + 1) := fun b hb => hρ₀b b hb
  have hK'0 : ∀ b' ∈ K', b' ≠ 0 := by
    intro b' hb' h0
    obtain ⟨b, hb, hd⟩ := hK'mem b' hb'
    have h2 : ‖b‖ ≤ ρ := by rw [h0, dist_comm, dist_zero_right] at hd; exact hd
    have h3 : ρ' ≤ ‖b‖ := (hmin b hb).trans (min_le_left _ _)
    linarith
  have hK're : ∀ b' ∈ K', -1 < b'.re := by
    intro b' hb'
    obtain ⟨b, hb, hd⟩ := hK'mem b' hb'
    have h1 : ρ' ≤ b.re + 1 := (hmin b hb).trans (min_le_right _ _)
    have h2 : |b'.re - b.re| ≤ ρ := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact hd)
    have := (abs_le.mp h2).1
    linarith
  have hKK' : Kb ⊆ K' := self_subset_cthickening Kb
  obtain ⟨B₀, hB₀⟩ := hK'c.exists_bound_of_continuousOn (f := fun b : ℂ => b) continuousOn_id
  set B := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ b ∈ K', ‖b‖ ≤ B := fun b hb => (hB₀ b hb).trans (le_max_left _ _)
  obtain ⟨Aν, Cν₀, hAν, hVν⟩ := lowv4_Vexp hν hK'c hK'0 hK're
  obtain ⟨A1, C1₀, hA1, hV1⟩ := lowv4_Vexp one_pos hK'c hK'0 hK're
  set Cν := max Cν₀ 0 with hCνdef
  set C1 := max C1₀ 0 with hC1def
  have hCν : 0 ≤ Cν := le_max_right _ _
  have hC1 : 0 ≤ C1 := le_max_right _ _
  set CU := 528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1) with hCU
  have hCU0 : 0 ≤ CU := by positivity
  set M := 1 + 2 * (2 * B + 1) + 16 * (ν + 1) * (1 + B) * (1 + 2 * B) + 32 * (Cν + C1) +
    4 * B + 8 * CU with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 16 * (ν + 1) * (1 + B) * (1 + 2 * B) := by positivity
    rw [hM]; nlinarith
  set A₀ := max (max (max Aν A1) (max 800 (128 * (2 * B + 1)))) (μ₀ / (2 * ρ) + 1) with hA₀
  have k1 : max (max Aν A1) (max 800 (128 * (2 * B + 1))) ≤ A₀ := le_max_left _ _
  have k2 : μ₀ / (2 * ρ) + 1 ≤ A₀ := le_max_right _ _
  have hA800 : (800 : ℝ) ≤ A₀ :=
    (le_max_left (800 : ℝ) (128 * (2 * B + 1))).trans ((le_max_right _ _).trans k1)
  refine ⟨A₀, M, lt_of_lt_of_le (by norm_num) hA800, hM1, ?_⟩
  intro a ha b hb μ hμ
  have haν : Aν ≤ a := (le_max_left Aν A1).trans ((le_max_left _ _).trans (k1.trans ha))
  have ha1 : A1 ≤ a := (le_max_right Aν A1).trans ((le_max_left _ _).trans (k1.trans ha))
  have ha800 : (800 : ℝ) ≤ a := hA800.trans ha
  have haB : 128 * (2 * B + 1) ≤ a :=
    (le_max_right (800 : ℝ) (128 * (2 * B + 1))).trans ((le_max_right _ _).trans (k1.trans ha))
  have haρ : μ₀ / (2 * ρ) + 1 ≤ a := k2.trans ha
  have ha0 : 0 < a := by linarith
  have ha1' : 1 ≤ a := by linarith
  have hbK' := hKK' hb
  have hbB := hB b hbK'
  -- the shifted parameter
  set bμ : ℂ := b - μ / (2 * a) with hbμ
  have hbμK' : bμ ∈ K' := by
    apply mem_cthickening_of_dist_le bμ b ρ Kb hb
    rw [hbμ, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have : ‖(μ : ℂ) / (2 * a)‖ = μ / (2 * a) := by
      rw [show ((μ : ℂ) / (2 * a)) = ((μ / (2 * a) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := hμ.1; positivity)]
    rw [this, div_le_iff₀ (by positivity)]
    have h1 : μ₀ ≤ 2 * ρ * a := by
      have := haρ
      rw [div_add_one (by positivity), div_le_iff₀ (by positivity)] at this
      nlinarith
    nlinarith [hμ.2]
  have hbμB := hB bμ hbμK'
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hshift : 2 * (a : ℂ) * bμ - a = 2 * a * b - a - μ := by
    rw [hbμ]; field_simp; ring
  -- a general bound from the expansion
  have hVgen : ∀ (d : ℝ) (bb : ℂ) (C₀ : ℝ) (V : ℂ) (x : ℝ), 0 < d → ‖bb‖ ≤ B → 1 / 2 ≤ x →
      ‖V - ((2 * bb - 1) / x - 2 * d * (1 - bb) * (1 - 2 * bb) / (a * x ^ 3))‖ ≤
        C₀ / (a ^ 2 * x ^ 5) →
      ‖V‖ ≤ 2 * (2 * B + 1) + 16 * d * (1 + B) * (1 + 2 * B) + 32 * max C₀ 0 := by
    intro d bb C₀ V x hd hbb hx hV
    have hx0 : 0 < x := by linarith
    have h1 : ‖(2 * bb - 1) / (x : ℂ)‖ ≤ 2 * (2 * B + 1) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, div_le_iff₀ hx0]
      have : ‖2 * bb - 1‖ ≤ 2 * B + 1 := by
        calc ‖2 * bb - 1‖ ≤ ‖2 * bb‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 * B + 1 := by rw [norm_mul]; norm_num; linarith
      nlinarith
    have h2 : ‖2 * (d : ℂ) * (1 - bb) * (1 - 2 * bb) / (a * x ^ 3)‖ ≤
        16 * d * (1 + B) * (1 + 2 * B) := by
      have hx3 : 1 / 8 ≤ x ^ 3 := by nlinarith [sq_nonneg x]
      have hden : 1 / 8 ≤ a * x ^ 3 := by nlinarith
      have hn : ‖(a : ℂ) * (x : ℂ) ^ 3‖ = a * x ^ 3 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos ha0, abs_of_pos hx0]
      rw [norm_div, hn, div_le_iff₀ (by linarith)]
      have n0 : ‖(2 : ℂ) * (d : ℂ)‖ = 2 * d := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]; norm_num
      have n1 : ‖1 - bb‖ ≤ 1 + B := by
        have := norm_sub_le (1 : ℂ) bb
        rw [norm_one] at this; linarith
      have n2 : ‖1 - 2 * bb‖ ≤ 1 + 2 * B := by
        have := norm_sub_le (1 : ℂ) (2 * bb)
        have h2bb : ‖(2 : ℂ) * bb‖ = 2 * ‖bb‖ := by rw [norm_mul]; norm_num
        rw [norm_one, h2bb] at this; linarith
      have e1 : ‖2 * (d : ℂ) * (1 - bb) * (1 - 2 * bb)‖ ≤ 2 * d * (1 + B) * (1 + 2 * B) := by
        rw [norm_mul, norm_mul, n0]
        have k1 : 2 * d * ‖1 - bb‖ ≤ 2 * d * (1 + B) :=
          mul_le_mul_of_nonneg_left n1 (by positivity)
        exact mul_le_mul k1 n2 (norm_nonneg _) (by positivity)
      have hpos' : 0 ≤ 2 * d * (1 + B) * (1 + 2 * B) := by positivity
      calc ‖2 * (d : ℂ) * (1 - bb) * (1 - 2 * bb)‖ ≤ 2 * d * (1 + B) * (1 + 2 * B) := e1
        _ = 2 * d * (1 + B) * (1 + 2 * B) * 1 := by ring
        _ ≤ 2 * d * (1 + B) * (1 + 2 * B) * (8 * (a * x ^ 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) hpos'
        _ = 16 * d * (1 + B) * (1 + 2 * B) * (a * x ^ 3) := by ring
    have h3 : C₀ / (a ^ 2 * x ^ 5) ≤ 32 * max C₀ 0 := by
      have hx5 : 1 / 32 ≤ x ^ 5 := by
        have : (1 / 2 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
        norm_num at this ⊢; linarith
      have hden : 1 / 32 ≤ a ^ 2 * x ^ 5 := by nlinarith
      calc C₀ / (a ^ 2 * x ^ 5) ≤ max C₀ 0 / (a ^ 2 * x ^ 5) :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)
        _ ≤ max C₀ 0 / (1 / 32) := div_le_div_of_nonneg_left (le_max_right _ _) (by norm_num) hden
        _ = 32 * max C₀ 0 := by ring
    set T : ℂ := (2 * bb - 1) / x - 2 * d * (1 - bb) * (1 - 2 * bb) / (a * x ^ 3) with hT
    have hTn : ‖T‖ ≤ 2 * (2 * B + 1) + 16 * d * (1 + B) * (1 + 2 * B) :=
      (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hVT : ‖V‖ ≤ ‖V - T‖ + ‖T‖ := by
      have := norm_add_le (V - T) T
      rwa [sub_add_cancel] at this
    have := hV.trans h3
    linarith
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨hνne, hνexp⟩ := hVν a haν bμ hbμK' x hx
    obtain ⟨h1ne, h1exp⟩ := hV1 a ha1 b hbK' x hx
    rw [hshift] at hνne hνexp
    refine ⟨hνne, h1ne, ?_, ?_⟩
    · have := hVgen ν bμ Cν₀ _ x hν hbμB hx hνexp
      have e : 16 * ν * (1 + B) * (1 + 2 * B) ≤ 16 * (ν + 1) * (1 + B) * (1 + 2 * B) := by
        have : 0 ≤ (1 + B) * (1 + 2 * B) := by positivity
        nlinarith
      have e2 : 32 * max Cν₀ 0 ≤ 32 * (Cν + C1) := by rw [← hCνdef]; linarith
      have : 0 ≤ 4 * B + 8 * CU := by positivity
      rw [hM]; linarith
    · have := hVgen 1 b C1₀ _ x one_pos hbB hx (by simpa using h1exp)
      have e : 16 * 1 * (1 + B) * (1 + 2 * B) ≤ 16 * (ν + 1) * (1 + B) * (1 + 2 * B) := by
        have : 0 ≤ (1 + B) * (1 + 2 * B) := by positivity
        nlinarith
      have e2 : 32 * max C1₀ 0 ≤ 32 * (Cν + C1) := by rw [← hC1def]; linarith
      have : 0 ≤ 4 * B + 8 * CU := by positivity
      rw [hM]; linarith
  · obtain ⟨⟨gm, gm1, gm2, hm, hm1, hode, hnz, hlim, hbd⟩, hexp⟩ := lowv4_Uexp hbB ha800 haB
    have hexp' := hexp gm gm1 gm2 hm hm1 hode (fun x _ => hnz x) hbd hlim
    refine ⟨gm, gm1, gm2, hm, hm1, hode, hnz, ?_, ?_⟩
    · rw [recU1_eq_recUlow]
      have hlam : 32 * 1 * ‖2 * (a : ℂ) * b - a‖ ≤ (a * 1) ^ 2 := by
        have h1 : ‖2 * (a : ℂ) * b - a‖ ≤ a * (2 * B + 1) := by
          calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
            _ = 2 * a * ‖b‖ + a := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
                norm_num
            _ ≤ a * (2 * B + 1) := by nlinarith
        have h2 : 32 * (2 * B + 1) ≤ a := by linarith
        nlinarith
      exact recUlow_eq (d := 1) (X₁ := 1) ha0 one_pos one_pos (by linarith) hlam hm hm1
        (fun x hx => by have := hode x (by linarith); push_cast at this ⊢; linear_combination this)
        (fun x _ => hnz x) (fun x hx => hbd x (by linarith))
    · intro x hx
      have hx0 : 0 < x := by linarith
      have h := hexp' x hx
      have h2b : ‖2 * b / (x : ℂ)‖ ≤ 4 * B := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0,
          div_le_iff₀ hx0]
        norm_num; nlinarith
      have hx3 : (1 / 2 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
      have hden : 1 / 8 ≤ a * x ^ 3 := by nlinarith
      have hC : (528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1)) / (a * x ^ 3) ≤ 8 * CU := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      calc ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ =
            ‖(gm1 x / gm x + ((a * x : ℝ) : ℂ) + 2 * b / x) - 2 * b / x‖ := by ring_nf
        _ ≤ ‖gm1 x / gm x + ((a * x : ℝ) : ℂ) + 2 * b / x‖ + ‖2 * b / (x : ℂ)‖ := norm_sub_le _ _
        _ ≤ 8 * CU + 4 * B := add_le_add (h.trans hC) h2b
        _ ≤ M := by
            have : 0 ≤ 2 * (2 * B + 1) + 16 * (ν + 1) * (1 + B) * (1 + 2 * B) + 32 * (Cν + C1) := by
              positivity
            rw [hM]; linarith

end Outer

section Chat

variable {a ν μ M : ℝ} {b : ℂ}

/-- The even logarithmic derivative `V = g'/g` of the series solution. -/
noncomputable def evenV (d a : ℝ) (lam : ℂ) (x : ℝ) : ℂ := serSol1 d a 0 lam x / serSol d a 0 lam x

/-- **The Riccati equation** `dV' = λ - axV - dV²`. -/
lemma hasDerivAt_evenV {d : ℝ} (hd : 0 < d) (lam : ℂ) {x : ℝ} (hx : serSol d a 0 lam x ≠ 0) :
    HasDerivAt (evenV d a lam)
      ((lam - ((a * x : ℝ) : ℂ) * evenV d a lam x) / d - evenV d a lam x ^ 2) x := by
  have h1 := serSol_hasDerivAt hd a (by norm_num : (0 : ℕ) ≤ 1) lam x
  have h2 := serSol1_hasDerivAt hd a (by norm_num : (0 : ℕ) ≤ 1) lam x
  have hode := serSol_ode hd a (by norm_num : (0 : ℕ) ≤ 1) lam x
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine (h2.div h1 hx).congr_deriv ?_
  unfold evenV
  have e : serSol2 d a 0 lam x = (lam * serSol d a 0 lam x -
      ((a * x : ℝ) : ℂ) * serSol1 d a 0 lam x) / d := by
    field_simp; linear_combination hode
  rw [e]
  field_simp

/-- **The recessive Riccati equation** `U' = λ - axU - U²`. -/
lemma hasDerivAt_recU {gm gm1 gm2 : ℝ → ℂ} {lam : ℂ} {x : ℝ} (hm : HasDerivAt gm (gm1 x) x)
    (hm1 : HasDerivAt gm1 (gm2 x) x) (hode : gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = lam * gm x)
    (hnz : gm x ≠ 0) :
    HasDerivAt (fun t => gm1 t / gm t)
      (lam - ((a * x : ℝ) : ℂ) * (gm1 x / gm x) - (gm1 x / gm x) ^ 2) x := by
  refine (hm1.div hm hnz).congr_deriv ?_
  have e : gm2 x = lam * gm x - ((a * x : ℝ) : ℂ) * gm1 x := by linear_combination hode
  rw [e]
  field_simp

/-- **The cut coefficient** `ĉ(x) = (V_ν - V₁)/(V₁ - U)`. -/
noncomputable def chatC (a ν μ : ℝ) (z : ℂ) (gm gm1 : ℝ → ℂ) (x : ℝ) : ℂ :=
  (evenV ν a (z - a - μ) x - evenV 1 a (z - a) x) / (evenV 1 a (z - a) x - gm1 x / gm x)

/-- `c_out(z) = ĉ(1)` when `recU1 = g₋'(1)/g₋(1)`. -/
lemma cOut_eq_chatC {z : ℂ} {gm gm1 : ℝ → ℂ} (h : recU1 a (z - a) = gm1 1 / gm 1) :
    cOut a ν μ z = chatC a ν μ z gm gm1 1 := by
  unfold cOut chatC evenV; rw [h]

set_option maxHeartbeats 2000000 in
/-- **The Lipschitz bound of the cut coefficient** (equation `transv4:chatcompare`):
`|ĉ(x) - ĉ(1)| ≤ 100M²(1 - x)/ν` on `[1/2, 1]` when `|V_ν|, |V₁|, |U + ax| ≤ M`,
`|z| ≤ 3a`, `0 ≤ μ ≤ 1 ≤ a`, `8M ≤ a`. -/
theorem chatC_lipschitz {z : ℂ} {gm gm1 gm2 : ℝ → ℂ} (hν : 0 < ν) (hν1 : ν ≤ 1) (ha : 1 ≤ a)
    (hM : 1 ≤ M) (haM : 8 * M ≤ a) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hz : ‖z‖ ≤ M * a)
    (hV : ∀ x ∈ Icc (1 / 2 : ℝ) 1, serSol ν a 0 (z - a - μ) x ≠ 0 ∧ serSol 1 a 0 (z - a) x ≠ 0 ∧
      ‖evenV ν a (z - a - μ) x‖ ≤ M ∧ ‖evenV 1 a (z - a) x‖ ≤ M)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hnz : ∀ x, gm x ≠ 0) (hU : ∀ x ∈ Icc (1 / 2 : ℝ) 1, ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
    ‖chatC a ν μ z gm gm1 x - chatC a ν μ z gm gm1 1‖ ≤ 100 * M ^ 2 / ν * (1 - x) := by
  have ha0 : 0 < a := by linarith
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  have hnμ : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
  have hl1b : ‖z - a‖ ≤ (M + 1) * a := by
    have := norm_sub_le z (a : ℂ)
    rw [hna] at this; linarith
  have hlνb : ‖z - a - μ‖ ≤ (M + 2) * a := by
    have := norm_sub_le (z - a) (μ : ℂ)
    rw [hnμ] at this; linarith
  set lν : ℂ := z - a - μ with hlν
  set l1 : ℂ := z - a with hl1
  -- the derivative of `ĉ` and its bound on `[1/2, 1]`
  set Vν := evenV ν a lν with hVνd
  set V1 := evenV 1 a l1 with hV1d
  set U : ℝ → ℂ := fun t => gm1 t / gm t with hUd
  have hden : ∀ t ∈ Icc (1 / 2 : ℝ) 1, a / 4 ≤ ‖V1 t - U t‖ := by
    intro t ht
    obtain ⟨-, -, -, h1⟩ := hV t ht
    have h2 := hU t ht
    have e : ((a * t : ℝ) : ℂ) = ((V1 t - U t) + (U t + ((a * t : ℝ) : ℂ))) - V1 t := by ring
    have hat : ‖((a * t : ℝ) : ℂ)‖ = a * t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith [ht.1])]
    have k1 := norm_sub_le ((V1 t - U t) + (U t + ((a * t : ℝ) : ℂ))) (V1 t)
    have k2 := norm_add_le (V1 t - U t) (U t + ((a * t : ℝ) : ℂ))
    rw [← e, hat] at k1
    nlinarith [ht.1]
  set c' : ℝ → ℂ := fun t =>
    (((lν - ((a * t : ℝ) : ℂ) * Vν t) / ν - Vν t ^ 2 -
        ((l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2)) * (V1 t - U t) -
      (Vν t - V1 t) * (((l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2) -
        (l1 - ((a * t : ℝ) : ℂ) * U t - U t ^ 2))) / (V1 t - U t) ^ 2 with hc'
  have hderiv : ∀ t ∈ Icc (1 / 2 : ℝ) 1, HasDerivAt (chatC a ν μ z gm gm1) (c' t) t := by
    intro t ht
    obtain ⟨hn1, hn2, -, -⟩ := hV t ht
    have dν := hasDerivAt_evenV hν lν hn1
    have d1 := hasDerivAt_evenV one_pos l1 hn2
    have dU := hasDerivAt_recU (hm t) (hm1 t) (hode t ht.1) (hnz t)
    have hne : V1 t - U t ≠ 0 := by
      intro h0; have := hden t ht; rw [h0, norm_zero] at this; linarith
    have := (dν.sub d1).div (d1.sub dU) hne
    refine this.congr_deriv ?_
    rfl
  have hbound : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ‖c' t‖ ≤ 100 * M ^ 2 / ν := by
    intro t ht
    obtain ⟨-, -, hνM, h1M⟩ := hV t ht
    have hUM := hU t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hat : ‖((a * t : ℝ) : ℂ)‖ ≤ a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; nlinarith [ht.2]
    have hUb : ‖U t‖ ≤ M + a := by
      have e : U t = (U t + ((a * t : ℝ) : ℂ)) - ((a * t : ℝ) : ℂ) := by ring
      rw [e]; exact (norm_sub_le _ _).trans (add_le_add hUM hat)
    have hD := hden t ht
    have hDpos : 0 < ‖V1 t - U t‖ := by linarith
    -- the three derivative bounds
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have hMM : M ≤ M ^ 2 := by nlinarith
    have q1 := mul_le_mul_of_nonneg_left hM2 ha0.le
    have q2 := mul_le_mul_of_nonneg_left hMM ha0.le
    have q3 := mul_le_mul_of_nonneg_left hν1 (sq_nonneg M)
    have q4 := mul_le_mul_of_nonneg_left ha (sq_nonneg M)
    have hatV : ‖((a * t : ℝ) : ℂ) * Vν t‖ ≤ a * M := by
      rw [norm_mul]; exact mul_le_mul hat hνM (norm_nonneg _) ha0.le
    have hatV1 : ‖((a * t : ℝ) : ℂ) * V1 t‖ ≤ a * M := by
      rw [norm_mul]; exact mul_le_mul hat h1M (norm_nonneg _) ha0.le
    have dVν : ‖(lν - ((a * t : ℝ) : ℂ) * Vν t) / ν - Vν t ^ 2‖ ≤ 7 * a * M ^ 2 / ν := by
      have hνC : ‖(ν : ℂ)‖ = ν := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
      have k1 := norm_sub_le ((lν - ((a * t : ℝ) : ℂ) * Vν t) / ν) (Vν t ^ 2)
      have k2 := norm_sub_le lν (((a * t : ℝ) : ℂ) * Vν t)
      have k3 : ‖Vν t ^ 2‖ ≤ M ^ 2 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hνM 2
      rw [norm_div, hνC] at k1
      have k4 : ‖lν - ((a * t : ℝ) : ℂ) * Vν t‖ / ν ≤ ((M + 2) * a + a * M) / ν :=
        div_le_div_of_nonneg_right (by linarith) hν.le
      have k5 : ((M + 2) * a + a * M) / ν + M ^ 2 ≤ 7 * a * M ^ 2 / ν := by
        rw [div_add' _ _ _ hν.ne', div_le_div_iff_of_pos_right hν]
        nlinarith
      linarith
    have dV1 : ‖(l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2‖ ≤ 6 * a * M ^ 2 := by
      rw [Complex.ofReal_one, div_one]
      have k1 := norm_sub_le (l1 - ((a * t : ℝ) : ℂ) * V1 t) (V1 t ^ 2)
      have k2 := norm_sub_le l1 (((a * t : ℝ) : ℂ) * V1 t)
      have k3 : ‖V1 t ^ 2‖ ≤ M ^ 2 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1M 2
      nlinarith
    have dU : ‖l1 - ((a * t : ℝ) : ℂ) * U t - U t ^ 2‖ ≤ 6 * a * M ^ 2 := by
      have e : l1 - ((a * t : ℝ) : ℂ) * U t - U t ^ 2 = l1 - U t * (U t + ((a * t : ℝ) : ℂ)) := by
        ring
      rw [e]
      have k1 := norm_sub_le l1 (U t * (U t + ((a * t : ℝ) : ℂ)))
      have k2 : ‖U t * (U t + ((a * t : ℝ) : ℂ))‖ ≤ (M + a) * M := by
        rw [norm_mul]; exact mul_le_mul hUb hUM (norm_nonneg _) (by linarith)
      nlinarith
    have hdiff : ‖Vν t - V1 t‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith)
    -- assemble
    have hc'e : c' t = ((lν - ((a * t : ℝ) : ℂ) * Vν t) / ν - Vν t ^ 2 -
        ((l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2)) / (V1 t - U t) -
      (Vν t - V1 t) * (((l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2) -
        (l1 - ((a * t : ℝ) : ℂ) * U t - U t ^ 2)) / (V1 t - U t) ^ 2 := by
      have hne : V1 t - U t ≠ 0 := fun h0 => by rw [h0, norm_zero] at hDpos; exact lt_irrefl _ hDpos
      rw [hc']; field_simp
    rw [hc'e]
    have T1 : ‖((lν - ((a * t : ℝ) : ℂ) * Vν t) / ν - Vν t ^ 2 -
        ((l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2)) / (V1 t - U t)‖ ≤
        (7 * a * M ^ 2 / ν + 6 * a * M ^ 2) / (a / 4) := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (add_le_add dVν dV1))
        (by positivity) hD
    have T2 : ‖(Vν t - V1 t) * (((l1 - ((a * t : ℝ) : ℂ) * V1 t) / ((1 : ℝ) : ℂ) - V1 t ^ 2) -
        (l1 - ((a * t : ℝ) : ℂ) * U t - U t ^ 2)) / (V1 t - U t) ^ 2‖ ≤
        2 * M * (12 * a * M ^ 2) / (a / 4) ^ 2 := by
      rw [norm_div, norm_mul, norm_pow]
      exact div_le_div₀ (by positivity) (mul_le_mul hdiff ((norm_sub_le _ _).trans
        (by linarith)) (norm_nonneg _) (by positivity)) (by positivity)
        (pow_le_pow_left₀ (by positivity) hD 2)
    have e1 : (7 * a * M ^ 2 / ν + 6 * a * M ^ 2) / (a / 4) = 28 * M ^ 2 / ν + 24 * M ^ 2 := by
      field_simp; ring
    have e2 : 2 * M * (12 * a * M ^ 2) / (a / 4) ^ 2 = 384 * M ^ 3 / a := by
      field_simp; ring
    have h3 : 384 * M ^ 3 / a ≤ 48 * M ^ 2 := by
      rw [div_le_iff₀ ha0]; nlinarith [sq_nonneg M]
    have h4 : 24 * M ^ 2 + 48 * M ^ 2 ≤ 72 * M ^ 2 / ν := by
      rw [le_div_iff₀ hν]; nlinarith [sq_nonneg M]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ (28 * M ^ 2 / ν + 24 * M ^ 2) + 384 * M ^ 3 / a := by rw [← e1, ← e2]; exact add_le_add T1 T2
      _ ≤ 100 * M ^ 2 / ν := by
          have : 28 * M ^ 2 / ν + 72 * M ^ 2 / ν = 100 * M ^ 2 / ν := by ring
          linarith
  -- mean value inequality on `[x, 1]`
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := chatC a ν μ z gm gm1) (a := x)
    (b := 1) (C := 100 * M ^ 2 / ν)
    (fun t ht => (hderiv t ⟨hx.1.trans ht.1, ht.2⟩).hasDerivWithinAt)
    (fun t ht => hbound t ⟨hx.1.trans ht.1, ht.2.le⟩) 1 ⟨hx.2, le_rfl⟩
  rw [norm_sub_rev]
  exact hmv

end Chat

end ThermoBlowup
