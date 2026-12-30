/-
Copyright (c) 2026. All rights reserved.

# Corollary `hotstripv5:referenceinitial` as stated

If the initial fuel is dominated by the reference fuel, `0 ≤ 𝓕(s₀, x) ≤ N_in f(s₀, x)` on the
initial strip, and `f ≤ 46e^{-c_*P(x-1)}` there (`c_* = 1/100`, the reference bound of the
constructed profile, `assembled_reference_bound`), then for `σ ≤ c_*` (σ decreased by a fixed
factor at the initial choice of constants) and every sufficiently large initial parameter
(`N_in·46e^{c₀/100}P(s₀)^{-k_L/100} ≤ C_Fβ(s₀)`): `𝓕(s₀, ·) ≤ 𝓑(s₀, ·)` on the strip, i.e.
`A₀ = sup[𝓕(s₀) - 𝓑(s₀)]₊ = 0`, and the small interior trace `𝓕 ≤ P^{-J}` of Corollary
`hotstripv5:smalltrace` holds from `s₀` onward.
-/
import ThermoBlowup.HotStripTrace
import ThermoBlowup.HotFuelProfileStated
import ThermoBlowup.ActualB21

open Real Set

namespace ThermoBlowup

set_option maxHeartbeats 4000000 in
/-- Corollary `hotstripv5:referenceinitial` with the largeness of the initial parameter written as
the explicit inequality `N_in·46e^{c₀/100}P(s₀)^{-k_L/100} ≤ C_Fβ(s₀)`. -/
theorem hotstripv5_referenceinitial_explicit {ν CF cE σ kL kR c0 Cl ρ J k1 k2 : ℝ} (hν0 : 0 < ν)
    (hν1 : ν ≤ 1) (hCF : 0 < CF) (hcE : 0 < cE) (hσ : 0 < σ)
    (hνσ : ν * σ ^ 2 ≤ Real.exp (-1) * cE / 8) (hσc : σ ≤ 1 / 100)
    (hkL : 0 < kL) (hkLR : kL < kR) (hCl : 0 ≤ Cl) (hρ : 1 ≤ ρ) (hJ : 0 < J)
    (hk1 : kL < k1) (hk12 : k1 ≤ k2) (hk2 : k2 < kR)
    (hσd : J + 2 ≤ σ * min (k1 - kL) (kR - k2)) :
    ∃ P₀ : ℝ, 2 ≤ P₀ ∧ ∀ {s0 s1 Nin : ℝ} {P Pd β e aeff ε I δs Bf f : ℝ → ℝ}
      {F E v yh : ℝ → ℝ → ℝ},
      s0 ≤ s1 →
      ContinuousOn P (Icc s0 s1) → (∀ t ∈ Icc s0 s1, P₀ ≤ P t) →
      (∀ t ∈ Ioc s0 s1, HasDerivAt P (Pd t) t ∧ |Pd t / P t| ≤ Cl * e t) →
      ContinuousOn β (Icc s0 s1) → (∀ t ∈ Icc s0 s1, 0 < β t) →
      (∀ t ∈ Ioc s0 s1, HasDerivAt β (e t * β t) t) →
      ContinuousOn I (Icc s0 s1) → I s0 = 0 → (∀ t ∈ Ioc s0 s1, HasDerivAt I (P t ^ 2) t) →
      (∀ t ∈ Ioc s0 s1, 0 ≤ e t ∧ e t ≤ 1 ∧ |aeff t| ≤ 2 * √(P t) ∧ |ε t| ≤ 1 ∧
        0 ≤ δs t ∧ δs t ≤ 1 ∧ 0 < Bf t) →
      ContinuousOn (Function.uncurry F)
        {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ stripCut kL c0 (P p.1) ≤ p.2 ∧
          p.2 ≤ stripCut kR c0 (P p.1)} →
      (∀ t ∈ Ioc s0 s1, ∀ x, stripCut kL c0 (P t) < x → x < stripCut kR c0 (P t) →
        DifferentiableAt ℝ (fun s => F s x) t ∧ DifferentiableAt ℝ (F t) x ∧
        DifferentiableAt ℝ (deriv (F t)) x ∧
        deriv (fun s => F s x) t = ν * deriv (deriv (F t)) x - aeff t * x * deriv (F t) x +
          (ε t - E t x * Real.exp (v t x + QBf ρ (Bf t) (yh t x + v t x))) * F t x ∧
        cE * P t ^ 2 ≤ E t x ∧ -δs t ≤ v t x ∧ 0 ≤ 1 + (yh t x + v t x) / (ρ * Bf t)) →
      (∀ t ∈ Icc s0 s1, ∀ x, stripCut kL c0 (P t) ≤ x → x ≤ stripCut kR c0 (P t) →
        0 ≤ F t x ∧ F t x ≤ CF * β t) →
      (∀ x, stripCut kL c0 (P s0) ≤ x → x ≤ stripCut kR c0 (P s0) →
        0 ≤ F s0 x ∧ F s0 x ≤ Nin * f x) →
      (∀ x, 22 ≤ P s0 * (x - 1) → x ≤ 2 → f x ≤ 46 * Real.exp (-(1 / 100 * (P s0 * (x - 1))))) →
      0 ≤ Nin →
      Nin * 46 * Real.exp (1 / 100 * c0) * P s0 ^ (-(1 / 100 * kL)) ≤ CF * β s0 →
      (∀ t ∈ Icc s0 s1, 4 * (CF * β t) ≤ P t ^ 2) →
      (∀ x, stripCut kL c0 (P s0) ≤ x → x ≤ stripCut kR c0 (P s0) →
        F s0 x ≤ CF * β s0 * (Real.exp (-(σ * stripDL kL c0 (P s0) x)) +
          Real.exp (-(σ * stripDR kR c0 (P s0) x)))) ∧
      ((∀ t ∈ Ioc s0 s1, J * |Pd t / P t| ≤ Real.exp (-1) * cE / 4 * P t ^ 2) →
        ∀ t ∈ Icc s0 s1, ∀ x, stripCut k1 c0 (P t) ≤ x → x ≤ stripCut k2 c0 (P t) →
          F t x ≤ P t ^ (-J)) := by
  obtain ⟨P₁, hP₁, htrace⟩ := hot_strip_smalltrace hν0 hν1 hCF.le hcE hσ hνσ hkL hkLR hCl hρ hJ
    hk1 hk12 hk2 hσd
  -- thresholds: the strip lies in `22 ≤ P(x - 1)`, `x ≤ 2`
  obtain ⟨P₂, hP₂⟩ : ∃ P₂ : ℝ, 1 ≤ P₂ ∧ 22 + c0 ≤ kL * log P₂ ∧ kR * log P₂ - c0 ≤ P₂ ∧
      (∀ P, P₂ ≤ P → 22 + c0 ≤ kL * log P ∧ kR * log P - c0 ≤ P) := by
    -- `log P ≤ √P`, so `P₂ = max (exp ((22 + |c0|)/kL)) ((kR + |c0| + 1)²)` works
    refine ⟨max (exp ((22 + |c0|) / kL)) ((kR + |c0| + 1) ^ 2 + 1), ?_⟩
    have hgen : ∀ P, max (exp ((22 + |c0|) / kL)) ((kR + |c0| + 1) ^ 2 + 1) ≤ P →
        22 + c0 ≤ kL * log P ∧ kR * log P - c0 ≤ P := by
      intro P hP
      have hP1 : exp ((22 + |c0|) / kL) ≤ P := le_trans (le_max_left _ _) hP
      have hP2 : (kR + |c0| + 1) ^ 2 + 1 ≤ P := le_trans (le_max_right _ _) hP
      have hPpos : 0 < P := lt_of_lt_of_le (exp_pos _) hP1
      have hc := le_abs_self c0
      have hc' := neg_abs_le c0
      constructor
      · have h1 : (22 + |c0|) / kL ≤ log P := by
          have := log_le_log (exp_pos _) hP1; rwa [log_exp] at this
        rw [div_le_iff₀ hkL] at h1
        linarith
      · have hls : log P ≤ √P := log_le_sqrt_self hPpos
        have hsP : kR + |c0| + 1 ≤ √P := by
          rw [show kR + |c0| + 1 = √((kR + |c0| + 1) ^ 2) by
            rw [sqrt_sq (by linarith [abs_nonneg c0])]]
          exact sqrt_le_sqrt (by linarith)
        have hPP : √P * √P = P := mul_self_sqrt hPpos.le
        have hlogP0 : 0 ≤ log P := by
          have : exp 0 ≤ P := le_trans (exp_le_exp.mpr (by positivity)) hP1
          rw [exp_zero] at this; exact log_nonneg this
        have h4 : kR * log P ≤ kR * √P := mul_le_mul_of_nonneg_left hls (by linarith)
        have h5 : (kR + |c0| + 1) * √P ≤ √P * √P := mul_le_mul_of_nonneg_right hsP (sqrt_nonneg _)
        have h6 : 1 ≤ √P := by nlinarith [abs_nonneg c0, sqrt_nonneg P]
        nlinarith [abs_nonneg c0, sqrt_nonneg P]
    have hm : (1 : ℝ) ≤ max (exp ((22 + |c0|) / kL)) ((kR + |c0| + 1) ^ 2 + 1) :=
      le_trans (by nlinarith [sq_nonneg (kR + |c0| + 1)]) (le_max_right _ _)
    obtain ⟨g1, g2⟩ := hgen _ le_rfl
    exact ⟨hm, g1, g2, hgen⟩
  obtain ⟨-, -, -, hgen⟩ := hP₂
  refine ⟨max P₁ P₂, le_trans hP₁ (le_max_left _ _), ?_⟩
  intro s0 s1 Nin P Pd β e aeff ε I δs Bf f F E v yh hs01 hPc hPbig hPd hβc hβ0 hβd hIc hI0 hId
    hslow hFc hFpde hFcap hFin hf hNin hlarge hβP
  have hPbig1 : ∀ t ∈ Icc s0 s1, P₁ ≤ P t := fun t ht => le_trans (le_max_left _ _) (hPbig t ht)
  have hs0 : s0 ∈ Icc s0 s1 := ⟨le_rfl, hs01⟩
  have hP0big : P₂ ≤ P s0 := le_trans (le_max_right _ _) (hPbig s0 hs0)
  obtain ⟨hcutL, hcutR⟩ := hgen (P s0) hP0big
  have hPs0 : 0 < P s0 := by linarith [hP₁, hPbig1 s0 hs0]
  have hβs0 : 0 < β s0 := hβ0 s0 hs0
  -- `A₀ = 0`: the initial fuel lies below the strip barrier
  have hinit : ∀ x, stripCut kL c0 (P s0) ≤ x → x ≤ stripCut kR c0 (P s0) →
      F s0 x ≤ CF * β s0 * (Real.exp (-(σ * stripDL kL c0 (P s0) x)) +
        Real.exp (-(σ * stripDR kR c0 (P s0) x))) := by
    intro x hx1 hx2
    obtain ⟨hF0, hFN⟩ := hFin x hx1 hx2
    have hdL : 0 ≤ stripDL kL c0 (P s0) x := by
      unfold stripDL; unfold stripCut at hx1
      have : (kL * log (P s0) - c0) / P s0 ≤ x - 1 := by linarith
      rw [div_le_iff₀ hPs0] at this
      linarith
    have hd : P s0 * (x - 1) = stripDL kL c0 (P s0) x + kL * log (P s0) - c0 := by
      unfold stripDL; ring
    have h22 : 22 ≤ P s0 * (x - 1) := by rw [hd]; linarith
    have hx2' : x ≤ 2 := by
      unfold stripCut at hx2
      have : (kR * log (P s0) - c0) / P s0 ≤ 1 := by rw [div_le_one hPs0]; linarith
      linarith
    have hfx := hf x h22 hx2'
    have hratio := reference_initial_ratio (C := 46) (cs := 1 / 100) (N := Nin) (K := CF)
      (β := β s0) hPs0 hfx hd hσc hdL hNin (mul_pos hCF hβs0) (by norm_num)
    have hKβ : 0 < CF * β s0 := mul_pos hCF hβs0
    have hE := Real.exp_pos (-(σ * stripDL kL c0 (P s0) x))
    have hR : 46 * Nin * Real.exp (1 / 100 * c0) / (CF * β s0) * P s0 ^ (-(1 / 100 * kL)) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hKβ]
      linarith
    have h1 : Nin * f x ≤ CF * β s0 * Real.exp (-(σ * stripDL kL c0 (P s0) x)) := by
      have := hratio.trans hR
      rwa [div_le_one (by positivity)] at this
    have h2 := Real.exp_pos (-(σ * stripDR kR c0 (P s0) x))
    have h3 : CF * β s0 * Real.exp (-(σ * stripDL kL c0 (P s0) x)) ≤
        CF * β s0 * (Real.exp (-(σ * stripDL kL c0 (P s0) x)) +
          Real.exp (-(σ * stripDR kR c0 (P s0) x))) :=
      mul_le_mul_of_nonneg_left (by linarith) hKβ.le
    linarith
  refine ⟨hinit, fun hJP t ht x hx1 hx2 => ?_⟩
  have hFinit : ∀ x, stripCut kL c0 (P s0) ≤ x → x ≤ stripCut kR c0 (P s0) →
      F s0 x ≤ CF * β s0 * (Real.exp (-(σ * stripDL kL c0 (P s0) x)) +
        Real.exp (-(σ * stripDR kR c0 (P s0) x))) + 0 := fun x hx1 hx2 => by
    rw [add_zero]; exact hinit x hx1 hx2
  obtain ⟨-, hprep, -⟩ := htrace hs01 le_rfl hPc hPbig1 hPd hβc hβ0 hβd hIc hI0 hId hslow hFc hFpde
    hFcap hFinit hβP
  exact hprep (by positivity) hJP t ht x hx1 hx2

set_option maxHeartbeats 4000000 in
/-- **Corollary `hotstripv5:referenceinitial`, as stated**: for a fixed polynomial bound
`N_in ≤ K(log β(s₀) + 1)^m` (a fixed polynomial in `a₀`, as `a₀ ≤ 3 log β₀ + 7` on the family)
and every sufficiently large initial parameter `β(s₀) ≥ β₁`, `A₀ = 0` and the small interior
trace holds from `s₀` onward. -/
theorem hotstripv5_referenceinitial_stated {ν CF cE σ kL kR c0 Cl ρ J k1 k2 : ℝ} (hν0 : 0 < ν)
    (hν1 : ν ≤ 1) (hCF : 0 < CF) (hcE : 0 < cE) (hσ : 0 < σ)
    (hνσ : ν * σ ^ 2 ≤ Real.exp (-1) * cE / 8) (hσc : σ ≤ 1 / 100)
    (hkL : 0 < kL) (hkLR : kL < kR) (hCl : 0 ≤ Cl) (hρ : 1 ≤ ρ) (hJ : 0 < J)
    (hk1 : kL < k1) (hk12 : k1 ≤ k2) (hk2 : k2 < kR)
    (hσd : J + 2 ≤ σ * min (k1 - kL) (kR - k2)) (K : ℝ) (m : ℕ) :
    ∃ P₀ β₁ : ℝ, 2 ≤ P₀ ∧ ∀ {s0 s1 Nin : ℝ} {P Pd β e aeff ε I δs Bf f : ℝ → ℝ}
      {F E v yh : ℝ → ℝ → ℝ},
      s0 ≤ s1 →
      ContinuousOn P (Icc s0 s1) → (∀ t ∈ Icc s0 s1, P₀ ≤ P t) →
      (∀ t ∈ Ioc s0 s1, HasDerivAt P (Pd t) t ∧ |Pd t / P t| ≤ Cl * e t) →
      ContinuousOn β (Icc s0 s1) → (∀ t ∈ Icc s0 s1, 0 < β t) →
      (∀ t ∈ Ioc s0 s1, HasDerivAt β (e t * β t) t) →
      ContinuousOn I (Icc s0 s1) → I s0 = 0 → (∀ t ∈ Ioc s0 s1, HasDerivAt I (P t ^ 2) t) →
      (∀ t ∈ Ioc s0 s1, 0 ≤ e t ∧ e t ≤ 1 ∧ |aeff t| ≤ 2 * √(P t) ∧ |ε t| ≤ 1 ∧
        0 ≤ δs t ∧ δs t ≤ 1 ∧ 0 < Bf t) →
      ContinuousOn (Function.uncurry F)
        {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ stripCut kL c0 (P p.1) ≤ p.2 ∧
          p.2 ≤ stripCut kR c0 (P p.1)} →
      (∀ t ∈ Ioc s0 s1, ∀ x, stripCut kL c0 (P t) < x → x < stripCut kR c0 (P t) →
        DifferentiableAt ℝ (fun s => F s x) t ∧ DifferentiableAt ℝ (F t) x ∧
        DifferentiableAt ℝ (deriv (F t)) x ∧
        deriv (fun s => F s x) t = ν * deriv (deriv (F t)) x - aeff t * x * deriv (F t) x +
          (ε t - E t x * Real.exp (v t x + QBf ρ (Bf t) (yh t x + v t x))) * F t x ∧
        cE * P t ^ 2 ≤ E t x ∧ -δs t ≤ v t x ∧ 0 ≤ 1 + (yh t x + v t x) / (ρ * Bf t)) →
      (∀ t ∈ Icc s0 s1, ∀ x, stripCut kL c0 (P t) ≤ x → x ≤ stripCut kR c0 (P t) →
        0 ≤ F t x ∧ F t x ≤ CF * β t) →
      (∀ x, stripCut kL c0 (P s0) ≤ x → x ≤ stripCut kR c0 (P s0) →
        0 ≤ F s0 x ∧ F s0 x ≤ Nin * f x) →
      (∀ x, 22 ≤ P s0 * (x - 1) → x ≤ 2 → f x ≤ 46 * Real.exp (-(1 / 100 * (P s0 * (x - 1))))) →
      0 ≤ Nin → Nin ≤ K * (log (β s0) + 1) ^ m → β₁ ≤ β s0 →
      (∀ t ∈ Icc s0 s1, 4 * (CF * β t) ≤ P t ^ 2) →
      (∀ x, stripCut kL c0 (P s0) ≤ x → x ≤ stripCut kR c0 (P s0) →
        F s0 x ≤ CF * β s0 * (Real.exp (-(σ * stripDL kL c0 (P s0) x)) +
          Real.exp (-(σ * stripDR kR c0 (P s0) x)))) ∧
      ((∀ t ∈ Ioc s0 s1, J * |Pd t / P t| ≤ Real.exp (-1) * cE / 4 * P t ^ 2) →
        ∀ t ∈ Icc s0 s1, ∀ x, stripCut k1 c0 (P t) ≤ x → x ≤ stripCut k2 c0 (P t) →
          F t x ≤ P t ^ (-J)) := by
  obtain ⟨P₀, hP₀, hmain⟩ := hotstripv5_referenceinitial_explicit hν0 hν1 hCF hcE hσ hνσ hσc hkL
    hkLR hCl hρ hJ hk1 hk12 hk2 hσd
  have hev := eventually_poly_le_exp (46 * Real.exp (1 / 100 * c0) * K / CF) 1 m one_pos
  obtain ⟨a₁, ha₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨P₀, Real.exp (max a₁ 0), hP₀, ?_⟩
  intro s0 s1 Nin P Pd β e aeff ε I δs Bf f F E v yh hs01 hPc hPbig hPd hβc hβ0 hβd hIc hI0 hId
    hslow hFc hFpde hFcap hFin hf hNin hNK hβ₁ hβP
  have hs0 : s0 ∈ Icc s0 s1 := ⟨le_rfl, hs01⟩
  have hβs0 : 0 < β s0 := hβ0 s0 hs0
  have hP1 : 1 ≤ P s0 := by linarith [hPbig s0 hs0]
  have hlogβ : max a₁ 0 ≤ log (β s0) := by
    have := Real.log_le_log (Real.exp_pos _) hβ₁; rwa [Real.log_exp] at this
  have hlog0 : 0 ≤ log (β s0) := le_trans (le_max_right _ _) hlogβ
  have hpoly := ha₁ (log (β s0)) (le_trans (le_max_left _ _) hlogβ)
  rw [one_mul, Real.exp_log hβs0] at hpoly
  have hK0 : 0 ≤ K * (log (β s0) + 1) ^ m := le_trans hNin hNK
  have hPpow : P s0 ^ (-(1 / 100 * kL)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
  have hPpow0 : 0 ≤ P s0 ^ (-(1 / 100 * kL)) := Real.rpow_nonneg (by linarith) _
  have hE0 := Real.exp_pos (1 / 100 * c0)
  have hlarge : Nin * 46 * Real.exp (1 / 100 * c0) * P s0 ^ (-(1 / 100 * kL)) ≤ CF * β s0 := by
    have h1 : Nin * 46 * Real.exp (1 / 100 * c0) * P s0 ^ (-(1 / 100 * kL)) ≤
        Nin * 46 * Real.exp (1 / 100 * c0) := by
      have : 0 ≤ Nin * 46 * Real.exp (1 / 100 * c0) := by positivity
      nlinarith
    have h2 : Nin * 46 * Real.exp (1 / 100 * c0) ≤
        K * (log (β s0) + 1) ^ m * 46 * Real.exp (1 / 100 * c0) := by
      have := mul_le_mul_of_nonneg_right hNK (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 46) hE0))
      linarith [this, show Nin * 46 * Real.exp (1 / 100 * c0) = Nin * (46 * Real.exp (1 / 100 * c0))
        by ring, show K * (log (β s0) + 1) ^ m * 46 * Real.exp (1 / 100 * c0) =
        K * (log (β s0) + 1) ^ m * (46 * Real.exp (1 / 100 * c0)) by ring]
    have h3 : K * (log (β s0) + 1) ^ m * 46 * Real.exp (1 / 100 * c0) =
        CF * (46 * Real.exp (1 / 100 * c0) * K / CF * (log (β s0) + 1) ^ m) := by
      field_simp
    have h4 : CF * (46 * Real.exp (1 / 100 * c0) * K / CF * (log (β s0) + 1) ^ m) ≤ CF * β s0 :=
      mul_le_mul_of_nonneg_left hpoly hCF.le
    linarith
  exact hmain hs01 hPc hPbig hPd hβc hβ0 hβd hIc hI0 hId hslow hFc hFpde hFcap hFin hf hNin hlarge
    hβP

end ThermoBlowup
