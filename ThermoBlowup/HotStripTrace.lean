/-
Copyright (c) 2026. All rights reserved.

# Corollary `hotstripv5:smalltrace`

Under the assumptions of Theorem `hotstripv5:comparison`, fix `J > 0` and interior cuts
`k_L < k₁ ≤ k₂ < k_R` with `σd_* ≥ J + 2`, `d_* = min(k₁ − k_L, k_R − k₂)`. Then, using `β ≍ P/a`
in the form `4C_Fβ ≤ P²`:

* `(hotstripv5:interior)`: `𝓕 ≤ ½P^{−J} + A₀e^{−γ𝓘}` on `x_{k₁} ≤ x ≤ x_{k₂}`;
* prepared initial fuel `A₀ ≤ ½P(s₀)^{−J}`: `𝓕 ≤ P^{−J}` from `s₀` on (once `J|(log P)_s| ≤ γP²`);
* capped initial fuel `A₀ ≤ C_Fβ(s₀)`: `𝓕 ≤ P^{−J}` at every time with
  `γ𝓘 ≥ J log P + log(2C_Fβ(s₀))` `(hotstripv5:waitcondition)`, which holds from the waiting time
  `4(J log(2P(s₀)) + log(2C_Fβ(s₀)))/(γP(s₀)²) ≤ 8(J + 1) log P(s₀)/(γP(s₀)²)` on
  `(hotstripv5:waittime)`, as long as the hypotheses continue (and `C(s − s₀) ≤ log 2`).
-/
import ThermoBlowup.HotStripComparison

open Real Set Filter Topology

namespace ThermoBlowup

/-- On the interior strip both distances are at least `d_* log P`. -/
lemma interior_distances {kL kR k1 k2 c0 P x : ℝ} (hP : 1 ≤ P)
    (hx1 : stripCut k1 c0 P ≤ x) (hx2 : x ≤ stripCut k2 c0 P) :
    (k1 - kL) * log P ≤ stripDL kL c0 P x ∧ (kR - k2) * log P ≤ stripDR kR c0 P x := by
  have hP0 : 0 < P := by linarith
  have h1 : k1 * log P - c0 ≤ P * (x - 1) := by
    unfold stripCut at hx1
    have : (k1 * log P - c0) / P ≤ x - 1 := by linarith
    rw [div_le_iff₀ hP0] at this; linarith
  have h2 : P * (x - 1) ≤ k2 * log P - c0 := by
    unfold stripCut at hx2
    have : x - 1 ≤ (k2 * log P - c0) / P := by linarith
    rw [le_div_iff₀ hP0] at this; linarith
  unfold stripDL stripDR
  constructor <;> nlinarith

/-- **The waiting time, for an antiderivative `𝓘` of `P²`.** If `|(log P)'| ≤ κ`,
`κ(s − s₀) ≤ log 2` and `s − s₀ ≥ 4(J log(2P(s₀)) + K)/(γP(s₀)²)`, then
`J log P(s) + K ≤ γ𝓘(s)`. -/
lemma waiting_condition {P Pd I : ℝ → ℝ} {s₀ s γ J K κ : ℝ} (hss : s₀ ≤ s) (hγ : 0 < γ)
    (hJ : 0 ≤ J) (hP0 : ∀ t ∈ Icc s₀ s, 0 < P t) (hPc : ContinuousOn P (Icc s₀ s))
    (hPd : ∀ t ∈ Ioo s₀ s, HasDerivAt P (Pd t) t) (hκ : ∀ t ∈ Ioo s₀ s, |Pd t / P t| ≤ κ)
    (hsmall : κ * (s - s₀) ≤ log 2) (hIc : ContinuousOn I (Icc s₀ s)) (hI0 : I s₀ = 0)
    (hId : ∀ t ∈ Ioo s₀ s, HasDerivAt I (P t ^ 2) t)
    (hwait : 4 * (J * log (2 * P s₀) + K) / (γ * P s₀ ^ 2) ≤ s - s₀) :
    J * log (P s) + K ≤ γ * I s := by
  have hκ0 : ∀ t, s₀ < t → t ≤ s → 0 ≤ κ := by
    intro t ht1 ht2
    obtain ⟨c, hc1, hc2⟩ := exists_between ht1
    exact le_trans (abs_nonneg _) (hκ c ⟨hc1, lt_of_lt_of_le hc2 ht2⟩)
  -- the ratio `P(s₀)/2 ≤ P ≤ 2P(s₀)` on `[s₀, s]`
  have hratio : ∀ t ∈ Icc s₀ s, P s₀ / 2 ≤ P t ∧ P t ≤ 2 * P s₀ := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; have := hP0 s₀ ⟨le_rfl, hss⟩; constructor <;> linarith
    · have hsub : Icc s₀ t ⊆ Icc s₀ s := Icc_subset_Icc le_rfl ht.2
      have hlogc : ContinuousOn (fun u => log (P u)) (Icc s₀ t) :=
        (hPc.mono hsub).log fun u hu => (hP0 u (hsub hu)).ne'
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun u => log (P u))
        (fun u => Pd u / P u) h hlogc (fun u hu =>
          (hPd u ⟨hu.1, lt_of_lt_of_le hu.2 ht.2⟩).log
            (hP0 u ⟨hu.1.le, le_trans hu.2.le ht.2⟩).ne')
      have hcκ := hκ c ⟨hc.1, lt_of_lt_of_le hc.2 ht.2⟩
      have hκ' : 0 ≤ κ := hκ0 t h ht.2
      have hdiff : |log (P t) - log (P s₀)| ≤ log 2 := by
        have e : log (P t) - log (P s₀) = Pd c / P c * (t - s₀) := by
          rw [hceq]; field_simp [(sub_pos.mpr h).ne']
        rw [e, abs_mul, abs_of_pos (sub_pos.mpr h)]
        have : κ * (t - s₀) ≤ κ * (s - s₀) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hκ'
        nlinarith [mul_le_mul_of_nonneg_right hcκ (sub_pos.mpr h).le]
      have hPs := hP0 s₀ ⟨le_rfl, hss⟩
      have hPt := hP0 t ht
      have h1 : log (P s₀ / 2) ≤ log (P t) := by
        rw [Real.log_div hPs.ne' (by norm_num)]; linarith [(abs_le.mp hdiff).1]
      have h2 : log (P t) ≤ log (2 * P s₀) := by
        rw [Real.log_mul (by norm_num) hPs.ne']; linarith [(abs_le.mp hdiff).2]
      exact ⟨(Real.log_le_log_iff (by positivity) hPt).mp h1,
        (Real.log_le_log_iff hPt (by positivity)).mp h2⟩
  have hPs := hP0 s₀ ⟨le_rfl, hss⟩
  -- `𝓘(s) ≥ (P(s₀)/2)²(s − s₀)`
  have hI : (P s₀ / 2) ^ 2 * (s - s₀) ≤ I s := by
    rcases eq_or_lt_of_le hss with h | h
    · subst h; rw [hI0]; simp
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope I (fun u => P u ^ 2) h hIc hId
      have hPc' := (hratio c ⟨hc.1.le, hc.2.le⟩).1
      have h1 : (P s₀ / 2) ^ 2 ≤ P c ^ 2 := pow_le_pow_left₀ (by positivity) hPc' 2
      have e : I s = P c ^ 2 * (s - s₀) := by
        have h7 := hceq
        rw [hI0, sub_zero] at h7
        rw [h7]; field_simp [(sub_pos.mpr h).ne']
      rw [e]
      exact mul_le_mul_of_nonneg_right h1 (sub_pos.mpr h).le
  have hPsr := (hratio s ⟨hss, le_rfl⟩).2
  have hlogs : log (P s) ≤ log (2 * P s₀) :=
    Real.log_le_log (hP0 s ⟨hss, le_rfl⟩) hPsr
  have hγP : 0 < γ * P s₀ ^ 2 := by positivity
  have h3 : 4 * (J * log (2 * P s₀) + K) ≤ γ * P s₀ ^ 2 * (s - s₀) := by
    rw [div_le_iff₀ hγP] at hwait; linarith
  have h4 : γ * ((P s₀ / 2) ^ 2 * (s - s₀)) ≤ γ * I s := mul_le_mul_of_nonneg_left hI hγ.le
  have h5 : γ * ((P s₀ / 2) ^ 2 * (s - s₀)) = γ * P s₀ ^ 2 * (s - s₀) / 4 := by ring
  have h6 : J * log (P s) ≤ J * log (2 * P s₀) := mul_le_mul_of_nonneg_left hlogs hJ
  linarith

set_option maxHeartbeats 8000000 in
/-- **Corollary `hotstripv5:smalltrace`.** Under the assumptions of Theorem
`hotstripv5:comparison` and `4C_Fβ ≤ P²` (`β ≍ P/a`), for fixed `J > 0` and interior cuts
`k_L < k₁ ≤ k₂ < k_R` with `σd_* ≥ J + 2`: the interior bound `(hotstripv5:interior)`; the
prepared case; the capped case under `(hotstripv5:waitcondition)`; and the waiting time
`(hotstripv5:waittime)`. -/
theorem hot_strip_smalltrace {ν CF cE σ kL kR c0 Cl ρ J k1 k2 : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hCF : 0 ≤ CF) (hcE : 0 < cE) (hσ : 0 < σ) (hνσ : ν * σ ^ 2 ≤ Real.exp (-1) * cE / 8)
    (hkL : 0 < kL) (hkLR : kL < kR) (hCl : 0 ≤ Cl) (hρ : 1 ≤ ρ) (hJ : 0 < J)
    (hk1 : kL < k1) (hk12 : k1 ≤ k2) (hk2 : k2 < kR)
    (hσd : J + 2 ≤ σ * min (k1 - kL) (kR - k2)) :
    ∃ P₀ : ℝ, 2 ≤ P₀ ∧ ∀ {s0 s1 A0 : ℝ} {P Pd β e aeff ε I δs Bf : ℝ → ℝ}
      {F E v yh : ℝ → ℝ → ℝ},
      s0 ≤ s1 → 0 ≤ A0 →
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
        F s0 x ≤ CF * β s0 * (Real.exp (-(σ * stripDL kL c0 (P s0) x)) +
          Real.exp (-(σ * stripDR kR c0 (P s0) x))) + A0) →
      (∀ t ∈ Icc s0 s1, 4 * (CF * β t) ≤ P t ^ 2) →
      (∀ t ∈ Icc s0 s1, ∀ x, stripCut k1 c0 (P t) ≤ x → x ≤ stripCut k2 c0 (P t) →
        F t x ≤ 1 / 2 * P t ^ (-J) + A0 * Real.exp (-(Real.exp (-1) * cE / 4 * I t))) ∧
      (A0 ≤ 1 / 2 * P s0 ^ (-J) →
        (∀ t ∈ Ioc s0 s1, J * |Pd t / P t| ≤ Real.exp (-1) * cE / 4 * P t ^ 2) →
        ∀ t ∈ Icc s0 s1, ∀ x, stripCut k1 c0 (P t) ≤ x → x ≤ stripCut k2 c0 (P t) →
          F t x ≤ P t ^ (-J)) ∧
      (A0 ≤ CF * β s0 → ∀ t ∈ Icc s0 s1,
        J * log (P t) + log (2 * (CF * β s0)) ≤ Real.exp (-1) * cE / 4 * I t →
        ∀ x, stripCut k1 c0 (P t) ≤ x → x ≤ stripCut k2 c0 (P t) → F t x ≤ P t ^ (-J)) ∧
      (∀ t ∈ Icc s0 s1, Cl * (t - s0) ≤ log 2 →
        4 * (J * log (2 * P s0) + log (2 * (CF * β s0))) / (Real.exp (-1) * cE / 4 * P s0 ^ 2) ≤
          t - s0 →
        J * log (P t) + log (2 * (CF * β s0)) ≤ Real.exp (-1) * cE / 4 * I t) ∧
      4 * (J * log (2 * P s0) + log (2 * (CF * β s0))) / (Real.exp (-1) * cE / 4 * P s0 ^ 2) ≤
        8 * (J + 1) * log (P s0) / (Real.exp (-1) * cE / 4 * P s0 ^ 2) := by
  obtain ⟨P₁, hP₁, hcomp⟩ := hot_strip_comparison hν0 hν1 hCF hcE hσ hνσ hkL hkLR hCl hρ
  refine ⟨max P₁ 2, le_max_right _ _, ?_⟩
  intro s0 s1 A0 P Pd β e aeff ε I δs Bf F E v yh hs01 hA0 hPc hPbig hPd hβc hβ0 hβd hIc hI0 hId
    hslow hFc hFpde hFcap hFinit hβP
  set γ := Real.exp (-1) * cE / 4 with hγ
  have hγ0 : 0 < γ := by positivity
  have hPbig1 : ∀ t ∈ Icc s0 s1, P₁ ≤ P t := fun t ht => le_trans (le_max_left _ _) (hPbig t ht)
  have hP2 : ∀ t ∈ Icc s0 s1, 2 ≤ P t := fun t ht => le_trans (le_max_right _ _) (hPbig t ht)
  have hmain := hcomp hs01 hA0 hPc hPbig1 hPd hβc hβ0 hβd hIc hI0 hId hslow hFc hFpde hFcap hFinit
  -- the interior strip lies in the strip
  have hsub : ∀ t ∈ Icc s0 s1, ∀ x, stripCut k1 c0 (P t) ≤ x → x ≤ stripCut k2 c0 (P t) →
      stripCut kL c0 (P t) ≤ x ∧ x ≤ stripCut kR c0 (P t) := by
    intro t ht x hx1 hx2
    have hP0 : 0 < P t := by linarith [hP2 t ht]
    have hlog : 0 ≤ log (P t) := Real.log_nonneg (by linarith [hP2 t ht])
    constructor
    · refine le_trans ?_ hx1
      unfold stripCut
      have : kL * log (P t) - c0 ≤ k1 * log (P t) - c0 := by nlinarith
      linarith [div_le_div_of_nonneg_right this hP0.le]
    · refine le_trans hx2 ?_
      unfold stripCut
      have : k2 * log (P t) - c0 ≤ kR * log (P t) - c0 := by nlinarith
      linarith [div_le_div_of_nonneg_right this hP0.le]
  -- the interior bound
  have hint : ∀ t ∈ Icc s0 s1, ∀ x, stripCut k1 c0 (P t) ≤ x → x ≤ stripCut k2 c0 (P t) →
      F t x ≤ 1 / 2 * P t ^ (-J) + A0 * Real.exp (-(γ * I t)) := by
    intro t ht x hx1 hx2
    obtain ⟨hxl, hxr⟩ := hsub t ht x hx1 hx2
    have h1 := hmain t ht x hxl hxr
    have hP1 : 1 ≤ P t := by linarith [hP2 t ht]
    obtain ⟨hdL, hdR⟩ := interior_distances (kL := kL) (kR := kR) hP1 hx1 hx2
    have hlog : 0 ≤ log (P t) := Real.log_nonneg hP1
    set dst := min (k1 - kL) (kR - k2) with hdst
    have hdL' : dst * log (P t) ≤ stripDL kL c0 (P t) x :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog) hdL
    have hdR' : dst * log (P t) ≤ stripDR kR c0 (P t) x :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog) hdR
    have hKβ : 2 * (CF * β t) ≤ 1 / 2 * P t ^ (2 : ℝ) := by
      rw [Real.rpow_two]; linarith [hβP t ht]
    have hsmall := interior_barrier_small (K := CF) (β := β t) hP1 hσ.le
      (mul_nonneg hCF (hβ0 t ht).le) hdL' hdR' hσd hKβ
    linarith
  refine ⟨hint, ?_, ?_, ?_, ?_⟩
  · -- the prepared case
    intro hprep hslowJ t ht x hx1 hx2
    have h1 := hint t ht x hx1 hx2
    -- `P^Je^{−γ𝓘}` is antitone
    set g : ℝ → ℝ := fun u => P u ^ J * Real.exp (-(γ * I u)) with hg
    have hgc : ContinuousOn g (Icc s0 s1) := by
      refine (hPc.rpow_const fun u hu => Or.inl ?_).mul ((hIc.const_smul γ).neg.rexp)
      have := hP2 u hu; positivity
    have hgd : ∀ u ∈ Ioc s0 s1, HasDerivAt g
        (P u ^ J * Real.exp (-(γ * I u)) * (J * (Pd u / P u) - γ * P u ^ 2)) u := fun u hu =>
      (prepared_monotone (hPd u hu).1 (by linarith [hP2 u ⟨hu.1.le, hu.2⟩]) (hId u hu) hJ.le
        (hslowJ u hu)).1
    have hganti : AntitoneOn g (Icc s0 s1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s0 s1) hgc ?_ ?_
      · intro u hu
        rw [interior_Icc] at hu
        exact (hgd u ⟨hu.1, hu.2.le⟩).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hgd u ⟨hu.1, hu.2.le⟩).deriv]
        exact (prepared_monotone (hPd u ⟨hu.1, hu.2.le⟩).1
          (by linarith [hP2 u ⟨hu.1.le, hu.2.le⟩]) (hId u ⟨hu.1, hu.2.le⟩) hJ.le
          (hslowJ u ⟨hu.1, hu.2.le⟩)).2
    have hs0 : s0 ∈ Icc s0 s1 := ⟨le_rfl, hs01⟩
    have hgt := hganti hs0 ht ht.1
    simp only [hg, hI0, mul_zero, neg_zero, Real.exp_zero, mul_one] at hgt
    have hPt : 0 < P t := by linarith [hP2 t ht]
    have hPs : 0 < P s0 := by linarith [hP2 s0 hs0]
    -- `A₀e^{−γ𝓘(t)} ≤ ½P(s₀)^{−J}P(s₀)^JP(t)^{−J} = ½P(t)^{−J}`
    have hexp : Real.exp (-(γ * I t)) ≤ P s0 ^ J * P t ^ (-J) := by
      have hPJ : 0 < P t ^ J := Real.rpow_pos_of_pos hPt J
      rw [Real.rpow_neg hPt.le]
      rw [← div_eq_mul_inv, le_div_iff₀ hPJ]
      linarith [show P t ^ J * Real.exp (-(γ * I t)) = Real.exp (-(γ * I t)) * P t ^ J by ring]
    have h2 : A0 * Real.exp (-(γ * I t)) ≤ 1 / 2 * P t ^ (-J) := by
      calc A0 * Real.exp (-(γ * I t)) ≤ 1 / 2 * P s0 ^ (-J) * (P s0 ^ J * P t ^ (-J)) :=
            mul_le_mul hprep hexp (Real.exp_pos _).le (by positivity)
        _ = 1 / 2 * (P s0 ^ (-J) * P s0 ^ J) * P t ^ (-J) := by ring
        _ = 1 / 2 * P t ^ (-J) := by
            rw [← Real.rpow_add hPs, neg_add_cancel, Real.rpow_zero]; ring
    linarith
  · -- the capped case under the waiting condition
    intro hcap t ht hwait x hx1 hx2
    have h1 := hint t ht x hx1 hx2
    have hPt : 0 < P t := by linarith [hP2 t ht]
    have h2 : A0 * Real.exp (-(γ * I t)) ≤ 1 / 2 * P t ^ (-J) := by
      rcases eq_or_lt_of_le (mul_nonneg hCF (hβ0 s0 ⟨le_rfl, hs01⟩).le) with h0 | h0
      · have : A0 = 0 := le_antisymm (h0 ▸ hcap) hA0
        rw [this, zero_mul]; positivity
      · have hexp : Real.exp (-(γ * I t)) ≤ Real.exp (-(J * log (P t) + log (2 * (CF * β s0)))) :=
          Real.exp_le_exp.mpr (by linarith)
        have e : Real.exp (-(J * log (P t) + log (2 * (CF * β s0)))) =
            P t ^ (-J) / (2 * (CF * β s0)) := by
          rw [neg_add, Real.exp_add, Real.exp_neg (log _), Real.exp_log (by positivity),
            Real.rpow_def_of_pos hPt]
          ring_nf
        rw [e] at hexp
        calc A0 * Real.exp (-(γ * I t)) ≤ CF * β s0 * (P t ^ (-J) / (2 * (CF * β s0))) :=
              mul_le_mul hcap hexp (Real.exp_pos _).le h0.le
          _ = (CF * β s0 / (CF * β s0)) * (1 / 2 * P t ^ (-J)) := by ring
          _ = 1 / 2 * P t ^ (-J) := by rw [div_self h0.ne', one_mul]
    linarith
  · -- the waiting time
    intro t ht hκt hwt
    have hPd' : ∀ u ∈ Ioo s0 t, HasDerivAt P (Pd u) u := fun u hu =>
      (hPd u ⟨hu.1, le_trans hu.2.le ht.2⟩).1
    have hκ : ∀ u ∈ Ioo s0 t, |Pd u / P u| ≤ Cl := fun u hu => by
      have h1 := (hPd u ⟨hu.1, le_trans hu.2.le ht.2⟩).2
      have h2 := (hslow u ⟨hu.1, le_trans hu.2.le ht.2⟩).2.1
      nlinarith [mul_le_mul_of_nonneg_left h2 hCl]
    have hsubI : Icc s0 t ⊆ Icc s0 s1 := Icc_subset_Icc le_rfl ht.2
    exact waiting_condition ht.1 hγ0 hJ.le (fun u hu => by linarith [hP2 u (hsubI hu)])
      (hPc.mono hsubI) hPd' hκ hκt (hIc.mono hsubI) hI0
      (fun u hu => hId u ⟨hu.1, le_trans hu.2.le ht.2⟩) hwt
  · -- `(hotstripv5:waittime)`
    have hs0 : s0 ∈ Icc s0 s1 := ⟨le_rfl, hs01⟩
    have hPs2 := hP2 s0 hs0
    have hPs : 0 < P s0 := by linarith
    have hlogP : log 2 ≤ log (P s0) := Real.log_le_log (by norm_num) hPs2
    have hlog2 : 0 ≤ log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have h1 : log (2 * P s0) ≤ 2 * log (P s0) := by
      rw [Real.log_mul (by norm_num) hPs.ne']; linarith
    have h2 : log (2 * (CF * β s0)) ≤ 2 * log (P s0) := by
      rcases eq_or_lt_of_le (mul_nonneg hCF (hβ0 s0 hs0).le) with h0 | h0
      · rw [← h0, mul_zero, Real.log_zero]; linarith
      · have h3 : 2 * (CF * β s0) ≤ P s0 ^ 2 := by linarith [hβP s0 hs0, sq_nonneg (P s0)]
        have h4 := Real.log_le_log (by positivity) h3
        rw [Real.log_pow] at h4; push_cast at h4; linarith
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hJ0 := hJ.le
    nlinarith [mul_le_mul_of_nonneg_left h1 hJ0]

/-- **The waiting condition persists** once `J|(log P)_s| ≤ γP²`: `γ𝓘 − J log P` is nondecreasing,
so `(hotstripv5:waitcondition)` at `t` gives it at every later `t' ≤ s₁`. -/
lemma wait_persists {P Pd I : ℝ → ℝ} {s1 t t' γ J K : ℝ} (htt' : t ≤ t') (ht's : t' ≤ s1)
    (hP0 : ∀ u ∈ Icc t s1, 0 < P u) (hPc : ContinuousOn P (Icc t s1))
    (hIc : ContinuousOn I (Icc t s1))
    (hPd : ∀ u ∈ Ioo t s1, HasDerivAt P (Pd u) u) (hId : ∀ u ∈ Ioo t s1, HasDerivAt I (P u ^ 2) u)
    (hJ : ∀ u ∈ Ioo t s1, J * (Pd u / P u) ≤ γ * P u ^ 2)
    (hwait : J * log (P t) + K ≤ γ * I t) : J * log (P t') + K ≤ γ * I t' := by
  set g : ℝ → ℝ := fun u => γ * I u - J * log (P u) with hg
  have hgc : ContinuousOn g (Icc t s1) :=
    (hIc.const_smul γ).sub ((hPc.log fun u hu => (hP0 u hu).ne').const_smul J)
  have hgd : ∀ u ∈ Ioo t s1, HasDerivAt g (γ * P u ^ 2 - J * (Pd u / P u)) u := fun u hu =>
    ((hId u hu).const_mul γ).sub (((hPd u hu).log (hP0 u ⟨hu.1.le, hu.2.le⟩).ne').const_mul J)
  have hmono : MonotoneOn g (Icc t s1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t s1) hgc ?_ ?_
    · intro u hu; rw [interior_Icc] at hu; exact (hgd u hu).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu; rw [(hgd u hu).deriv]; linarith [hJ u hu]
  have h := hmono ⟨le_rfl, le_trans htt' ht's⟩ ⟨htt', ht's⟩ htt'
  simp only [hg] at h
  linarith

end ThermoBlowup
