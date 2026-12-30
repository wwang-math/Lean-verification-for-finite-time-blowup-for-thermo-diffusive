/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Lemma `rc9:physical`: the physical flow, in full

* `stability_dSpace2_zero`: Lipschitz dependence of the second space derivatives on the data in
  `C²`, for all positive times (no loss as `t → 0`): with `C²` data the free part is
  `∂ₓS(dt)ψ' = S(dt)ψ''`.
* `maxSol_param_smooth`: for smooth bounded data depending on a parameter continuously in `C_b²`,
  `{(τ, θ) : τ < τ*(θ)}` is open and `(F, T)`, `∂_X(F, T)`, `∂_X²(F, T)`, `∂_τ(F, T)` are
  continuous in `(τ, X, θ)` on `{0 ≤ τ < τ*(θ)}`, uniformly in `X` (`JointCont`): uniform
  convergence in the parameter on `[0, τ'] × ℝ` (`param_unif`) and Lipschitz continuity in time,
  uniformly in `X`, of each function at a fixed parameter (`TReg.time_lipschitz`).
* `rc9_physical_full`, `rc9_physical_param`: the two halves of Lemma `rc9:physical` for the data
  of Theorem A (smooth, compactly supported, even, nonnegative) and the rate `e^{T^ρ}`.
-/
import ThermoBlowup.PhysicalSmooth

open Real Set MeasureTheory Filter Topology
open scoped ContDiff Interval

namespace ThermoBlowup

namespace Smooth

/-! ### Second derivatives: Lipschitz dependence on the data up to the initial time -/

section Stab2

variable {ν : ℝ} {g : ℝ → ℝ}

/-- For smooth bounded data, the space derivative of the reaction is continuous and bounded up
to the initial time. -/
lemma reactX_xreg {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {t : ℝ}
    (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hν : 0 < ν) (hg : ContDiff ℝ ∞ g)
    (hF₀ : CbSmooth F₀) (hT₀ : CbSmooth T₀) (ht : 0 < t) (htm : t < τmax) :
    (∃ M, SourceHyp t M (reactX g F T)) ∧
      SourceC1 t (fun s y => F s y * g (T s y)) (reactX g F T) := by
  obtain ⟨hF, hT⟩ := xreg_solution hsol hν hg hF₀ hT₀ ht htm 1
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hF0 : XReg t 0 F := hF.mono
  have hT0 : XReg t 0 T := hT.mono
  have h1 : XReg t 0 (fun s y => dx F s y * g (T s y) + F s y * (deriv g (T s y) * dx T s y)) :=
    (XReg.mul hF.dxReg.2 (XReg.comp hg hT0)).add
      (XReg.mul hF0 (XReg.mul (XReg.comp hg' hT0) hT.dxReg.2))
  refine ⟨h1.base, ⟨fun s hs y => ?_⟩⟩
  have hFd := hF.dxReg.1.deriv s hs y
  have hTd := hT.dxReg.1.deriv s hs y
  have hgd : HasDerivAt g (deriv g (T s y)) (T s y) :=
    ((contDiff_infty_iff_deriv.mp hg).1 (T s y)).hasDerivAt
  exact hFd.mul (hgd.comp (h := T s) y hTd)

set_option maxHeartbeats 1000000 in
/-- **Lipschitz dependence of the second space derivatives on the data in `C²`, for all positive
times** (no loss as `t → 0`). For a smooth rate, bounds `M`, `B` and a time `τ'` there is `C`
such that two classical solutions bounded by `M` on `[0, t]`, `0 < t ≤ τ'`, with smooth bounded
data whose first derivatives are bounded by `B` and which differ by at most `δ` together with
their first two derivatives, satisfy `|∂ₓ²F₁ − ∂ₓ²F₂| ≤ Cδ`, `|∂ₓ²T₁ − ∂ₓ²T₂| ≤ Cδ` at time
`t`. -/
theorem stability_dSpace2_zero (hν : 0 < ν) (hg : ContDiff ℝ ∞ g) (M B τ' : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ τ' →
      ∀ (F₀ T₀ F₀' T₀' : ℝ → ℝ) (A τ₁ τ₂ : ℝ) (F₁ T₁ F₂ T₂ : ℝ → ℝ → ℝ),
      IsClassicalSolution ν g F₀ T₀ τ₁ F₁ T₁ → IsClassicalSolution ν g F₀' T₀' τ₂ F₂ T₂ →
      t < τ₁ → t < τ₂ →
      CbSmooth F₀ → CbSmooth T₀ → CbSmooth F₀' → CbSmooth T₀' →
      C1Data A B F₀ (deriv F₀) → C1Data A B T₀ (deriv T₀) →
      C1Data A B F₀' (deriv F₀') → C1Data A B T₀' (deriv T₀') →
      (∀ s ∈ Icc 0 t, ∀ X, |F₁ s X| ≤ M ∧ |T₁ s X| ≤ M ∧ |F₂ s X| ≤ M ∧ |T₂ s X| ≤ M) →
      ∀ δ : ℝ, (∀ X, |F₀ X - F₀' X| ≤ δ ∧ |T₀ X - T₀' X| ≤ δ ∧
        |deriv F₀ X - deriv F₀' X| ≤ δ ∧ |deriv T₀ X - deriv T₀' X| ≤ δ ∧
        |deriv (deriv F₀) X - deriv (deriv F₀') X| ≤ δ ∧
        |deriv (deriv T₀) X - deriv (deriv T₀') X| ≤ δ) →
      ∀ X, |dSpace2 F₁ t X - dSpace2 F₂ t X| ≤ C * δ ∧
        |dSpace2 T₁ t X - dSpace2 T₂ t X| ≤ C * δ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (mod_cast le_top)
  have hgc := hg1.continuous
  obtain ⟨C₀, hC₀, hstab⟩ := stability_const hν hg1 M τ'
  obtain ⟨C₁, hC₁, hstab1⟩ := stability_dSpace hν hg1 M τ'
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hgc M
  obtain ⟨Lg, hLg0, hLg⟩ := lipschitz_on_Icc_of_contDiff hg1 M
  have hg'i : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hg' : ContDiff ℝ 1 (deriv g) := hg'i.of_le (mod_cast le_top)
  obtain ⟨G', hG'0, hG'⟩ := exists_bound_on_Icc hg'.continuous M
  obtain ⟨Lg', hLg'0, hLg'⟩ := lipschitz_on_Icc_of_contDiff hg' M
  have hm : 0 < min ν 1 := lt_min hν one_pos
  set W := 2 * √τ' / √(π * min ν 1) with hW
  have hW0 : 0 ≤ W := by positivity
  set D := |B| + |M| * G * W with hD
  set L := G + |M| * Lg + 1 with hL
  set K₁ := 2 * C₀ * L with hK₁
  set C₁' := C₁ + 1 with hC₁'
  set K₂ := C₁' * G + D * (Lg * C₀) + C₀ * G' * D + |M| * (Lg' * C₀) * D + |M| * G' * C₁'
    with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨1 + K₂ * W, by positivity, ?_⟩
  intro t ht htτ F₀ T₀ F₀' T₀' A τ₁ τ₂ F₁ T₁ F₂ T₂ h₁ h₂ ht1 ht2 sF₀ sT₀ sF₀' sT₀'
    hF₁ hT₁ hF₂ hT₂ hM δ hδ
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0).1
  have e1F : F₁ 0 = F₀ := funext h₁.initial_F
  have e1T : T₁ 0 = T₀ := funext h₁.initial_T
  have e2F : F₂ 0 = F₀' := funext h₂.initial_F
  have e2T : T₂ 0 = T₀' := funext h₂.initial_T
  -- values and first derivatives
  have hval : ∀ s ∈ Icc 0 t, ∀ X, |F₁ s X - F₂ s X| ≤ C₀ * δ ∧ |T₁ s X - T₂ s X| ≤ C₀ * δ :=
    hstab t ht.le htτ F₀ T₀ F₀' T₀' τ₁ τ₂ F₁ T₁ F₂ T₂ h₁ h₂ ht1 ht2 hM δ
      (fun X => ⟨(hδ X).1, (hδ X).2.1⟩)
  have hder : ∀ s ∈ Icc 0 t, ∀ X, |dSpace F₁ s X - dSpace F₂ s X| ≤ C₁' * δ ∧
      |dSpace T₁ s X - dSpace T₂ s X| ≤ C₁' * δ := by
    intro s hs X
    have hCδ : 0 ≤ C₁ * δ := by positivity
    rcases hs.1.eq_or_lt with h0 | hpos
    · subst h0
      unfold dSpace
      rw [e1F, e2F, e1T, e2T]
      have := hδ X
      constructor
      · calc |deriv F₀ X - deriv F₀' X| ≤ δ := this.2.2.1
          _ ≤ C₁' * δ := by rw [hC₁']; nlinarith
      · calc |deriv T₀ X - deriv T₀' X| ≤ δ := this.2.2.2.1
          _ ≤ C₁' * δ := by rw [hC₁']; nlinarith
    · have := hstab1 s hpos (le_trans hs.2 htτ) F₀ T₀ F₀' T₀' (deriv F₀) (deriv T₀)
        (deriv F₀') (deriv T₀') A B τ₁ τ₂ F₁ T₁ F₂ T₂ h₁ h₂
        (lt_of_le_of_lt hs.2 ht1) (lt_of_le_of_lt hs.2 ht2) hF₁ hT₁ hF₂ hT₂
        (fun s' hs' X => hM s' ⟨hs'.1, le_trans hs'.2 hs.2⟩ X) δ
        (fun X => ⟨(hδ X).1, (hδ X).2.1, (hδ X).2.2.1, (hδ X).2.2.2.1⟩) X
      constructor
      · calc _ ≤ C₁ * δ := this.1
          _ ≤ C₁' * δ := by rw [hC₁']; nlinarith
      · calc _ ≤ C₁ * δ := this.2
          _ ≤ C₁' * δ := by rw [hC₁']; nlinarith
  -- bounds for the derivatives of each solution
  have hWs : ∀ s d' : ℝ, 0 ≤ s → s ≤ τ' → min ν 1 ≤ d' → 2 * √s / √(π * d') ≤ W := by
    intro s d' hs0 hs hd'
    rw [hW]
    apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
    exact Real.sqrt_le_sqrt (by nlinarith [pi_pos])
  have hBD : |B| ≤ D := by
    rw [hD]
    have : 0 ≤ |M| * G * W := by positivity
    linarith
  have dbound : ∀ {F₀ T₀ : ℝ → ℝ} {τ₃ : ℝ} {F T : ℝ → ℝ → ℝ},
      IsClassicalSolution ν g F₀ T₀ τ₃ F T → t < τ₃ → C1Data A B F₀ (deriv F₀) →
      C1Data A B T₀ (deriv T₀) → (∀ s ∈ Icc 0 t, ∀ X, |F s X| ≤ M ∧ |T s X| ≤ M) →
      ∀ s ∈ Icc 0 t, ∀ X, |dSpace F s X| ≤ D ∧ |dSpace T s X| ≤ D := by
    intro F₀ T₀ τ₃ F T hs htτ₃ hFd hTd hMs s hsI X
    have hF0 : F 0 = F₀ := funext hs.initial_F
    have hT0 : T 0 = T₀ := funext hs.initial_T
    rcases hsI.1.eq_or_lt with h0 | hs0
    · subst h0
      unfold dSpace
      rw [hF0, hT0]
      exact ⟨(hFd.bdd' X).trans ((le_abs_self B).trans hBD),
        (hTd.bdd' X).trans ((le_abs_self B).trans hBD)⟩
    have hst := hsI.2
    have hsτ₃ : s < τ₃ := lt_of_le_of_lt hst htτ₃
    obtain ⟨Ma, Mfa, Ha⟩ := hs.duhamelHyp_F0 hν hgc hs0 hsτ₃
    obtain ⟨Mb, Mfb, Hb⟩ := hs.duhamelHyp_T0 hgc hs0 hsτ₃
    have hsrc : ∀ s' ∈ Icc 0 s, ∀ y, |F s' y * g (T s' y)| ≤ M * G := by
      intro s' hs' y
      obtain ⟨m1, m2⟩ := hMs s' ⟨hs'.1, le_trans hs'.2 hst⟩ y
      rw [abs_mul]
      exact mul_le_mul m1 (hG _ m2) (abs_nonneg _) (le_trans (abs_nonneg _) m1)
    have HsF : SourceHyp s (M * G) (fun s' y => -(F s' y * g (T s' y))) :=
      ⟨(hs.react_cont hgc hsτ₃).neg, fun s' hs' y => by rw [abs_neg]; exact hsrc s' hs' y⟩
    have HsT : SourceHyp s (M * G) (fun s' y => F s' y * g (T s' y)) :=
      ⟨hs.react_cont hgc hsτ₃, hsrc⟩
    have bF := Ha.abs_dSpace_le HsF (hF0 ▸ hFd) hs0 le_rfl X
    have bT := Hb.abs_dSpace_le HsT (hT0 ▸ hTd) hs0 le_rfl X
    have hMG : M * G ≤ |M| * G := mul_le_mul_of_nonneg_right (le_abs_self M) hG0
    have w1 := hWs s ν hs0.le (le_trans hst htτ) (min_le_left _ _)
    have w2 := hWs s 1 hs0.le (le_trans hst htτ) (min_le_right _ _)
    have hMG0 : 0 ≤ |M| * G := by positivity
    constructor
    · calc |dSpace F s X| ≤ B + M * G * (2 * √s / √(π * ν)) := bF
        _ ≤ |B| + |M| * G * W := add_le_add (le_abs_self B)
            (le_trans (mul_le_mul_of_nonneg_right hMG (by positivity))
              (mul_le_mul_of_nonneg_left w1 hMG0))
    · calc |dSpace T s X| ≤ B + M * G * (2 * √s / √(π * 1)) := bT
        _ ≤ |B| + |M| * G * W := add_le_add (le_abs_self B)
            (le_trans (mul_le_mul_of_nonneg_right hMG (by positivity))
              (mul_le_mul_of_nonneg_left w2 hMG0))
  have hM₁ : ∀ s ∈ Icc 0 t, ∀ X, |F₁ s X| ≤ M ∧ |T₁ s X| ≤ M :=
    fun s hs X => ⟨(hM s hs X).1, (hM s hs X).2.1⟩
  have hM₂ : ∀ s ∈ Icc 0 t, ∀ X, |F₂ s X| ≤ M ∧ |T₂ s X| ≤ M :=
    fun s hs X => ⟨(hM s hs X).2.2.1, (hM s hs X).2.2.2⟩
  have db₁ := dbound h₁ ht1 hF₁ hT₁ hM₁
  have db₂ := dbound h₂ ht2 hF₂ hT₂ hM₂
  -- the reactions and their derivatives
  have hreact : ∀ s ∈ Icc 0 t, ∀ Y, |F₁ s Y * g (T₁ s Y) - F₂ s Y * g (T₂ s Y)| ≤ K₁ * δ := by
    intro s hs Y
    obtain ⟨m1, m2, m3, m4⟩ := hM s hs Y
    obtain ⟨v1, v2⟩ := hval s hs Y
    have e : F₁ s Y * g (T₁ s Y) - F₂ s Y * g (T₂ s Y) =
        (F₁ s Y - F₂ s Y) * g (T₁ s Y) + F₂ s Y * (g (T₁ s Y) - g (T₂ s Y)) := by ring
    rw [e]
    have hC₀0 : 0 ≤ C₀ := by linarith
    have k1 : |(F₁ s Y - F₂ s Y) * g (T₁ s Y)| ≤ C₀ * δ * G := by
      rw [abs_mul]; exact mul_le_mul v1 (hG _ m2) (abs_nonneg _) (by positivity)
    have k2 : |F₂ s Y * (g (T₁ s Y) - g (T₂ s Y))| ≤ |M| * (Lg * (C₀ * δ)) := by
      rw [abs_mul]
      exact mul_le_mul (le_trans m3 (le_abs_self M))
        (le_trans (hLg _ _ m2 m4) (mul_le_mul_of_nonneg_left v2 hLg0)) (abs_nonneg _)
        (abs_nonneg _)
    have k3 : C₀ * δ * G + |M| * (Lg * (C₀ * δ)) ≤ K₁ * δ := by
      have hCδ : 0 ≤ C₀ * δ := by positivity
      rw [hK₁]
      nlinarith [abs_nonneg M, mul_nonneg (abs_nonneg M) hLg0]
    calc _ ≤ |(F₁ s Y - F₂ s Y) * g (T₁ s Y)| + |F₂ s Y * (g (T₁ s Y) - g (T₂ s Y))| :=
          abs_add_le _ _
      _ ≤ K₁ * δ := by linarith
  have hreactX : ∀ s ∈ Icc 0 t, ∀ Y,
      |reactX g F₁ T₁ s Y - reactX g F₂ T₂ s Y| ≤ K₂ * δ := by
    intro s hs Y
    obtain ⟨m1, m2, m3, m4⟩ := hM s hs Y
    obtain ⟨v1, v2⟩ := hval s hs Y
    obtain ⟨w1, w2⟩ := hder s hs Y
    have hb := react_deriv_diff (hG _ m2) (hLg _ _ m2 m4) (hG' _ m2) (hG' _ m4)
      (hLg' _ _ m2 m4) (le_trans m3 (le_abs_self M)) (db₂ s hs Y).1 (db₁ s hs Y).2
      v1 v2 w1 w2 hLg0 hLg'0
    unfold reactX
    calc _ ≤ _ := hb
      _ = K₂ * δ := by rw [hK₂]; ring
  -- the Duhamel hypotheses for the differences
  obtain ⟨Ma, Mfa, Ha⟩ := h₁.duhamelHyp_T0 hgc ht ht1
  obtain ⟨Mb, Mfb, Hb⟩ := h₂.duhamelHyp_T0 hgc ht ht2
  obtain ⟨Mc, Mfc, Hc⟩ := h₁.duhamelHyp_F0 hν hgc ht ht1
  obtain ⟨Md, Mfd, Hd⟩ := h₂.duhamelHyp_F0 hν hgc ht ht2
  have HT := Ha.sub Hb
  have HF := Hc.sub Hd
  obtain ⟨⟨_, hX1⟩, hC1⟩ := reactX_xreg h₁ hν hg sF₀ sT₀ ht ht1
  obtain ⟨⟨_, hX2⟩, hC2⟩ := reactX_xreg h₂ hν hg sF₀' sT₀' ht ht2
  have hc1 := h₁.react_cont hgc ht1
  have hc2 := h₂.react_cont hgc ht2
  have HsT : SourceHyp t (K₁ * δ)
      (fun s y => F₁ s y * g (T₁ s y) - F₂ s y * g (T₂ s y)) := ⟨hc1.sub hc2, hreact⟩
  have HsT' : SourceHyp t (K₂ * δ)
      (fun s y => reactX g F₁ T₁ s y - reactX g F₂ T₂ s y) := ⟨hX1.cont.sub hX2.cont, hreactX⟩
  have hCT : SourceC1 t (fun s y => F₁ s y * g (T₁ s y) - F₂ s y * g (T₂ s y))
      (fun s y => reactX g F₁ T₁ s y - reactX g F₂ T₂ s y) :=
    ⟨fun s hs y => (hC1.deriv s hs y).sub (hC2.deriv s hs y)⟩
  have HsF : SourceHyp t (K₁ * δ)
      (fun s y => -(F₁ s y * g (T₁ s y)) - -(F₂ s y * g (T₂ s y))) := by
    refine ⟨hc1.neg.sub hc2.neg, fun s hs y => ?_⟩
    rw [show -(F₁ s y * g (T₁ s y)) - -(F₂ s y * g (T₂ s y)) =
      -(F₁ s y * g (T₁ s y) - F₂ s y * g (T₂ s y)) by ring, abs_neg]
    exact hreact s hs y
  have HsF' : SourceHyp t (K₂ * δ)
      (fun s y => -reactX g F₁ T₁ s y - -reactX g F₂ T₂ s y) := by
    refine ⟨hX1.cont.neg.sub hX2.cont.neg, fun s hs y => ?_⟩
    rw [show -reactX g F₁ T₁ s y - -reactX g F₂ T₂ s y =
      -(reactX g F₁ T₁ s y - reactX g F₂ T₂ s y) by ring, abs_neg]
    exact hreactX s hs y
  have hCF : SourceC1 t (fun s y => -(F₁ s y * g (T₁ s y)) - -(F₂ s y * g (T₂ s y)))
      (fun s y => -reactX g F₁ T₁ s y - -reactX g F₂ T₂ s y) :=
    ⟨fun s hs y => (hC1.deriv s hs y).neg.sub (hC2.deriv s hs y).neg⟩
  -- the data of the differences
  have dT : C1Data (A + A) δ ((fun s y => T₁ s y - T₂ s y) 0)
      (fun y => deriv T₀ y - deriv T₀' y) := by
    have e : (fun s y => T₁ s y - T₂ s y) 0 = fun y => T₀ y - T₀' y := by
      funext y; simp only [h₁.initial_T, h₂.initial_T]
    rw [e]; exact hT₁.sub hT₂ fun y => (hδ y).2.2.2.1
  have dF : C1Data (A + A) δ ((fun s y => F₁ s y - F₂ s y) 0)
      (fun y => deriv F₀ y - deriv F₀' y) := by
    have e : (fun s y => F₁ s y - F₂ s y) 0 = fun y => F₀ y - F₀' y := by
      funext y; simp only [h₁.initial_F, h₂.initial_F]
    rw [e]; exact hF₁.sub hF₂ fun y => (hδ y).2.2.1
  -- the free part: `∂ₓS(dt)ψ' = S(dt)ψ''`, bounded by `δ`
  have heat : ∀ {φ₁ φ₂ : ℝ → ℝ} (d' : ℝ), 0 < d' → CbSmooth φ₁ → CbSmooth φ₂ →
      (∀ y, |deriv φ₁ y - deriv φ₂ y| ≤ δ) →
      (∀ y, |deriv (deriv φ₁) y - deriv (deriv φ₂) y| ≤ δ) →
      ∀ X, |heatSGx (d' * t) (fun y => deriv φ₁ y - deriv φ₂ y) X| ≤ δ := by
    intro φ₁ φ₂ d' hd' s₁ s₂ hd1 hd2 X
    have c1 := s₁.derivative.smooth
    have c2 := s₂.derivative.smooth
    have c1' := s₁.derivative.derivative.smooth
    have c2' := s₂.derivative.derivative.smooth
    have hrw := heatSGx_eq_heatSG_deriv (T := d' * t)
      (φ := fun y => deriv φ₁ y - deriv φ₂ y)
      (φ' := fun y => deriv (deriv φ₁) y - deriv (deriv φ₂) y)
      (M₀ := δ) (M₁ := δ) (mul_pos hd' ht) (c1.continuous.sub c2.continuous)
      (fun y => (((contDiff_infty_iff_deriv.mp c1).1 y).hasDerivAt).sub
        (((contDiff_infty_iff_deriv.mp c2).1 y).hasDerivAt))
      (c1'.continuous.sub c2'.continuous).measurable hd1 hd2 X
    rw [hrw]
    exact abs_heatSG_le (c1'.continuous.sub c2'.continuous).aestronglyMeasurable hd2
      (mul_pos hd' ht).le X
  have hK2δ : 0 ≤ K₂ * δ := by positivity
  intro X
  constructor
  · have b := HF.dSpace2_eq HsF HsF' hCF dF ht le_rfl X
    rw [dSpace2_sub_eq (h₁.contDiffSpace_F t ⟨ht, ht1⟩) (h₂.contDiffSpace_F t ⟨ht, ht2⟩)] at b
    rw [b]
    have w := hWs t ν ht.le htτ (min_le_left _ _)
    have h1 := heat ν hν sF₀ sF₀' (fun y => (hδ y).2.2.1) (fun y => (hδ y).2.2.2.2.1) X
    have h2 := abs_duhOpX_le hν HsF' ht.le le_rfl X
    calc _ ≤ |heatSGx (ν * t) (fun y => deriv F₀ y - deriv F₀' y) X|
          + |duhOpX ν (fun s y => -reactX g F₁ T₁ s y - -reactX g F₂ T₂ s y) t X| :=
          abs_add_le _ _
      _ ≤ δ + K₂ * δ * (2 * √t / √(π * ν)) := add_le_add h1 h2
      _ ≤ δ + K₂ * δ * W := by gcongr
      _ = (1 + K₂ * W) * δ := by ring
  · have b := HT.dSpace2_eq HsT HsT' hCT dT ht le_rfl X
    rw [dSpace2_sub_eq (h₁.contDiffSpace_T t ⟨ht, ht1⟩) (h₂.contDiffSpace_T t ⟨ht, ht2⟩)] at b
    rw [b]
    have w := hWs t 1 ht.le htτ (min_le_right _ _)
    have h1 := heat 1 one_pos sT₀ sT₀' (fun y => (hδ y).2.2.2.1) (fun y => (hδ y).2.2.2.2.2) X
    have h2 := abs_duhOpX_le one_pos HsT' ht.le le_rfl X
    calc _ ≤ |heatSGx (1 * t) (fun y => deriv T₀ y - deriv T₀' y) X|
          + |duhOpX 1 (fun s y => reactX g F₁ T₁ s y - reactX g F₂ T₂ s y) t X| :=
          abs_add_le _ _
      _ ≤ δ + K₂ * δ * (2 * √t / √(π * 1)) := add_le_add h1 h2
      _ ≤ δ + K₂ * δ * W := by gcongr
      _ = (1 + K₂ * W) * δ := by ring

end Stab2


/-! ### Lipschitz continuity in time, uniformly in space -/

lemma TReg.time_lipschitz {τ₁ : ℝ} {u : ℝ → ℝ → ℝ} (h : TReg τ₁ 1 u) {t₁ : ℝ} (h0 : 0 < t₁)
    (h1 : t₁ < τ₁) :
    ∃ L, 0 ≤ L ∧ ∀ a ∈ Icc 0 t₁, ∀ b ∈ Icc 0 t₁, ∀ X, |u b X - u a X| ≤ L * |b - a| := by
  obtain ⟨_, ut, hd, hut⟩ := h
  obtain ⟨L, hL⟩ := hut.base.bdd h0 h1
  refine ⟨|L|, abs_nonneg _, fun a ha b hb X => ?_⟩
  have haI : a ∈ Ico 0 τ₁ := ⟨ha.1, lt_of_le_of_lt ha.2 h1⟩
  have hbI : b ∈ Ico 0 τ₁ := ⟨hb.1, lt_of_le_of_lt hb.2 h1⟩
  rw [integral_identity_of_hasDerivWithinAt (w := fun t => u t X) (wt := fun t => ut t X)
    (fun s hs => hd s hs X) (hut.base.time_continuousOn X) a haI b hbI]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := |L|)
    (f := fun t => ut t X) (fun s hs => by
      rw [Real.norm_eq_abs]
      exact (hL s (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb) hs) X).trans
        (le_abs_self L))
  rwa [Real.norm_eq_abs] at this

/-! ### Continuity in a parameter, uniformly in space -/

section Param

variable {Q : Type*} [TopologicalSpace Q]

/-- `(τ, θ) ↦ U_θ(τ, ·)` is continuous into the sup norm on `{0 ≤ τ < τ*(θ)}`: for `(τ, θ)` near
`(τ₀, θ₀)` with `τ ≥ 0`, `|U_θ(τ, X) − U_{θ₀}(τ₀, X)| ≤ ε` for all `X` at once. -/
def UnifContAt (τs : Q → EReal) (U : Q → ℝ → ℝ → ℝ) : Prop :=
  ∀ θ₀ (τ₀ : ℝ), 0 ≤ τ₀ → (τ₀ : EReal) < τs θ₀ → ∀ ε > 0,
    ∀ᶠ p in 𝓝[{p : ℝ × Q | 0 ≤ p.1}] (τ₀, θ₀), ∀ X, |U p.2 p.1 X - U θ₀ τ₀ X| ≤ ε

/-- Continuity in `(τ, θ)` uniformly in `X`, together with joint continuity in `(τ, X, θ)`, on
`{0 ≤ τ < τ*(θ)}`. -/
def JointCont (τs : Q → EReal) (U : Q → ℝ → ℝ → ℝ) : Prop :=
  UnifContAt τs U ∧ ContinuousOn (fun p : ℝ × ℝ × Q => U p.2.2 p.1 p.2.1)
    {p | 0 ≤ p.1 ∧ (p.1 : EReal) < τs p.2.2}

variable {τs : Q → EReal} {U V : Q → ℝ → ℝ → ℝ}

lemma unifContAt_of
    (hunif : ∀ θ₀ (τ' : ℝ), 0 ≤ τ' → (τ' : EReal) < τs θ₀ → ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀,
      ∀ s ∈ Icc 0 τ', ∀ X, |U θ s X - U θ₀ s X| ≤ ε)
    (hlip : ∀ θ₀ (τ' : ℝ), 0 < τ' → (τ' : EReal) < τs θ₀ → ∃ L, 0 ≤ L ∧
      ∀ a ∈ Icc 0 τ', ∀ b ∈ Icc 0 τ', ∀ X, |U θ₀ b X - U θ₀ a X| ≤ L * |b - a|) :
    UnifContAt τs U := by
  intro θ₀ τ₀ hτ₀0 hτ₀ ε hε
  obtain ⟨τ', h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hτ₀
  have h1' : τ₀ < τ' := EReal.coe_lt_coe_iff.mp h1
  have hτ'0 : 0 < τ' := lt_of_le_of_lt hτ₀0 h1'
  obtain ⟨L, hL0, hL⟩ := hlip θ₀ τ' hτ'0 h2
  have hfst : Tendsto (fun p : ℝ × Q => p.1) (𝓝[{p : ℝ × Q | 0 ≤ p.1}] (τ₀, θ₀)) (𝓝 τ₀) :=
    (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto (fun p : ℝ × Q => p.2) (𝓝[{p : ℝ × Q | 0 ≤ p.1}] (τ₀, θ₀)) (𝓝 θ₀) :=
    (continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds
  have e1 := hsnd.eventually (hunif θ₀ τ' hτ'0.le h2 (ε / 2) (half_pos hε))
  have e2 : ∀ᶠ p in 𝓝[{p : ℝ × Q | 0 ≤ p.1}] (τ₀, θ₀), p.1 < τ' :=
    hfst.eventually (eventually_lt_nhds h1')
  have hr : 0 < ε / (2 * (L + 1)) := by positivity
  have e3 : ∀ᶠ p in 𝓝[{p : ℝ × Q | 0 ≤ p.1}] (τ₀, θ₀), p.1 ∈ Metric.ball τ₀ (ε / (2 * (L + 1))) :=
    hfst.eventually (Metric.ball_mem_nhds τ₀ hr)
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with p hp1 hp2 hp3 hp4 X
  have hp40 : 0 ≤ p.1 := hp4
  rw [Metric.mem_ball, Real.dist_eq] at hp3
  have k1 := hp1 p.1 ⟨hp40, hp2.le⟩ X
  have k2 := hL τ₀ ⟨hτ₀0, h1'.le⟩ p.1 ⟨hp40, hp2.le⟩ X
  have k3 : L * |p.1 - τ₀| ≤ ε / 2 := by
    have e : ε / (2 * (L + 1)) * (L + 1) = ε / 2 := by field_simp
    have h3 : L * |p.1 - τ₀| ≤ L * (ε / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hp3.le hL0
    nlinarith
  calc |U p.2 p.1 X - U θ₀ τ₀ X|
      ≤ |U p.2 p.1 X - U θ₀ p.1 X| + |U θ₀ p.1 X - U θ₀ τ₀ X| := abs_sub_le _ _ _
    _ ≤ ε := by linarith

lemma continuousOn_of_unifContAt (h : UnifContAt τs U)
    (hX : ∀ θ₀ (τ₀ : ℝ), 0 ≤ τ₀ → (τ₀ : EReal) < τs θ₀ → Continuous (U θ₀ τ₀)) :
    ContinuousOn (fun p : ℝ × ℝ × Q => U p.2.2 p.1 p.2.1)
      {p | 0 ≤ p.1 ∧ (p.1 : EReal) < τs p.2.2} := by
  rintro ⟨τ₀, X₀, θ₀⟩ ⟨h0, h1⟩
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have hmap : Tendsto (fun p : ℝ × ℝ × Q => ((p.1, p.2.2) : ℝ × Q))
      (𝓝[{p : ℝ × ℝ × Q | 0 ≤ p.1 ∧ (p.1 : EReal) < τs p.2.2}] (τ₀, X₀, θ₀))
      (𝓝[{p : ℝ × Q | 0 ≤ p.1}] (τ₀, θ₀)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _).mono_left
        nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with p hp using hp.1
  have e1 := hmap.eventually (h θ₀ τ₀ h0 h1 (ε / 3) (by positivity))
  have hx : Tendsto (fun p : ℝ × ℝ × Q => p.2.1)
      (𝓝[{p : ℝ × ℝ × Q | 0 ≤ p.1 ∧ (p.1 : EReal) < τs p.2.2}] (τ₀, X₀, θ₀)) (𝓝 X₀) :=
    ((continuous_fst.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have e2 := (Metric.tendsto_nhds.mp (((hX θ₀ τ₀ h0 h1).tendsto X₀).comp hx)) (ε / 3)
    (by positivity)
  filter_upwards [e1, e2] with p hp1 hp2
  have k1 := hp1 p.2.1
  simp only [Function.comp_apply] at hp2
  rw [Real.dist_eq] at hp2 ⊢
  calc |U p.2.2 p.1 p.2.1 - U θ₀ τ₀ X₀|
      ≤ |U p.2.2 p.1 p.2.1 - U θ₀ τ₀ p.2.1| + |U θ₀ τ₀ p.2.1 - U θ₀ τ₀ X₀| := abs_sub_le _ _ _
    _ < ε := by linarith

lemma JointCont.congr (hopen : IsOpen {p : ℝ × Q | (p.1 : EReal) < τs p.2})
    (h : JointCont τs U)
    (heq : ∀ θ (τ : ℝ), 0 ≤ τ → (τ : EReal) < τs θ → ∀ X, V θ τ X = U θ τ X) :
    JointCont τs V := by
  refine ⟨fun θ₀ τ₀ hτ₀0 hτ₀ ε hε => ?_, h.2.congr fun p hp => heq p.2.2 p.1 hp.1 hp.2 p.2.1⟩
  have hmem : {p : ℝ × Q | (p.1 : EReal) < τs p.2} ∈ 𝓝[{p : ℝ × Q | 0 ≤ p.1}] (τ₀, θ₀) :=
    nhdsWithin_le_nhds (hopen.mem_nhds (show ((τ₀, θ₀) : ℝ × Q) ∈ _ from hτ₀))
  filter_upwards [h.1 θ₀ τ₀ hτ₀0 hτ₀ ε hε, hmem, self_mem_nhdsWithin] with p hp1 hp2 hp3 X
  rw [heq p.2 p.1 hp3 hp2 X, heq θ₀ τ₀ hτ₀0 hτ₀ X]
  exact hp1 X

end Param


/-! ### The solutions depend continuously on a parameter, up to the initial time -/

section ParamSol

variable {Q : Type*} [TopologicalSpace Q] {ν : ℝ} {g : ℝ → ℝ}
  {F₀ T₀ : Q → ℝ → ℝ} {τs : Q → EReal} {F T : Q → ℝ → ℝ → ℝ}

/-- Data depending continuously on the parameter in `C_b²`: the values and the first two
derivatives converge uniformly. -/
def DataCont2 (F₀ T₀ : Q → ℝ → ℝ) : Prop :=
  ∀ θ₀, ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ X,
    |F₀ θ X - F₀ θ₀ X| ≤ ε ∧ |T₀ θ X - T₀ θ₀ X| ≤ ε ∧
    |deriv (F₀ θ) X - deriv (F₀ θ₀) X| ≤ ε ∧ |deriv (T₀ θ) X - deriv (T₀ θ₀) X| ≤ ε ∧
    |deriv (deriv (F₀ θ)) X - deriv (deriv (F₀ θ₀)) X| ≤ ε ∧
    |deriv (deriv (T₀ θ)) X - deriv (deriv (T₀ θ₀)) X| ≤ ε

/-- Data depending continuously on the parameter in `C_b⁴` (the hypothesis of Lemma
`rc9:physical`): the values and the first four derivatives converge uniformly. -/
def DataCont4 (F₀ T₀ : Q → ℝ → ℝ) : Prop :=
  ∀ θ₀, ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ X, ∀ k ≤ 4,
    |iteratedDeriv k (F₀ θ) X - iteratedDeriv k (F₀ θ₀) X| ≤ ε ∧
    |iteratedDeriv k (T₀ θ) X - iteratedDeriv k (T₀ θ₀) X| ≤ ε

lemma DataCont4.cont2 (h : DataCont4 F₀ T₀) : DataCont2 F₀ T₀ := by
  intro θ₀ ε hε
  filter_upwards [h θ₀ ε hε] with θ hθ X
  have h0 := hθ X 0 (by norm_num)
  have h1 := hθ X 1 (by norm_num)
  have h2 := hθ X 2 (by norm_num)
  have e2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [iteratedDeriv_zero, iteratedDeriv_one, e2] at h0 h1 h2
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

set_option maxHeartbeats 1000000 in
/-- **Uniform convergence of the solutions and of their first two space derivatives** on
`[0, τ'] × ℝ`, `τ' < τ*(θ₀)`, as `θ → θ₀`, for data continuous in `C_b²`. -/
theorem param_unif (hν : 0 < ν) (hg : ContDiff ℝ ∞ g)
    (hmax : ∀ θ, IsMaxSol ν g (F₀ θ) (T₀ θ) (τs θ) (F θ) (T θ))
    (hdata : ∀ θ, CbSmooth (F₀ θ) ∧ CbSmooth (T₀ θ)) (hcont : DataCont2 F₀ T₀)
    (θ₀ : Q) {τ' : ℝ} (hτ'0 : 0 ≤ τ') (hτ' : (τ' : EReal) < τs θ₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 θ₀, (τ' : EReal) < τs θ ∧ ∀ s ∈ Icc 0 τ', ∀ X,
      |F θ s X - F θ₀ s X| ≤ ε ∧ |T θ s X - T θ₀ s X| ≤ ε ∧
      |dSpace (F θ) s X - dSpace (F θ₀) s X| ≤ ε ∧ |dSpace (T θ) s X - dSpace (T θ₀) s X| ≤ ε ∧
      |dSpace2 (F θ) s X - dSpace2 (F θ₀) s X| ≤ ε ∧
      |dSpace2 (T θ) s X - dSpace2 (T θ₀) s X| ≤ ε := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (mod_cast le_top)
  obtain ⟨τ₂, hτ₂, hsol₀⟩ := (hmax θ₀).exists_gt hτ'0 hτ'
  obtain ⟨M₁, hM₁⟩ := hsol₀.bounded τ' ⟨hτ'0, hτ₂⟩
  obtain ⟨δ₀, hδ₀, C, hC, hlsc⟩ := (hmax θ₀).lsc hν hg1 hτ'0 hτ'
  obtain ⟨AF, BF, hDF⟩ := (hdata θ₀).1.c1data
  obtain ⟨AT, BT, hDT⟩ := (hdata θ₀).2.c1data
  set A := max AF AT + 1 with hA
  set B := max BF BT + 1 with hB
  obtain ⟨C₁, hC₁, hstab1⟩ := stability_dSpace hν hg1 (M₁ + 1) τ'
  obtain ⟨C₂, hC₂, hstab2⟩ := stability_dSpace2_zero hν hg (M₁ + 1) B τ'
  set κ := C + C₁ + C₂ + 1 with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ]; linarith
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  set δ := min (δ₀ / 2) (e / κ) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδlt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδe : δ * κ ≤ e := by
    have h1 : δ ≤ e / κ := min_le_right _ _
    calc δ * κ ≤ e / κ * κ := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = e := by field_simp
  have hCδ : C * δ ≤ e := by rw [hκ] at hδe; nlinarith
  have hC₁δ : C₁ * δ ≤ e := by rw [hκ] at hδe; nlinarith
  have hC₂δ : C₂ * δ ≤ e := by rw [hκ] at hδe; nlinarith
  have hδ1 : δ ≤ e := by rw [hκ] at hδe; nlinarith
  have heε : e ≤ ε := min_le_left _ _
  have he1 : e ≤ 1 := min_le_right _ _
  filter_upwards [hcont θ₀ δ hδpos] with θ hθ
  obtain ⟨hτθ, hclose⟩ := hlsc (F₀ θ) (T₀ θ) (τs θ) (F θ) (T θ) (hmax θ) δ hδlt
    (fun X => ⟨(hθ X).1, (hθ X).2.1⟩)
  obtain ⟨τ₃, hτ₃, hsolθ⟩ := (hmax θ).exists_gt hτ'0 hτθ
  refine ⟨hτθ, ?_⟩
  have tri : ∀ a b : ℝ, |a| ≤ |a - b| + |b| := fun a b => by
    have := abs_add_le (a - b) b
    simpa using this
  -- a common bound for the two solutions
  have hMb : ∀ s ∈ Icc 0 τ', ∀ X, |F θ s X| ≤ M₁ + 1 ∧ |T θ s X| ≤ M₁ + 1 ∧
      |F θ₀ s X| ≤ M₁ + 1 ∧ |T θ₀ s X| ≤ M₁ + 1 := by
    intro s hs X
    obtain ⟨c1, c2⟩ := hclose s hs X
    obtain ⟨m1, m2⟩ := hM₁ s hs X
    have a1 := tri (F θ s X) (F θ₀ s X)
    have a2 := tri (T θ s X) (T θ₀ s X)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- common bounds for the data
  have hAF : AF ≤ A - 1 := by rw [hA]; linarith [le_max_left AF AT]
  have hAT : AT ≤ A - 1 := by rw [hA]; linarith [le_max_right AF AT]
  have hBF : BF ≤ B - 1 := by rw [hB]; linarith [le_max_left BF BT]
  have hBT : BT ≤ B - 1 := by rw [hB]; linarith [le_max_right BF BT]
  have dθ₀F : C1Data A B (F₀ θ₀) (deriv (F₀ θ₀)) :=
    ⟨hDF.cont, hDF.deriv, hDF.cont', fun y => by linarith [hDF.bdd y],
      fun y => by linarith [hDF.bdd' y]⟩
  have dθ₀T : C1Data A B (T₀ θ₀) (deriv (T₀ θ₀)) :=
    ⟨hDT.cont, hDT.deriv, hDT.cont', fun y => by linarith [hDT.bdd y],
      fun y => by linarith [hDT.bdd' y]⟩
  have dθF : C1Data A B (F₀ θ) (deriv (F₀ θ)) := by
    obtain ⟨a, b, h⟩ := (hdata θ).1.c1data
    refine ⟨h.cont, h.deriv, h.cont', fun y => ?_, fun y => ?_⟩
    · have a1 := tri (F₀ θ y) (F₀ θ₀ y)
      linarith [(hθ y).1, hDF.bdd y]
    · have a1 := tri (deriv (F₀ θ) y) (deriv (F₀ θ₀) y)
      linarith [(hθ y).2.2.1, hDF.bdd' y]
  have dθT : C1Data A B (T₀ θ) (deriv (T₀ θ)) := by
    obtain ⟨a, b, h⟩ := (hdata θ).2.c1data
    refine ⟨h.cont, h.deriv, h.cont', fun y => ?_, fun y => ?_⟩
    · have a1 := tri (T₀ θ y) (T₀ θ₀ y)
      linarith [(hθ y).2.1, hDT.bdd y]
    · have a1 := tri (deriv (T₀ θ) y) (deriv (T₀ θ₀) y)
      linarith [(hθ y).2.2.2.1, hDT.bdd' y]
  intro s hs X
  obtain ⟨c1, c2⟩ := hclose s hs X
  rcases hs.1.eq_or_lt with h0 | hpos
  · subst h0
    have i1 : F θ 0 = F₀ θ := funext hsolθ.initial_F
    have i2 : T θ 0 = T₀ θ := funext hsolθ.initial_T
    have i3 : F θ₀ 0 = F₀ θ₀ := funext hsol₀.initial_F
    have i4 : T θ₀ 0 = T₀ θ₀ := funext hsol₀.initial_T
    unfold dSpace dSpace2
    rw [i1, i2, i3, i4]
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hθ X
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have hsτ₃ : s < τ₃ := lt_of_le_of_lt hs.2 hτ₃
    have hsτ₂ : s < τ₂ := lt_of_le_of_lt hs.2 hτ₂
    have hMs : ∀ s' ∈ Icc 0 s, ∀ X, |F θ s' X| ≤ M₁ + 1 ∧ |T θ s' X| ≤ M₁ + 1 ∧
        |F θ₀ s' X| ≤ M₁ + 1 ∧ |T θ₀ s' X| ≤ M₁ + 1 :=
      fun s' hs' X => hMb s' ⟨hs'.1, hs'.2.trans hs.2⟩ X
    have k1 := hstab1 s hpos hs.2 (F₀ θ) (T₀ θ) (F₀ θ₀) (T₀ θ₀) (deriv (F₀ θ)) (deriv (T₀ θ))
      (deriv (F₀ θ₀)) (deriv (T₀ θ₀)) A B τ₃ τ₂ (F θ) (T θ) (F θ₀) (T θ₀) hsolθ hsol₀ hsτ₃ hsτ₂
      dθF dθT dθ₀F dθ₀T hMs δ
      (fun X => ⟨(hθ X).1, (hθ X).2.1, (hθ X).2.2.1, (hθ X).2.2.2.1⟩) X
    have k2 := hstab2 s hpos hs.2 (F₀ θ) (T₀ θ) (F₀ θ₀) (T₀ θ₀) A τ₃ τ₂ (F θ) (T θ) (F θ₀)
      (T θ₀) hsolθ hsol₀ hsτ₃ hsτ₂ (hdata θ).1 (hdata θ).2 (hdata θ₀).1 (hdata θ₀).2
      dθF dθT dθ₀F dθ₀T hMs δ hθ X
    exact ⟨by linarith, by linarith, by linarith [k1.1], by linarith [k1.2],
      by linarith [k2.1], by linarith [k2.2]⟩

/-- The time derivative from the right: `∂_τu(τ, X)` for `τ > 0`, and the right derivative at
`τ = 0`. -/
noncomputable def dTimeR (u : ℝ → ℝ → ℝ) (τ X : ℝ) : ℝ := derivWithin (fun t => u t X) (Ici 0) τ

/-- **The equations hold up to the initial time**, the time derivative being taken from the
right at `τ = 0`. -/
lemma pde_up_to_zero {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hν : 0 < ν) (hg : ContDiff ℝ ∞ g)
    (hF₀ : CbSmooth F₀) (hT₀ : CbSmooth T₀) {t : ℝ} (ht : t ∈ Ico 0 τmax) (X : ℝ) :
    HasDerivWithinAt (fun s => F s X) (ν * dSpace2 F t X - F t X * g (T t X)) (Ici 0) t ∧
    HasDerivWithinAt (fun s => T s X) (dSpace2 T t X + F t X * g (T t X)) (Ici 0) t := by
  have h1 := fuel_time_deriv hsol hν hg hF₀ hT₀ t ht X
  have h2 := temp_time_deriv hsol hν hg hF₀ hT₀ t ht X
  rw [xD_two] at h1 h2
  have e : Ico (0 : ℝ) τmax = Ici 0 ∩ Iio τmax := Ici_inter_Iio.symm
  rw [e, hasDerivWithinAt_inter (Iio_mem_nhds ht.2)] at h1 h2
  exact ⟨h1, h2⟩

set_option maxHeartbeats 1000000 in
/-- **Continuous dependence on a parameter, up to the initial time and uniformly in space**
(Lemma `rc9:physical`). Let smooth bounded data depend on a parameter `θ` continuously in `C_b²`
and let `(τ*(θ), F_θ, T_θ)` be maximal solutions. Then `{(τ, θ) : τ < τ*(θ)}` is open, and
`(F, T)`, `∂_X(F, T)`, `∂_X²(F, T)`, `∂_τ(F, T)` are continuous functions of `(τ, X, θ)` on
`{0 ≤ τ < τ*(θ)}`, uniformly in `X`. -/
theorem maxSol_param_smooth (hν : 0 < ν) (hg : ContDiff ℝ ∞ g)
    (hmax : ∀ θ, IsMaxSol ν g (F₀ θ) (T₀ θ) (τs θ) (F θ) (T θ))
    (hdata : ∀ θ, CbSmooth (F₀ θ) ∧ CbSmooth (T₀ θ)) (hcont : DataCont2 F₀ T₀) :
    IsOpen {p : ℝ × Q | (p.1 : EReal) < τs p.2} ∧
    JointCont τs F ∧ JointCont τs T ∧
    JointCont τs (fun θ => dSpace (F θ)) ∧ JointCont τs (fun θ => dSpace (T θ)) ∧
    JointCont τs (fun θ => dSpace2 (F θ)) ∧ JointCont τs (fun θ => dSpace2 (T θ)) ∧
    JointCont τs (fun θ => dTimeR (F θ)) ∧ JointCont τs (fun θ => dTimeR (T θ)) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (mod_cast le_top)
  have hopen : IsOpen {p : ℝ × Q | (p.1 : EReal) < τs p.2} :=
    (maxSol_param hν hg1 hmax (fun θ₀ ε hε => (hcont θ₀ ε hε).mono
      fun θ h X => ⟨(h X).1, (h X).2.1⟩)).1
  -- regularity of each solution
  have hreg : ∀ θ (τ' : ℝ), 0 < τ' → (τ' : EReal) < τs θ → ∃ τ₂, τ' < τ₂ ∧
      TReg τ₂ 1 (F θ) ∧ TReg τ₂ 1 (T θ) := by
    intro θ τ' h0 h
    obtain ⟨τ₂, hτ₂, hsol⟩ := (hmax θ).exists_gt h0.le h
    exact ⟨τ₂, hτ₂, treg_solution hsol hν hg (hdata θ).1 (hdata θ).2 1⟩
  -- a function built from the solution that converges uniformly is jointly continuous
  have build : ∀ (U : Q → ℝ → ℝ → ℝ),
      (∀ θ₀ (τ' : ℝ), 0 ≤ τ' → (τ' : EReal) < τs θ₀ → ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀,
        ∀ s ∈ Icc 0 τ', ∀ X, |U θ s X - U θ₀ s X| ≤ ε) →
      (∀ θ (τ₂ : ℝ), TReg τ₂ 1 (F θ) → TReg τ₂ 1 (T θ) → TReg τ₂ 1 (U θ)) →
      JointCont τs U := by
    intro U hunif hT
    have hlip : ∀ θ₀ (τ' : ℝ), 0 < τ' → (τ' : EReal) < τs θ₀ → ∃ L, 0 ≤ L ∧
        ∀ a ∈ Icc 0 τ', ∀ b ∈ Icc 0 τ', ∀ X, |U θ₀ b X - U θ₀ a X| ≤ L * |b - a| := by
      intro θ₀ τ' h0 h
      obtain ⟨τ₂, hτ₂, hF, hTT⟩ := hreg θ₀ τ' h0 h
      exact (hT θ₀ τ₂ hF hTT).time_lipschitz h0 hτ₂
    have hU := unifContAt_of hunif hlip
    refine ⟨hU, continuousOn_of_unifContAt hU fun θ₀ τ₀ h0 h => ?_⟩
    obtain ⟨τ', h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have h1' : τ₀ < τ' := EReal.coe_lt_coe_iff.mp h1
    obtain ⟨τ₂, hτ₂, hF, hTT⟩ := hreg θ₀ τ' (lt_of_le_of_lt h0 h1') h2
    obtain ⟨M, H⟩ := ((hT θ₀ τ₂ hF hTT).base τ' (lt_of_le_of_lt h0 h1') hτ₂ 0).base
    exact H.slice_cont ⟨h0, h1'.le⟩
  have hu : ∀ θ₀ (τ' : ℝ), 0 ≤ τ' → (τ' : EReal) < τs θ₀ → ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀,
      ∀ s ∈ Icc 0 τ', ∀ X,
      |F θ s X - F θ₀ s X| ≤ ε ∧ |T θ s X - T θ₀ s X| ≤ ε ∧
      |dSpace (F θ) s X - dSpace (F θ₀) s X| ≤ ε ∧ |dSpace (T θ) s X - dSpace (T θ₀) s X| ≤ ε ∧
      |dSpace2 (F θ) s X - dSpace2 (F θ₀) s X| ≤ ε ∧
      |dSpace2 (T θ) s X - dSpace2 (T θ₀) s X| ≤ ε := fun θ₀ τ' h0 h ε hε =>
    (param_unif hν hg hmax hdata hcont θ₀ h0 h hε).mono fun θ hθ => hθ.2
  -- the reaction term converges uniformly
  have hreactU : ∀ θ₀ (τ' : ℝ), 0 ≤ τ' → (τ' : EReal) < τs θ₀ → ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀,
      ∀ s ∈ Icc 0 τ', ∀ X,
        |F θ s X * g (T θ s X) - F θ₀ s X * g (T θ₀ s X)| ≤ ε := by
    intro θ₀ τ' h0 h ε hε
    obtain ⟨τ₂, hτ₂, hsol₀⟩ := (hmax θ₀).exists_gt h0 h
    obtain ⟨M₁, hM₁⟩ := hsol₀.bounded τ' ⟨h0, hτ₂⟩
    obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hg1.continuous (|M₁| + 1)
    obtain ⟨Lg, hLg0, hLg⟩ := lipschitz_on_Icc_of_contDiff hg1 (|M₁| + 1)
    set κ := G + (|M₁| + 1) * Lg + 1 with hκ
    have hκ0 : 0 < κ := by positivity
    filter_upwards [hu θ₀ τ' h0 h (min 1 (ε / κ)) (lt_min one_pos (by positivity))]
      with θ hθ s hs X
    obtain ⟨c1, c2, -⟩ := hθ s hs X
    obtain ⟨m1, m2⟩ := hM₁ s hs X
    have e1 : min 1 (ε / κ) ≤ 1 := min_le_left _ _
    have e2 : min 1 (ε / κ) ≤ ε / κ := min_le_right _ _
    have hεκ : 0 ≤ ε / κ := by positivity
    have tri : |T θ s X| ≤ |T θ s X - T θ₀ s X| + |T θ₀ s X| := by
      have := abs_add_le (T θ s X - T θ₀ s X) (T θ₀ s X)
      simpa using this
    have b1 : |T θ s X| ≤ |M₁| + 1 := by linarith [le_abs_self M₁]
    have b2 : |T θ₀ s X| ≤ |M₁| + 1 := by linarith [le_abs_self M₁]
    have b3 : |F θ₀ s X| ≤ |M₁| + 1 := by linarith [le_abs_self M₁]
    have e : F θ s X * g (T θ s X) - F θ₀ s X * g (T θ₀ s X) =
        (F θ s X - F θ₀ s X) * g (T θ s X) + F θ₀ s X * (g (T θ s X) - g (T θ₀ s X)) := by ring
    rw [e]
    have k1 : |(F θ s X - F θ₀ s X) * g (T θ s X)| ≤ ε / κ * G := by
      rw [abs_mul]
      exact mul_le_mul (c1.trans e2) (hG _ b1) (abs_nonneg _) hεκ
    have k2 : |F θ₀ s X * (g (T θ s X) - g (T θ₀ s X))| ≤ (|M₁| + 1) * (Lg * (ε / κ)) := by
      rw [abs_mul]
      exact mul_le_mul b3 ((hLg _ _ b1 b2).trans (mul_le_mul_of_nonneg_left (c2.trans e2) hLg0))
        (abs_nonneg _) (by positivity)
    have k3 : ε / κ * G + (|M₁| + 1) * (Lg * (ε / κ)) ≤ ε := by
      have h3 : ε / κ * G + (|M₁| + 1) * (Lg * (ε / κ)) = ε / κ * (G + (|M₁| + 1) * Lg) := by
        ring
      have h4 : ε / κ * (G + (|M₁| + 1) * Lg) ≤ ε / κ * κ :=
        mul_le_mul_of_nonneg_left (by rw [hκ]; linarith) hεκ
      have h5 : ε / κ * κ = ε := by field_simp
      linarith
    calc _ ≤ |(F θ s X - F θ₀ s X) * g (T θ s X)|
          + |F θ₀ s X * (g (T θ s X) - g (T θ₀ s X))| := abs_add_le _ _
      _ ≤ ε := by linarith
  -- the six space functions
  have jF : JointCont τs F := build F
    (fun θ₀ τ' h0 h ε hε => (hu θ₀ τ' h0 h ε hε).mono fun θ hθ s hs X => (hθ s hs X).1)
    (fun θ τ₂ hF _ => hF)
  have jT : JointCont τs T := build T
    (fun θ₀ τ' h0 h ε hε => (hu θ₀ τ' h0 h ε hε).mono fun θ hθ s hs X => (hθ s hs X).2.1)
    (fun θ τ₂ _ hT => hT)
  have jFx : JointCont τs (fun θ => dSpace (F θ)) := build (fun θ => dSpace (F θ))
    (fun θ₀ τ' h0 h ε hε => (hu θ₀ τ' h0 h ε hε).mono fun θ hθ s hs X => (hθ s hs X).2.2.1)
    (fun θ τ₂ hF _ => hF.dxT)
  have jTx : JointCont τs (fun θ => dSpace (T θ)) := build (fun θ => dSpace (T θ))
    (fun θ₀ τ' h0 h ε hε => (hu θ₀ τ' h0 h ε hε).mono fun θ hθ s hs X => (hθ s hs X).2.2.2.1)
    (fun θ τ₂ _ hT => hT.dxT)
  have x2F : ∀ θ (τ₂ : ℝ), TReg τ₂ 1 (F θ) → TReg τ₂ 1 (dSpace2 (F θ)) := fun θ τ₂ hF =>
    (hF.xDT 2).congr fun s _ y => (xD_two (F θ) s y).symm
  have x2T : ∀ θ (τ₂ : ℝ), TReg τ₂ 1 (T θ) → TReg τ₂ 1 (dSpace2 (T θ)) := fun θ τ₂ hT =>
    (hT.xDT 2).congr fun s _ y => (xD_two (T θ) s y).symm
  have jFxx : JointCont τs (fun θ => dSpace2 (F θ)) := build (fun θ => dSpace2 (F θ))
    (fun θ₀ τ' h0 h ε hε => (hu θ₀ τ' h0 h ε hε).mono
      fun θ hθ s hs X => (hθ s hs X).2.2.2.2.1)
    (fun θ τ₂ hF _ => x2F θ τ₂ hF)
  have jTxx : JointCont τs (fun θ => dSpace2 (T θ)) := build (fun θ => dSpace2 (T θ))
    (fun θ₀ τ' h0 h ε hε => (hu θ₀ τ' h0 h ε hε).mono
      fun θ hθ s hs X => (hθ s hs X).2.2.2.2.2)
    (fun θ τ₂ _ hT => x2T θ τ₂ hT)
  -- the right sides of the equations
  have jtF : JointCont τs (fun θ s X => ν * dSpace2 (F θ) s X - F θ s X * g (T θ s X)) := by
    refine build _ (fun θ₀ τ' h0 h ε hε => ?_)
      (fun θ τ₂ hF hT => ((x2F θ τ₂ hF).const_mul ν).sub (hF.mul (hT.comp hg)))
    filter_upwards [hu θ₀ τ' h0 h (ε / (2 * (ν + 1))) (by positivity),
      hreactU θ₀ τ' h0 h (ε / 2) (half_pos hε)] with θ h1 h2 s hs X
    have a1 := (h1 s hs X).2.2.2.2.1
    have a2 := h2 s hs X
    have e : ν * dSpace2 (F θ) s X - F θ s X * g (T θ s X)
        - (ν * dSpace2 (F θ₀) s X - F θ₀ s X * g (T θ₀ s X))
        = ν * (dSpace2 (F θ) s X - dSpace2 (F θ₀) s X)
          - (F θ s X * g (T θ s X) - F θ₀ s X * g (T θ₀ s X)) := by ring
    rw [e]
    have a3 : |ν * (dSpace2 (F θ) s X - dSpace2 (F θ₀) s X)| ≤ ν * (ε / (2 * (ν + 1))) := by
      rw [abs_mul, abs_of_pos hν]
      exact mul_le_mul_of_nonneg_left a1 hν.le
    have a4 : ν * (ε / (2 * (ν + 1))) ≤ ε / 2 := by
      have e' : ε / (2 * (ν + 1)) * (ν + 1) = ε / 2 := by field_simp
      have hpos : 0 ≤ ε / (2 * (ν + 1)) := by positivity
      nlinarith
    calc _ ≤ |ν * (dSpace2 (F θ) s X - dSpace2 (F θ₀) s X)|
          + |F θ s X * g (T θ s X) - F θ₀ s X * g (T θ₀ s X)| := abs_sub _ _
      _ ≤ ε := by linarith
  have jtT : JointCont τs (fun θ s X => dSpace2 (T θ) s X + F θ s X * g (T θ s X)) := by
    refine build _ (fun θ₀ τ' h0 h ε hε => ?_)
      (fun θ τ₂ hF hT => (x2T θ τ₂ hT).add (hF.mul (hT.comp hg)))
    filter_upwards [hu θ₀ τ' h0 h (ε / 2) (half_pos hε),
      hreactU θ₀ τ' h0 h (ε / 2) (half_pos hε)] with θ h1 h2 s hs X
    have a1 := (h1 s hs X).2.2.2.2.2
    have a2 := h2 s hs X
    have e : dSpace2 (T θ) s X + F θ s X * g (T θ s X)
        - (dSpace2 (T θ₀) s X + F θ₀ s X * g (T θ₀ s X))
        = (dSpace2 (T θ) s X - dSpace2 (T θ₀) s X)
          + (F θ s X * g (T θ s X) - F θ₀ s X * g (T θ₀ s X)) := by ring
    rw [e]
    calc _ ≤ |dSpace2 (T θ) s X - dSpace2 (T θ₀) s X|
          + |F θ s X * g (T θ s X) - F θ₀ s X * g (T θ₀ s X)| := abs_add_le _ _
      _ ≤ ε := by linarith
  -- the time derivatives equal the right sides, up to the initial time
  have hpde : ∀ θ (τ : ℝ), 0 ≤ τ → (τ : EReal) < τs θ → ∀ X,
      dTimeR (F θ) τ X = ν * dSpace2 (F θ) τ X - F θ τ X * g (T θ τ X) ∧
      dTimeR (T θ) τ X = dSpace2 (T θ) τ X + F θ τ X * g (T θ τ X) := by
    intro θ τ h0 h X
    obtain ⟨τ₂, hτ₂, hsol⟩ := (hmax θ).exists_gt h0 h
    obtain ⟨p1, p2⟩ := pde_up_to_zero hsol hν hg (hdata θ).1 (hdata θ).2 ⟨h0, hτ₂⟩ X
    exact ⟨p1.derivWithin (uniqueDiffOn_Ici 0 τ h0), p2.derivWithin (uniqueDiffOn_Ici 0 τ h0)⟩
  exact ⟨hopen, jF, jT, jFx, jTx, jFxx, jTxx,
    jtF.congr hopen fun θ τ h0 h X => (hpde θ τ h0 h X).1,
    jtT.congr hopen fun θ τ h0 h X => (hpde θ τ h0 h X).2⟩

end ParamSol

/-! ### The statement for the data of Theorem A -/

lemma contDiff_infty_expPow (ρ : ℕ) : ContDiff ℝ ∞ (expPow ρ) := by
  show ContDiff ℝ ∞ (fun T : ℝ => Real.exp (T ^ ρ))
  exact Real.contDiff_exp.comp (contDiff_id.pow ρ)

lemma CbSmooth.of_admissible {u : ℝ → ℝ} (h : IsAdmissibleDatum u) : CbSmooth u := by
  have hs : ∀ k : ℕ, HasCompactSupport (iteratedDeriv k u) := by
    intro k
    induction k with
    | zero => rw [iteratedDeriv_zero]; exact h.compactSupport
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  refine ⟨h.smooth, fun k => ?_⟩
  have hc : Continuous (iteratedDeriv k u) :=
    h.smooth.continuous_iteratedDeriv k (mod_cast le_top)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (hs k)
  exact ⟨C, fun x => by simpa using hC x⟩

/-- **Lemma `rc9:physical` (standard facts).** For `ν > 0`, an integer `ρ` and smooth, compactly
supported, even, nonnegative data there are `τ* ∈ (0, ∞]` and a solution `(F, T)` on `[0, τ*)`
which is `C^∞` on `[0, τ*) × ℝ` and bounded with all its derivatives on `[0, τ'] × ℝ` for every
`τ' < τ*`; the equations hold up to the initial time; every classical solution with the same data
is a restriction of it; it is even, `0 ≤ F ≤ sup F₀`, `T ≥ 0`; and if `τ* < ∞` then `T` is
unbounded. -/
theorem rc9_physical_full (ρ : ℕ) {ν : ℝ} (hν : 0 < ν) {F₀ T₀ : ℝ → ℝ}
    (hF₀ : IsAdmissibleDatum F₀) (hT₀ : IsAdmissibleDatum T₀) :
    ∃ (τs : EReal) (F T : ℝ → ℝ → ℝ), IsMaxSol ν (expPow ρ) F₀ T₀ τs F T ∧
      (∀ τ : ℝ, 0 < τ → (τ : EReal) ≤ τs →
        ContDiffOn ℝ ∞ (Function.uncurry F) (Ico 0 τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (Function.uncurry T) (Ico 0 τ ×ˢ univ) ∧
        ∀ τ' : ℝ, 0 < τ' → τ' < τ → ∀ n : ℕ, ∃ C, ∀ p ∈ Icc 0 τ' ×ˢ (univ : Set ℝ),
          ‖iteratedFDerivWithin ℝ n (Function.uncurry F) (Ico 0 τ ×ˢ univ) p‖ ≤ C ∧
          ‖iteratedFDerivWithin ℝ n (Function.uncurry T) (Ico 0 τ ×ˢ univ) p‖ ≤ C) ∧
      (∀ t : ℝ, 0 ≤ t → (t : EReal) < τs → ∀ X,
        HasDerivWithinAt (fun s => F s X)
          (ν * dSpace2 F t X - F t X * expPow ρ (T t X)) (Ici 0) t ∧
        HasDerivWithinAt (fun s => T s X)
          (dSpace2 T t X + F t X * expPow ρ (T t X)) (Ici 0) t) ∧
      (∀ (τ : ℝ) (F' T' : ℝ → ℝ → ℝ), IsClassicalSolution ν (expPow ρ) F₀ T₀ τ F' T' →
        (τ : EReal) ≤ τs ∧ ∀ t ∈ Ico 0 τ, ∀ X, F' t X = F t X ∧ T' t X = T t X) ∧
      (∀ t : ℝ, 0 ≤ t → (t : EReal) < τs → ∀ X, F t (-X) = F t X ∧ T t (-X) = T t X ∧
        0 ≤ F t X ∧ 0 ≤ T t X ∧ ∀ M : ℝ, (∀ x, F₀ x ≤ M) → F t X ≤ M) ∧
      (τs ≠ ⊤ → ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ (t : EReal) < τs ∧ ∃ X, M < T t X) := by
  have hg := contDiff_infty_expPow ρ
  have hg1 : ContDiff ℝ 1 (expPow ρ) := hg.of_le (mod_cast le_top)
  have hg0 : ∀ y, 0 ≤ expPow ρ y := fun y => (expPow_pos ρ y).le
  have sF := CbSmooth.of_admissible hF₀
  have sT := CbSmooth.of_admissible hT₀
  obtain ⟨AF, BF, dF⟩ := sF.c1data
  obtain ⟨AT, BT, dT⟩ := sT.c1data
  have dF' : C1Data (max AF AT) (max BF BT) F₀ (deriv F₀) :=
    ⟨dF.cont, dF.deriv, dF.cont', fun y => (dF.bdd y).trans (le_max_left _ _),
      fun y => (dF.bdd' y).trans (le_max_left _ _)⟩
  have dT' : C1Data (max AF AT) (max BF BT) T₀ (deriv T₀) :=
    ⟨dT.cont, dT.deriv, dT.cont', fun y => (dT.bdd y).trans (le_max_right _ _),
      fun y => (dT.bdd' y).trans (le_max_right _ _)⟩
  obtain ⟨τs, F, T, hmaxs, huniq, hbnd, hblow, heven⟩ :=
    physical_flow hν hg1 hg0 dF' dT' hF₀.nonneg hT₀.nonneg
  refine ⟨τs, F, T, hmaxs, fun τ hτ0 hτ => ?_, fun t ht0 ht X => ?_, huniq,
    fun t ht0 ht X => ?_, hblow⟩
  · exact smooth_solution (hmaxs.sol τ hτ0 hτ) hν hg sF sT
  · obtain ⟨t₂, ht₂, hs⟩ := hmaxs.exists_gt ht0 ht
    exact pde_up_to_zero hs hν hg sF sT ⟨ht0, ht₂⟩ X
  · obtain ⟨t₂, ht₂, hs⟩ := hmaxs.exists_gt ht0 ht
    obtain ⟨b1, -, b3⟩ := hbnd t ht0 ht X
    have he := heven hF₀.even hT₀.even t ht0 ht X
    exact ⟨he.1, he.2, b1, b3,
      fun M hM => hs.fuel_le hν.le hg0 hF₀.nonneg hM t ⟨ht0, ht₂⟩ X⟩

/-- **Lemma `rc9:physical`, dependence on a parameter.** If smooth, compactly supported, even,
nonnegative data depend on a parameter `θ` (in any topological space) continuously in `C_b⁴`,
then `{(τ, θ) : τ < τ*(θ)}` is open and `(F, T)`, `∂_X(F, T)`, `∂_X²(F, T)`, `∂_τ(F, T)` are
continuous functions of `(τ, X, θ)` on `{0 ≤ τ < τ*(θ)}`, uniformly in `X`. -/
theorem rc9_physical_param {Q : Type*} [TopologicalSpace Q] (ρ : ℕ) {ν : ℝ} (hν : 0 < ν)
    {F₀ T₀ : Q → ℝ → ℝ} {τs : Q → EReal} {F T : Q → ℝ → ℝ → ℝ}
    (hdata : ∀ θ, IsAdmissibleDatum (F₀ θ) ∧ IsAdmissibleDatum (T₀ θ))
    (hmax : ∀ θ, IsMaxSol ν (expPow ρ) (F₀ θ) (T₀ θ) (τs θ) (F θ) (T θ))
    (hcont : DataCont4 F₀ T₀) :
    IsOpen {p : ℝ × Q | (p.1 : EReal) < τs p.2} ∧
    JointCont τs F ∧ JointCont τs T ∧
    JointCont τs (fun θ => dSpace (F θ)) ∧ JointCont τs (fun θ => dSpace (T θ)) ∧
    JointCont τs (fun θ => dSpace2 (F θ)) ∧ JointCont τs (fun θ => dSpace2 (T θ)) ∧
    JointCont τs (fun θ => dTimeR (F θ)) ∧ JointCont τs (fun θ => dTimeR (T θ)) :=
  maxSol_param_smooth hν (contDiff_infty_expPow ρ) hmax
    (fun θ => ⟨CbSmooth.of_admissible (hdata θ).1, CbSmooth.of_admissible (hdata θ).2⟩)
    hcont.cont2

end Smooth

end ThermoBlowup
