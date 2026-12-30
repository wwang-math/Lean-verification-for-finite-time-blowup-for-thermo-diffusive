/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Tools for Lemma `zonev3:C1`: weighted backward estimates

* `weighted_backward`: the scalar estimate in the relative norm determined by a positive,
  decreasing solution `W` of the homogeneous equation `W'' = QW`. If `Ψ'' = QΨ + H`, `Ψ(Z) = 0`
  and `|H| ≤ hW`, then `|Ψ| ≤ (Z - η)kW` and `|Ψ'| ≤ (1 + K(Z - η))kW` with
  `k = |Ψ'(Z)|/W(Z) + h(Z - η)`. The proof is the reduction of order `Ψ = Wχ`,
  `(W²χ')' = WH`; it is the paper's backward Green kernel `W(η)W(t)∫_η^t W⁻²` written as two
  integrations.
* `backward_linear_bound`: `Υ'' = eΥ' + g`, `Υ(Z) = 0`, `|e|(Z - lo) ≤ 1/2`, `|g| ≤ G` give
  `|Υ'| ≤ 2(|Υ'(Z)| + G(Z - lo))` and `|Υ| ≤ 2(Z - lo)(|Υ'(Z)| + G(Z - lo))`.
-/
import ThermoBlowup.ZoneTransfer

open Real Set Filter Topology

namespace ThermoBlowup

/-- **The weighted backward estimate.** -/
theorem weighted_backward {W W₁ Q Ψ Ψ₁ H : ℝ → ℝ} {lo Z K h : ℝ} (hloZ : lo ≤ Z)
    (hW : ∀ t ∈ Icc lo Z, 0 < W t) (hWd : ∀ t ∈ Icc lo Z, HasDerivAt W (W₁ t) t)
    (hW₁d : ∀ t ∈ Icc lo Z, HasDerivAt W₁ (Q t * W t) t)
    (hWanti : ∀ t ∈ Icc lo Z, ∀ v ∈ Icc t Z, W v ≤ W t)
    (hW₁ : ∀ t ∈ Icc lo Z, |W₁ t| ≤ K * W t)
    (hΨd : ∀ t ∈ Icc lo Z, HasDerivAt Ψ (Ψ₁ t) t)
    (hΨ₁d : ∀ t ∈ Icc lo Z, HasDerivAt Ψ₁ (Q t * Ψ t + H t) t)
    (hΨZ : Ψ Z = 0) (hh : 0 ≤ h) (hH : ∀ t ∈ Icc lo Z, |H t| ≤ h * W t) :
    ∀ η ∈ Icc lo Z, |Ψ η| ≤ (Z - η) * (|Ψ₁ Z| / W Z + h * (Z - η)) * W η ∧
      |Ψ₁ η| ≤ (1 + K * (Z - η)) * (|Ψ₁ Z| / W Z + h * (Z - η)) * W η := by
  intro η hη
  have hZmem : Z ∈ Icc lo Z := ⟨hloZ, le_rfl⟩
  have hsub : ∀ t ∈ Icc η Z, t ∈ Icc lo Z := fun t ht => ⟨hη.1.trans ht.1, ht.2⟩
  have hWZ := hW Z hZmem
  -- the Wronskian-type quantity `ω = WΨ' - W'Ψ`, with `ω' = WH`
  set ω : ℝ → ℝ := fun t => W t * Ψ₁ t - W₁ t * Ψ t with hω
  have hωd : ∀ t ∈ Icc lo Z, HasDerivAt ω (W t * H t) t := by
    intro t ht
    have := ((hWd t ht).mul (hΨ₁d t ht)).sub ((hW₁d t ht).mul (hΨd t ht))
    refine this.congr_deriv ?_
    ring
  have hωZ : ω Z = W Z * Ψ₁ Z := by simp [hω, hΨZ]
  -- `|ω(t)| ≤ W(Z)|Ψ'(Z)| + hW(t)²(Z - t)`
  have hωb : ∀ t ∈ Icc lo Z, |ω t| ≤ W Z * |Ψ₁ Z| + h * W t ^ 2 * (Z - t) := by
    intro t ht
    have hsub' : ∀ v ∈ Icc t Z, v ∈ Icc lo Z := fun v hv => ⟨ht.1.trans hv.1, hv.2⟩
    have hmv := abs_sub_le_of_hasDerivAt (φ := ω) (φ' := fun v => W v * H v)
      (M := h * W t ^ 2) ht.2 (fun v hv => hωd v (hsub' v hv)) (fun v hv => by
        have hv' := hsub' v hv
        have h1 := hH v hv'
        have h2 := hWanti t ht v hv
        have h3 := (hW v hv').le
        rw [abs_mul, abs_of_pos (hW v hv')]
        calc W v * |H v| ≤ W v * (h * W v) := mul_le_mul_of_nonneg_left h1 h3
          _ = h * (W v * W v) := by ring
          _ ≤ h * (W t * W t) := mul_le_mul_of_nonneg_left (mul_le_mul h2 h2 h3
              (hW t ht).le) hh
          _ = h * W t ^ 2 := by ring)
    rw [hωZ] at hmv
    have h4 : |ω t| ≤ |W Z * Ψ₁ Z - ω t| + W Z * |Ψ₁ Z| := by
      have h5 := abs_sub_abs_le_abs_sub (ω t) (W Z * Ψ₁ Z)
      rw [abs_mul, abs_of_pos hWZ, abs_sub_comm (ω t) (W Z * Ψ₁ Z)] at h5
      linarith
    linarith
  -- `χ = Ψ/W` with `χ' = ω/W²`
  have hχd : ∀ t ∈ Icc lo Z, HasDerivAt (fun t => Ψ t / W t) (ω t / W t ^ 2) t := by
    intro t ht
    have := (hΨd t ht).div (hWd t ht) (hW t ht).ne'
    refine this.congr_deriv ?_
    simp only [hω]
    ring
  set k := |Ψ₁ Z| / W Z + h * (Z - η) with hk
  have hk0 : 0 ≤ k := by
    have : 0 ≤ Z - η := by linarith [hη.2]
    positivity
  have hχ'b : ∀ t ∈ Icc η Z, |ω t / W t ^ 2| ≤ k := by
    intro t ht
    have ht' := hsub t ht
    have hWt := hW t ht'
    have hWZt := hWanti t ht' Z ⟨ht.2, le_rfl⟩
    rw [abs_div, abs_of_pos (by positivity : 0 < W t ^ 2), div_le_iff₀ (by positivity)]
    have h1 := hωb t ht'
    have h2 : W Z * |Ψ₁ Z| ≤ |Ψ₁ Z| / W Z * W t ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hWZ]
      have : W Z * W Z ≤ W t ^ 2 := by nlinarith
      nlinarith [abs_nonneg (Ψ₁ Z)]
    have h3 : h * W t ^ 2 * (Z - t) ≤ h * (Z - η) * W t ^ 2 := by
      have : Z - t ≤ Z - η := by linarith [ht.1]
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ h * W t ^ 2)
      linarith
    nlinarith
  have hχη : |Ψ η / W η| ≤ k * (Z - η) := by
    have hmv := abs_sub_le_of_hasDerivAt (φ := fun t => Ψ t / W t)
      (φ' := fun t => ω t / W t ^ 2) (M := k) hη.2 (fun t ht => hχd t (hsub t ht)) hχ'b
    simp only [hΨZ, zero_div, zero_sub, abs_neg] at hmv
    exact hmv
  have hWη := hW η hη
  have hΨη : |Ψ η| ≤ (Z - η) * k * W η := by
    have e : |Ψ η| = |Ψ η / W η| * W η := by
      rw [abs_div, abs_of_pos hWη, div_mul_cancel₀ _ hWη.ne']
    rw [e]
    have := mul_le_mul_of_nonneg_right hχη hWη.le
    linarith
  refine ⟨hΨη, ?_⟩
  -- `Ψ' = (ω + W'Ψ)/W`
  have hΨ₁e : Ψ₁ η = ω η / W η + W₁ η * (Ψ η / W η) := by
    simp only [hω]
    field_simp
    ring
  have hω' : |ω η / W η| ≤ k * W η := by
    rw [abs_div, abs_of_pos hWη, div_le_iff₀ hWη]
    have h1 := hωb η hη
    have h2 : W Z * |Ψ₁ Z| ≤ |Ψ₁ Z| / W Z * W η ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hWZ]
      have hWZη := hWanti η hη Z ⟨hη.2, le_rfl⟩
      have : W Z * W Z ≤ W η ^ 2 := by nlinarith
      nlinarith [abs_nonneg (Ψ₁ Z)]
    have e : k * W η * W η = |Ψ₁ Z| / W Z * W η ^ 2 + h * W η ^ 2 * (Z - η) := by
      rw [hk]; ring
    linarith
  have hW₁η : |W₁ η * (Ψ η / W η)| ≤ K * (Z - η) * k * W η := by
    rw [abs_mul]
    have h1 := hW₁ η hη
    have hK : 0 ≤ K * W η := (abs_nonneg _).trans h1
    calc |W₁ η| * |Ψ η / W η| ≤ (K * W η) * (k * (Z - η)) :=
          mul_le_mul h1 hχη (abs_nonneg _) hK
      _ = K * (Z - η) * k * W η := by ring
  rw [hΨ₁e]
  calc |ω η / W η + W₁ η * (Ψ η / W η)| ≤ |ω η / W η| + |W₁ η * (Ψ η / W η)| := abs_add_le _ _
    _ ≤ k * W η + K * (Z - η) * k * W η := add_le_add hω' hW₁η
    _ = (1 + K * (Z - η)) * k * W η := by ring

/-- **Backward bound for `Υ'' = eΥ' + g`.** -/
theorem backward_linear_bound {Υ Υ₁ e g : ℝ → ℝ} {lo Z e₀ G : ℝ} (hloZ : lo ≤ Z)
    (hΥd : ∀ t ∈ Icc lo Z, HasDerivAt Υ (Υ₁ t) t)
    (hΥ₁d : ∀ t ∈ Icc lo Z, HasDerivAt Υ₁ (e t * Υ₁ t + g t) t)
    (he : ∀ t ∈ Icc lo Z, |e t| ≤ e₀) (hg : ∀ t ∈ Icc lo Z, |g t| ≤ G)
    (hsmall : e₀ * (Z - lo) ≤ 1 / 2) (hΥZ : Υ Z = 0) :
    ∀ η ∈ Icc lo Z, |Υ₁ η| ≤ 2 * (|Υ₁ Z| + G * (Z - lo)) ∧
      |Υ η| ≤ 2 * (Z - lo) * (|Υ₁ Z| + G * (Z - lo)) := by
  have hZmem : Z ∈ Icc lo Z := ⟨hloZ, le_rfl⟩
  have hc : ContinuousOn (fun t => |Υ₁ t|) (Icc lo Z) :=
    (fun t ht => (hΥ₁d t ht).continuousAt.continuousWithinAt.abs)
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨Z, hZmem⟩ hc
  set U := |Υ₁ t₀| with hU
  have hUb : ∀ t ∈ Icc lo Z, |Υ₁ t| ≤ U := fun t ht => hmax ht
  have he0 : 0 ≤ e₀ := (abs_nonneg _).trans (he Z hZmem)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hg Z hZmem)
  have hpt : ∀ η ∈ Icc lo Z, |Υ₁ η| ≤ |Υ₁ Z| + (e₀ * U + G) * (Z - lo) := by
    intro η hη
    have hmv := abs_sub_le_of_hasDerivAt (φ := Υ₁) (φ' := fun t => e t * Υ₁ t + g t)
      (M := e₀ * U + G) hη.2 (fun t ht => hΥ₁d t ⟨hη.1.trans ht.1, ht.2⟩) (fun t ht => by
        have ht' : t ∈ Icc lo Z := ⟨hη.1.trans ht.1, ht.2⟩
        calc |e t * Υ₁ t + g t| ≤ |e t| * |Υ₁ t| + |g t| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ e₀ * U + G := add_le_add (mul_le_mul (he t ht') (hUb t ht') (abs_nonneg _) he0)
              (hg t ht'))
    have h1 : (e₀ * U + G) * (Z - η) ≤ (e₀ * U + G) * (Z - lo) :=
      mul_le_mul_of_nonneg_left (by linarith [hη.1]) (by positivity)
    have h2 := abs_sub_abs_le_abs_sub (Υ₁ η) (Υ₁ Z)
    rw [abs_sub_comm] at h2
    linarith
  have hUle : U ≤ 2 * (|Υ₁ Z| + G * (Z - lo)) := by
    have h := hpt t₀ ht₀
    have : e₀ * U * (Z - lo) ≤ U / 2 := by
      have := mul_le_mul_of_nonneg_left hsmall (abs_nonneg (Υ₁ t₀))
      nlinarith
    nlinarith
  intro η hη
  refine ⟨(hUb η hη).trans hUle, ?_⟩
  have hmv := abs_sub_le_of_hasDerivAt (φ := Υ) (φ' := Υ₁) (M := U) hη.2
    (fun t ht => hΥd t ⟨hη.1.trans ht.1, ht.2⟩)
    (fun t ht => hUb t ⟨hη.1.trans ht.1, ht.2⟩)
  rw [hΥZ, zero_sub, abs_neg] at hmv
  have hU0 : 0 ≤ U := abs_nonneg _
  calc |Υ η| ≤ U * (Z - η) := hmv
    _ ≤ U * (Z - lo) := mul_le_mul_of_nonneg_left (by linarith [hη.1]) hU0
    _ ≤ 2 * (|Υ₁ Z| + G * (Z - lo)) * (Z - lo) :=
        mul_le_mul_of_nonneg_right hUle (by linarith)
    _ = 2 * (Z - lo) * (|Υ₁ Z| + G * (Z - lo)) := by ring

/-- **The closing absorption of Lemma `zonev3:C1`**, in abstract form. `Ψ'' = QΨ + H` is
measured in the relative norm of `W` and `Υ'' = eΥ' + g` in the sup norm; the forcings are
bounded in terms of any bound `M` for `(|Ψ| + |Ψ'|)/W`, and the coupling is small. -/
theorem c1_absorb {Ψ Ψ₁ Υ Υ₁ W W₁ Q H e g : ℝ → ℝ} {Z B₀ B₁ B₂ G₀ G₁ e₀ : ℝ} (hZ : 0 < Z)
    (hW : ∀ t ∈ Icc (-Z) Z, 0 < W t) (hWd : ∀ t ∈ Icc (-Z) Z, HasDerivAt W (W₁ t) t)
    (hW₁d : ∀ t ∈ Icc (-Z) Z, HasDerivAt W₁ (Q t * W t) t)
    (hWanti : ∀ t ∈ Icc (-Z) Z, ∀ v ∈ Icc t Z, W v ≤ W t)
    (hW₁ : ∀ t ∈ Icc (-Z) Z, |W₁ t| ≤ W t)
    (hΨd : ∀ t ∈ Icc (-Z) Z, HasDerivAt Ψ (Ψ₁ t) t)
    (hΨ₁d : ∀ t ∈ Icc (-Z) Z, HasDerivAt Ψ₁ (Q t * Ψ t + H t) t) (hΨZ : Ψ Z = 0)
    (hΥd : ∀ t ∈ Icc (-Z) Z, HasDerivAt Υ (Υ₁ t) t)
    (hΥ₁d : ∀ t ∈ Icc (-Z) Z, HasDerivAt Υ₁ (e t * Υ₁ t + g t) t) (hΥZ : Υ Z = 0)
    (he : ∀ t ∈ Icc (-Z) Z, |e t| ≤ e₀) (he₀ : e₀ * (2 * Z) ≤ 1 / 2)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁)
    (hH : ∀ M, 0 ≤ M → (∀ t ∈ Icc (-Z) Z, |Ψ t| + |Ψ₁ t| ≤ M * W t) →
      ∀ t ∈ Icc (-Z) Z, |H t| ≤ (B₀ + B₁ * M + B₂ * |Υ t|) * W t)
    (hg : ∀ M, 0 ≤ M → (∀ t ∈ Icc (-Z) Z, |Ψ t| + |Ψ₁ t| ≤ M * W t) →
      ∀ t ∈ Icc (-Z) Z, |g t| ≤ G₀ + G₁ * M)
    (hθ : (4 * Z + 1) * (2 * Z * B₁ + 16 * Z ^ 3 * B₂ * G₁) ≤ 1 / 2) :
    ∀ t ∈ Icc (-Z) Z,
      |Ψ t| + |Ψ₁ t| ≤ 2 * (4 * Z + 1) * (|Ψ₁ Z| / W Z + 2 * Z * B₀ + 8 * Z ^ 2 * B₂ * |Υ₁ Z| +
        16 * Z ^ 3 * B₂ * G₀) * W t ∧
      |Υ₁ t| ≤ 2 * (|Υ₁ Z| + (G₀ + G₁ * (2 * (4 * Z + 1) * (|Ψ₁ Z| / W Z + 2 * Z * B₀ +
        8 * Z ^ 2 * B₂ * |Υ₁ Z| + 16 * Z ^ 3 * B₂ * G₀))) * (2 * Z)) ∧
      |Υ t| ≤ 4 * Z * (|Υ₁ Z| + (G₀ + G₁ * (2 * (4 * Z + 1) * (|Ψ₁ Z| / W Z + 2 * Z * B₀ +
        8 * Z ^ 2 * B₂ * |Υ₁ Z| + 16 * Z ^ 3 * B₂ * G₀))) * (2 * Z)) := by
  have hZmem : Z ∈ Icc (-Z) Z := ⟨by linarith, le_rfl⟩
  have hloZ : -Z ≤ Z := by linarith
  -- the maximum of `(|Ψ| + |Ψ'|)/W`
  have hc : ContinuousOn (fun t => (|Ψ t| + |Ψ₁ t|) / W t) (Icc (-Z) Z) := by
    intro t ht
    exact (((hΨd t ht).continuousAt.continuousWithinAt.abs).add
      ((hΨ₁d t ht).continuousAt.continuousWithinAt.abs)).div
      (hWd t ht).continuousAt.continuousWithinAt (hW t ht).ne'
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨Z, hZmem⟩ hc
  set M := (|Ψ t₀| + |Ψ₁ t₀|) / W t₀ with hM
  have hM0 : 0 ≤ M := div_nonneg (by positivity) (hW t₀ ht₀).le
  have hMb : ∀ t ∈ Icc (-Z) Z, |Ψ t| + |Ψ₁ t| ≤ M * W t := by
    intro t ht
    have h := hmax ht
    simp only [mem_setOf_eq] at h
    rwa [div_le_iff₀ (hW t ht)] at h
  -- the `Υ` bounds
  have hΥb := backward_linear_bound hloZ hΥd hΥ₁d he (hg M hM0 hMb)
    (by rw [show Z - -Z = 2 * Z by ring]; exact he₀) hΥZ
  simp only [show Z - -Z = 2 * Z by ring] at hΥb
  set Yb := 2 * (2 * Z) * (|Υ₁ Z| + (G₀ + G₁ * M) * (2 * Z)) with hYb
  -- the weighted estimate
  set h := B₀ + B₁ * M + B₂ * Yb with hh
  have hh0 : 0 ≤ h := by
    have : 0 ≤ Yb := by rw [hYb]; positivity
    positivity
  have hHb : ∀ t ∈ Icc (-Z) Z, |H t| ≤ h * W t := by
    intro t ht
    have h1 := hH M hM0 hMb t ht
    have h2 := (hΥb t ht).2
    have h3 := (hW t ht).le
    have h4 : B₂ * |Υ t| ≤ B₂ * Yb := mul_le_mul_of_nonneg_left h2 hB₂
    calc |H t| ≤ (B₀ + B₁ * M + B₂ * |Υ t|) * W t := h1
      _ ≤ h * W t := mul_le_mul_of_nonneg_right (by rw [hh]; linarith) h3
  have hwb := weighted_backward (K := 1) hloZ hW hWd hW₁d hWanti
    (fun t ht => by rw [one_mul]; exact hW₁ t ht) hΨd hΨ₁d hΨZ hh0 hHb
  -- at the maximum
  have hb₁ : 0 ≤ |Ψ₁ Z| / W Z := div_nonneg (abs_nonneg _) (hW Z hZmem).le
  set b₁ := |Ψ₁ Z| / W Z with hb₁def
  have hkey : M ≤ (4 * Z + 1) * (b₁ + 2 * Z * h) := by
    obtain ⟨h1, h2⟩ := hwb t₀ ht₀
    have hWt := hW t₀ ht₀
    have hd : Z - t₀ ≤ 2 * Z := by linarith [ht₀.1]
    have hd0 : 0 ≤ Z - t₀ := by linarith [ht₀.2]
    have hk : b₁ + h * (Z - t₀) ≤ b₁ + 2 * Z * h := by nlinarith
    have hk0 : 0 ≤ b₁ + h * (Z - t₀) := by positivity
    have hsum : |Ψ t₀| + |Ψ₁ t₀| ≤ (4 * Z + 1) * (b₁ + 2 * Z * h) * W t₀ := by
      have e1 : (Z - t₀) * (b₁ + h * (Z - t₀)) * W t₀ + (1 + 1 * (Z - t₀)) *
          (b₁ + h * (Z - t₀)) * W t₀ = (2 * (Z - t₀) + 1) * (b₁ + h * (Z - t₀)) * W t₀ := by ring
      have e2 : (2 * (Z - t₀) + 1) * (b₁ + h * (Z - t₀)) ≤ (4 * Z + 1) * (b₁ + 2 * Z * h) :=
        mul_le_mul (by linarith) hk hk0 (by linarith)
      have := mul_le_mul_of_nonneg_right e2 hWt.le
      linarith
    rw [hM, div_le_iff₀ hWt]
    exact hsum
  -- absorption
  have hMle : M ≤ 2 * (4 * Z + 1) * (b₁ + 2 * Z * B₀ + 8 * Z ^ 2 * B₂ * |Υ₁ Z| +
      16 * Z ^ 3 * B₂ * G₀) := by
    have e : (4 * Z + 1) * (b₁ + 2 * Z * h) = (4 * Z + 1) * (b₁ + 2 * Z * B₀ +
        8 * Z ^ 2 * B₂ * |Υ₁ Z| + 16 * Z ^ 3 * B₂ * G₀) +
        (4 * Z + 1) * (2 * Z * B₁ + 16 * Z ^ 3 * B₂ * G₁) * M := by
      rw [hh, hYb]; ring
    have hθM := mul_le_mul_of_nonneg_right hθ hM0
    nlinarith
  set Mb := 2 * (4 * Z + 1) * (b₁ + 2 * Z * B₀ + 8 * Z ^ 2 * B₂ * |Υ₁ Z| +
    16 * Z ^ 3 * B₂ * G₀) with hMbdef
  intro t ht
  have hG : G₀ + G₁ * M ≤ G₀ + G₁ * Mb := by nlinarith
  obtain ⟨hy1, hy2⟩ := hΥb t ht
  refine ⟨(hMb t ht).trans (mul_le_mul_of_nonneg_right hMle (hW t ht).le), ?_, ?_⟩
  · calc |Υ₁ t| ≤ 2 * (|Υ₁ Z| + (G₀ + G₁ * M) * (2 * Z)) := hy1
      _ ≤ 2 * (|Υ₁ Z| + (G₀ + G₁ * Mb) * (2 * Z)) := by nlinarith
  · calc |Υ t| ≤ 2 * (2 * Z) * (|Υ₁ Z| + (G₀ + G₁ * M) * (2 * Z)) := hy2
      _ ≤ 4 * Z * (|Υ₁ Z| + (G₀ + G₁ * Mb) * (2 * Z)) := by nlinarith

end ThermoBlowup
