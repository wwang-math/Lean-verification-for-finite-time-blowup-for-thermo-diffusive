/-
# A comparison principle for cooperative 2×2 systems
# (the comparison step of Lemma `directv4:tail-growth`)

The proof of Lemma `directv4:tail-growth` compares `(|u|, |v|)` with `CB + εG` through the
cooperative majorant
`(𝓜Z)₁ = Z₁'' + b₁Z₁' - c₁Z₁ + d₁Z₂`, `(𝓜Z)₂ = Z₂'' + b₂Z₂' - c₂Z₂ + d₂Z₁`
of a system `y₁'' + b₁y₁' - c₁y₁ + e₁y₂ = 0`, `y₂'' + b₂y₂' - c₂y₂ + e₂y₁ = 0` with
`|e_i| ≤ d_i` (the signed couplings are bounded by those of `𝓜`):

> We claim that `w ≤ 0` throughout `[R, T]`. If not, let `k > 0` be the largest value of
> `w_i/B_i`, attained at an interior point `x₀` and a component `i`. ... At that point,
> `(w_i/B_i)' = 0`, `(w_i/B_i)'' ≤ 0`, and the other component satisfies `w_j(x₀) ≤ kB_j(x₀)`.
> Nonnegativity of the off-diagonal coefficients therefore gives
> `(𝓜w)_i(x₀) ≤ k(𝓜B)_i(x₀) < 0`, which is a contradiction.

## What is formalized

* `coop_contra`: the contradiction at an interior maximum. It works with the signed component
  `sy_i` (`s = ±1`, the sign of `y_i(x₀)`): `(C + k)B_i + εG_i - sy_i` is `≥ 0` on `[R, T]` and
  vanishes at `x₀`, so its first derivative vanishes and its second derivative is `≥ 0` there;
  the equation then gives `(C + k)(𝓜B)_i + ε(𝓜G)_i ≥ 0`.
* `coop_comparison`: if `B > 0`, `𝓜B < 0` and `𝓜G ≤ 0` componentwise on `(R, T)`,
  and `|y_i| ≤ CB_i + εG_i` at `R` and at `T`, then `|y_i| ≤ CB_i + εG_i` on `[R, T]`.
-/
import ThermoBlowup.ODEComparison

open Real Set Filter Topology

namespace ThermoBlowup

/-- **The contradiction at an interior maximum.** If `|y| ≤ (C + k)B + εG` on `[R, T]` with
equality at an interior point `x₀`, `k > 0`, the other component satisfies
`|z(x₀)| ≤ (C + k)B_z(x₀) + εG_z(x₀)`, `y'' + by' - cy + ez = 0` at `x₀` with `|e| ≤ d`, and
`B'' + bB' - cB + dB_z < 0`, `G'' + bG' - cG + dG_z ≤ 0` at `x₀`, then `False`. -/
lemma coop_contra {R T x₀ C ε k : ℝ} {y z B G Bz Gz b c e d : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hIU : Icc R T ⊆ U) (hx₀ : x₀ ∈ Ioo R T) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hk : 0 < k)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : DifferentiableAt ℝ (deriv y) x₀)
    (hB1 : ∀ x ∈ U, DifferentiableAt ℝ B x) (hB2 : DifferentiableAt ℝ (deriv B) x₀)
    (hG1 : ∀ x ∈ U, DifferentiableAt ℝ G x) (hG2 : DifferentiableAt ℝ (deriv G) x₀)
    (heq : deriv (deriv y) x₀ + b x₀ * deriv y x₀ - c x₀ * y x₀ + e x₀ * z x₀ = 0)
    (he : |e x₀| ≤ d x₀)
    (hMB : deriv (deriv B) x₀ + b x₀ * deriv B x₀ - c x₀ * B x₀ + d x₀ * Bz x₀ < 0)
    (hMG : deriv (deriv G) x₀ + b x₀ * deriv G x₀ - c x₀ * G x₀ + d x₀ * Gz x₀ ≤ 0)
    (hz : |z x₀| ≤ (C + k) * Bz x₀ + ε * Gz x₀)
    (hle : ∀ x ∈ Icc R T, |y x| ≤ (C + k) * B x + ε * G x)
    (heq0 : |y x₀| = (C + k) * B x₀ + ε * G x₀) : False := by
  have hx₀U : x₀ ∈ U := hIU (Ioo_subset_Icc_self hx₀)
  obtain ⟨s, hs, hsy⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * y x₀ = |y x₀| := by
    rcases le_total 0 (y x₀) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  have hsabs : ∀ t : ℝ, s * t ≤ |t| := fun t => by
    rcases hs with rfl | rfl
    · simpa using le_abs_self t
    · simpa using neg_le_abs t
  -- `W = (C + k)B + εG - sy ≥ 0` on `[R, T]`, with `W(x₀) = 0`
  set W : ℝ → ℝ := fun x => (C + k) * B x + ε * G x - s * y x with hW
  have hW0 : ∀ x ∈ Icc R T, 0 ≤ W x := fun x hx => by
    have h1 := hle x hx
    have h2 := hsabs (y x)
    simp only [hW]
    linarith
  have hWx₀ : W x₀ = 0 := by
    simp only [hW]
    linarith
  have hnhds : Icc R T ∈ 𝓝 x₀ := Icc_mem_nhds hx₀.1 hx₀.2
  have hloc : IsLocalMin W x₀ := by
    filter_upwards [hnhds] with x hx
    rw [hWx₀]
    exact hW0 x hx
  -- the derivatives of `W`
  have hev : deriv W =ᶠ[𝓝 x₀]
      fun x => (C + k) * deriv B x + ε * deriv G x - s * deriv y x := by
    filter_upwards [hU.mem_nhds hx₀U] with x hx
    exact ((((hB1 x hx).hasDerivAt.const_mul (C + k)).add
      ((hG1 x hx).hasDerivAt.const_mul ε)).sub ((hy1 x hx).hasDerivAt.const_mul s)).deriv
  have hd1 : deriv W x₀ = (C + k) * deriv B x₀ + ε * deriv G x₀ - s * deriv y x₀ :=
    hev.eq_of_nhds
  have hd2 : deriv (deriv W) x₀ = (C + k) * deriv (deriv B) x₀ + ε * deriv (deriv G) x₀ -
      s * deriv (deriv y) x₀ := by
    rw [hev.deriv_eq]
    exact (((hB2.hasDerivAt.const_mul (C + k)).add (hG2.hasDerivAt.const_mul ε)).sub
      (hy2.hasDerivAt.const_mul s)).deriv
  have hcont : ContinuousAt W x₀ :=
    ((((hB1 x₀ hx₀U).const_mul (C + k)).add ((hG1 x₀ hx₀U).const_mul ε)).sub
      ((hy1 x₀ hx₀U).const_mul s)).continuousAt
  have h1 : deriv W x₀ = 0 := hloc.deriv_eq_zero
  have h2 : 0 ≤ deriv (deriv W) x₀ := deriv_deriv_nonneg_of_isLocalMin hloc hcont
  rw [hd1] at h1
  rw [hd2] at h2
  -- the coupling term
  have hez : s * (e x₀ * z x₀) ≤ d x₀ * ((C + k) * Bz x₀ + ε * Gz x₀) := by
    have h3 : |s * (e x₀ * z x₀)| = |e x₀| * |z x₀| := by
      rw [abs_mul, abs_mul]
      rcases hs with rfl | rfl <;> simp
    have h4 : |e x₀| * |z x₀| ≤ d x₀ * ((C + k) * Bz x₀ + ε * Gz x₀) :=
      mul_le_mul he hz (abs_nonneg _) (le_trans (abs_nonneg _) he)
    have := le_abs_self (s * (e x₀ * z x₀))
    linarith
  -- the equation multiplied by `s`
  have hseq : s * deriv (deriv y) x₀ + b x₀ * (s * deriv y x₀) - c x₀ * (s * y x₀) +
      s * (e x₀ * z x₀) = 0 := by
    linear_combination s * heq
  have hsy0 : s * y x₀ = (C + k) * B x₀ + ε * G x₀ := by rw [hsy, heq0]
  have hsy1 : s * deriv y x₀ = (C + k) * deriv B x₀ + ε * deriv G x₀ := by linarith
  rw [hsy0, hsy1] at hseq
  have key : 0 ≤ (C + k) * (deriv (deriv B) x₀ + b x₀ * deriv B x₀ - c x₀ * B x₀ +
      d x₀ * Bz x₀) + ε * (deriv (deriv G) x₀ + b x₀ * deriv G x₀ - c x₀ * G x₀ +
      d x₀ * Gz x₀) := by
    linarith
  have hCk : 0 < C + k := by linarith
  have h5 := mul_neg_of_pos_of_neg hCk hMB
  have h6 : ε * (deriv (deriv G) x₀ + b x₀ * deriv G x₀ - c x₀ * G x₀ + d x₀ * Gz x₀) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hε hMG
  linarith

/-- **Comparison principle for cooperative 2×2 systems.** Let
`y₁'' + b₁y₁' - c₁y₁ + e₁y₂ = 0` and `y₂'' + b₂y₂' - c₂y₂ + e₂y₁ = 0` on `(R, T)` with
`|e_i| ≤ d_i`. Let `B₁, B₂ > 0`, and let `G₁, G₂` satisfy `(𝓜B)_i < 0` and `(𝓜G)_i ≤ 0` on
`(R, T)` for the cooperative majorant `𝓜`. If `|y_i| ≤ CB_i + εG_i` at `R` and at `T`
(`C, ε ≥ 0`), then `|y_i| ≤ CB_i + εG_i` on `[R, T]`. -/
theorem coop_comparison {R T C ε : ℝ}
    {y₁ y₂ b₁ b₂ c₁ c₂ e₁ e₂ d₁ d₂ B₁ B₂ G₁ G₂ : ℝ → ℝ} {U : Set ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hU : IsOpen U) (hIU : Icc R T ⊆ U)
    (hy₁ : ∀ x ∈ U, DifferentiableAt ℝ y₁ x)
    (hy₁' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv y₁) x)
    (hy₂ : ∀ x ∈ U, DifferentiableAt ℝ y₂ x)
    (hy₂' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv y₂) x)
    (hB₁ : ∀ x ∈ U, DifferentiableAt ℝ B₁ x)
    (hB₁' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv B₁) x)
    (hB₂ : ∀ x ∈ U, DifferentiableAt ℝ B₂ x)
    (hB₂' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv B₂) x)
    (hG₁ : ∀ x ∈ U, DifferentiableAt ℝ G₁ x)
    (hG₁' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv G₁) x)
    (hG₂ : ∀ x ∈ U, DifferentiableAt ℝ G₂ x)
    (hG₂' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv G₂) x)
    (heq₁ : ∀ x ∈ Ioo R T,
      deriv (deriv y₁) x + b₁ x * deriv y₁ x - c₁ x * y₁ x + e₁ x * y₂ x = 0)
    (heq₂ : ∀ x ∈ Ioo R T,
      deriv (deriv y₂) x + b₂ x * deriv y₂ x - c₂ x * y₂ x + e₂ x * y₁ x = 0)
    (he₁ : ∀ x ∈ Ioo R T, |e₁ x| ≤ d₁ x) (he₂ : ∀ x ∈ Ioo R T, |e₂ x| ≤ d₂ x)
    (hBpos₁ : ∀ x ∈ Icc R T, 0 < B₁ x) (hBpos₂ : ∀ x ∈ Icc R T, 0 < B₂ x)
    (hMB₁ : ∀ x ∈ Ioo R T,
      deriv (deriv B₁) x + b₁ x * deriv B₁ x - c₁ x * B₁ x + d₁ x * B₂ x < 0)
    (hMB₂ : ∀ x ∈ Ioo R T,
      deriv (deriv B₂) x + b₂ x * deriv B₂ x - c₂ x * B₂ x + d₂ x * B₁ x < 0)
    (hMG₁ : ∀ x ∈ Ioo R T,
      deriv (deriv G₁) x + b₁ x * deriv G₁ x - c₁ x * G₁ x + d₁ x * G₂ x ≤ 0)
    (hMG₂ : ∀ x ∈ Ioo R T,
      deriv (deriv G₂) x + b₂ x * deriv G₂ x - c₂ x * G₂ x + d₂ x * G₁ x ≤ 0)
    (hR₁ : |y₁ R| ≤ C * B₁ R + ε * G₁ R) (hR₂ : |y₂ R| ≤ C * B₂ R + ε * G₂ R)
    (hT₁ : |y₁ T| ≤ C * B₁ T + ε * G₁ T) (hT₂ : |y₂ T| ≤ C * B₂ T + ε * G₂ T) :
    ∀ x ∈ Icc R T, |y₁ x| ≤ C * B₁ x + ε * G₁ x ∧ |y₂ x| ≤ C * B₂ x + ε * G₂ x := by
  intro x hx
  have hRT : R ≤ T := hx.1.trans hx.2
  have hne : (Icc R T).Nonempty := ⟨R, le_rfl, hRT⟩
  -- the ratios `φ_i = (|y_i| - CB_i - εG_i)/B_i`
  have hcont : ∀ {y B G : ℝ → ℝ}, (∀ x ∈ U, DifferentiableAt ℝ y x) →
      (∀ x ∈ U, DifferentiableAt ℝ B x) → (∀ x ∈ U, DifferentiableAt ℝ G x) →
      (∀ x ∈ Icc R T, 0 < B x) →
      ContinuousOn (fun x => (|y x| - C * B x - ε * G x) / B x) (Icc R T) := by
    intro y B G hy hB hG hBp
    have cy : ContinuousOn y (Icc R T) := fun x hx =>
      (hy x (hIU hx)).continuousAt.continuousWithinAt
    have cB : ContinuousOn B (Icc R T) := fun x hx =>
      (hB x (hIU hx)).continuousAt.continuousWithinAt
    have cG : ContinuousOn G (Icc R T) := fun x hx =>
      (hG x (hIU hx)).continuousAt.continuousWithinAt
    exact ((cy.abs.sub (cB.const_smul C)).sub (cG.const_smul ε)).div cB
      (fun x hx => (hBp x hx).ne')
  obtain ⟨x₁, hx₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne (hcont hy₁ hB₁ hG₁ hBpos₁)
  obtain ⟨x₂, hx₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hne (hcont hy₂ hB₂ hG₂ hBpos₂)
  rw [isMaxOn_iff] at hmax₁ hmax₂
  set k₁ := (|y₁ x₁| - C * B₁ x₁ - ε * G₁ x₁) / B₁ x₁ with hk₁
  set k₂ := (|y₂ x₂| - C * B₂ x₂ - ε * G₂ x₂) / B₂ x₂ with hk₂
  -- conversions between the ratio and the inequality
  have conv : ∀ {y B G : ℝ → ℝ} {t k : ℝ}, 0 < B t →
      (|y t| - C * B t - ε * G t) / B t ≤ k → |y t| ≤ (C + k) * B t + ε * G t := by
    intro y B G t k hBt h
    rw [div_le_iff₀ hBt] at h
    linarith
  -- both maxima are `≤ 0`
  have hk : k₁ ≤ 0 ∧ k₂ ≤ 0 := by
    by_contra hcon
    rw [not_and_or] at hcon
    -- the larger of the two maxima is positive
    rcases le_total k₂ k₁ with h12 | h21
    · have hk1 : 0 < k₁ := by
        rcases hcon with h | h
        · exact lt_of_not_ge h
        · exact lt_of_lt_of_le (lt_of_not_ge h) h12
      have hR : x₁ ≠ R := by
        intro h
        rw [h] at hk₁
        have : k₁ ≤ 0 := by
          rw [hk₁, div_le_iff₀ (hBpos₁ R ⟨le_rfl, hRT⟩)]
          linarith
        linarith
      have hT : x₁ ≠ T := by
        intro h
        rw [h] at hk₁
        have : k₁ ≤ 0 := by
          rw [hk₁, div_le_iff₀ (hBpos₁ T ⟨hRT, le_rfl⟩)]
          linarith
        linarith
      have hx₁o : x₁ ∈ Ioo R T := ⟨lt_of_le_of_ne hx₁.1 (Ne.symm hR), lt_of_le_of_ne hx₁.2 hT⟩
      have hB0 := hBpos₁ x₁ hx₁
      refine coop_contra (y := y₁) (z := y₂) (B := B₁) (G := G₁) (Bz := B₂) (Gz := G₂)
        (b := b₁) (c := c₁) (e := e₁) (d := d₁) hU hIU hx₁o hC hε hk1 hy₁ (hy₁' x₁ hx₁o) hB₁
        (hB₁' x₁ hx₁o) hG₁ (hG₁' x₁ hx₁o) (heq₁ x₁ hx₁o) (he₁ x₁ hx₁o) (hMB₁ x₁ hx₁o)
        (hMG₁ x₁ hx₁o) ?_ ?_ ?_
      · exact conv (hBpos₂ x₁ hx₁) (le_trans (hmax₂ x₁ hx₁) h12)
      · exact fun t ht => conv (hBpos₁ t ht) (hmax₁ t ht)
      · have e : k₁ * B₁ x₁ = |y₁ x₁| - C * B₁ x₁ - ε * G₁ x₁ := by
          rw [hk₁]
          exact div_mul_cancel₀ _ hB0.ne'
        linarith
    · have hk2 : 0 < k₂ := by
        rcases hcon with h | h
        · exact lt_of_lt_of_le (lt_of_not_ge h) h21
        · exact lt_of_not_ge h
      have hR : x₂ ≠ R := by
        intro h
        rw [h] at hk₂
        have : k₂ ≤ 0 := by
          rw [hk₂, div_le_iff₀ (hBpos₂ R ⟨le_rfl, hRT⟩)]
          linarith
        linarith
      have hT : x₂ ≠ T := by
        intro h
        rw [h] at hk₂
        have : k₂ ≤ 0 := by
          rw [hk₂, div_le_iff₀ (hBpos₂ T ⟨hRT, le_rfl⟩)]
          linarith
        linarith
      have hx₂o : x₂ ∈ Ioo R T := ⟨lt_of_le_of_ne hx₂.1 (Ne.symm hR), lt_of_le_of_ne hx₂.2 hT⟩
      have hB0 := hBpos₂ x₂ hx₂
      refine coop_contra (y := y₂) (z := y₁) (B := B₂) (G := G₂) (Bz := B₁) (Gz := G₁)
        (b := b₂) (c := c₂) (e := e₂) (d := d₂) hU hIU hx₂o hC hε hk2 hy₂ (hy₂' x₂ hx₂o) hB₂
        (hB₂' x₂ hx₂o) hG₂ (hG₂' x₂ hx₂o) (heq₂ x₂ hx₂o) (he₂ x₂ hx₂o) (hMB₂ x₂ hx₂o)
        (hMG₂ x₂ hx₂o) ?_ ?_ ?_
      · exact conv (hBpos₁ x₂ hx₂) (le_trans (hmax₁ x₂ hx₂) h21)
      · exact fun t ht => conv (hBpos₂ t ht) (hmax₂ t ht)
      · have e : k₂ * B₂ x₂ = |y₂ x₂| - C * B₂ x₂ - ε * G₂ x₂ := by
          rw [hk₂]
          exact div_mul_cancel₀ _ hB0.ne'
        linarith
  constructor
  · have h := conv (hBpos₁ x hx) (le_trans (hmax₁ x hx) hk.1)
    linarith
  · have h := conv (hBpos₂ x hx) (le_trans (hmax₂ x hx) hk.2)
    linarith

end ThermoBlowup
