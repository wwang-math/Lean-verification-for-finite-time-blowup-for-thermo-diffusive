/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# The physical flow: continuous dependence of the derivatives (Lemma `rc9:physical`)

For data depending continuously on a parameter in `C¹` (sup norms of the data and of their
derivatives), the space derivatives of the solutions depend continuously on the parameter, uniformly
on `[τ₁, τ'] × ℝ`, and `(τ, X, θ) ↦ ∂ₓ(F, T)` is continuous on `{0 < τ < τ*(θ)}`.

* `DuhamelHyp.hasDerivAt_x`, `DuhamelHyp.abs_dSpace_le`: the space derivative of a Duhamel
  solution with `C¹` data, `∂ₓu(t) = S(dt)u₀' + ∫₀ᵗ∂ₓS(d(t − s))f(s) ds`, and its bound.
* `stability_dSpace`: Lipschitz dependence of `∂ₓ(F, T)` on the data in `C¹`.
-/
import ThermoBlowup.Stability

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

section Duh

variable {d t₁ M Mf : ℝ} {u f : ℝ → ℝ → ℝ}

/-- The Duhamel representation of `u(t)` as a function. -/
lemma DuhamelHyp.eq_semigroup (H : DuhamelHyp d t₁ M Mf u f) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ t₁) : u t = fun x => heatSG (d * t) (u 0) x + duhOp d f t x := by
  funext x
  rw [duhamel_representation H ht0 ht x]
  rfl

/-- **The space derivative of a Duhamel solution** with `C¹` data. -/
theorem DuhamelHyp.hasDerivAt_x (H : DuhamelHyp d t₁ M Mf u f) {K : ℝ} (Hs : SourceHyp t₁ K f)
    {M₀ M₁ : ℝ} {φ' : ℝ → ℝ} (hφ : C1Data M₀ M₁ (u 0) φ') {t : ℝ} (ht0 : 0 < t) (ht : t ≤ t₁)
    (x : ℝ) : HasDerivAt (u t) (heatSG (d * t) φ' x + duhOpX d f t x) x := by
  rw [H.eq_semigroup ht0 ht]
  exact (hasDerivAt_heatSG_of_deriv (mul_pos H.pos_d ht0) hφ.cont hφ.deriv hφ.cont'.measurable
    hφ.bdd hφ.bdd' x).add (hasDerivAt_duhOp_x H.pos_d Hs ht0.le ht x)

/-- **The bound for the space derivative of a Duhamel solution**:
`|∂ₓu(t)| ≤ ‖u₀'‖ + K · 2√t/√(πd)` when `|f| ≤ K`. -/
theorem DuhamelHyp.abs_dSpace_le (H : DuhamelHyp d t₁ M Mf u f) {K : ℝ}
    (Hs : SourceHyp t₁ K f) {M₀ M₁ : ℝ} {φ' : ℝ → ℝ} (hφ : C1Data M₀ M₁ (u 0) φ') {t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ t₁) (x : ℝ) :
    |dSpace u t x| ≤ M₁ + K * (2 * √t / √(π * d)) := by
  unfold dSpace
  rw [(H.hasDerivAt_x Hs hφ ht0 ht x).deriv]
  calc |heatSG (d * t) φ' x + duhOpX d f t x| ≤ |heatSG (d * t) φ' x| + |duhOpX d f t x| :=
        abs_add_le _ _
    _ ≤ M₁ + K * (2 * √t / √(π * d)) :=
        add_le_add (abs_heatSG_le hφ.cont'.aestronglyMeasurable hφ.bdd'
          (mul_pos H.pos_d ht0).le x) (abs_duhOpX_le H.pos_d Hs ht0.le ht x)

end Duh

/-- The difference of two `C¹` data, with a given bound for the difference of the derivatives. -/
lemma C1Data.sub {A₁ B₁ A₂ B₂ δ : ℝ} {φ₁ φ₁' φ₂ φ₂' : ℝ → ℝ} (h₁ : C1Data A₁ B₁ φ₁ φ₁')
    (h₂ : C1Data A₂ B₂ φ₂ φ₂') (hδ : ∀ y, |φ₁' y - φ₂' y| ≤ δ) :
    C1Data (A₁ + A₂) δ (fun y => φ₁ y - φ₂ y) (fun y => φ₁' y - φ₂' y) :=
  ⟨h₁.cont.sub h₂.cont, fun y => (h₁.deriv y).sub (h₂.deriv y), h₁.cont'.sub h₂.cont',
    fun y => le_trans (abs_sub _ _) (add_le_add (h₁.bdd y) (h₂.bdd y)), hδ⟩

section Classical

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

/-- The Duhamel hypotheses for the temperature from time `0`. -/
lemma IsClassicalSolution.duhamelHyp_T0 (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hg : Continuous g) {t : ℝ} (ht : 0 < t) (htm : t < τmax) :
    ∃ M Mf, DuhamelHyp 1 t M Mf T (fun s y => F s y * g (T s y)) := by
  obtain ⟨M, Mf, H⟩ := hsol.duhamelHyp_T hg le_rfl ht htm
  simp only [zero_add, sub_zero] at H
  exact ⟨M, Mf, H⟩

/-- The Duhamel hypotheses for the fuel from time `0`. -/
lemma IsClassicalSolution.duhamelHyp_F0 (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hν : 0 < ν) (hg : Continuous g) {t : ℝ} (ht : 0 < t) (htm : t < τmax) :
    ∃ M Mf, DuhamelHyp ν t M Mf F (fun s y => -(F s y * g (T s y))) := by
  obtain ⟨M, Mf, H⟩ := hsol.duhamelHyp_F hν hg le_rfl ht htm
  simp only [zero_add, sub_zero] at H
  exact ⟨M, Mf, H⟩

/-- The reaction `F g(T)` is a continuous bounded source on `[0, τ']`. -/
lemma IsClassicalSolution.react_cont (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hg : Continuous g) {τ' : ℝ} (hτ' : τ' < τmax) :
    ContinuousOn (Function.uncurry fun s y => F s y * g (T s y)) (Icc 0 τ' ×ˢ univ) := by
  have hsub : Icc 0 τ' ×ˢ (univ : Set ℝ) ⊆ Ico 0 τmax ×ˢ univ :=
    prod_mono (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hτ'⟩) subset_rfl
  exact (hsol.cont_F.mono hsub).mul (hg.comp_continuousOn (hsol.cont_T.mono hsub))

end Classical

/-! ### Lipschitz dependence of the space derivatives -/

section DerivStab

variable {ν : ℝ} {g : ℝ → ℝ}

/-- The space derivative of a difference of `C²` functions. -/
lemma dSpace_sub_eq {u₁ u₂ : ℝ → ℝ → ℝ} {t : ℝ} (h₁ : ContDiff ℝ 2 (u₁ t))
    (h₂ : ContDiff ℝ 2 (u₂ t)) (x : ℝ) :
    dSpace (fun s y => u₁ s y - u₂ s y) t x = dSpace u₁ t x - dSpace u₂ t x := by
  unfold dSpace
  exact deriv_sub ((h₁.differentiable two_ne_zero) x) ((h₂.differentiable two_ne_zero) x)

/-- **Lipschitz dependence of the space derivatives on the data in `C¹`.** For a `C¹` rate, a
bound `M` and a time `τ'` there is a constant `C` such that, for two classical solutions bounded by
`M` on `[0, t]`, `0 < t ≤ τ'`, whose data and data derivatives differ by at most `δ`, the space
derivatives at time `t` differ by at most `Cδ`. -/
theorem stability_dSpace (hν : 0 < ν) (hg : ContDiff ℝ 1 g) (M τ' : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ τ' →
      ∀ (F₀ T₀ F₀' T₀' Fd₁ Td₁ Fd₂ Td₂ : ℝ → ℝ) (A B τ₁ τ₂ : ℝ) (F₁ T₁ F₂ T₂ : ℝ → ℝ → ℝ),
      IsClassicalSolution ν g F₀ T₀ τ₁ F₁ T₁ → IsClassicalSolution ν g F₀' T₀' τ₂ F₂ T₂ →
      t < τ₁ → t < τ₂ →
      C1Data A B F₀ Fd₁ → C1Data A B T₀ Td₁ → C1Data A B F₀' Fd₂ → C1Data A B T₀' Td₂ →
      (∀ s ∈ Icc 0 t, ∀ X, |F₁ s X| ≤ M ∧ |T₁ s X| ≤ M ∧ |F₂ s X| ≤ M ∧ |T₂ s X| ≤ M) →
      ∀ δ : ℝ, (∀ X, |F₀ X - F₀' X| ≤ δ ∧ |T₀ X - T₀' X| ≤ δ ∧ |Fd₁ X - Fd₂ X| ≤ δ ∧
        |Td₁ X - Td₂ X| ≤ δ) →
      ∀ X, |dSpace F₁ t X - dSpace F₂ t X| ≤ C * δ ∧
        |dSpace T₁ t X - dSpace T₂ t X| ≤ C * δ := by
  have hgc := hg.continuous
  obtain ⟨C₀, hC₀, hstab⟩ := stability_const hν hg M τ'
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hgc M
  obtain ⟨Lg, hLg0, hLg⟩ := lipschitz_on_Icc_of_contDiff hg M
  set L := G + |M| * Lg + 1 with hL
  have hL0 : 0 < L := by positivity
  set K₁ := 2 * C₀ * L with hK₁
  set W := 2 * √τ' / √(π * min ν 1) with hW
  have hW0 : 0 ≤ W := by positivity
  refine ⟨1 + K₁ * W, by positivity, ?_⟩
  intro t ht0 htτ F₀ T₀ F₀' T₀' Fd₁ Td₁ Fd₂ Td₂ A B τ₁ τ₂ F₁ T₁ F₂ T₂ h₁ h₂ ht1 ht2
    hF₁ hT₁ hF₂ hT₂ hM δ hδ
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0).1
  -- the values differ by at most `C₀δ` on `[0, t]`
  have hval := hstab t ht0.le htτ F₀ T₀ F₀' T₀' τ₁ τ₂ F₁ T₁ F₂ T₂ h₁ h₂ ht1 ht2 hM δ
    (fun X => ⟨(hδ X).1, (hδ X).2.1⟩)
  -- the reactions differ by at most `K₁δ`
  have hreact : ∀ s ∈ Icc 0 t, ∀ Y, |F₁ s Y * g (T₁ s Y) - F₂ s Y * g (T₂ s Y)| ≤ K₁ * δ := by
    intro s hs Y
    obtain ⟨m1, m2, m3, m4⟩ := hM s hs Y
    obtain ⟨v1, v2⟩ := hval s hs Y
    have e : F₁ s Y * g (T₁ s Y) - F₂ s Y * g (T₂ s Y) =
        (F₁ s Y - F₂ s Y) * g (T₁ s Y) + F₂ s Y * (g (T₁ s Y) - g (T₂ s Y)) := by ring
    rw [e]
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
  -- the Duhamel hypotheses of the differences
  obtain ⟨Ma, Mfa, Ha⟩ := h₁.duhamelHyp_T0 hgc ht0 ht1
  obtain ⟨Mb, Mfb, Hb⟩ := h₂.duhamelHyp_T0 hgc ht0 ht2
  obtain ⟨Mc, Mfc, Hc⟩ := h₁.duhamelHyp_F0 hν hgc ht0 ht1
  obtain ⟨Md, Mfd, Hd⟩ := h₂.duhamelHyp_F0 hν hgc ht0 ht2
  have HT := Ha.sub Hb
  have HF := Hc.sub Hd
  have hsT : SourceHyp t (K₁ * δ)
      (fun s y => F₁ s y * g (T₁ s y) - F₂ s y * g (T₂ s y)) :=
    ⟨(h₁.react_cont hgc ht1).sub (h₂.react_cont hgc ht2), hreact⟩
  have hsF : SourceHyp t (K₁ * δ)
      (fun s y => -(F₁ s y * g (T₁ s y)) - -(F₂ s y * g (T₂ s y))) := by
    refine ⟨((h₁.react_cont hgc ht1).neg).sub ((h₂.react_cont hgc ht2).neg), fun s hs y => ?_⟩
    rw [show -(F₁ s y * g (T₁ s y)) - -(F₂ s y * g (T₂ s y)) =
      -(F₁ s y * g (T₁ s y) - F₂ s y * g (T₂ s y)) by ring, abs_neg]
    exact hreact s hs y
  -- the data of the differences
  have dT : C1Data (A + A) δ ((fun s y => T₁ s y - T₂ s y) 0) (fun y => Td₁ y - Td₂ y) := by
    have e : (fun s y => T₁ s y - T₂ s y) 0 = fun y => T₀ y - T₀' y := by
      funext y; simp only [h₁.initial_T, h₂.initial_T]
    rw [e]
    exact hT₁.sub hT₂ fun y => (hδ y).2.2.2
  have dF : C1Data (A + A) δ ((fun s y => F₁ s y - F₂ s y) 0) (fun y => Fd₁ y - Fd₂ y) := by
    have e : (fun s y => F₁ s y - F₂ s y) 0 = fun y => F₀ y - F₀' y := by
      funext y; simp only [h₁.initial_F, h₂.initial_F]
    rw [e]
    exact hF₁.sub hF₂ fun y => (hδ y).2.2.1
  have hWt : ∀ d' : ℝ, min ν 1 ≤ d' → 2 * √t / √(π * d') ≤ W := by
    intro d' hd'
    have hm : 0 < min ν 1 := lt_min hν one_pos
    rw [hW]
    apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
    exact Real.sqrt_le_sqrt (by nlinarith [pi_pos])
  have hKδ : 0 ≤ K₁ * δ := by positivity
  intro X
  have hFs := h₁.contDiffSpace_F t ⟨ht0, ht1⟩
  have hFs' := h₂.contDiffSpace_F t ⟨ht0, ht2⟩
  have hTs := h₁.contDiffSpace_T t ⟨ht0, ht1⟩
  have hTs' := h₂.contDiffSpace_T t ⟨ht0, ht2⟩
  constructor
  · have b := HF.abs_dSpace_le hsF dF ht0 le_rfl X
    rw [dSpace_sub_eq hFs hFs'] at b
    have := hWt ν (min_le_left _ _)
    calc _ ≤ δ + K₁ * δ * (2 * √t / √(π * ν)) := b
      _ ≤ δ + K₁ * δ * W := by gcongr
      _ = (1 + K₁ * W) * δ := by ring
  · have b := HT.abs_dSpace_le hsT dT ht0 le_rfl X
    rw [dSpace_sub_eq hTs hTs'] at b
    have := hWt 1 (min_le_right _ _)
    calc _ ≤ δ + K₁ * δ * (2 * √t / √(π * 1)) := b
      _ ≤ δ + K₁ * δ * W := by gcongr
      _ = (1 + K₁ * W) * δ := by ring

end DerivStab

/-! ### Second space derivatives -/

section Duh2

variable {d t₁ M Mf : ℝ} {u f : ℝ → ℝ → ℝ}

/-- **The second space derivative of a Duhamel solution** with `C¹` data and a `C¹` source:
`∂ₓ²u(t) = ∂ₓS(dt)u₀' + ∫₀ᵗ∂ₓS(d(t − s))∂ₓf(s) ds`. -/
theorem DuhamelHyp.dSpace2_eq (H : DuhamelHyp d t₁ M Mf u f) {K K' : ℝ} {f' : ℝ → ℝ → ℝ}
    (Hs : SourceHyp t₁ K f) (Hs' : SourceHyp t₁ K' f') (hC : SourceC1 t₁ f f') {M₀ M₁ : ℝ}
    {φ' : ℝ → ℝ} (hφ : C1Data M₀ M₁ (u 0) φ') {t : ℝ} (ht0 : 0 < t) (ht : t ≤ t₁) (x : ℝ) :
    dSpace2 u t x = heatSGx (d * t) φ' x + duhOpX d f' t x := by
  unfold dSpace2
  have e : deriv (u t) = fun y => heatSG (d * t) φ' y + duhOpX d f t y :=
    funext fun y => (H.hasDerivAt_x Hs hφ ht0 ht y).deriv
  rw [e]
  exact ((hasDerivAt_heatSG_x (mul_pos H.pos_d ht0) hφ.cont'.aestronglyMeasurable hφ.bdd' x).add
    (hasDerivAt_duhOpX_x H.pos_d Hs Hs' hC ht0.le ht x)).deriv

/-- The bound for the second space derivative of a Duhamel solution. -/
theorem DuhamelHyp.abs_dSpace2_le (H : DuhamelHyp d t₁ M Mf u f) {K K' : ℝ}
    {f' : ℝ → ℝ → ℝ} (Hs : SourceHyp t₁ K f) (Hs' : SourceHyp t₁ K' f') (hC : SourceC1 t₁ f f')
    {M₀ M₁ : ℝ} {φ' : ℝ → ℝ} (hφ : C1Data M₀ M₁ (u 0) φ') {t : ℝ} (ht0 : 0 < t) (ht : t ≤ t₁)
    (x : ℝ) :
    |dSpace2 u t x| ≤ M₁ * (1 / √(π * (d * t))) + K' * (2 * √t / √(π * d)) := by
  rw [H.dSpace2_eq Hs Hs' hC hφ ht0 ht x]
  calc |heatSGx (d * t) φ' x + duhOpX d f' t x| ≤ |heatSGx (d * t) φ' x| + |duhOpX d f' t x| :=
        abs_add_le _ _
    _ ≤ _ := add_le_add (abs_heatSGx_le (mul_pos H.pos_d ht0) hφ.bdd' x)
        (abs_duhOpX_le H.pos_d Hs' ht0.le ht x)

end Duh2

/-- The second space derivative of a difference of `C²` functions. -/
lemma dSpace2_sub_eq {u₁ u₂ : ℝ → ℝ → ℝ} {t : ℝ} (h₁ : ContDiff ℝ 2 (u₁ t))
    (h₂ : ContDiff ℝ 2 (u₂ t)) (x : ℝ) :
    dSpace2 (fun s y => u₁ s y - u₂ s y) t x = dSpace2 u₁ t x - dSpace2 u₂ t x := by
  unfold dSpace2
  have hd1 : deriv (fun z => u₁ t z - u₂ t z) = fun z => deriv (u₁ t) z - deriv (u₂ t) z := by
    funext z
    exact deriv_sub ((h₁.differentiable two_ne_zero) z) ((h₂.differentiable two_ne_zero) z)
  show deriv (deriv (fun z => u₁ t z - u₂ t z)) x = _
  rw [hd1]
  exact deriv_sub (h₁.differentiable_deriv_two x) (h₂.differentiable_deriv_two x)

/-- The algebra of the differentiated reaction `∂ₓ(F g(T)) = F' g(T) + F g'(T) T'`. -/
lemma react_deriv_diff {a₁ a₂ b₁ b₂ p₁ p₂ q₁ q₂ g₁ g₂ h₁ h₂ G Lg G' Lg' M D e0 e1 : ℝ}
    (hg₁ : |g₁| ≤ G) (hgL : |g₁ - g₂| ≤ Lg * |b₁ - b₂|) (hh₁ : |h₁| ≤ G') (hh₂ : |h₂| ≤ G')
    (hhL : |h₁ - h₂| ≤ Lg' * |b₁ - b₂|) (ha₂ : |a₂| ≤ M) (hp₂ : |p₂| ≤ D) (hq₁ : |q₁| ≤ D)
    (ea : |a₁ - a₂| ≤ e0) (eb : |b₁ - b₂| ≤ e0) (ep : |p₁ - p₂| ≤ e1) (eq : |q₁ - q₂| ≤ e1)
    (hLg : 0 ≤ Lg) (hLg' : 0 ≤ Lg') :
    |(p₁ * g₁ + a₁ * (h₁ * q₁)) - (p₂ * g₂ + a₂ * (h₂ * q₂))| ≤
      e1 * G + D * (Lg * e0) + e0 * G' * D + M * (Lg' * e0) * D + M * G' * e1 := by
  have he0 : 0 ≤ e0 := le_trans (abs_nonneg _) ea
  have hG' : 0 ≤ G' := le_trans (abs_nonneg _) hh₁
  have hM : 0 ≤ M := le_trans (abs_nonneg _) ha₂
  have hD : 0 ≤ D := le_trans (abs_nonneg _) hp₂
  have e : (p₁ * g₁ + a₁ * (h₁ * q₁)) - (p₂ * g₂ + a₂ * (h₂ * q₂)) =
      (p₁ - p₂) * g₁ + p₂ * (g₁ - g₂) + (a₁ - a₂) * h₁ * q₁ + a₂ * (h₁ - h₂) * q₁ +
        a₂ * h₂ * (q₁ - q₂) := by ring
  rw [e]
  have t1 : |(p₁ - p₂) * g₁| ≤ e1 * G := by
    rw [abs_mul]; exact mul_le_mul ep hg₁ (abs_nonneg _) (le_trans (abs_nonneg _) ep)
  have t2 : |p₂ * (g₁ - g₂)| ≤ D * (Lg * e0) := by
    rw [abs_mul]
    exact mul_le_mul hp₂ (le_trans hgL (mul_le_mul_of_nonneg_left eb hLg)) (abs_nonneg _) hD
  have t3 : |(a₁ - a₂) * h₁ * q₁| ≤ e0 * G' * D := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ea hh₁ (abs_nonneg _) he0) hq₁ (abs_nonneg _)
      (mul_nonneg he0 hG')
  have t4 : |a₂ * (h₁ - h₂) * q₁| ≤ M * (Lg' * e0) * D := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ha₂ (le_trans hhL (mul_le_mul_of_nonneg_left eb hLg'))
      (abs_nonneg _) hM) hq₁ (abs_nonneg _) (mul_nonneg hM (mul_nonneg hLg' he0))
  have t5 : |a₂ * h₂ * (q₁ - q₂)| ≤ M * G' * e1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ha₂ hh₂ (abs_nonneg _) hM) eq (abs_nonneg _)
      (mul_nonneg hM hG')
  have s1 := abs_add_le ((p₁ - p₂) * g₁ + p₂ * (g₁ - g₂) + (a₁ - a₂) * h₁ * q₁ +
    a₂ * (h₁ - h₂) * q₁) (a₂ * h₂ * (q₁ - q₂))
  have s2 := abs_add_le ((p₁ - p₂) * g₁ + p₂ * (g₁ - g₂) + (a₁ - a₂) * h₁ * q₁)
    (a₂ * (h₁ - h₂) * q₁)
  have s3 := abs_add_le ((p₁ - p₂) * g₁ + p₂ * (g₁ - g₂)) ((a₁ - a₂) * h₁ * q₁)
  have s4 := abs_add_le ((p₁ - p₂) * g₁) (p₂ * (g₁ - g₂))
  linarith

section DerivStab2

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

/-- The space derivative of the reaction along a solution, `∂ₓ(F g(T))`. -/
noncomputable def reactX (g : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  dSpace F s y * g (T s y) + F s y * (deriv g (T s y) * dSpace T s y)

lemma IsClassicalSolution.react_hasDerivAt (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hg : ContDiff ℝ 1 g) {s : ℝ} (hs : s ∈ Ioo 0 τmax) (y : ℝ) :
    HasDerivAt (fun y => F s y * g (T s y)) (reactX g F T s y) y := by
  have hF := ((hsol.contDiffSpace_F s hs).differentiable two_ne_zero y).hasDerivAt
  have hT := ((hsol.contDiffSpace_T s hs).differentiable two_ne_zero y).hasDerivAt
  have hgd := ((hg.differentiable one_ne_zero) (T s y)).hasDerivAt
  exact hF.mul (hgd.comp (h := T s) y hT)

lemma IsClassicalSolution.reactX_cont (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hg : ContDiff ℝ 1 g) : ContinuousOn (Function.uncurry (reactX g F T)) (Ioo 0 τmax ×ˢ univ) := by
  have hsub : Ioo 0 τmax ×ˢ (univ : Set ℝ) ⊆ Ico 0 τmax ×ˢ univ :=
    prod_mono Ioo_subset_Ico_self subset_rfl
  have h1 : ContinuousOn (fun p : ℝ × ℝ => dSpace F p.1 p.2) (Ioo 0 τmax ×ˢ univ) :=
    hsol.contDeriv_F.2.1
  have h2 : ContinuousOn (fun p : ℝ × ℝ => g (T p.1 p.2)) (Ioo 0 τmax ×ˢ univ) :=
    hg.continuous.comp_continuousOn (hsol.cont_T.mono hsub)
  have h3 : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioo 0 τmax ×ˢ univ) :=
    hsol.cont_F.mono hsub
  have h4 : ContinuousOn (fun p : ℝ × ℝ => deriv g (T p.1 p.2)) (Ioo 0 τmax ×ˢ univ) :=
    (hg.continuous_deriv le_rfl).comp_continuousOn (hsol.cont_T.mono hsub)
  have h5 : ContinuousOn (fun p : ℝ × ℝ => dSpace T p.1 p.2) (Ioo 0 τmax ×ˢ univ) :=
    hsol.contDeriv_T.2.1
  exact (h1.mul h2).add (h3.mul (h4.mul h5))

set_option maxHeartbeats 1000000 in
/-- **Lipschitz dependence of the second space derivatives on the data in `C¹`**, for times
`t ≥ τ₀' > 0` and a `C²` rate. -/
theorem stability_dSpace2 (hν : 0 < ν) (hg : ContDiff ℝ 2 g) (M B τ₀' τ' : ℝ) (hτ₀' : 0 < τ₀') :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, τ₀' ≤ t → t ≤ τ' →
      ∀ (F₀ T₀ F₀' T₀' Fd₁ Td₁ Fd₂ Td₂ : ℝ → ℝ) (A τ₁ τ₂ : ℝ) (F₁ T₁ F₂ T₂ : ℝ → ℝ → ℝ),
      IsClassicalSolution ν g F₀ T₀ τ₁ F₁ T₁ → IsClassicalSolution ν g F₀' T₀' τ₂ F₂ T₂ →
      t < τ₁ → t < τ₂ →
      C1Data A B F₀ Fd₁ → C1Data A B T₀ Td₁ → C1Data A B F₀' Fd₂ → C1Data A B T₀' Td₂ →
      (∀ s ∈ Icc 0 t, ∀ X, |F₁ s X| ≤ M ∧ |T₁ s X| ≤ M ∧ |F₂ s X| ≤ M ∧ |T₂ s X| ≤ M) →
      ∀ δ : ℝ, (∀ X, |F₀ X - F₀' X| ≤ δ ∧ |T₀ X - T₀' X| ≤ δ ∧ |Fd₁ X - Fd₂ X| ≤ δ ∧
        |Td₁ X - Td₂ X| ≤ δ) →
      ∀ X, |dSpace2 F₁ t X - dSpace2 F₂ t X| ≤ C * δ ∧
        |dSpace2 T₁ t X - dSpace2 T₂ t X| ≤ C * δ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hgc := hg1.continuous
  obtain ⟨C₀, hC₀, hstab⟩ := stability_const hν hg1 M τ'
  obtain ⟨C₁, hC₁, hstab1⟩ := stability_dSpace hν hg1 M τ'
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hgc M
  obtain ⟨Lg, hLg0, hLg⟩ := lipschitz_on_Icc_of_contDiff hg1 M
  have hg' : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g from hg)).2.2
  obtain ⟨G', hG'0, hG'⟩ := exists_bound_on_Icc hg'.continuous M
  obtain ⟨Lg', hLg'0, hLg'⟩ := lipschitz_on_Icc_of_contDiff hg' M
  have hm : 0 < min ν 1 := lt_min hν one_pos
  set W := 2 * √τ' / √(π * min ν 1) with hW
  have hW0 : 0 ≤ W := by positivity
  set D := |B| + |M| * G * W with hD
  set L := G + |M| * Lg + 1 with hL
  set K₁ := 2 * C₀ * L with hK₁
  set K₂ := C₁ * G + D * (Lg * C₀) + C₀ * G' * D + |M| * (Lg' * C₀) * D + |M| * G' * C₁ with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set V := 1 / √(π * (min ν 1 * (τ₀' / 2))) with hV
  have hV0 : 0 ≤ V := by positivity
  refine ⟨C₁ * V + K₂ * W + 1, by positivity, ?_⟩
  intro t ht0 htτ F₀ T₀ F₀' T₀' Fd₁ Td₁ Fd₂ Td₂ A τ₁ τ₂ F₁ T₁ F₂ T₂ h₁ h₂ ht1 ht2
    hF₁ hT₁ hF₂ hT₂ hM δ hδ
  have ht : 0 < t := lt_of_lt_of_le hτ₀' ht0
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0).1
  -- values and first derivatives
  have hval : ∀ s ∈ Icc 0 t, ∀ X, |F₁ s X - F₂ s X| ≤ C₀ * δ ∧ |T₁ s X - T₂ s X| ≤ C₀ * δ :=
    hstab t ht.le htτ F₀ T₀ F₀' T₀' τ₁ τ₂ F₁ T₁ F₂ T₂ h₁ h₂ ht1 ht2 hM δ
      (fun X => ⟨(hδ X).1, (hδ X).2.1⟩)
  have hder : ∀ s, 0 < s → s ≤ t → ∀ X, |dSpace F₁ s X - dSpace F₂ s X| ≤ C₁ * δ ∧
      |dSpace T₁ s X - dSpace T₂ s X| ≤ C₁ * δ := fun s hs0 hst =>
    hstab1 s hs0 (le_trans hst htτ) F₀ T₀ F₀' T₀' Fd₁ Td₁ Fd₂ Td₂ A B τ₁ τ₂ F₁ T₁ F₂ T₂ h₁ h₂
      (lt_of_le_of_lt hst ht1) (lt_of_le_of_lt hst ht2) hF₁ hT₁ hF₂ hT₂
      (fun s' hs' X => hM s' ⟨hs'.1, le_trans hs'.2 hst⟩ X) δ hδ
  -- bounds for the derivatives of each solution
  have hWs : ∀ s d' : ℝ, 0 ≤ s → s ≤ τ' → min ν 1 ≤ d' → 2 * √s / √(π * d') ≤ W := by
    intro s d' hs0 hs hd'
    rw [hW]
    apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
    exact Real.sqrt_le_sqrt (by nlinarith [pi_pos])
  have dbound : ∀ {F₀ T₀ Fd Td : ℝ → ℝ} {τ₃ : ℝ} {F T : ℝ → ℝ → ℝ},
      IsClassicalSolution ν g F₀ T₀ τ₃ F T → t < τ₃ → C1Data A B F₀ Fd → C1Data A B T₀ Td →
      (∀ s ∈ Icc 0 t, ∀ X, |F s X| ≤ M ∧ |T s X| ≤ M) →
      ∀ s, 0 < s → s ≤ t → ∀ X, |dSpace F s X| ≤ D ∧ |dSpace T s X| ≤ D := by
    intro F₀ T₀ Fd Td τ₃ F T hs htτ₃ hFd hTd hMs s hs0 hst X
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
    have hF0 : F 0 = F₀ := funext hs.initial_F
    have hT0 : T 0 = T₀ := funext hs.initial_T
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
  have hreactX : ∀ s, 0 < s → s ≤ t → ∀ Y,
      |reactX g F₁ T₁ s Y - reactX g F₂ T₂ s Y| ≤ K₂ * δ := by
    intro s hs0 hst Y
    have hs : s ∈ Icc 0 t := ⟨hs0.le, hst⟩
    obtain ⟨m1, m2, m3, m4⟩ := hM s hs Y
    obtain ⟨v1, v2⟩ := hval s hs Y
    obtain ⟨w1, w2⟩ := hder s hs0 hst Y
    have hb := react_deriv_diff (hG _ m2) (hLg _ _ m2 m4) (hG' _ m2) (hG' _ m4)
      (hLg' _ _ m2 m4) (le_trans m3 (le_abs_self M)) (db₂ s hs0 hst Y).1 (db₁ s hs0 hst Y).2
      v1 v2 w1 w2 hLg0 hLg'0
    unfold reactX
    calc _ ≤ _ := hb
      _ = K₂ * δ := by rw [hK₂]; ring
  -- the shifted Duhamel hypotheses from `a = t/2`
  set a := t / 2 with ha
  have ha0 : 0 < a := by positivity
  have hat : a < t := by linarith
  have hta : t - a = t / 2 := by linarith
  have hshift : Continuous fun p : ℝ × ℝ => ((a + p.1, p.2) : ℝ × ℝ) := by fun_prop
  have hmapI : MapsTo (fun p : ℝ × ℝ => ((a + p.1, p.2) : ℝ × ℝ)) (Icc 0 (t - a) ×ˢ univ)
      (Icc 0 t ×ˢ univ) :=
    fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have hmapO : ∀ τ₃, t < τ₃ → MapsTo (fun p : ℝ × ℝ => ((a + p.1, p.2) : ℝ × ℝ))
      (Icc 0 (t - a) ×ˢ univ) (Ioo 0 τ₃ ×ˢ univ) :=
    fun τ₃ hτ₃ p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have hc1 := (h₁.react_cont hgc ht1).comp hshift.continuousOn hmapI
  have hc2 := (h₂.react_cont hgc ht2).comp hshift.continuousOn hmapI
  have hcX1 := (h₁.reactX_cont hg1).comp hshift.continuousOn (hmapO τ₁ ht1)
  have hcX2 := (h₂.reactX_cont hg1).comp hshift.continuousOn (hmapO τ₂ ht2)
  have hIa : ∀ s ∈ Icc 0 (t - a), a + s ∈ Icc 0 t ∧ 0 < a + s ∧ a + s ≤ t := fun s hs =>
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1], by linarith [hs.2]⟩
  have HsT : SourceHyp (t - a) (K₁ * δ)
      (fun s y => F₁ (a + s) y * g (T₁ (a + s) y) - F₂ (a + s) y * g (T₂ (a + s) y)) :=
    ⟨hc1.sub hc2, fun s hs y => hreact (a + s) (hIa s hs).1 y⟩
  have HsT' : SourceHyp (t - a) (K₂ * δ)
      (fun s y => reactX g F₁ T₁ (a + s) y - reactX g F₂ T₂ (a + s) y) :=
    ⟨hcX1.sub hcX2, fun s hs y => hreactX (a + s) (hIa s hs).2.1 (hIa s hs).2.2 y⟩
  have hCT : SourceC1 (t - a)
      (fun s y => F₁ (a + s) y * g (T₁ (a + s) y) - F₂ (a + s) y * g (T₂ (a + s) y))
      (fun s y => reactX g F₁ T₁ (a + s) y - reactX g F₂ T₂ (a + s) y) :=
    ⟨fun s hs y => (h₁.react_hasDerivAt hg1 ⟨(hIa s hs).2.1, by linarith [(hIa s hs).2.2]⟩ y).sub
      (h₂.react_hasDerivAt hg1 ⟨(hIa s hs).2.1, by linarith [(hIa s hs).2.2]⟩ y)⟩
  have HsF : SourceHyp (t - a) (K₁ * δ)
      (fun s y => -(F₁ (a + s) y * g (T₁ (a + s) y)) - -(F₂ (a + s) y * g (T₂ (a + s) y))) := by
    refine ⟨hc1.neg.sub hc2.neg, fun s hs y => ?_⟩
    rw [show -(F₁ (a + s) y * g (T₁ (a + s) y)) - -(F₂ (a + s) y * g (T₂ (a + s) y)) =
      -(F₁ (a + s) y * g (T₁ (a + s) y) - F₂ (a + s) y * g (T₂ (a + s) y)) by ring, abs_neg]
    exact hreact (a + s) (hIa s hs).1 y
  have HsF' : SourceHyp (t - a) (K₂ * δ)
      (fun s y => -reactX g F₁ T₁ (a + s) y - -reactX g F₂ T₂ (a + s) y) := by
    refine ⟨hcX1.neg.sub hcX2.neg, fun s hs y => ?_⟩
    rw [show -reactX g F₁ T₁ (a + s) y - -reactX g F₂ T₂ (a + s) y =
      -(reactX g F₁ T₁ (a + s) y - reactX g F₂ T₂ (a + s) y) by ring, abs_neg]
    exact hreactX (a + s) (hIa s hs).2.1 (hIa s hs).2.2 y
  have hCF : SourceC1 (t - a)
      (fun s y => -(F₁ (a + s) y * g (T₁ (a + s) y)) - -(F₂ (a + s) y * g (T₂ (a + s) y)))
      (fun s y => -reactX g F₁ T₁ (a + s) y - -reactX g F₂ T₂ (a + s) y) :=
    ⟨fun s hs y => (h₁.react_hasDerivAt hg1 ⟨(hIa s hs).2.1, by linarith [(hIa s hs).2.2]⟩
      y).neg.sub (h₂.react_hasDerivAt hg1 ⟨(hIa s hs).2.1, by linarith [(hIa s hs).2.2]⟩ y).neg⟩
  -- the data at time `a`
  have haτ₁ : a ∈ Ioo 0 τ₁ := ⟨ha0, by linarith⟩
  have haτ₂ : a ∈ Ioo 0 τ₂ := ⟨ha0, by linarith⟩
  have dataD : ∀ {u₁ u₂ : ℝ → ℝ → ℝ}, ContDiff ℝ 2 (u₁ a) → ContDiff ℝ 2 (u₂ a) →
      (∀ y, |u₁ a y| ≤ M ∧ |u₂ a y| ≤ M) → (∀ y, |dSpace u₁ a y - dSpace u₂ a y| ≤ C₁ * δ) →
      C1Data (2 * M) (C₁ * δ) ((fun s y => u₁ (a + s) y - u₂ (a + s) y) 0)
        (fun y => dSpace u₁ a y - dSpace u₂ a y) := by
    intro u₁ u₂ hu₁ hu₂ hbd hdd
    have e : (fun s y => u₁ (a + s) y - u₂ (a + s) y) 0 = fun y => u₁ a y - u₂ a y := by
      funext y; simp only [add_zero]
    rw [e]
    refine ⟨hu₁.continuous.sub hu₂.continuous, fun y => ?_,
      (hu₁.continuous_deriv (by norm_num)).sub (hu₂.continuous_deriv (by norm_num)),
      fun y => ?_, hdd⟩
    · exact ((hu₁.differentiable two_ne_zero) y).hasDerivAt.sub
        ((hu₂.differentiable two_ne_zero) y).hasDerivAt
    · have := abs_sub (u₁ a y) (u₂ a y)
      linarith [(hbd y).1, (hbd y).2]
  have haIcc : a ∈ Icc 0 t := ⟨ha0.le, hat.le⟩
  have dT := dataD (h₁.contDiffSpace_T a haτ₁) (h₂.contDiffSpace_T a haτ₂)
    (fun y => ⟨(hM a haIcc y).2.1, (hM a haIcc y).2.2.2⟩) (fun y => (hder a ha0 hat.le y).2)
  have dF := dataD (h₁.contDiffSpace_F a haτ₁) (h₂.contDiffSpace_F a haτ₂)
    (fun y => ⟨(hM a haIcc y).1, (hM a haIcc y).2.2.1⟩) (fun y => (hder a ha0 hat.le y).1)
  obtain ⟨Ma, Mfa, Ha⟩ := h₁.duhamelHyp_T hgc ha0.le hat ht1
  obtain ⟨Mb, Mfb, Hb⟩ := h₂.duhamelHyp_T hgc ha0.le hat ht2
  obtain ⟨Mc, Mfc, Hc⟩ := h₁.duhamelHyp_F hν hgc ha0.le hat ht1
  obtain ⟨Md, Mfd, Hd⟩ := h₂.duhamelHyp_F hν hgc ha0.le hat ht2
  have HT := Ha.sub Hb
  have HF := Hc.sub Hd
  have hta0 : 0 < t - a := by linarith
  -- the factors
  have hVle : ∀ d' : ℝ, min ν 1 ≤ d' → 1 / √(π * (d' * (t - a))) ≤ V := by
    intro d' hd'
    rw [hV]
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_sqrt
    have : min ν 1 * (τ₀' / 2) ≤ d' * (t - a) := by
      rw [hta]; exact mul_le_mul hd' (by linarith) (by positivity) (by linarith)
    nlinarith [pi_pos]
  have hWle : ∀ d' : ℝ, min ν 1 ≤ d' → 2 * √(t - a) / √(π * d') ≤ W :=
    fun d' hd' => hWs (t - a) d' hta0.le (by linarith) hd'
  have hshift2 : ∀ {u₁ u₂ : ℝ → ℝ → ℝ} (x : ℝ),
      dSpace2 (fun s y => u₁ (a + s) y - u₂ (a + s) y) (t - a) x =
        dSpace2 (fun s y => u₁ s y - u₂ s y) t x := by
    intro u₁ u₂ x
    show deriv (deriv (fun y => u₁ (a + (t - a)) y - u₂ (a + (t - a)) y)) x =
      deriv (deriv (fun y => u₁ t y - u₂ t y)) x
    rw [show a + (t - a) = t by ring]
  have hCδ1 : 0 ≤ C₁ * δ := by positivity
  have hK2δ : 0 ≤ K₂ * δ := by positivity
  intro X
  constructor
  · have b := HF.abs_dSpace2_le HsF HsF' hCF dF hta0 le_rfl X
    rw [hshift2 (u₁ := F₁) (u₂ := F₂) X, dSpace2_sub_eq (h₁.contDiffSpace_F t ⟨ht, ht1⟩)
      (h₂.contDiffSpace_F t ⟨ht, ht2⟩)] at b
    have v := hVle ν (min_le_left _ _)
    have w := hWle ν (min_le_left _ _)
    calc _ ≤ C₁ * δ * (1 / √(π * (ν * (t - a)))) + K₂ * δ * (2 * √(t - a) / √(π * ν)) := b
      _ ≤ C₁ * δ * V + K₂ * δ * W := by gcongr
      _ ≤ (C₁ * V + K₂ * W + 1) * δ := by nlinarith
  · have b := HT.abs_dSpace2_le HsT HsT' hCT dT hta0 le_rfl X
    rw [hshift2 (u₁ := T₁) (u₂ := T₂) X, dSpace2_sub_eq (h₁.contDiffSpace_T t ⟨ht, ht1⟩)
      (h₂.contDiffSpace_T t ⟨ht, ht2⟩)] at b
    have v := hVle 1 (min_le_right _ _)
    have w := hWle 1 (min_le_right _ _)
    calc _ ≤ C₁ * δ * (1 / √(π * (1 * (t - a)))) + K₂ * δ * (2 * √(t - a) / √(π * 1)) := b
      _ ≤ C₁ * δ * V + K₂ * δ * W := by gcongr
      _ ≤ (C₁ * V + K₂ * W + 1) * δ := by nlinarith

end DerivStab2

/-! ### Data depending on a parameter: the derivatives -/

/-- Joint continuity at an interior time from uniform convergence on a time interval around it and
continuity at a fixed parameter. -/
lemma continuousWithinAt_of_unif' {Q : Type*} [TopologicalSpace Q] {U : Q → ℝ → ℝ → ℝ}
    (S : Set (ℝ × ℝ × Q)) {τ₀ X₀ τl τ' : ℝ} {θ₀ : Q} (h0 : τl < τ₀) (h1 : τ₀ < τ')
    (hunif : ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ s ∈ Icc τl τ', ∀ X, |U θ s X - U θ₀ s X| ≤ ε)
    (hc : ContinuousAt (Function.uncurry (U θ₀)) (τ₀, X₀)) :
    ContinuousWithinAt (fun p : ℝ × ℝ × Q => U p.2.2 p.1 p.2.1) S (τ₀, X₀, θ₀) := by
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have hfst : Tendsto (fun p : ℝ × ℝ × Q => p.1) (𝓝[S] (τ₀, X₀, θ₀)) (𝓝 τ₀) :=
    (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto (fun p : ℝ × ℝ × Q => p.2.2) (𝓝[S] (τ₀, X₀, θ₀)) (𝓝 θ₀) :=
    ((continuous_snd.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have hmap : Tendsto (fun p : ℝ × ℝ × Q => ((p.1, p.2.1) : ℝ × ℝ)) (𝓝[S] (τ₀, X₀, θ₀))
      (𝓝 (τ₀, X₀)) :=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _).mono_left
      nhdsWithin_le_nhds
  have e1 := (Metric.tendsto_nhds.mp (hc.tendsto.comp hmap)) (ε / 2) (by positivity)
  have e2 := hsnd.eventually (hunif (ε / 4) (by positivity))
  have e3 : ∀ᶠ p in 𝓝[S] (τ₀, X₀, θ₀), p.1 < τ' := hfst.eventually (eventually_lt_nhds h1)
  have e4 : ∀ᶠ p in 𝓝[S] (τ₀, X₀, θ₀), τl < p.1 := hfst.eventually (eventually_gt_nhds h0)
  filter_upwards [e1, e2, e3, e4] with p hp1 hp2 hp3 hp4
  have k := hp2 p.1 ⟨hp4.le, hp3.le⟩ p.2.1
  simp only [Function.comp_apply, Function.uncurry_apply_pair] at hp1
  rw [Real.dist_eq] at hp1 ⊢
  calc |U p.2.2 p.1 p.2.1 - U θ₀ τ₀ X₀|
      ≤ |U p.2.2 p.1 p.2.1 - U θ₀ p.1 p.2.1| + |U θ₀ p.1 p.2.1 - U θ₀ τ₀ X₀| :=
        abs_sub_le _ _ _
    _ < ε := by linarith

set_option maxHeartbeats 1000000 in
/-- **Continuous dependence of the derivatives on a parameter** (Lemma `rc9:physical`). Let the
data depend on a parameter `θ` continuously in `C¹` (sup norms of the data and of their
derivatives), with uniform `C¹` bounds, and let `(τ*(θ), F_θ, T_θ)` be maximal solutions. Then
`∂ₓ(F, T)`, `∂ₓ²(F, T)` and `∂_τ(F, T)` converge uniformly on `[τ₁, τ'] × ℝ` as `θ → θ₀`, for
`0 < τ₁` and `τ' < τ*(θ₀)`, and they are continuous functions of `(τ, X, θ)` on
`{0 < τ < τ*(θ)}`. -/
theorem maxSol_param_deriv {Q : Type*} [TopologicalSpace Q] {ν : ℝ} {g : ℝ → ℝ} (hν : 0 < ν)
    (hg : ContDiff ℝ 2 g) {F₀ T₀ Fd Td : Q → ℝ → ℝ} {A B : ℝ} {τs : Q → EReal}
    {F T : Q → ℝ → ℝ → ℝ} (hmax : ∀ θ, IsMaxSol ν g (F₀ θ) (T₀ θ) (τs θ) (F θ) (T θ))
    (hdata : ∀ θ, C1Data A B (F₀ θ) (Fd θ) ∧ C1Data A B (T₀ θ) (Td θ))
    (hcont : ∀ θ₀, ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ X, |F₀ θ X - F₀ θ₀ X| ≤ ε ∧
      |T₀ θ X - T₀ θ₀ X| ≤ ε ∧ |Fd θ X - Fd θ₀ X| ≤ ε ∧ |Td θ X - Td θ₀ X| ≤ ε) :
    (∀ θ₀ (τl τ' : ℝ), 0 < τl → (τ' : EReal) < τs θ₀ → ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀,
      ∀ s ∈ Icc τl τ', ∀ X,
        |dSpace (F θ) s X - dSpace (F θ₀) s X| ≤ ε ∧ |dSpace (T θ) s X - dSpace (T θ₀) s X| ≤ ε ∧
        |dSpace2 (F θ) s X - dSpace2 (F θ₀) s X| ≤ ε ∧
        |dSpace2 (T θ) s X - dSpace2 (T θ₀) s X| ≤ ε ∧
        |dTime (F θ) s X - dTime (F θ₀) s X| ≤ ε ∧ |dTime (T θ) s X - dTime (T θ₀) s X| ≤ ε) ∧
    ContinuousOn (fun p : ℝ × ℝ × Q => dSpace (F p.2.2) p.1 p.2.1)
      {p | 0 < p.1 ∧ (p.1 : EReal) < τs p.2.2} ∧
    ContinuousOn (fun p : ℝ × ℝ × Q => dSpace (T p.2.2) p.1 p.2.1)
      {p | 0 < p.1 ∧ (p.1 : EReal) < τs p.2.2} ∧
    ContinuousOn (fun p : ℝ × ℝ × Q => dSpace2 (F p.2.2) p.1 p.2.1)
      {p | 0 < p.1 ∧ (p.1 : EReal) < τs p.2.2} ∧
    ContinuousOn (fun p : ℝ × ℝ × Q => dSpace2 (T p.2.2) p.1 p.2.1)
      {p | 0 < p.1 ∧ (p.1 : EReal) < τs p.2.2} ∧
    ContinuousOn (fun p : ℝ × ℝ × Q => dTime (F p.2.2) p.1 p.2.1)
      {p | 0 < p.1 ∧ (p.1 : EReal) < τs p.2.2} ∧
    ContinuousOn (fun p : ℝ × ℝ × Q => dTime (T p.2.2) p.1 p.2.1)
      {p | 0 < p.1 ∧ (p.1 : EReal) < τs p.2.2} := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hgc := hg1.continuous
  -- uniform convergence
  have hunif : ∀ θ₀ (τl τ' : ℝ), 0 < τl → (τ' : EReal) < τs θ₀ → ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀,
      ∀ s ∈ Icc τl τ', ∀ X,
        |dSpace (F θ) s X - dSpace (F θ₀) s X| ≤ ε ∧ |dSpace (T θ) s X - dSpace (T θ₀) s X| ≤ ε ∧
        |dSpace2 (F θ) s X - dSpace2 (F θ₀) s X| ≤ ε ∧
        |dSpace2 (T θ) s X - dSpace2 (T θ₀) s X| ≤ ε ∧
        |dTime (F θ) s X - dTime (F θ₀) s X| ≤ ε ∧ |dTime (T θ) s X - dTime (T θ₀) s X| ≤ ε := by
    intro θ₀ τl τ' hτl hτ' ε hε
    by_cases hlt : τ' < τl
    · exact Eventually.of_forall fun θ s hs => absurd (lt_of_lt_of_le hlt (le_trans hs.1 hs.2))
        (lt_irrefl _)
    push Not at hlt
    have hτ'0 : 0 ≤ τ' := by linarith
    obtain ⟨τ₂, hτ₂, hsol₀⟩ := (hmax θ₀).exists_gt hτ'0 hτ'
    obtain ⟨M₁, hM₁⟩ := hsol₀.bounded τ' ⟨hτ'0, hτ₂⟩
    have hM₁0 : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM₁ 0 ⟨le_rfl, hτ'0⟩ 0).1
    obtain ⟨δ₀, hδ₀, C, hC, hlsc⟩ := (hmax θ₀).lsc hν hg1 hτ'0 hτ'
    obtain ⟨C₁, hC₁, hstab1⟩ := stability_dSpace hν hg1 (M₁ + 1) τ'
    obtain ⟨C₂, hC₂, hstab2⟩ := stability_dSpace2 hν hg (M₁ + 1) B τl τ' hτl
    obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hgc (M₁ + 1)
    obtain ⟨Lg, hLg0, hLg⟩ := lipschitz_on_Icc_of_contDiff hg1 (M₁ + 1)
    set K := C₁ + C₂ + ν * C₂ + G * C + (M₁ + 1) * Lg * C + 1 with hK
    have hK0 : 0 < K := by positivity
    set δ := min (δ₀ / 2) (min (1 / (2 * C)) (ε / K)) with hδ
    have hδpos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hδ1 : δ ≤ 1 / (2 * C) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ2 : δ ≤ ε / K := le_trans (min_le_right _ _) (min_le_right _ _)
    have hKδ : K * δ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hδ2 hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    have hCδ : C * δ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hδ1 hC.le
      rwa [show C * (1 / (2 * C)) = 1 / 2 by field_simp] at this
    filter_upwards [hcont θ₀ δ hδpos] with θ hθ s hs X
    obtain ⟨hτθ, hclose⟩ := hlsc (F₀ θ) (T₀ θ) (τs θ) (F θ) (T θ) (hmax θ) δ
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (fun X => ⟨(hθ X).1, (hθ X).2.1⟩)
    obtain ⟨τ₃, hτ₃, hsolθ⟩ := (hmax θ).exists_gt hτ'0 hτθ
    have hs0 : 0 < s := lt_of_lt_of_le hτl hs.1
    have hbd : ∀ s' ∈ Icc 0 s, ∀ X, |F θ s' X| ≤ M₁ + 1 ∧ |T θ s' X| ≤ M₁ + 1 ∧
        |F θ₀ s' X| ≤ M₁ + 1 ∧ |T θ₀ s' X| ≤ M₁ + 1 := by
      intro s' hs' X
      have hs'' : s' ∈ Icc 0 τ' := ⟨hs'.1, le_trans hs'.2 hs.2⟩
      obtain ⟨c1, c2⟩ := hclose s' hs'' X
      obtain ⟨b1, b2⟩ := hM₁ s' hs'' X
      have e1 := abs_sub_abs_le_abs_sub (F θ s' X) (F θ₀ s' X)
      have e2 := abs_sub_abs_le_abs_sub (T θ s' X) (T θ₀ s' X)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hsτ₃ : s < τ₃ := lt_of_le_of_lt hs.2 hτ₃
    have hsτ₂ : s < τ₂ := lt_of_le_of_lt hs.2 hτ₂
    have hd : ∀ X, |F₀ θ X - F₀ θ₀ X| ≤ δ ∧ |T₀ θ X - T₀ θ₀ X| ≤ δ ∧ |Fd θ X - Fd θ₀ X| ≤ δ ∧
        |Td θ X - Td θ₀ X| ≤ δ := hθ
    obtain ⟨d1, d2⟩ := hstab1 s hs0 hs.2 (F₀ θ) (T₀ θ) (F₀ θ₀) (T₀ θ₀) (Fd θ) (Td θ) (Fd θ₀)
      (Td θ₀) A B τ₃ τ₂ (F θ) (T θ) (F θ₀) (T θ₀) hsolθ hsol₀ hsτ₃ hsτ₂ (hdata θ).1 (hdata θ).2
      (hdata θ₀).1 (hdata θ₀).2 hbd δ hd X
    obtain ⟨d3, d4⟩ := hstab2 s hs.1 hs.2 (F₀ θ) (T₀ θ) (F₀ θ₀) (T₀ θ₀) (Fd θ) (Td θ) (Fd θ₀)
      (Td θ₀) A τ₃ τ₂ (F θ) (T θ) (F θ₀) (T θ₀) hsolθ hsol₀ hsτ₃ hsτ₂ (hdata θ).1 (hdata θ).2
      (hdata θ₀).1 (hdata θ₀).2 hbd δ hd X
    -- the reaction difference
    obtain ⟨c1, c2⟩ := hclose s ⟨hs0.le, hs.2⟩ X
    obtain ⟨m1, m2, m3, m4⟩ := hbd s ⟨hs0.le, le_rfl⟩ X
    have hr : |F θ s X * g (T θ s X) - F θ₀ s X * g (T θ₀ s X)| ≤ (G * C + (M₁ + 1) * Lg * C) * δ := by
      have e : F θ s X * g (T θ s X) - F θ₀ s X * g (T θ₀ s X) =
          (F θ s X - F θ₀ s X) * g (T θ s X) + F θ₀ s X * (g (T θ s X) - g (T θ₀ s X)) := by ring
      rw [e]
      have k1 : |(F θ s X - F θ₀ s X) * g (T θ s X)| ≤ C * δ * G := by
        rw [abs_mul]; exact mul_le_mul c1 (hG _ m2) (abs_nonneg _) (by positivity)
      have k2 : |F θ₀ s X * (g (T θ s X) - g (T θ₀ s X))| ≤ (M₁ + 1) * (Lg * (C * δ)) := by
        rw [abs_mul]
        exact mul_le_mul m3 (le_trans (hLg _ _ m2 m4) (mul_le_mul_of_nonneg_left c2 hLg0))
          (abs_nonneg _) (by positivity)
      calc _ ≤ |(F θ s X - F θ₀ s X) * g (T θ s X)| +
            |F θ₀ s X * (g (T θ s X) - g (T θ₀ s X))| := abs_add_le _ _
        _ ≤ C * δ * G + (M₁ + 1) * (Lg * (C * δ)) := add_le_add k1 k2
        _ = (G * C + (M₁ + 1) * Lg * C) * δ := by ring
    have hpF : dTime (F θ) s X - dTime (F θ₀) s X = ν * (dSpace2 (F θ) s X - dSpace2 (F θ₀) s X) -
        (F θ s X * g (T θ s X) - F θ₀ s X * g (T θ₀ s X)) := by
      rw [hsolθ.pde_F s ⟨hs0, hsτ₃⟩ X, hsol₀.pde_F s ⟨hs0, hsτ₂⟩ X]; ring
    have hpT : dTime (T θ) s X - dTime (T θ₀) s X = (dSpace2 (T θ) s X - dSpace2 (T θ₀) s X) +
        (F θ s X * g (T θ s X) - F θ₀ s X * g (T θ₀ s X)) := by
      rw [hsolθ.pde_T s ⟨hs0, hsτ₃⟩ X, hsol₀.pde_T s ⟨hs0, hsτ₂⟩ X]; ring
    have hδ0 := hδpos.le
    have hM1 : (0 : ℝ) ≤ M₁ + 1 := by linarith
    have p1 := mul_nonneg hν.le hC₂.le
    have p2 := mul_nonneg hG0 hC.le
    have p3 := mul_nonneg (mul_nonneg hM1 hLg0) hC.le
    have k1 : C₁ * δ ≤ ε :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith [hC₂.le]) hδ0) hKδ
    have k2 : C₂ * δ ≤ ε :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith [hC₁.le]) hδ0) hKδ
    have k3 : ν * (C₂ * δ) + (G * C + (M₁ + 1) * Lg * C) * δ ≤ ε := by
      refine le_trans ?_ hKδ
      have : ν * (C₂ * δ) + (G * C + (M₁ + 1) * Lg * C) * δ =
          (ν * C₂ + G * C + (M₁ + 1) * Lg * C) * δ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith [hC₁.le, hC₂.le]) hδ0
    have k4 : C₂ * δ + (G * C + (M₁ + 1) * Lg * C) * δ ≤ ε := by
      refine le_trans ?_ hKδ
      have : C₂ * δ + (G * C + (M₁ + 1) * Lg * C) * δ = (C₂ + G * C + (M₁ + 1) * Lg * C) * δ := by
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith [hC₁.le]) hδ0
    refine ⟨le_trans d1 k1, le_trans d2 k1, le_trans d3 k2, le_trans d4 k2, ?_, ?_⟩
    · rw [hpF]
      calc _ ≤ |ν * (dSpace2 (F θ) s X - dSpace2 (F θ₀) s X)| +
            |F θ s X * g (T θ s X) - F θ₀ s X * g (T θ₀ s X)| := abs_sub _ _
        _ ≤ ν * (C₂ * δ) + (G * C + (M₁ + 1) * Lg * C) * δ := by
          rw [abs_mul, abs_of_pos hν]
          exact add_le_add (mul_le_mul_of_nonneg_left d3 hν.le) hr
        _ ≤ ε := k3
    · rw [hpT]
      calc _ ≤ |dSpace2 (T θ) s X - dSpace2 (T θ₀) s X| +
            |F θ s X * g (T θ s X) - F θ₀ s X * g (T θ₀ s X)| := abs_add_le _ _
        _ ≤ C₂ * δ + (G * C + (M₁ + 1) * Lg * C) * δ := add_le_add d4 hr
        _ ≤ ε := k4
  -- a time strictly between
  have hbtw : ∀ θ₀, ∀ τ : ℝ, (τ : EReal) < τs θ₀ → ∃ τ' : ℝ, τ < τ' ∧ (τ' : EReal) < τs θ₀ :=
    fun θ₀ τ hτ => by
      obtain ⟨x, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hτ
      exact ⟨x, EReal.coe_lt_coe_iff.mp h1, h2⟩
  refine ⟨hunif, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rintro ⟨τ₀, X₀, θ₀⟩ ⟨hτ0, hτs⟩
    obtain ⟨τ', hττ', hτ'⟩ := hbtw θ₀ τ₀ hτs
    obtain ⟨τ₂, hτ₂, hsol⟩ := (hmax θ₀).exists_gt (le_trans hτ0.le hττ'.le) hτ'
    have hmem : (τ₀, X₀) ∈ Ioo 0 τ₂ ×ˢ (univ : Set ℝ) := ⟨⟨hτ0, by linarith⟩, mem_univ _⟩
    have hopen : Ioo 0 τ₂ ×ˢ (univ : Set ℝ) ∈ 𝓝 (τ₀, X₀) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds hmem
    have hun := hunif θ₀ (τ₀ / 2) τ' (by positivity) hτ'
  · exact continuousWithinAt_of_unif' _ (by linarith) hττ'
      (fun ε hε => (hun ε hε).mono fun θ hθ s hs X => (hθ s hs X).1)
      ((hsol.contDeriv_F.2.1).continuousAt hopen)
  · exact continuousWithinAt_of_unif' _ (by linarith) hττ'
      (fun ε hε => (hun ε hε).mono fun θ hθ s hs X => (hθ s hs X).2.1)
      ((hsol.contDeriv_T.2.1).continuousAt hopen)
  · exact continuousWithinAt_of_unif' _ (by linarith) hττ'
      (fun ε hε => (hun ε hε).mono fun θ hθ s hs X => (hθ s hs X).2.2.1)
      ((hsol.contDeriv_F.2.2).continuousAt hopen)
  · exact continuousWithinAt_of_unif' _ (by linarith) hττ'
      (fun ε hε => (hun ε hε).mono fun θ hθ s hs X => (hθ s hs X).2.2.2.1)
      ((hsol.contDeriv_T.2.2).continuousAt hopen)
  · exact continuousWithinAt_of_unif' _ (by linarith) hττ'
      (fun ε hε => (hun ε hε).mono fun θ hθ s hs X => (hθ s hs X).2.2.2.2.1)
      ((hsol.contDeriv_F.1).continuousAt hopen)
  · exact continuousWithinAt_of_unif' _ (by linarith) hττ'
      (fun ε hε => (hun ε hε).mono fun θ hθ s hs X => (hθ s hs X).2.2.2.2.2)
      ((hsol.contDeriv_T.1).continuousAt hopen)

end ThermoBlowup
