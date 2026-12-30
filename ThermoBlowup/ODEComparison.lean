/-
# One-dimensional minimum and comparison principles

The ordinary-differential comparison arguments of the paper (Section `uc8:tools`,
Lemma `rc9:hotmaxeps`, Lemma `uc8:strip` (b), ...) all rest on the elementary minimum
principle for
`𝔏 y = -d y'' + b(x) y' + κ(x) y`, `d ≥ 0`, `κ > 0`:
at a negative interior minimum, `y' = 0` and `y'' ≥ 0`, so `𝔏 y < 0`.

We prove
* `ode_min_principle`            : Dirichlet data at both ends;
* `ode_min_principle_neumann`    : a Neumann condition `y'(α) = 0` at the left end;
* `interval_comparison`          : `|𝔏 y| ≤ 𝔏 Ω`, `|y| ≤ Ω` at both ends ⇒ `|y| ≤ Ω`;
* `interval_comparison_neumann`  : the same with Neumann conditions at the left end;
* `halfline_comparison`          : the half-line version, with an auxiliary supersolution
  `Ω₂` that eventually dominates `y` (the device used in Lemmas `uc8:hotmax`, `rc9:hotmaxeps`).

Derivatives are Mathlib's `deriv`; the functions are assumed differentiable on an open set
containing the closed interval (or half-line) under consideration, with `deriv y` differentiable
at the points where the equation is used.
-/
import ThermoBlowup.MaxPrinciple
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Real Set Filter Topology

namespace ThermoBlowup

/-- The operator `𝔏 y (x) = -d y''(x) + b(x) y'(x) + κ(x) y(x)`. -/
noncomputable def odeOp (d : ℝ) (b κ : ℝ → ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  -d * deriv (deriv y) x + b x * deriv y x + κ x * y x

/-- `deriv (u - s w) = deriv u - s deriv w` near points of an open set where both are
differentiable. -/
lemma deriv_sub_smul_eventually {u w : ℝ → ℝ} {s x : ℝ} {U : Set ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hu : ∀ z ∈ U, DifferentiableAt ℝ u z) (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) :
    deriv (fun y => u y - s * w y) =ᶠ[𝓝 x] fun y => deriv u y - s * deriv w y := by
  filter_upwards [hU.mem_nhds hx] with z hz
  exact ((hu z hz).hasDerivAt.sub ((hw z hz).hasDerivAt.const_mul s)).deriv

/-- Linearity of `𝔏` on `u - s w`, at a point of an open set where `u, w` are differentiable. -/
lemma odeOp_sub_smul {d : ℝ} {b κ u w : ℝ → ℝ} {s x : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hx : x ∈ U) (hu : ∀ z ∈ U, DifferentiableAt ℝ u z) (hw : ∀ z ∈ U, DifferentiableAt ℝ w z)
    (hu2 : DifferentiableAt ℝ (deriv u) x) (hw2 : DifferentiableAt ℝ (deriv w) x) :
    odeOp d b κ (fun y => u y - s * w y) x = odeOp d b κ u x - s * odeOp d b κ w x := by
  have hev := deriv_sub_smul_eventually (s := s) hU hx hu hw
  have hd1 : deriv (fun y => u y - s * w y) x = deriv u x - s * deriv w x := hev.eq_of_nhds
  have hd2 : deriv (deriv (fun y => u y - s * w y)) x =
      deriv (deriv u) x - s * deriv (deriv w) x := by
    rw [hev.deriv_eq]
    exact (hu2.hasDerivAt.sub (hw2.hasDerivAt.const_mul s)).deriv
  unfold odeOp
  rw [hd2, hd1]
  ring

/-- `deriv (u + c v) = deriv u + c deriv v` near points of an open set. -/
lemma deriv_add_smul_eventually {u v : ℝ → ℝ} {c x : ℝ} {U : Set ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hu : ∀ z ∈ U, DifferentiableAt ℝ u z) (hv : ∀ z ∈ U, DifferentiableAt ℝ v z) :
    deriv (fun y => u y + c * v y) =ᶠ[𝓝 x] fun y => deriv u y + c * deriv v y := by
  filter_upwards [hU.mem_nhds hx] with z hz
  exact ((hu z hz).hasDerivAt.add ((hv z hz).hasDerivAt.const_mul c)).deriv

/-- Linearity of `𝔏` on `u + c v`. -/
lemma odeOp_add_smul {d : ℝ} {b κ u v : ℝ → ℝ} {c x : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hx : x ∈ U) (hu : ∀ z ∈ U, DifferentiableAt ℝ u z) (hv : ∀ z ∈ U, DifferentiableAt ℝ v z)
    (hu2 : DifferentiableAt ℝ (deriv u) x) (hv2 : DifferentiableAt ℝ (deriv v) x) :
    odeOp d b κ (fun y => u y + c * v y) x = odeOp d b κ u x + c * odeOp d b κ v x := by
  have hev := deriv_add_smul_eventually (c := c) hU hx hu hv
  have hd1 : deriv (fun y => u y + c * v y) x = deriv u x + c * deriv v x := hev.eq_of_nhds
  have hd2 : deriv (deriv (fun y => u y + c * v y)) x =
      deriv (deriv u) x + c * deriv (deriv v) x := by
    rw [hev.deriv_eq]
    exact (hu2.hasDerivAt.add (hv2.hasDerivAt.const_mul c)).deriv
  unfold odeOp
  rw [hd2, hd1]
  ring

/-- `𝔏` of a constant multiple. -/
lemma odeOp_const_mul {d : ℝ} {b κ u : ℝ → ℝ} {c x : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hx : x ∈ U) (hu : ∀ z ∈ U, DifferentiableAt ℝ u z) (hu2 : DifferentiableAt ℝ (deriv u) x) :
    odeOp d b κ (fun y => c * u y) x = c * odeOp d b κ u x := by
  have hev : deriv (fun y => c * u y) =ᶠ[𝓝 x] fun y => c * deriv u y := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact ((hu z hz).hasDerivAt.const_mul c).deriv
  have hd1 : deriv (fun y => c * u y) x = c * deriv u x := hev.eq_of_nhds
  have hd2 : deriv (deriv (fun y => c * u y)) x = c * deriv (deriv u) x := by
    rw [hev.deriv_eq]
    exact (hu2.hasDerivAt.const_mul c).deriv
  unfold odeOp
  rw [hd2, hd1]
  ring

/-- `𝔏` of `u + e` for a constant `e`. -/
lemma odeOp_add_const {d : ℝ} {b κ u : ℝ → ℝ} {e x : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hx : x ∈ U) (hu : ∀ z ∈ U, DifferentiableAt ℝ u z) :
    odeOp d b κ (fun y => u y + e) x = odeOp d b κ u x + κ x * e := by
  have hev : deriv (fun y => u y + e) =ᶠ[𝓝 x] deriv u := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact ((hu z hz).hasDerivAt.add_const e).deriv
  have hd1 : deriv (fun y => u y + e) x = deriv u x := hev.eq_of_nhds
  have hd2 : deriv (deriv (fun y => u y + e)) x = deriv (deriv u) x := by rw [hev.deriv_eq]
  unfold odeOp
  rw [hd2, hd1]
  ring

/-! ### Minimum principles -/

/-- **Minimum principle, Dirichlet ends.** If `d ≥ 0`, `κ > 0` and `𝔏 Y ≥ 0` on `(α, β)`,
`Y(α) ≥ 0`, `Y(β) ≥ 0`, then `Y ≥ 0` on `[α, β]`. -/
theorem ode_min_principle {α β d : ℝ} {b κ Y : ℝ → ℝ} (hd : 0 ≤ d)
    (hY : ContinuousOn Y (Icc α β)) (hκ : ∀ x ∈ Ioo α β, 0 < κ x)
    (hL : ∀ x ∈ Ioo α β, 0 ≤ odeOp d b κ Y x)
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
  nlinarith [mul_nonneg hd hd2, mul_neg_of_pos_of_neg hκ0 hY0]

/-- At a minimum over `[α, β]` attained at the left end, where `Y'(α) = 0`, the second
derivative is nonnegative. -/
lemma deriv2_nonneg_of_min_left {Y : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hmin : ∀ x ∈ Icc α β, Y α ≤ Y x) (hd0 : deriv Y α = 0)
    (hdiff : ∀ x ∈ Ico α β, DifferentiableAt ℝ Y x)
    (hdiff2 : DifferentiableAt ℝ (deriv Y) α) : 0 ≤ deriv (deriv Y) α := by
  by_contra hneg
  push Not at hneg
  have hslope : Tendsto (slope (deriv Y) α) (𝓝[>] α) (𝓝 (deriv (deriv Y) α)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff2.hasDerivAt).mono_left
      (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  have hev : ∀ᶠ x in 𝓝[>] α, slope (deriv Y) α x < 0 := hslope.eventually (gt_mem_nhds hneg)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hu' : α < u := hu
  have hm : α < min u β := lt_min hu' hαβ
  set x₁ := (α + min u β) / 2 with hx₁
  have hx₁a : α < x₁ := by linarith
  have hx₁b : x₁ < min u β := by linarith
  have hx₁u : x₁ < u := lt_of_lt_of_le hx₁b (min_le_left _ _)
  have hx₁β : x₁ < β := lt_of_lt_of_le hx₁b (min_le_right _ _)
  have hneg' : ∀ x ∈ Ioo α x₁, deriv Y x < 0 := by
    intro x hx
    have h : slope (deriv Y) α x < 0 := hsub ⟨hx.1, lt_trans hx.2 hx₁u⟩
    rw [slope_def_field, hd0, sub_zero] at h
    have hxa : 0 < x - α := by linarith [hx.1]
    rcases div_neg_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
    · linarith
    · exact ha
  have hcont : ContinuousOn Y (Icc α x₁) := fun x hx =>
    (hdiff x ⟨hx.1, lt_of_le_of_lt hx.2 hx₁β⟩).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ Y (Ioo α x₁) := fun x hx =>
    (hdiff x ⟨hx.1.le, lt_trans hx.2 hx₁β⟩).differentiableWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope Y hx₁a hcont hdiffOn
  have hdξ := hneg' ξ hξ
  rw [hξeq] at hdξ
  have hdrop : Y x₁ - Y α < 0 := by
    rcases div_neg_iff.mp hdξ with ⟨_, hb⟩ | ⟨ha, _⟩
    · linarith
    · exact ha
  have := hmin x₁ ⟨hx₁a.le, hx₁β.le⟩
  linarith

/-- **Minimum principle with a Neumann condition at the left end.** If `Y'(α) = 0`,
`𝔏 Y ≥ 0` on `[α, β)` and `Y(β) ≥ 0`, then `Y ≥ 0` on `[α, β]`. -/
theorem ode_min_principle_neumann {α β d : ℝ} {b κ Y : ℝ → ℝ} (hαβ : α < β) (hd : 0 ≤ d)
    (hY : ContinuousOn Y (Icc α β)) (hdiff : ∀ x ∈ Ico α β, DifferentiableAt ℝ Y x)
    (hdiff2 : DifferentiableAt ℝ (deriv Y) α) (hneu : deriv Y α = 0)
    (hκ : ∀ x ∈ Ico α β, 0 < κ x) (hL : ∀ x ∈ Ico α β, 0 ≤ odeOp d b κ Y x)
    (hβ : 0 ≤ Y β) : ∀ x ∈ Icc α β, 0 ≤ Y x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, hx₁, hneg⟩ := hcon
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x₁, hx₁⟩ hY
  have hmin' := hmin
  rw [isMinOn_iff] at hmin'
  have hY0 : Y x₀ < 0 := lt_of_le_of_lt (hmin' x₁ hx₁) hneg
  have h2 : x₀ < β := lt_of_le_of_ne hx₀.2 (fun h => by rw [h] at hY0; linarith)
  rcases hx₀.1.lt_or_eq with h1 | h1
  · have hnhds : Icc α β ∈ 𝓝 x₀ := Icc_mem_nhds h1 h2
    have hloc : IsLocalMin Y x₀ := hmin.isLocalMin hnhds
    have hd1 : deriv Y x₀ = 0 := hloc.deriv_eq_zero
    have hd2 : 0 ≤ deriv (deriv Y) x₀ :=
      deriv_deriv_nonneg_of_isLocalMin hloc (hY.continuousAt hnhds)
    have hLx := hL x₀ ⟨h1.le, h2⟩
    unfold odeOp at hLx
    rw [hd1] at hLx
    have hκ0 := hκ x₀ ⟨h1.le, h2⟩
    nlinarith [mul_nonneg hd hd2, mul_neg_of_pos_of_neg hκ0 hY0]
  · have hmα : ∀ x ∈ Icc α β, Y α ≤ Y x := fun x hx => by rw [h1]; exact hmin' x hx
    have hYα : Y α < 0 := by rw [h1]; exact hY0
    have hd2 := deriv2_nonneg_of_min_left hαβ hmα hneu hdiff hdiff2
    have hLx := hL α ⟨le_rfl, hαβ⟩
    unfold odeOp at hLx
    rw [hneu] at hLx
    have hκ0 := hκ α ⟨le_rfl, hαβ⟩
    nlinarith [mul_nonneg hd hd2, mul_neg_of_pos_of_neg hκ0 hYα]

/-! ### Comparison principles -/

/-- **Comparison on an interval with Dirichlet ends.** Let `y, Ω` be differentiable on an open
set `U ⊇ [α, β]`, twice at the points of `(α, β)`. If `|𝔏 y| ≤ 𝔏 Ω` on `(α, β)` and `|y| ≤ Ω`
at both ends, then `|y| ≤ Ω` on `[α, β]`. -/
theorem interval_comparison {α β d : ℝ} {b κ y Ω : ℝ → ℝ} {U : Set ℝ} (hd : 0 ≤ d)
    (hU : IsOpen U) (hIU : Icc α β ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv y) x)
    (hΩ1 : ∀ x ∈ U, DifferentiableAt ℝ Ω x) (hΩ2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv Ω) x)
    (hκ : ∀ x ∈ Ioo α β, 0 < κ x)
    (hsuper : ∀ x ∈ Ioo α β, |odeOp d b κ y x| ≤ odeOp d b κ Ω x)
    (hα : |y α| ≤ Ω α) (hβ : |y β| ≤ Ω β) : ∀ x ∈ Icc α β, |y x| ≤ Ω x := by
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ x ∈ Icc α β, s * y x ≤ Ω x := by
    intro s hs
    have hsabs : ∀ t : ℝ, s * t ≤ |t| := fun t => by
      rcases hs with rfl | rfl
      · simpa using le_abs_self t
      · simpa using neg_le_abs t
    have hcont : ContinuousOn (fun z => Ω z - s * y z) (Icc α β) := fun z hz =>
      ((hΩ1 z (hIU hz)).sub ((hy1 z (hIU hz)).const_mul s)).continuousAt.continuousWithinAt
    have hmin := ode_min_principle (α := α) (β := β) (d := d) (b := b) (κ := κ)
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

/-- **Comparison on an interval with a Neumann condition at the left end.** If
`y'(α) = Ω'(α) = 0`, `|𝔏 y| ≤ 𝔏 Ω` on `[α, β)` and `|y(β)| ≤ Ω(β)`, then `|y| ≤ Ω` on
`[α, β]`. -/
theorem interval_comparison_neumann {α β d : ℝ} {b κ y Ω : ℝ → ℝ} {U : Set ℝ} (hαβ : α < β)
    (hd : 0 ≤ d) (hU : IsOpen U) (hIU : Icc α β ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : ∀ x ∈ Ico α β, DifferentiableAt ℝ (deriv y) x)
    (hΩ1 : ∀ x ∈ U, DifferentiableAt ℝ Ω x) (hΩ2 : ∀ x ∈ Ico α β, DifferentiableAt ℝ (deriv Ω) x)
    (hκ : ∀ x ∈ Ico α β, 0 < κ x)
    (hsuper : ∀ x ∈ Ico α β, |odeOp d b κ y x| ≤ odeOp d b κ Ω x)
    (hneuy : deriv y α = 0) (hneuΩ : deriv Ω α = 0) (hβ : |y β| ≤ Ω β) :
    ∀ x ∈ Icc α β, |y x| ≤ Ω x := by
  have hαU : α ∈ U := hIU ⟨le_rfl, hαβ.le⟩
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ x ∈ Icc α β, s * y x ≤ Ω x := by
    intro s hs
    have hsabs : ∀ t : ℝ, s * t ≤ |t| := fun t => by
      rcases hs with rfl | rfl
      · simpa using le_abs_self t
      · simpa using neg_le_abs t
    have hD : ∀ z ∈ U, DifferentiableAt ℝ (fun z => Ω z - s * y z) z := fun z hz =>
      (hΩ1 z hz).sub ((hy1 z hz).const_mul s)
    have hev := deriv_sub_smul_eventually (s := s) hU hαU hΩ1 hy1
    have hmin := ode_min_principle_neumann (α := α) (β := β) (d := d) (b := b) (κ := κ)
      (Y := fun z => Ω z - s * y z) hαβ hd
      (fun z hz => (hD z (hIU hz)).continuousAt.continuousWithinAt)
      (fun x hx => hD x (hIU (Ico_subset_Icc_self hx))) ?_ ?_ hκ ?_ ?_
    · intro x hx
      have := hmin x hx
      beta_reduce at this
      linarith
    · rw [hev.differentiableAt_iff]
      exact (hΩ2 α ⟨le_rfl, hαβ⟩).sub ((hy2 α ⟨le_rfl, hαβ⟩).const_mul s)
    · rw [hev.eq_of_nhds]; simp [hneuy, hneuΩ]
    · intro x hx
      rw [odeOp_sub_smul hU (hIU (Ico_subset_Icc_self hx)) hΩ1 hy1 (hΩ2 x hx) (hy2 x hx)]
      have h1 := hsuper x hx
      have h2 := hsabs (odeOp d b κ y x)
      linarith
    · linarith [hsabs (y β)]
  intro x hx
  rw [abs_le]
  constructor
  · have := key (-1) (Or.inr rfl) x hx; linarith
  · have := key 1 (Or.inl rfl) x hx; linarith

/-- **Comparison on a half-line.** Let `y, Ω, Ω₂` be differentiable on an open set
`U ⊇ [x₁, ∞)`, twice on `[x₁, ∞)`. If `|𝔏 y| ≤ 𝔏 Ω` and `𝔏 Ω₂ ≥ 0` on `[x₁, ∞)`, with
`Ω₂ > 0`, `|y(x₁)| ≤ Ω(x₁)`, and for every `ε > 0` eventually `|y| < Ω + ε Ω₂`, then
`|y| ≤ Ω` on `[x₁, ∞)`. -/
theorem halfline_comparison {x₁ d : ℝ} {b κ y Ω Ω₂ : ℝ → ℝ} {U : Set ℝ} (hd : 0 ≤ d)
    (hU : IsOpen U) (hIU : Ici x₁ ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : ∀ x ≥ x₁, DifferentiableAt ℝ (deriv y) x)
    (hΩ1 : ∀ x ∈ U, DifferentiableAt ℝ Ω x) (hΩ2 : ∀ x ≥ x₁, DifferentiableAt ℝ (deriv Ω) x)
    (hΩ₂1 : ∀ x ∈ U, DifferentiableAt ℝ Ω₂ x)
    (hΩ₂2 : ∀ x ≥ x₁, DifferentiableAt ℝ (deriv Ω₂) x)
    (hκ : ∀ x ≥ x₁, 0 < κ x)
    (hsuper : ∀ x ≥ x₁, |odeOp d b κ y x| ≤ odeOp d b κ Ω x)
    (hsuper₂ : ∀ x ≥ x₁, 0 ≤ odeOp d b κ Ω₂ x) (hΩ₂pos : ∀ x ≥ x₁, 0 < Ω₂ x)
    (hinit : |y x₁| ≤ Ω x₁) (hdom : ∀ ε > 0, ∀ᶠ x in atTop, |y x| < Ω x + ε * Ω₂ x) :
    ∀ x ≥ x₁, |y x| ≤ Ω x := by
  intro x hx
  -- for every `ε > 0`, `|y x| ≤ Ω x + ε Ω₂ x`
  have hε : ∀ ε > 0, |y x| ≤ Ω x + ε * Ω₂ x := by
    intro ε hεpos
    obtain ⟨X, hX, hXx⟩ := ((hdom ε hεpos).and (eventually_ge_atTop (max x x₁))).exists
    have hXx₁ : x₁ ≤ X := le_trans (le_max_right _ _) hXx
    have hxX : x ≤ X := le_trans (le_max_left _ _) hXx
    have hIU' : Icc x₁ X ⊆ U := fun z hz => hIU hz.1
    have hW1 : ∀ z ∈ U, DifferentiableAt ℝ (fun z => Ω z + ε * Ω₂ z) z := fun z hz =>
      (hΩ1 z hz).add ((hΩ₂1 z hz).const_mul ε)
    have hW2 : ∀ z ∈ Ioo x₁ X, DifferentiableAt ℝ (deriv (fun z => Ω z + ε * Ω₂ z)) z := by
      intro z hz
      rw [(deriv_add_smul_eventually (c := ε) hU (hIU (le_of_lt hz.1)) hΩ1
        hΩ₂1).differentiableAt_iff]
      exact (hΩ2 z (le_of_lt hz.1)).add ((hΩ₂2 z (le_of_lt hz.1)).const_mul ε)
    have hsup : ∀ z ∈ Ioo x₁ X,
        |odeOp d b κ y z| ≤ odeOp d b κ (fun z => Ω z + ε * Ω₂ z) z := by
      intro z hz
      rw [odeOp_add_smul hU (hIU (le_of_lt hz.1)) hΩ1 hΩ₂1 (hΩ2 z (le_of_lt hz.1))
        (hΩ₂2 z (le_of_lt hz.1))]
      have h1 := hsuper z (le_of_lt hz.1)
      have h2 := hsuper₂ z (le_of_lt hz.1)
      have h3 : 0 ≤ ε * odeOp d b κ Ω₂ z := mul_nonneg hεpos.le h2
      linarith
    have hinit' : |y x₁| ≤ Ω x₁ + ε * Ω₂ x₁ := by
      have := mul_pos hεpos (hΩ₂pos x₁ le_rfl)
      linarith
    have hcmp := interval_comparison (α := x₁) (β := X) (d := d) (b := b) (κ := κ) (y := y)
      (Ω := fun z => Ω z + ε * Ω₂ z) hd hU hIU' hy1 (fun z hz => hy2 z (le_of_lt hz.1)) hW1
      hW2 (fun z hz => hκ z (le_of_lt hz.1)) hsup hinit' hX.le
    exact hcmp x ⟨hx, hxX⟩
  -- let `ε → 0`
  by_contra hlt
  push Not at hlt
  have hΩ₂x := hΩ₂pos x hx
  have hpos : 0 < (|y x| - Ω x) / (2 * Ω₂ x) := by
    apply div_pos (by linarith) (by positivity)
  have := hε ((|y x| - Ω x) / (2 * Ω₂ x)) hpos
  have e : (|y x| - Ω x) / (2 * Ω₂ x) * Ω₂ x = (|y x| - Ω x) / 2 := by
    field_simp
  rw [e] at this
  linarith

end ThermoBlowup
