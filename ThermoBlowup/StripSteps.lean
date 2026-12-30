/-
# Steps 3 and 4, and the closing, of Lemma `directv4:lem:strip`

> *Step 3 (decay into the hot side).* On `[η_h, η(2)]` we have `p̃ ≥ c_h` by (H3)(i) (and
> `V₁ ≥ 0`), and `|ε̃| ≤ 2|L-2|a/P`. The maximum principle for `(directv4:eq:sigma-eta)` with the
> barriers `e^{-c₁(η-η_h)}`, `e^{-c₁(η(2)-η)}` and the constant `F̄/c_h` gives, on `[η_h, η(2)]`,
> `|ς(η)| ≤ |ς(η_h)|e^{-c₁(η-η_h)} + |ς(η(2))|e^{-c₁(η(2)-η)} + F̄/c_h`.

> *Step 4 (the endpoint).* On an interval of length `2`, `sup|g'| ≤ C(sup|g| + sup|g''|)`.
> Applied to `ς` on `[Z-1, Z+1]`, with `ς_ηη = F̃ - ε̃ς_η + p̃ς`, `|p̃| ≤ C` and `|ε̃| → 0`, it
> gives `|ς_η(Z)| ≤ C(sup_{[Z-1,Z+1]}|ς| + F̄)`.

Here `(directv4:eq:sigma-eta)` is `ς_ηη + ε̃ς_η - p̃ς = F̃` and `c₁ = √c_h/2`.

## What is formalized

* `strip_hot_decay`: Step 3, by comparison (`interval_comparison`) with the barrier
  `|ς(η_h)|e^{-c₁(η-η_h)} + |ς(η₂)|e^{-c₁(η₂-η)} + F̄/c_h`, under `p̃ ≥ c_h > 0` and
  `c₁² + |ε̃|c₁ ≤ p̃` (which holds for `c₁ = √c_h/2` once `|ε̃| ≤ √c_h`).
* `deriv_bound_unit`, `deriv_bound_two`: the interpolation inequality
  `|g'| ≤ 2 sup|g| + sup|g''|` on intervals of length `1` and `2`.
* `strip_endpoint`: Step 4: if `g'' = F - εg' + pg` on `[a, a+2]` with `|F| ≤ F̄`, `|ε| ≤ ½`,
  `|p| ≤ C_p` and `|g| ≤ M₀`, then `|g'| ≤ 2((2 + C_p)M₀ + F̄)` there.
* `strip_endpoint_combined`: Steps 3 and 4 together give `(directv4:eq:endpoint)` in the form
  `|ς(Z)| + |ς_η(Z)| ≤ (5 + 2C_p)(e^{c₁}(|ς(η_h)|e^{-c₁(Z-η_h)} + |ς(η₂)|e^{-c₁(η₂-Z)}) + F̄/c_h)
  + 2F̄` (in the paper `e^{-c₁(Z-η_h)} ≤ CP^{-c₁M}` and `e^{-c₁(η₂-Z)} ≤ e^{-c₁P/3}`).
* `strip_sigma_bound`: the consequences `Σ ≤ C|α| + CZ²T` and `|ς(η_h)| ≤ C|α| + CT` of Step 5.
* `strip_close`: the closing absorption, as an inequality between the quantities
  `T, R̃, F̄, Σ, |ς(η_h)|, K_h`.
-/
import ThermoBlowup.DirectHot
import ThermoBlowup.StripVariation

open Real Set Filter Topology

namespace ThermoBlowup

/-! ### Step 3: decay into the hot side -/

/-- **Lemma `directv4:lem:strip`, Step 3.** Let `ς'' + ες' - pς = F` on `(η_h, η₂)` with
`p ≥ c_h > 0`, `c₁² + |ε|c₁ ≤ p` and `|F| ≤ F̄`. Then on `[η_h, η₂]`
`|ς(η)| ≤ |ς(η_h)|e^{-c₁(η-η_h)} + |ς(η₂)|e^{-c₁(η₂-η)} + F̄/c_h`. -/
theorem strip_hot_decay {ηh η₂ c₁ ch Fbar : ℝ} {ς ε p F : ℝ → ℝ} {U : Set ℝ}
    (hc₁ : 0 ≤ c₁) (hch : 0 < ch) (hF0 : 0 ≤ Fbar)
    (hU : IsOpen U) (hIU : Icc ηh η₂ ⊆ U)
    (hς1 : ∀ x ∈ U, DifferentiableAt ℝ ς x)
    (hς2 : ∀ x ∈ Ioo ηh η₂, DifferentiableAt ℝ (deriv ς) x)
    (heq : ∀ x ∈ Ioo ηh η₂, deriv (deriv ς) x + ε x * deriv ς x - p x * ς x = F x)
    (hp : ∀ x ∈ Ioo ηh η₂, ch ≤ p x)
    (hmargin : ∀ x ∈ Ioo ηh η₂, c₁ ^ 2 + |ε x| * c₁ ≤ p x)
    (hF : ∀ x ∈ Ioo ηh η₂, |F x| ≤ Fbar) :
    ∀ x ∈ Icc ηh η₂, |ς x| ≤ |ς ηh| * exp (-c₁ * (x - ηh)) +
      |ς η₂| * exp (c₁ * (x - η₂)) + Fbar / ch := by
  set A₁ := |ς ηh| with hA₁
  set A₂ := |ς η₂| with hA₂
  have hA₁0 : 0 ≤ A₁ := abs_nonneg _
  have hA₂0 : 0 ≤ A₂ := abs_nonneg _
  set b : ℝ → ℝ := fun x => -ε x with hb
  set Ω : ℝ → ℝ := fun x => A₁ * exp (-c₁ * (x - ηh)) + A₂ * exp (c₁ * (x - η₂)) + Fbar / ch
    with hΩ
  have hΩd : ∀ x, HasDerivAt Ω (A₁ * (-c₁ * exp (-c₁ * (x - ηh))) +
      A₂ * (c₁ * exp (c₁ * (x - η₂)))) x := fun x =>
    ((((hasDerivAt_expAff _ ηh x).const_mul A₁).add
      ((hasDerivAt_expAff _ η₂ x).const_mul A₂)).add_const _)
  have hΩderiv : deriv Ω = fun x => A₁ * (-c₁ * exp (-c₁ * (x - ηh))) +
      A₂ * (c₁ * exp (c₁ * (x - η₂))) := funext fun x => (hΩd x).deriv
  have hΩd2 : ∀ x, HasDerivAt (deriv Ω) (A₁ * (-c₁ * (-c₁ * exp (-c₁ * (x - ηh)))) +
      A₂ * (c₁ * (c₁ * exp (c₁ * (x - η₂))))) x := by
    intro x
    rw [hΩderiv]
    exact (((hasDerivAt_expAff _ ηh x).const_mul (-c₁)).const_mul A₁).add
      (((hasDerivAt_expAff _ η₂ x).const_mul c₁).const_mul A₂)
  refine interval_comparison (d := 1) (b := b) (κ := p) (y := ς) (Ω := Ω) zero_le_one hU hIU hς1
    hς2 (fun x _ => (hΩd x).differentiableAt) (fun x _ => (hΩd2 x).differentiableAt)
    (fun x hx => lt_of_lt_of_le hch (hp x hx)) ?_ ?_ ?_
  · intro x hx
    have hop : odeOp 1 b p ς x = -F x := by
      unfold odeOp
      simp only [hb]
      linear_combination (-1 : ℝ) * heq x hx
    rw [hop, abs_neg]
    have hΩop : odeOp 1 b p Ω x = A₁ * exp (-c₁ * (x - ηh)) * (p x - c₁ ^ 2 + ε x * c₁) +
        A₂ * exp (c₁ * (x - η₂)) * (p x - c₁ ^ 2 - ε x * c₁) + p x * (Fbar / ch) := by
      unfold odeOp
      rw [(hΩd2 x).deriv, hΩderiv]
      simp only [hb, hΩ]
      ring
    rw [hΩop]
    have hm := hmargin x hx
    have hεc : |ε x * c₁| ≤ |ε x| * c₁ := by rw [abs_mul, abs_of_nonneg hc₁]
    obtain ⟨hε1, hε2⟩ := abs_le.mp hεc
    have t1 : 0 ≤ A₁ * exp (-c₁ * (x - ηh)) * (p x - c₁ ^ 2 + ε x * c₁) :=
      mul_nonneg (mul_nonneg hA₁0 (exp_pos _).le) (by linarith)
    have t2 : 0 ≤ A₂ * exp (c₁ * (x - η₂)) * (p x - c₁ ^ 2 - ε x * c₁) :=
      mul_nonneg (mul_nonneg hA₂0 (exp_pos _).le) (by linarith)
    have t3 : Fbar ≤ p x * (Fbar / ch) := by
      have h1 : ch * (Fbar / ch) = Fbar := mul_div_cancel₀ _ hch.ne'
      have h2 : ch * (Fbar / ch) ≤ p x * (Fbar / ch) :=
        mul_le_mul_of_nonneg_right (hp x hx) (div_nonneg hF0 hch.le)
      linarith
    linarith [hF x hx]
  · show |ς ηh| ≤ A₁ * exp (-c₁ * (ηh - ηh)) + A₂ * exp (c₁ * (ηh - η₂)) + Fbar / ch
    rw [sub_self, mul_zero, exp_zero, mul_one]
    have h1 : 0 ≤ A₂ * exp (c₁ * (ηh - η₂)) := mul_nonneg hA₂0 (exp_pos _).le
    have h2 : 0 ≤ Fbar / ch := div_nonneg hF0 hch.le
    linarith
  · show |ς η₂| ≤ A₁ * exp (-c₁ * (η₂ - ηh)) + A₂ * exp (c₁ * (η₂ - η₂)) + Fbar / ch
    rw [sub_self, mul_zero, exp_zero, mul_one]
    have h1 : 0 ≤ A₁ * exp (-c₁ * (η₂ - ηh)) := mul_nonneg hA₁0 (exp_pos _).le
    have h2 : 0 ≤ Fbar / ch := div_nonneg hF0 hch.le
    linarith

/-! ### Step 4: the interpolation inequality and the endpoint -/

/-- **Interpolation on a unit interval.** If `|g| ≤ M₀` and `|g''| ≤ M₂` on `[a, a+1]`, then
`|g'| ≤ 2M₀ + M₂` there. -/
lemma deriv_bound_unit {g g' g'' : ℝ → ℝ} {a M₀ M₂ : ℝ}
    (hd : ∀ t ∈ Icc a (a + 1), HasDerivAt g (g' t) t)
    (hd2 : ∀ t ∈ Icc a (a + 1), HasDerivAt g' (g'' t) t)
    (h0 : ∀ t ∈ Icc a (a + 1), |g t| ≤ M₀) (h2 : ∀ t ∈ Icc a (a + 1), |g'' t| ≤ M₂) :
    ∀ x ∈ Icc a (a + 1), |g' x| ≤ 2 * M₀ + M₂ := by
  intro x hx
  have ha : a < a + 1 := by linarith
  have hgc : ContinuousOn g (Icc a (a + 1)) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' ha hgc
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hcI : c ∈ Icc a (a + 1) := Ioo_subset_Icc_self hc
  have hgc' : |g' c| ≤ 2 * M₀ := by
    rw [hslope, show a + 1 - a = 1 by ring, div_one]
    have h1 := h0 (a + 1) ⟨by linarith, le_rfl⟩
    have h2 := h0 a ⟨le_rfl, by linarith⟩
    calc |g (a + 1) - g a| ≤ |g (a + 1)| + |g a| := abs_sub _ _
      _ ≤ 2 * M₀ := by linarith
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd2 t ht).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact h2 t ht) (convex_Icc a (a + 1)) hcI hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hxc : |x - c| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hcI.1, hcI.2]
  have hM₂ : 0 ≤ M₂ := le_trans (abs_nonneg _) (h2 x hx)
  have h3 : M₂ * |x - c| ≤ M₂ := by
    have := mul_le_mul_of_nonneg_left hxc hM₂
    linarith
  have h4 := abs_sub_abs_le_abs_sub (g' x) (g' c)
  linarith

/-- **Interpolation on an interval of length `2`.** If `|g| ≤ M₀` and `|g''| ≤ M₂` on
`[a, a+2]`, then `|g'| ≤ 2M₀ + M₂` there. -/
lemma deriv_bound_two {g g' g'' : ℝ → ℝ} {a M₀ M₂ : ℝ}
    (hd : ∀ t ∈ Icc a (a + 2), HasDerivAt g (g' t) t)
    (hd2 : ∀ t ∈ Icc a (a + 2), HasDerivAt g' (g'' t) t)
    (h0 : ∀ t ∈ Icc a (a + 2), |g t| ≤ M₀) (h2 : ∀ t ∈ Icc a (a + 2), |g'' t| ≤ M₂) :
    ∀ x ∈ Icc a (a + 2), |g' x| ≤ 2 * M₀ + M₂ := by
  intro x hx
  rcases le_total x (a + 1) with h | h
  · have hsub : Icc a (a + 1) ⊆ Icc a (a + 2) := Icc_subset_Icc le_rfl (by linarith)
    exact deriv_bound_unit (a := a) (fun t ht => hd t (hsub ht)) (fun t ht => hd2 t (hsub ht))
      (fun t ht => h0 t (hsub ht)) (fun t ht => h2 t (hsub ht)) x ⟨hx.1, h⟩
  · have hsub : Icc (a + 1) (a + 1 + 1) ⊆ Icc a (a + 2) :=
      Icc_subset_Icc (by linarith) (by linarith)
    exact deriv_bound_unit (a := a + 1) (fun t ht => hd t (hsub ht))
      (fun t ht => hd2 t (hsub ht)) (fun t ht => h0 t (hsub ht)) (fun t ht => h2 t (hsub ht)) x
      ⟨h, by linarith [hx.2]⟩

/-- **Lemma `directv4:lem:strip`, Step 4.** If `g'' = F - εg' + pg` on `[a, a+2]` with
`|F| ≤ F̄`, `|ε| ≤ ½`, `|p| ≤ C_p` and `|g| ≤ M₀`, then `|g'| ≤ 2((2 + C_p)M₀ + F̄)` on
`[a, a+2]`; in particular at the midpoint `Z = a + 1`. -/
theorem strip_endpoint {a M₀ Fbar Cp : ℝ} {g g' F ε p : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a (a + 2), HasDerivAt g (g' t) t)
    (hd2 : ∀ t ∈ Icc a (a + 2), HasDerivAt g' (F t - ε t * g' t + p t * g t) t)
    (h0 : ∀ t ∈ Icc a (a + 2), |g t| ≤ M₀) (hF : ∀ t ∈ Icc a (a + 2), |F t| ≤ Fbar)
    (hε : ∀ t ∈ Icc a (a + 2), |ε t| ≤ 1 / 2) (hp : ∀ t ∈ Icc a (a + 2), |p t| ≤ Cp) :
    ∀ x ∈ Icc a (a + 2), |g' x| ≤ 2 * ((2 + Cp) * M₀ + Fbar) := by
  have hne : (Icc a (a + 2)).Nonempty := ⟨a, le_rfl, by linarith⟩
  have hc' : ContinuousOn (fun t => |g' t|) (Icc a (a + 2)) := fun t ht =>
    (hd2 t ht).continuousAt.abs.continuousWithinAt
  obtain ⟨x₁, hx₁, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc'
  rw [isMaxOn_iff] at hmax
  set M₁ := |g' x₁| with hM₁
  have hCp : 0 ≤ Cp := le_trans (abs_nonneg _) (hp a ⟨le_rfl, by linarith⟩)
  -- `|g''| ≤ F̄ + M₁/2 + C_pM₀`
  have hg2 : ∀ t ∈ Icc a (a + 2), |F t - ε t * g' t + p t * g t| ≤ Fbar + M₁ / 2 + Cp * M₀ := by
    intro t ht
    have h1 : |ε t * g' t| ≤ 1 / 2 * M₁ := by
      rw [abs_mul]
      exact mul_le_mul (hε t ht) (hmax t ht) (abs_nonneg _) (by norm_num)
    have h2 : |p t * g t| ≤ Cp * M₀ := by
      rw [abs_mul]
      exact mul_le_mul (hp t ht) (h0 t ht) (abs_nonneg _) hCp
    have h3 := abs_add_le (F t - ε t * g' t) (p t * g t)
    have h4 := abs_sub (F t) (ε t * g' t)
    linarith [hF t ht]
  have hM₁b : M₁ ≤ 2 * M₀ + (Fbar + M₁ / 2 + Cp * M₀) := deriv_bound_two hd hd2 h0 hg2 x₁ hx₁
  intro x hx
  have := hmax x hx
  linarith

/-! ### Steps 3 and 4 together: `(directv4:eq:endpoint)` -/

/-- **`(directv4:eq:endpoint)`.** Let `ς'' = F - ες' + pς` on an open set `U ⊇ [η_h, η₂]`, with
`c_h ≤ p ≤ C_p`, `c₁² + |ε|c₁ ≤ p`, `|ε| ≤ ½` and `|F| ≤ F̄` on `[η_h, η₂]`, and let
`[Z-1, Z+1] ⊆ [η_h, η₂]`. Then `|ς(Z)| + |ς'(Z)| ≤ (5 + 2C_p)M₀ + 2F̄` with
`M₀ = e^{c₁}(|ς(η_h)|e^{-c₁(Z-η_h)} + |ς(η₂)|e^{-c₁(η₂-Z)}) + F̄/c_h`. -/
theorem strip_endpoint_combined {ηh η₂ Z c₁ ch Fbar Cp : ℝ} {ς ς' ε p F : ℝ → ℝ} {U : Set ℝ}
    (hc₁ : 0 ≤ c₁) (hch : 0 < ch) (hF0 : 0 ≤ Fbar)
    (hZ1 : ηh ≤ Z - 1) (hZ2 : Z + 1 ≤ η₂)
    (hU : IsOpen U) (hIU : Icc ηh η₂ ⊆ U)
    (hd1 : ∀ x ∈ U, HasDerivAt ς (ς' x) x)
    (hd2 : ∀ x ∈ U, HasDerivAt ς' (F x - ε x * ς' x + p x * ς x) x)
    (hp : ∀ x ∈ Icc ηh η₂, ch ≤ p x) (hpC : ∀ x ∈ Icc ηh η₂, p x ≤ Cp)
    (hmargin : ∀ x ∈ Icc ηh η₂, c₁ ^ 2 + |ε x| * c₁ ≤ p x)
    (hε : ∀ x ∈ Icc ηh η₂, |ε x| ≤ 1 / 2)
    (hF : ∀ x ∈ Icc ηh η₂, |F x| ≤ Fbar) :
    |ς Z| + |ς' Z| ≤ (5 + 2 * Cp) * (exp c₁ * (|ς ηh| * exp (-c₁ * (Z - ηh)) +
        |ς η₂| * exp (-c₁ * (η₂ - Z))) + Fbar / ch) + 2 * Fbar := by
  have hIoo : ∀ x ∈ Ioo ηh η₂, x ∈ Icc ηh η₂ := fun x hx => Ioo_subset_Icc_self hx
  have hderiv : ∀ x ∈ U, deriv ς =ᶠ[𝓝 x] ς' := fun x hx =>
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (hd1 y hy).deriv
  have hd2' : ∀ x ∈ U, HasDerivAt (deriv ς) (F x - ε x * ς' x + p x * ς x) x := fun x hx =>
    (hd2 x hx).congr_of_eventuallyEq (hderiv x hx)
  -- Step 3
  have h3 := strip_hot_decay (ηh := ηh) (η₂ := η₂) (ς := ς) (ε := ε) (p := p) (F := F) hc₁ hch
    hF0 hU hIU (fun x hx => (hd1 x hx).differentiableAt)
    (fun x hx => (hd2' x (hIU (hIoo x hx))).differentiableAt)
    (fun x hx => by
      have hxU := hIU (hIoo x hx)
      rw [(hd2' x hxU).deriv, (hd1 x hxU).deriv]
      ring)
    (fun x hx => hp x (hIoo x hx)) (fun x hx => hmargin x (hIoo x hx))
    (fun x hx => hF x (hIoo x hx))
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = exp c₁ * (|ς ηh| * exp (-c₁ * (Z - ηh)) +
      |ς η₂| * exp (-c₁ * (η₂ - Z))) + Fbar / ch := ⟨_, rfl⟩
  rw [← hM₀]
  have hsubI : Icc (Z - 1) (Z - 1 + 2) ⊆ Icc ηh η₂ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hM : ∀ t ∈ Icc (Z - 1) (Z - 1 + 2), |ς t| ≤ M₀ := by
    intro t ht
    have h := h3 t (hsubI ht)
    have e1 : exp (-c₁ * (t - ηh)) ≤ exp c₁ * exp (-c₁ * (Z - ηh)) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      have : c₁ * (Z - 1) ≤ c₁ * t := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hc₁
      linarith
    have e2 : exp (c₁ * (t - η₂)) ≤ exp c₁ * exp (-c₁ * (η₂ - Z)) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      have : c₁ * t ≤ c₁ * (Z + 1) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hc₁
      linarith
    have i1 := mul_le_mul_of_nonneg_left e1 (abs_nonneg (ς ηh))
    have i2 := mul_le_mul_of_nonneg_left e2 (abs_nonneg (ς η₂))
    have e : M₀ = |ς ηh| * (exp c₁ * exp (-c₁ * (Z - ηh))) +
        |ς η₂| * (exp c₁ * exp (-c₁ * (η₂ - Z))) + Fbar / ch := by rw [hM₀]; ring
    linarith
  -- Step 4
  have hZmem : Z ∈ Icc (Z - 1) (Z - 1 + 2) := ⟨by linarith, by linarith⟩
  have h4 := strip_endpoint (a := Z - 1) (M₀ := M₀) (Fbar := Fbar) (Cp := Cp) (g := ς) (g' := ς')
    (F := F) (ε := ε) (p := p)
    (fun t ht => hd1 t (hIU (hsubI ht))) (fun t ht => hd2 t (hIU (hsubI ht))) hM
    (fun t ht => hF t (hsubI ht)) (fun t ht => hε t (hsubI ht))
    (fun t ht => by
      have h1 := hp t (hsubI ht)
      rw [abs_of_pos (lt_of_lt_of_le hch h1)]
      exact hpC t (hsubI ht))
    Z hZmem
  have hZM := hM Z hZmem
  have e : (5 + 2 * Cp) * M₀ + 2 * Fbar = M₀ + 2 * ((2 + Cp) * M₀ + Fbar) := by ring
  linarith

/-! ### Consequences of Step 5 -/

/-- **Lemma `directv4:lem:strip`, consequences of Step 5.** With `A = Γ₁(η_h)` (the paper's
`Lα`) and `T = R̃ + |ς(Z)| + |ς'(Z)|`: `|ς| + |ς'| ≤ 2|A| + K(1+Z²)T` on `[-Z, Z]` (so
`Σ ≤ C|α| + CZ²T`) and `|ς(η_h)| ≤ |A| + KT`. -/
theorem strip_sigma_bound {ηh : ℝ} (hηh : 0 ≤ ηh) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), ηh ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      (∀ η ∈ Icc (-Z) Z, |ς η| + |ς' η| ≤
          2 * |ς ηh * fundY2' ηh - ς' ηh * fundY2 ηh| +
            K * (1 + Z ^ 2) * (Rt + |ς Z| + |ς' Z|)) ∧
      |ς ηh| ≤ |ς ηh * fundY2' ηh - ς' ηh * fundY2 ηh| + K * (Rt + |ς Z| + |ς' Z|) := by
  obtain ⟨K, hK, h⟩ := strip_variation hηh
  refine ⟨3 * K * (1 + ηh ^ 2), by positivity, ?_⟩
  intro Z Rt ς ς' r hZ hd1 hd2 hr
  have hmain := h Z Rt ς ς' r hZ hd1 hd2 hr
  obtain ⟨A, hA⟩ : ∃ A, A = ς ηh * fundY2' ηh - ς' ηh * fundY2 ηh := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Rt + |ς Z| + |ς' Z| := ⟨_, rfl⟩
  rw [← hA, ← hT] at hmain ⊢
  have hZ0 : 0 ≤ Z := le_trans hηh hZ
  have hZmem : Z ∈ Icc (-Z) Z := ⟨by linarith, le_rfl⟩
  have hT0 : 0 ≤ T := by
    have := le_trans (abs_nonneg _) (hr Z hZmem)
    rw [hT]
    linarith [abs_nonneg (ς Z), abs_nonneg (ς' Z)]
  have hKT : 0 ≤ K * T := mul_nonneg hK hT0
  have hy1 : ∀ t, |A * fundY1 t| ≤ |A| := fun t => by
    rw [abs_mul]
    have h1 : |fundY1 t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(fundY1_bounds t).1, (fundY1_bounds t).2]
    exact mul_le_of_le_one_right (abs_nonneg A) h1
  have hy1' : ∀ t, |A * fundY1' t| ≤ |A| * (1 / 2) := fun t => by
    rw [abs_mul, abs_of_nonneg (fundY1'_nonneg t)]
    exact mul_le_mul_of_nonneg_left (fundY1'_le_half t) (abs_nonneg A)
  refine ⟨fun η hη => ?_, ?_⟩
  · obtain ⟨hv, hdv⟩ := hmain η hη
    have t1 := abs_sub_abs_le_abs_sub (ς η) (A * fundY1 η)
    have t2 := abs_sub_abs_le_abs_sub (ς' η) (A * fundY1' η)
    have hη2 : η ^ 2 ≤ Z ^ 2 := sq_le_sq' hη.1 hη.2
    have habs : |η| ≤ Z := abs_le.mpr ⟨hη.1, hη.2⟩
    have hZsq : Z ≤ 1 + Z ^ 2 := by nlinarith [sq_nonneg (Z - 1)]
    have hW : 2 + η ^ 2 + |η| ≤ 3 * (1 + ηh ^ 2) * (1 + Z ^ 2) := by
      have i1 : 3 * (1 + Z ^ 2) * 1 ≤ 3 * (1 + Z ^ 2) * (1 + ηh ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ηh]) (by positivity)
      have e : 3 * (1 + ηh ^ 2) * (1 + Z ^ 2) = 3 * (1 + Z ^ 2) * (1 + ηh ^ 2) := by ring
      linarith [sq_nonneg Z]
    have hW' := mul_le_mul_of_nonneg_left hW hKT
    have e1 : K * (1 + η ^ 2) * T + K * (1 + |η|) * T = K * T * (2 + η ^ 2 + |η|) := by ring
    have e2 : 3 * K * (1 + ηh ^ 2) * (1 + Z ^ 2) * T = K * T * (3 * (1 + ηh ^ 2) * (1 + Z ^ 2)) := by
      ring
    linarith [hy1 η, hy1' η, abs_nonneg A]
  · have hηhmem : ηh ∈ Icc (-Z) Z := ⟨by linarith, hZ⟩
    obtain ⟨hv, -⟩ := hmain ηh hηhmem
    have t1 := abs_sub_abs_le_abs_sub (ς ηh) (A * fundY1 ηh)
    have i1 : K * (1 + ηh ^ 2) * T ≤ 3 * K * (1 + ηh ^ 2) * T := by
      have : 0 ≤ K * (1 + ηh ^ 2) * T := by positivity
      linarith
    linarith [hy1 ηh]

/-! ### The closing absorption -/

/-- **Lemma `directv4:lem:strip`, closing.** With `T = R̃ + E` (`E = |ς(Z)| + |ς_η(Z)|`), the
inputs are `(directv4:eq:endpoint)` `E ≤ Cδ₁|ς(η_h)| + CF̄ + C(Σ + K_h)δ₂`, the forcing bounds
`F̄ ≤ N(r₀ + δ₃Σ)` and `R̃ ≤ F̄ + Nδ₃Σ` of Steps 2 and 5, `K_h ≤ k₀ + κΣ` (from
`(directv4:eq:K)` and `A₊ ≤ Σ`), and the consequences `Σ ≤ C|α| + CZ₂T` and
`|ς(η_h)| ≤ C|α| + CT` of Step 5. In the paper `δ₁ = P^{-c₁M}`, `δ₂ = e^{-c₁P/3}`,
`δ₃ = P^{-1}` and `Z₂ = 1 + Z²`. If the coefficient
`θ = μCZ₂ + C²δ₁`, `μ = (2 + C)Nδ₃ + Cδ₂(1 + κ)`, of `T` is at most `½`, then
`T ≤ 2[(1 + C)Nr₀ + (μC + C²δ₁)|α| + Cδ₂k₀]`. -/
theorem strip_close {T Rt E Fb Sg sh Kh al C N κ δ₁ δ₂ δ₃ Z₂ r₀ k₀ : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hκ : 0 ≤ κ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₃ : 0 ≤ δ₃)
    (hT0 : 0 ≤ T) (hT : T = Rt + E)
    (hE : E ≤ C * δ₁ * sh + C * Fb + C * (Sg + Kh) * δ₂)
    (hF : Fb ≤ N * (r₀ + δ₃ * Sg))
    (hR : Rt ≤ Fb + N * δ₃ * Sg)
    (hSg : Sg ≤ C * al + C * Z₂ * T)
    (hsh : sh ≤ C * al + C * T)
    (hK : Kh ≤ k₀ + κ * Sg)
    (hθ : ((2 + C) * N * δ₃ + C * δ₂ * (1 + κ)) * C * Z₂ + C ^ 2 * δ₁ ≤ 1 / 2) :
    T ≤ 2 * ((1 + C) * N * r₀ +
      (((2 + C) * N * δ₃ + C * δ₂ * (1 + κ)) * C + C ^ 2 * δ₁) * al + C * δ₂ * k₀) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (2 + C) * N * δ₃ + C * δ₂ * (1 + κ) := ⟨_, rfl⟩
  rw [← hμ] at hθ ⊢
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have i1 : (1 + C) * Fb ≤ (1 + C) * (N * (r₀ + δ₃ * Sg)) :=
    mul_le_mul_of_nonneg_left hF (by linarith)
  have i2 : μ * Sg ≤ μ * (C * al + C * Z₂ * T) := mul_le_mul_of_nonneg_left hSg hμ0
  have i3 : C * δ₁ * sh ≤ C * δ₁ * (C * al + C * T) :=
    mul_le_mul_of_nonneg_left hsh (by positivity)
  have i4 : C * δ₂ * Kh ≤ C * δ₂ * (k₀ + κ * Sg) := mul_le_mul_of_nonneg_left hK (by positivity)
  have i5 : (μ * C * Z₂ + C ^ 2 * δ₁) * T ≤ 1 / 2 * T := mul_le_mul_of_nonneg_right hθ hT0
  have e1 : C * (Sg + Kh) * δ₂ = C * δ₂ * Sg + C * δ₂ * Kh := by ring
  have e2 : μ * Sg = (2 + C) * N * δ₃ * Sg + C * δ₂ * (1 + κ) * Sg := by rw [hμ]; ring
  have key : T ≤ (1 + C) * N * r₀ + (μ * C + C ^ 2 * δ₁) * al + C * δ₂ * k₀ +
      (μ * C * Z₂ + C ^ 2 * δ₁) * T := by
    linarith
  linarith

end ThermoBlowup
