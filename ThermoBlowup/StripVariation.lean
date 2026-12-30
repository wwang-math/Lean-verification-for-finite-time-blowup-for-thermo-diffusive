/-
# Variation of parameters on the strip (Step 5 of Lemma `directv4:lem:strip`)

> **Lemma `directv4:lem:strip`.** Under the assumptions of Theorem `directv4:thm:B` there is
> `α ∈ ℝ` such that, for `η ∈ I`,
> `|ς(η) - Lαϑ'(η)| ≤ N(a)(1+η²)r_*`, `|ς_η(η) - Lαϑ''(η)| ≤ N(a)(1+|η|)r_*`, ...

> *Step 5 (variation of parameters).* On `I` write `(directv4:eq:sigma-eta)` as
> `ς_ηη - q(1-ϑ)ς = r̃` ... Let `Γ₁ := ςy₂' - ς_ηy₂` and `Γ₂ := y₁ς_η - y₁'ς`. Then
> `ς = Γ₁y₁ + Γ₂y₂`, `ς_η = Γ₁y₁' + Γ₂y₂'`, `Γ₁' = -y₂r̃` and `Γ₂' = y₁r̃`. Define `α` by
> `Lα := Γ₁(η_h)`, and put `T := R̃ + |ς(Z)| + |ς_η(Z)|`.
> * `|Γ₂(Z)| ≤ CP^{-M/√2}(|ς(Z)| + |ς_η(Z)|)` (Lemma `directv4:lem:fund`).
> * For `η ∈ I`, `|Γ₂(η)| ≤ |Γ₂(Z)| + CR̃(1+|η|)`.
> * For `η ≤ η_h`, `|Γ₁(η) - Lα| ≤ CR̃(1+|η|)²`.
> * For `η ≥ η_h`, `|(Γ₁(η) - Lα)y₁^{(i)}(η)| ≤ R̃∫_{η_h}^η|y₂(t)y₁^{(i)}(η)|dt ≤ CR̃`, and
>   `|Γ₂(η)y₂^{(i)}(η)| ≤ CR̃ + C|Γ₂(Z)|e^{η/√2}`, where `|Γ₂(Z)|e^{η/√2} ≤ C(|ς(Z)| + |ς_η(Z)|)`.
> Since `ς - Lαy₁ = (Γ₁ - Lα)y₁ + Γ₂y₂` and `ς_η - Lαy₁' = (Γ₁ - Lα)y₁' + Γ₂y₂'`, and
> `y₁' = V` decays exponentially at `-∞`,
> `sup_I |ς - Lαϑ'|/(1+η²) + sup_I |ς_η - Lαϑ''|/(1+|η|) ≤ CT`.

## What is formalized

The estimate of Step 5, for the fundamental system `y₁ = ϑ'`, `y₂ = ϑ'∫₀^η(ϑ')^{-2}` of
`InnerFundamental.lean` (Lemma `directv4:lem:fund`).

* `gamma_one_hasDerivAt`, `gamma_two_hasDerivAt`, `gamma_recover`, `gamma_recover_deriv`: the
  variation-of-parameters identities, from `y_i'' = q(1-ϑ)y_i` and the Wronskian
  `y₁y₂' - y₁'y₂ = 1`.
* `abs_sub_le_of_abs_deriv_le`: `|f(b) - f(a)| ≤ g(b) - g(a)` when `|f'| ≤ g'`; it replaces
  the integrals `∫|y_i r̃|` of the proof, so `r̃` need not be integrable.
* `fundY1'_le_half`, `fundY1'_weighted`: `0 ≤ ϑ'' ≤ ½` and `(1 + |η|)ϑ''(η) ≤ 2(6 + |c₀|)e^{-c₀}`
  for `η ≤ 0` (the exponential decay of `y₁' = V` at `-∞`, in the form used).
* `strip_variation`: for every `η_h ≥ 0` there is `K` such that for every `Z ≥ η_h` and every
  `ς` with `ς'' = q(1-ϑ)ς + r̃`, `|r̃| ≤ R̃` on `[-Z, Z]`: with `A := Γ₁(η_h)` (the paper's `Lα`)
  and `T := R̃ + |ς(Z)| + |ς'(Z)|`,
  `|ς(η) - Aϑ'(η)| ≤ K(1+η²)T` and `|ς'(η) - Aϑ''(η)| ≤ K(1+|η|)T` on `[-Z, Z]`. The constant
  does not depend on `Z`.

Not formalized: Steps 1–4 of the proof (the slope of `ψ_v` on the strip, the forcing, the decay
into the hot side, the endpoint) and the closing argument, which bound `T` by `N(a)r_*`.
-/
import ThermoBlowup.InnerFundamental
import ThermoBlowup.InnerProfile

open Real Set Filter Topology

namespace ThermoBlowup

/-! ### Comparison of increments -/

/-- If `|f'| ≤ g'` on `[a, b]`, then `|f(b) - f(a)| ≤ g(b) - g(a)`. -/
lemma abs_sub_le_of_abs_deriv_le {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hle : ∀ t ∈ Icc a b, |f' t| ≤ g' t) : |f b - f a| ≤ g b - g a := by
  have hmono : ∀ s : ℝ, (s = 1 ∨ s = -1) → MonotoneOn (fun t => g t - s * f t) (Icc a b) := by
    intro s hs
    have hd : ∀ t ∈ Icc a b, HasDerivAt (fun t => g t - s * f t) (g' t - s * f' t) t :=
      fun t ht => (hg t ht).sub ((hf t ht).const_mul s)
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
      have h1 := hle t (Ioo_subset_Icc_self ht)
      have h2 : s * f' t ≤ |f' t| := by
        rcases hs with rfl | rfl
        · simpa using le_abs_self (f' t)
        · simpa using neg_le_abs (f' t)
      linarith
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have h1 := hmono 1 (Or.inl rfl) ha hb hab
  have h2 := hmono (-1) (Or.inr rfl) ha hb hab
  simp only at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-! ### The fundamental system: two more bounds -/

/-- `0 ≤ ϑ'' = y₁' ≤ ½`. -/
lemma fundY1'_le_half (η : ℝ) : fundY1' η ≤ 1 / 2 := by
  unfold fundY1'
  have hθ := (innerTheta_pos η).le
  have h1 : innerTheta η ≤ exp (innerTheta η) := by linarith [add_one_le_exp (innerTheta η)]
  have h2 : innerTheta η * exp (-innerTheta η) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    exact h1
  linarith

/-- `(1 + |η|)²e^η ≤ 4` for `η ≤ 0`. -/
lemma one_add_abs_sq_mul_exp_le {η : ℝ} (hη : η ≤ 0) : (1 + |η|) ^ 2 * exp η ≤ 4 := by
  rw [abs_of_nonpos hη]
  have h := quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ -η)
  have he : exp (-η) * exp η = 1 := by rw [← exp_add]; simp
  have hpos := exp_pos η
  have h2 : (1 + -η) ^ 2 ≤ 4 * exp (-η) := by nlinarith
  calc (1 + -η) ^ 2 * exp η ≤ 4 * exp (-η) * exp η := mul_le_mul_of_nonneg_right h2 hpos.le
    _ = 4 := by rw [mul_assoc, he, mul_one]

/-- `(1 + |η|)ϑ''(η) ≤ 2(6 + |c₀|)e^{-c₀}` for `η ≤ 0`. -/
lemma fundY1'_weighted {η : ℝ} (hη : η ≤ 0) :
    (1 + |η|) * fundY1' η ≤ 2 * (6 + |innerC0|) * exp (-innerC0) := by
  unfold fundY1'
  have h1 := exp_neg_innerTheta_le hη
  have h2 := two_add_innerTheta_le hη
  have h3 := one_add_abs_sq_mul_exp_le hη
  have hθ := (innerTheta_pos η).le
  have hc := abs_nonneg innerC0
  have hη' := abs_nonneg η
  have h4 : innerTheta η ≤ (6 + |innerC0|) * (1 + |η|) := by nlinarith
  have h5 : (1 + |η|) * (innerTheta η * exp (-innerTheta η) / 2) ≤
      (1 + |η|) * ((6 + |innerC0|) * (1 + |η|) * (exp (-innerC0) * exp η) / 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul h4 h1 (exp_pos _).le (by positivity)
  have e : (1 + |η|) * ((6 + |innerC0|) * (1 + |η|) * (exp (-innerC0) * exp η) / 2) =
      (6 + |innerC0|) * exp (-innerC0) / 2 * ((1 + |η|) ^ 2 * exp η) := by ring
  have h6 : (6 + |innerC0|) * exp (-innerC0) / 2 * ((1 + |η|) ^ 2 * exp η) ≤
      (6 + |innerC0|) * exp (-innerC0) / 2 * 4 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-! ### The variation-of-parameters identities -/

/-- The potential `q(1-ϑ)` of the fundamental system. -/
noncomputable def stripQ (η : ℝ) : ℝ := innerQ η * (1 - innerTheta η)

lemma gamma_one_hasDerivAt {ς ς' r : ℝ → ℝ} {t : ℝ} (h1 : HasDerivAt ς (ς' t) t)
    (h2 : HasDerivAt ς' (stripQ t * ς t + r t) t) :
    HasDerivAt (fun t => ς t * fundY2' t - ς' t * fundY2 t) (-(fundY2 t * r t)) t := by
  have h := (h1.mul (hasDerivAt_fundY2' t)).sub (h2.mul (hasDerivAt_fundY2 t))
  refine h.congr_deriv ?_
  unfold stripQ
  ring

lemma gamma_two_hasDerivAt {ς ς' r : ℝ → ℝ} {t : ℝ} (h1 : HasDerivAt ς (ς' t) t)
    (h2 : HasDerivAt ς' (stripQ t * ς t + r t) t) :
    HasDerivAt (fun t => fundY1 t * ς' t - fundY1' t * ς t) (fundY1 t * r t) t := by
  have h := ((hasDerivAt_fundY1 t).mul h2).sub ((hasDerivAt_fundY1' t).mul h1)
  refine h.congr_deriv ?_
  unfold stripQ
  ring

lemma gamma_recover (ς ς' : ℝ → ℝ) (t : ℝ) :
    ς t = (ς t * fundY2' t - ς' t * fundY2 t) * fundY1 t +
      (fundY1 t * ς' t - fundY1' t * ς t) * fundY2 t := by
  linear_combination (-(ς t)) * fund_wronskian t

lemma gamma_recover_deriv (ς ς' : ℝ → ℝ) (t : ℝ) :
    ς' t = (ς t * fundY2' t - ς' t * fundY2 t) * fundY1' t +
      (fundY1 t * ς' t - fundY1' t * ς t) * fundY2' t := by
  linear_combination (-(ς' t)) * fund_wronskian t

/-! ### Auxiliary exponential primitives -/

lemma hasDerivAt_expShift (c η₀ t : ℝ) :
    HasDerivAt (fun t => c * √2 * exp ((t - η₀) / √2)) (c * exp ((t - η₀) / √2)) t := by
  have hs : √2 ≠ 0 := by positivity
  have h := ((((hasDerivAt_id' t).sub_const η₀).div_const √2).exp).const_mul (c * √2)
  refine h.congr_deriv ?_
  field_simp

lemma hasDerivAt_expShiftNeg (c η₀ t : ℝ) :
    HasDerivAt (fun t => -(c * √2) * exp ((η₀ - t) / √2)) (c * exp ((η₀ - t) / √2)) t := by
  have hs : √2 ≠ 0 := by positivity
  have h := ((((hasDerivAt_id' t).const_sub η₀).div_const √2).exp).const_mul (-(c * √2))
  refine h.congr_deriv ?_
  field_simp

/-! ### Step 5 of Lemma `directv4:lem:strip` -/

/-- The algebra of the final assembly. -/
lemma strip_assemble {X₁ X₂ B₁ B₂ T W K : ℝ} (hT : 0 ≤ T) (hW : 1 ≤ W)
    (h₁ : X₁ ≤ B₁ * W * T) (h₂ : X₂ ≤ B₂ * W * T) (hK : B₁ + B₂ ≤ K) :
    X₁ + X₂ ≤ K * W * T := by
  have h3 : (B₁ + B₂) * (W * T) ≤ K * (W * T) :=
    mul_le_mul_of_nonneg_right hK (mul_nonneg (by linarith) hT)
  have e1 : B₁ * W * T + B₂ * W * T = (B₁ + B₂) * (W * T) := by ring
  have e2 : K * W * T = K * (W * T) := by ring
  linarith

/-- **Lemma `directv4:lem:strip`, Step 5.** For every `η_h ≥ 0` there is `K ≥ 0` such that for
every `Z ≥ η_h` and every `ς` with `ς'' = q(1-ϑ)ς + r̃`, `|r̃| ≤ R̃` on `[-Z, Z]`: with
`A := Γ₁(η_h) = ς(η_h)y₂'(η_h) - ς'(η_h)y₂(η_h)` (the paper's `Lα`) and
`T := R̃ + |ς(Z)| + |ς'(Z)|`,
`|ς(η) - Aϑ'(η)| ≤ K(1+η²)T` and `|ς'(η) - Aϑ''(η)| ≤ K(1+|η|)T` for `η ∈ [-Z, Z]`. -/
theorem strip_variation {ηh : ℝ} (hηh : 0 ≤ ηh) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), ηh ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς ηh * fundY2' ηh - ς' ηh * fundY2 ηh) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς ηh * fundY2' ηh - ς' ηh * fundY2 ηh) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|) := by
  obtain ⟨C, hb1, hb2, hb3, hb4, hb5⟩ := inner_fundamental_system
  have hC0 : 0 ≤ C := by
    have h := hb2 0 le_rfl
    rw [zero_div, neg_zero, exp_zero, mul_one] at h
    linarith [abs_nonneg (fundY1 0), abs_nonneg (fundY1' 0)]
  set c₀ := C * √2 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set Ch := C * exp (ηh / √2) with hCh
  have hCh0 : 0 ≤ Ch := by positivity
  set K₇ := 2 * (6 + |innerC0|) * exp (-innerC0) with hK₇
  have hK₇0 : 0 ≤ K₇ := by positivity
  set Kv := (c₀ + Ch * ηh + C) + c₀ + C ^ 2 + 2 * C * (C + c₀ + 1) with hKv
  set Kd := c₀ + Ch * ηh + C * K₇ + c₀ + C ^ 2 + C * (C + c₀ + 1) with hKd
  have hChη : 0 ≤ Ch * ηh := by positivity
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have hCc : 0 ≤ C * (C + c₀ + 1) := by positivity
  have hCK : 0 ≤ C * K₇ := by positivity
  have hKv0 : 0 ≤ Kv := by rw [hKv]; positivity
  have hKd0 : 0 ≤ Kd := by rw [hKd]; positivity
  refine ⟨Kv + Kd, by positivity, ?_⟩
  intro Z Rt ς ς' r hZ hd1 hd2 hr η hη
  -- elementary bounds for the fundamental system
  have hy1 : ∀ t, |fundY1 t| ≤ 1 := fun t => by
    rw [abs_le]; constructor <;> linarith [(hb1 t).1, (hb1 t).2]
  have hy1' : ∀ t, |fundY1' t| ≤ 1 / 2 := fun t => by
    rw [abs_of_nonneg (fundY1'_nonneg t)]; exact fundY1'_le_half t
  have hy1pos : ∀ t, 0 ≤ t → |fundY1 t| ≤ C * exp (-(t / √2)) := fun t ht => by
    have := hb2 t ht; have := abs_nonneg (fundY1' t); linarith
  have hy2pos : ∀ t, 0 ≤ t → t ≤ ηh → |fundY2 t| ≤ Ch := fun t ht hth => by
    have h := hb4 t ht
    have h2 : C * exp (t / √2) ≤ Ch :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (div_le_div_of_nonneg_right hth (by positivity)))
        hC0
    linarith [abs_nonneg (fundY2' t)]
  have hZ0 : 0 ≤ Z := le_trans hηh hZ
  have hZmem : Z ∈ Icc (-Z) Z := ⟨by linarith, le_rfl⟩
  have hRt : 0 ≤ Rt := le_trans (abs_nonneg _) (hr Z hZmem)
  set S := |ς Z| + |ς' Z| with hS
  have hS0 : 0 ≤ S := by positivity
  set T := Rt + S with hT
  have hT0 : 0 ≤ T := by positivity
  have hRtT : Rt ≤ T := by linarith
  have hST : S ≤ T := by linarith
  have hTeq : Rt + |ς Z| + |ς' Z| = T := by rw [hT, hS]; ring
  rw [hTeq]
  -- the functions `Γ₁`, `Γ₂`
  set Γ₁ : ℝ → ℝ := fun t => ς t * fundY2' t - ς' t * fundY2 t with hΓ₁
  set Γ₂ : ℝ → ℝ := fun t => fundY1 t * ς' t - fundY1' t * ς t with hΓ₂
  have hΓ₁d : ∀ t ∈ Icc (-Z) Z, HasDerivAt Γ₁ (-(fundY2 t * r t)) t := fun t ht =>
    gamma_one_hasDerivAt (hd1 t ht) (hd2 t ht)
  have hΓ₂d : ∀ t ∈ Icc (-Z) Z, HasDerivAt Γ₂ (fundY1 t * r t) t := fun t ht =>
    gamma_two_hasDerivAt (hd1 t ht) (hd2 t ht)
  set A := Γ₁ ηh with hA
  have hsub : ∀ {a b : ℝ}, -Z ≤ a → b ≤ Z → Icc a b ⊆ Icc (-Z) Z := fun ha hb t ht =>
    ⟨le_trans ha ht.1, le_trans ht.2 hb⟩
  -- `|Γ₂(Z)| ≤ Ce^{-Z/√2} S`
  have hΓ₂Z : |Γ₂ Z| ≤ C * exp (-(Z / √2)) * S := by
    have h := hb2 Z hZ0
    have h1 : |Γ₂ Z| ≤ |fundY1 Z| * |ς' Z| + |fundY1' Z| * |ς Z| := by
      simp only [hΓ₂]
      calc _ ≤ |fundY1 Z * ς' Z| + |fundY1' Z * ς Z| := abs_sub _ _
        _ = _ := by rw [abs_mul, abs_mul]
    have h2 : |fundY1 Z| * |ς' Z| + |fundY1' Z| * |ς Z| ≤ (|fundY1 Z| + |fundY1' Z|) * S := by
      have i1 : |fundY1 Z| * |ς' Z| ≤ |fundY1 Z| * S :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (ς Z)]) (abs_nonneg _)
      have i2 : |fundY1' Z| * |ς Z| ≤ |fundY1' Z| * S :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (ς' Z)]) (abs_nonneg _)
      linarith
    have h3 : (|fundY1 Z| + |fundY1' Z|) * S ≤ C * exp (-(Z / √2)) * S :=
      mul_le_mul_of_nonneg_right h hS0
    linarith
  have hexpZ : exp (-(Z / √2)) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ Z / √2 := by positivity
    linarith
  have hΓ₂Z' : |Γ₂ Z| ≤ C * S := by
    have : C * exp (-(Z / √2)) * S ≤ C * 1 * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexpZ hC0) hS0
    linarith
  -- (E2) `Γ₂` between `η ≥ 0` and `Z`
  have hE2pos : ∀ η ∈ Icc (0 : ℝ) Z, |Γ₂ Z - Γ₂ η| ≤ Rt * c₀ := by
    intro η hη
    have h := abs_sub_le_of_abs_deriv_le (f := Γ₂)
      (g := fun t => -(Rt * C * √2) * exp ((0 - t) / √2))
      (g' := fun t => Rt * C * exp ((0 - t) / √2)) hη.2
      (fun t ht => hΓ₂d t (hsub (by linarith [hη.1]) le_rfl ht))
      (fun t _ => hasDerivAt_expShiftNeg (Rt * C) 0 t)
      (fun t ht => by
        have ht0 : 0 ≤ t := le_trans hη.1 ht.1
        rw [abs_mul, show (0 - t) / √2 = -(t / √2) by ring]
        calc |fundY1 t| * |r t| ≤ C * exp (-(t / √2)) * Rt :=
              mul_le_mul (hy1pos t ht0) (hr t (hsub (by linarith [hη.1]) le_rfl ht))
                (abs_nonneg _) (by positivity)
          _ = Rt * C * exp (-(t / √2)) := by ring)
    have h3 : 0 ≤ Rt * C * √2 * exp ((0 - Z) / √2) := by positivity
    have h4 : exp ((0 - η) / √2) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ η / √2 := div_nonneg hη.1 (by positivity)
      have e : (0 - η) / √2 = -(η / √2) := by ring
      rw [e]
      linarith
    have h5 : Rt * C * √2 * exp ((0 - η) / √2) ≤ Rt * C * √2 * 1 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have e1 : -(Rt * C * √2) * exp ((0 - Z) / √2) - -(Rt * C * √2) * exp ((0 - η) / √2) =
        Rt * C * √2 * exp ((0 - η) / √2) - Rt * C * √2 * exp ((0 - Z) / √2) := by ring
    have e2 : Rt * c₀ = Rt * C * √2 * 1 := by rw [hc₀]; ring
    linarith
  -- (E2') `Γ₂` between `η < 0` and `0`
  have hE2neg : ∀ η ∈ Icc (-Z) 0, |Γ₂ 0 - Γ₂ η| ≤ Rt * (-η) := by
    intro η hη
    have h := abs_sub_le_of_abs_deriv_le (f := Γ₂) (g := fun t => Rt * t) (g' := fun _ => Rt) hη.2
      (fun t ht => hΓ₂d t (hsub hη.1 hZ0 ht))
      (fun t _ => ((hasDerivAt_id' t).const_mul Rt).congr_deriv (by ring))
      (fun t ht => by
        rw [abs_mul]
        calc |fundY1 t| * |r t| ≤ 1 * Rt :=
              mul_le_mul (hy1 t) (hr t (hsub hη.1 hZ0 ht)) (abs_nonneg _) zero_le_one
          _ = Rt := one_mul _)
    have e : Rt * 0 - Rt * η = Rt * (-η) := by ring
    linarith
  -- (E3) `Γ₁` between `η ∈ [0, η_h]` and `η_h`
  have hE3pos : ∀ η ∈ Icc (0 : ℝ) ηh, |Γ₁ ηh - Γ₁ η| ≤ Rt * (Ch * ηh) := by
    intro η hη
    have h := abs_sub_le_of_abs_deriv_le (f := Γ₁) (g := fun t => Rt * Ch * t)
      (g' := fun _ => Rt * Ch) hη.2
      (fun t ht => hΓ₁d t (hsub (by linarith [hη.1]) hZ ht))
      (fun t _ => ((hasDerivAt_id' t).const_mul (Rt * Ch)).congr_deriv (by ring))
      (fun t ht => by
        have ht0 : 0 ≤ t := le_trans hη.1 ht.1
        rw [abs_neg, abs_mul]
        calc |fundY2 t| * |r t| ≤ Ch * Rt :=
              mul_le_mul (hy2pos t ht0 ht.2) (hr t (hsub (by linarith [hη.1]) hZ ht))
                (abs_nonneg _) hCh0
          _ = Rt * Ch := by ring)
    have h1 : 0 ≤ Rt * Ch * η := mul_nonneg (mul_nonneg hRt hCh0) hη.1
    have e : Rt * (Ch * ηh) = Rt * Ch * ηh := by ring
    linarith
  -- (E3') `Γ₁` between `η < 0` and `0`
  have hE3neg : ∀ η ∈ Icc (-Z) 0, |Γ₁ 0 - Γ₁ η| ≤ Rt * (C * (-η + η ^ 2 / 2)) := by
    intro η hη
    have h := abs_sub_le_of_abs_deriv_le (f := Γ₁) (g := fun t => Rt * C * (t - t ^ 2 / 2))
      (g' := fun t => Rt * C * (1 - t)) hη.2
      (fun t ht => hΓ₁d t (hsub hη.1 hZ0 ht))
      (fun t _ => by
        have := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2))).const_mul (Rt * C)
        refine this.congr_deriv ?_
        push_cast
        ring)
      (fun t ht => by
        have ht0 : t ≤ 0 := ht.2
        rw [abs_neg, abs_mul]
        have h1 := (hb3 t ht0).1
        rw [abs_of_nonpos ht0] at h1
        have h2 : 0 ≤ C * (1 + -t) := mul_nonneg hC0 (by linarith)
        calc |fundY2 t| * |r t| ≤ C * (1 + -t) * Rt :=
              mul_le_mul h1 (hr t (hsub hη.1 hZ0 ht)) (abs_nonneg _) h2
          _ = Rt * C * (1 - t) := by ring)
    have e : Rt * C * (0 - 0 ^ 2 / 2) - Rt * C * (η - η ^ 2 / 2) =
        Rt * (C * (-η + η ^ 2 / 2)) := by ring
    linarith
  -- (E4) the cross term for `η ≥ η_h`
  have hE4 : ∀ η ∈ Icc ηh Z, ∀ w, (w = fundY1 η ∨ w = fundY1' η) →
      |(Γ₁ η - A) * w| ≤ Rt * c₀ := by
    intro η hη w hw
    have h := abs_sub_le_of_abs_deriv_le (f := fun t => Γ₁ t * w)
      (g := fun t => Rt * C * √2 * exp ((t - η) / √2))
      (g' := fun t => Rt * C * exp ((t - η) / √2)) hη.1
      (fun t ht => (hΓ₁d t (hsub (by linarith) hη.2 ht)).mul_const w)
      (fun t _ => hasDerivAt_expShift (Rt * C) η t)
      (fun t ht => by
        have ht0 : 0 ≤ t := le_trans hηh ht.1
        have hcross := hb5 η t ht0 ht.2 w (fundY2 t) hw (Or.inl rfl)
        rw [show -((η - t) / √2) = (t - η) / √2 by ring] at hcross
        calc |-(fundY2 t * r t) * w| = |w * fundY2 t| * |r t| := by
              rw [abs_mul, abs_neg, abs_mul, abs_mul]; ring
          _ ≤ C * exp ((t - η) / √2) * Rt :=
              mul_le_mul hcross (hr t (hsub (by linarith) hη.2 ht)) (abs_nonneg _)
                (by positivity)
          _ = Rt * C * exp ((t - η) / √2) := by ring)
    have h1 : Γ₁ η * w - Γ₁ ηh * w = (Γ₁ η - A) * w := by rw [hA]; ring
    rw [h1] at h
    have h3 : Rt * C * √2 * exp ((η - η) / √2) = Rt * c₀ := by
      rw [sub_self, zero_div, exp_zero, hc₀]; ring
    have h4 : 0 ≤ Rt * C * √2 * exp ((ηh - η) / √2) := by positivity
    linarith
  -- (E5) the second cross term for `η ≥ 0`
  have hE5 : ∀ η ∈ Icc (0 : ℝ) Z, ∀ w, (w = fundY2 η ∨ w = fundY2' η) →
      |(Γ₂ η - Γ₂ Z) * w| ≤ Rt * c₀ := by
    intro η hη w hw
    have h := abs_sub_le_of_abs_deriv_le (f := fun t => Γ₂ t * w)
      (g := fun t => -(Rt * C * √2) * exp ((η - t) / √2))
      (g' := fun t => Rt * C * exp ((η - t) / √2)) hη.2
      (fun t ht => (hΓ₂d t (hsub (by linarith [hη.1]) le_rfl ht)).mul_const w)
      (fun t _ => hasDerivAt_expShiftNeg (Rt * C) η t)
      (fun t ht => by
        have hcross := hb5 t η hη.1 ht.1 (fundY1 t) w (Or.inl rfl) hw
        rw [show -((t - η) / √2) = (η - t) / √2 by ring] at hcross
        calc |fundY1 t * r t * w| = |fundY1 t * w| * |r t| := by
              rw [abs_mul, abs_mul, abs_mul]; ring
          _ ≤ C * exp ((η - t) / √2) * Rt :=
              mul_le_mul hcross (hr t (hsub (by linarith [hη.1]) le_rfl ht)) (abs_nonneg _)
                (by positivity)
          _ = Rt * C * exp ((η - t) / √2) := by ring)
    have h1 : Γ₂ Z * w - Γ₂ η * w = -((Γ₂ η - Γ₂ Z) * w) := by ring
    rw [h1, abs_neg] at h
    have h3 : -(Rt * C * √2) * exp ((η - η) / √2) = -(Rt * c₀) := by
      rw [sub_self, zero_div, exp_zero, hc₀]; ring
    have h4 : 0 ≤ Rt * C * √2 * exp ((η - Z) / √2) := by positivity
    have e : -(Rt * C * √2) * exp ((η - Z) / √2) = -(Rt * C * √2 * exp ((η - Z) / √2)) := by ring
    linarith
  -- (E6) `|Γ₂(Z) w| ≤ C² S` for `η ∈ [0, Z]`
  have hE6 : ∀ η ∈ Icc (0 : ℝ) Z, ∀ w, (w = fundY2 η ∨ w = fundY2' η) →
      |Γ₂ Z * w| ≤ C ^ 2 * S := by
    intro η hη w hw
    have hw' : |w| ≤ C * exp (η / √2) := by
      have h := hb4 η hη.1
      rcases hw with rfl | rfl
      · linarith [abs_nonneg (fundY2' η)]
      · linarith [abs_nonneg (fundY2 η)]
    have hexp : exp (-((Z - η) / √2)) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ (Z - η) / √2 := div_nonneg (by linarith [hη.2]) (by positivity)
      linarith
    rw [abs_mul]
    calc |Γ₂ Z| * |w| ≤ C * exp (-(Z / √2)) * S * (C * exp (η / √2)) :=
          mul_le_mul hΓ₂Z hw' (abs_nonneg _) (by positivity)
      _ = C ^ 2 * S * exp (-((Z - η) / √2)) := by
          rw [show -((Z - η) / √2) = -(Z / √2) + η / √2 by ring, exp_add]; ring
      _ ≤ C ^ 2 * S * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = C ^ 2 * S := mul_one _
  -- the decompositions
  have hdec : ς η - A * fundY1 η = (Γ₁ η - A) * fundY1 η + Γ₂ η * fundY2 η := by
    have := gamma_recover ς ς' η
    simp only [hΓ₁, hΓ₂]
    linarith
  have hdec' : ς' η - A * fundY1' η = (Γ₁ η - A) * fundY1' η + Γ₂ η * fundY2' η := by
    have := gamma_recover_deriv ς ς' η
    simp only [hΓ₁, hΓ₂]
    linarith
  have hw1 : 1 ≤ 1 + η ^ 2 := by linarith [sq_nonneg η]
  have hw2 : 1 ≤ 1 + |η| := by linarith [abs_nonneg η]
  rw [hdec, hdec']
  rcases le_total 0 η with hη0 | hη0
  · -- `η ≥ 0`
    have hηZ : η ∈ Icc (0 : ℝ) Z := ⟨hη0, hη.2⟩
    have hP2 : |Γ₂ η * fundY2 η| ≤ Rt * c₀ + C ^ 2 * S := by
      have e : Γ₂ η * fundY2 η = (Γ₂ η - Γ₂ Z) * fundY2 η + Γ₂ Z * fundY2 η := by ring
      rw [e]
      exact le_trans (abs_add_le _ _) (add_le_add (hE5 η hηZ _ (Or.inl rfl))
        (hE6 η hηZ _ (Or.inl rfl)))
    have hQ2 : |Γ₂ η * fundY2' η| ≤ Rt * c₀ + C ^ 2 * S := by
      have e : Γ₂ η * fundY2' η = (Γ₂ η - Γ₂ Z) * fundY2' η + Γ₂ Z * fundY2' η := by ring
      rw [e]
      exact le_trans (abs_add_le _ _) (add_le_add (hE5 η hηZ _ (Or.inr rfl))
        (hE6 η hηZ _ (Or.inr rfl)))
    have hRc : 0 ≤ Rt * c₀ := mul_nonneg hRt hc₀0
    have hRCh : 0 ≤ Rt * (Ch * ηh) := mul_nonneg hRt hChη
    have hP1 : |(Γ₁ η - A) * fundY1 η| ≤ Rt * (c₀ + Ch * ηh) ∧
        |(Γ₁ η - A) * fundY1' η| ≤ Rt * (c₀ + Ch * ηh) := by
      have e : Rt * (c₀ + Ch * ηh) = Rt * c₀ + Rt * (Ch * ηh) := by ring
      rcases le_total ηh η with hhη | hhη
      · have h1 := hE4 η ⟨hhη, hη.2⟩ _ (Or.inl rfl)
        have h2 := hE4 η ⟨hhη, hη.2⟩ _ (Or.inr rfl)
        constructor <;> linarith
      · have h1 := hE3pos η ⟨hη0, hhη⟩
        have h1' : |Γ₁ η - A| ≤ Rt * (Ch * ηh) := by rw [abs_sub_comm]; exact h1
        constructor
        · rw [abs_mul]
          have := mul_le_mul h1' (hy1 η) (abs_nonneg _) hRCh
          linarith
        · rw [abs_mul]
          have := mul_le_mul h1' (hy1' η) (abs_nonneg _) hRCh
          linarith
    -- both bounds are `≤ (c₀ + C_hη_h + c₀ + C²)T`
    have hsum : Rt * (c₀ + Ch * ηh) + (Rt * c₀ + C ^ 2 * S) ≤ (c₀ + Ch * ηh + c₀ + C ^ 2) * T := by
      have i1 : Rt * (c₀ + Ch * ηh) ≤ T * (c₀ + Ch * ηh) :=
        mul_le_mul_of_nonneg_right hRtT (by positivity)
      have i2 : Rt * c₀ ≤ T * c₀ := mul_le_mul_of_nonneg_right hRtT hc₀0
      have i3 : C ^ 2 * S ≤ C ^ 2 * T := mul_le_mul_of_nonneg_left hST hC2
      have e : (c₀ + Ch * ηh + c₀ + C ^ 2) * T = T * (c₀ + Ch * ηh) + T * c₀ + C ^ 2 * T := by ring
      linarith
    have hKK : c₀ + Ch * ηh + c₀ + C ^ 2 ≤ Kv + Kd := by
      rw [hKv, hKd]
      have : 0 ≤ 2 * C * (C + c₀ + 1) := by positivity
      linarith
    have hfin : ∀ W, 1 ≤ W → Rt * (c₀ + Ch * ηh) + (Rt * c₀ + C ^ 2 * S) ≤ (Kv + Kd) * W * T := by
      intro W hW
      have h1 : (c₀ + Ch * ηh + c₀ + C ^ 2) * T ≤ (Kv + Kd) * T := mul_le_mul_of_nonneg_right hKK hT0
      have h2 : (Kv + Kd) * T * 1 ≤ (Kv + Kd) * T * W :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      have e : (Kv + Kd) * W * T = (Kv + Kd) * T * W := by ring
      linarith
    constructor
    · calc |(Γ₁ η - A) * fundY1 η + Γ₂ η * fundY2 η|
          ≤ |(Γ₁ η - A) * fundY1 η| + |Γ₂ η * fundY2 η| := abs_add_le _ _
        _ ≤ Rt * (c₀ + Ch * ηh) + (Rt * c₀ + C ^ 2 * S) := add_le_add hP1.1 hP2
        _ ≤ (Kv + Kd) * (1 + η ^ 2) * T := hfin _ hw1
    · calc |(Γ₁ η - A) * fundY1' η + Γ₂ η * fundY2' η|
          ≤ |(Γ₁ η - A) * fundY1' η| + |Γ₂ η * fundY2' η| := abs_add_le _ _
        _ ≤ Rt * (c₀ + Ch * ηh) + (Rt * c₀ + C ^ 2 * S) := add_le_add hP1.2 hQ2
        _ ≤ (Kv + Kd) * (1 + |η|) * T := hfin _ hw2
  · -- `η ≤ 0`
    have hηneg : η ∈ Icc (-Z) 0 := ⟨hη.1, hη0⟩
    have hab : |η| = -η := abs_of_nonpos hη0
    have hmη : 0 ≤ -η := by linarith
    -- `|Γ₁(η) - A| ≤ R̃(C(-η + η²/2) + C_hη_h)`
    have hG1 : |Γ₁ η - A| ≤ Rt * (C * (-η + η ^ 2 / 2) + Ch * ηh) := by
      have h1 := hE3neg η hηneg
      have h2 := hE3pos 0 ⟨le_rfl, hηh⟩
      have e : Γ₁ η - A = -((Γ₁ 0 - Γ₁ η) + (Γ₁ ηh - Γ₁ 0)) := by rw [hA]; ring
      rw [e, abs_neg]
      have h3 := abs_add_le (Γ₁ 0 - Γ₁ η) (Γ₁ ηh - Γ₁ 0)
      have e2 : Rt * (C * (-η + η ^ 2 / 2) + Ch * ηh) =
          Rt * (C * (-η + η ^ 2 / 2)) + Rt * (Ch * ηh) := by ring
      linarith
    -- `|Γ₂(η)| ≤ (C + c₀ + 1)(1 - η)T`
    have hG2 : |Γ₂ η| ≤ (C + c₀ + 1) * (1 + -η) * T := by
      have h1 := hE2neg η hηneg
      have h2 := hE2pos 0 ⟨le_rfl, hZ0⟩
      have h3 : |Γ₂ η| ≤ |Γ₂ Z| + |Γ₂ Z - Γ₂ 0| + |Γ₂ 0 - Γ₂ η| := by
        have e : |Γ₂ η| = |Γ₂ Z - (Γ₂ Z - Γ₂ 0) - (Γ₂ 0 - Γ₂ η)| := by congr 1; ring
        rw [e]
        have i1 := abs_sub (Γ₂ Z - (Γ₂ Z - Γ₂ 0)) (Γ₂ 0 - Γ₂ η)
        have i2 := abs_sub (Γ₂ Z) (Γ₂ Z - Γ₂ 0)
        linarith
      have i1 : C * S ≤ C * T := mul_le_mul_of_nonneg_left hST hC0
      have i2 : Rt * c₀ ≤ T * c₀ := mul_le_mul_of_nonneg_right hRtT hc₀0
      have i3 : Rt * (-η) ≤ T * (-η) := mul_le_mul_of_nonneg_right hRtT hmη
      have i4 : 0 ≤ (C + c₀) * (-η) * T := by positivity
      have e : (C + c₀ + 1) * (1 + -η) * T = C * T + T * c₀ + T + T * (-η) + (C + c₀) * (-η) * T := by
        ring
      linarith
    have hb3η := hb3 η hη0
    rw [hab] at hb3η
    constructor
    · -- value
      have hP1 : |(Γ₁ η - A) * fundY1 η| ≤ (C + Ch * ηh) * (1 + η ^ 2) * T := by
        rw [abs_mul]
        have h1 : |Γ₁ η - A| * |fundY1 η| ≤ Rt * (C * (-η + η ^ 2 / 2) + Ch * ηh) * 1 :=
          mul_le_mul hG1 (hy1 η) (abs_nonneg _) (by positivity)
        have h2 : -η + η ^ 2 / 2 ≤ 1 + η ^ 2 := by linarith [sq_nonneg (η + 1)]
        have h3 : C * (-η + η ^ 2 / 2) + Ch * ηh ≤ (C + Ch * ηh) * (1 + η ^ 2) := by
          have i1 := mul_le_mul_of_nonneg_left h2 hC0
          have i2 := mul_le_mul_of_nonneg_left hw1 hChη
          have e : (C + Ch * ηh) * (1 + η ^ 2) = C * (1 + η ^ 2) + Ch * ηh * (1 + η ^ 2) := by
            ring
          linarith
        have h4 : Rt * (C * (-η + η ^ 2 / 2) + Ch * ηh) ≤ T * ((C + Ch * ηh) * (1 + η ^ 2)) :=
          mul_le_mul hRtT h3 (by positivity) hT0
        have e : (C + Ch * ηh) * (1 + η ^ 2) * T = T * ((C + Ch * ηh) * (1 + η ^ 2)) := by ring
        linarith
      have hP2 : |Γ₂ η * fundY2 η| ≤ (2 * C * (C + c₀ + 1)) * (1 + η ^ 2) * T := by
        rw [abs_mul]
        have h1 : |Γ₂ η| * |fundY2 η| ≤ (C + c₀ + 1) * (1 + -η) * T * (C * (1 + -η)) :=
          mul_le_mul hG2 hb3η.1 (abs_nonneg _) (by positivity)
        have h2 : (1 + -η) ^ 2 ≤ 2 * (1 + η ^ 2) := by linarith [sq_nonneg (η + 1)]
        have h3 : C * (C + c₀ + 1) * T * (1 + -η) ^ 2 ≤ C * (C + c₀ + 1) * T * (2 * (1 + η ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have e1 : (C + c₀ + 1) * (1 + -η) * T * (C * (1 + -η)) =
            C * (C + c₀ + 1) * T * (1 + -η) ^ 2 := by ring
        have e2 : (2 * C * (C + c₀ + 1)) * (1 + η ^ 2) * T =
            C * (C + c₀ + 1) * T * (2 * (1 + η ^ 2)) := by ring
        linarith
      have hKK : (C + Ch * ηh) + 2 * C * (C + c₀ + 1) ≤ Kv + Kd := by
        rw [hKv, hKd]; linarith
      calc |(Γ₁ η - A) * fundY1 η + Γ₂ η * fundY2 η|
          ≤ |(Γ₁ η - A) * fundY1 η| + |Γ₂ η * fundY2 η| := abs_add_le _ _
        _ ≤ (Kv + Kd) * (1 + η ^ 2) * T := strip_assemble hT0 hw1 hP1 hP2 hKK
    · -- derivative
      have hw7 := fundY1'_weighted hη0
      rw [hab, ← hK₇] at hw7
      have hy1'n := fundY1'_nonneg η
      have hP1 : |(Γ₁ η - A) * fundY1' η| ≤ (C * K₇ + Ch * ηh) * (1 + |η|) * T := by
        rw [abs_mul, abs_of_nonneg hy1'n, hab]
        have h1 : |Γ₁ η - A| * fundY1' η ≤
            Rt * (C * (-η + η ^ 2 / 2) + Ch * ηh) * fundY1' η :=
          mul_le_mul_of_nonneg_right hG1 hy1'n
        have h2 : (-η + η ^ 2 / 2) * fundY1' η ≤ (1 + -η) * K₇ := by
          have h3 : -η + η ^ 2 / 2 ≤ (1 + -η) * (1 + -η) := by linarith [sq_nonneg η]
          have i1 := mul_le_mul_of_nonneg_right h3 hy1'n
          have i2 := mul_le_mul_of_nonneg_left hw7 (by linarith : (0 : ℝ) ≤ 1 + -η)
          have e : (1 + -η) * (1 + -η) * fundY1' η = (1 + -η) * ((1 + -η) * fundY1' η) := by ring
          linarith
        have h4 : ηh * fundY1' η ≤ ηh * (1 + -η) := by
          have := fundY1'_le_half η
          exact mul_le_mul_of_nonneg_left (by linarith) hηh
        have h6 : C * ((-η + η ^ 2 / 2) * fundY1' η) + Ch * (ηh * fundY1' η) ≤
            (C * K₇ + Ch * ηh) * (1 + -η) := by
          have i1 := mul_le_mul_of_nonneg_left h2 hC0
          have i2 := mul_le_mul_of_nonneg_left h4 hCh0
          have e : (C * K₇ + Ch * ηh) * (1 + -η) = C * ((1 + -η) * K₇) + Ch * (ηh * (1 + -η)) := by
            ring
          linarith
        have h7 : Rt * (C * ((-η + η ^ 2 / 2) * fundY1' η) + Ch * (ηh * fundY1' η)) ≤
            T * ((C * K₇ + Ch * ηh) * (1 + -η)) := mul_le_mul hRtT h6 (by positivity) hT0
        have e1 : Rt * (C * (-η + η ^ 2 / 2) + Ch * ηh) * fundY1' η =
            Rt * (C * ((-η + η ^ 2 / 2) * fundY1' η) + Ch * (ηh * fundY1' η)) := by ring
        have e2 : (C * K₇ + Ch * ηh) * (1 + -η) * T = T * ((C * K₇ + Ch * ηh) * (1 + -η)) := by
          ring
        linarith
      have hQ2 : |Γ₂ η * fundY2' η| ≤ C * (C + c₀ + 1) * (1 + |η|) * T := by
        rw [abs_mul, hab]
        have h1 : |Γ₂ η| * |fundY2' η| ≤ (C + c₀ + 1) * (1 + -η) * T * C :=
          mul_le_mul hG2 hb3η.2 (abs_nonneg _) (by positivity)
        have e : (C + c₀ + 1) * (1 + -η) * T * C = C * (C + c₀ + 1) * (1 + -η) * T := by ring
        linarith
      have hKK : (C * K₇ + Ch * ηh) + C * (C + c₀ + 1) ≤ Kv + Kd := by
        rw [hKv, hKd]
        have : 0 ≤ 2 * C * (C + c₀ + 1) := by positivity
        linarith
      calc |(Γ₁ η - A) * fundY1' η + Γ₂ η * fundY2' η|
          ≤ |(Γ₁ η - A) * fundY1' η| + |Γ₂ η * fundY2' η| := abs_add_le _ _
        _ ≤ (Kv + Kd) * (1 + |η|) * T := strip_assemble hT0 hw2 hP1 hQ2 hKK

end ThermoBlowup
