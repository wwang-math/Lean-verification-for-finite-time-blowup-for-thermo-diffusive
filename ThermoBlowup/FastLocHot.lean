/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Lemma `rc9:fastloc`: the hot side

On the hot side `[x_Z, X₁]` the fast column satisfies
`(λ − μ + E − A_ν)u = −Efv` and `(λ − LEf − A₁)v = LEu`. With `κ = c₂P` the barrier
`Ω = Ae^{−κ(x−α)} + B(1 + x)e^{κ(x−β)} + δ(1 + x)` is a supersolution with margin `λ/4`
(`hotBarrier_super`), which gives the value bounds by comparison (`hot_comparison`,
`fastloc_hot_values`). The derivative bounds come from the flux formula
`d m_d y'(x) = −∫ₓ^∞ m_d g` (`flux_deriv_bound`), using
`∫ₓ^∞ m_d e^{−κ'(t−α)} ≤ m_d(x)e^{−κ'(x−α)}/κ'` and `∫ₓ^∞ m_d(1 + t) ≤ 3m_d(x)(1 + x)d/(ax)`.
-/
import ThermoBlowup.FastLocDeriv
import ThermoBlowup.AmpRemainder

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- `𝔏Ω` from explicit first and second derivatives. -/
lemma odeOp_of_hasDerivAt {d : ℝ} {b c Ω Ω1 Ω2 : ℝ → ℝ} (h1 : ∀ z, HasDerivAt Ω (Ω1 z) z)
    (h2 : ∀ z, HasDerivAt Ω1 (Ω2 z) z) (x : ℝ) :
    odeOp d b c Ω x = -d * Ω2 x + b x * Ω1 x + c x * Ω x := by
  have e1 : deriv Ω = Ω1 := funext fun z => (h1 z).deriv
  unfold odeOp
  rw [e1, (h2 x).deriv]

/-- The hot barrier `Ae^{−κ(x−α)} + B(1 + x)e^{κ(x−β)} + δ(1 + x)`. -/
noncomputable def hotBarrier (A B δ κ α β x : ℝ) : ℝ :=
  A * exp (-κ * (x - α)) + B * ((1 + x) * exp (κ * (x - β))) + δ * (1 + x)

noncomputable def hotBarrier1 (A B δ κ α β x : ℝ) : ℝ :=
  -κ * A * exp (-κ * (x - α)) + B * ((1 + κ * (1 + x)) * exp (κ * (x - β))) + δ

noncomputable def hotBarrier2 (A B κ α β x : ℝ) : ℝ :=
  κ ^ 2 * A * exp (-κ * (x - α)) + B * ((2 * κ + κ ^ 2 * (1 + x)) * exp (κ * (x - β)))

lemma hotBarrier_hasDerivAt (A B δ κ α β x : ℝ) :
    HasDerivAt (hotBarrier A B δ κ α β) (hotBarrier1 A B δ κ α β x) x := by
  have e1 : HasDerivAt (fun x => exp (-κ * (x - α))) (-κ * exp (-κ * (x - α))) x := by
    have := (((hasDerivAt_id' x).sub_const α).const_mul (-κ)).exp
    exact this.congr_deriv (by ring)
  have e2 : HasDerivAt (fun x => exp (κ * (x - β))) (κ * exp (κ * (x - β))) x := by
    have := (((hasDerivAt_id' x).sub_const β).const_mul κ).exp
    exact this.congr_deriv (by ring)
  have h1 : HasDerivAt (fun x => 1 + x) 1 x := (hasDerivAt_id' x).const_add 1
  have h := ((e1.const_mul A).add ((h1.mul e2).const_mul B)).add (h1.const_mul δ)
  unfold hotBarrier hotBarrier1
  exact h.congr_deriv (by ring)

lemma hotBarrier1_hasDerivAt (A B δ κ α β x : ℝ) :
    HasDerivAt (hotBarrier1 A B δ κ α β) (hotBarrier2 A B κ α β x) x := by
  have e1 : HasDerivAt (fun x => exp (-κ * (x - α))) (-κ * exp (-κ * (x - α))) x := by
    have := (((hasDerivAt_id' x).sub_const α).const_mul (-κ)).exp
    exact this.congr_deriv (by ring)
  have e2 : HasDerivAt (fun x => exp (κ * (x - β))) (κ * exp (κ * (x - β))) x := by
    have := (((hasDerivAt_id' x).sub_const β).const_mul κ).exp
    exact this.congr_deriv (by ring)
  have h1 : HasDerivAt (fun x => 1 + κ * (1 + x)) κ x := by
    have := (((hasDerivAt_id' x).const_add 1).const_mul κ).const_add 1
    exact this.congr_deriv (by ring)
  have h := ((e1.const_mul (-κ * A)).add ((h1.mul e2).const_mul B)).add (hasDerivAt_const x δ)
  unfold hotBarrier1 hotBarrier2
  exact h.congr_deriv (by ring)

/-- **The hot barrier is a supersolution with margin `λ/4`.** -/
theorem hotBarrier_super {d a lam κ α β A B δ x cx : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hx0 : 0 ≤ x) (hxβ : x ≤ β)
    (hc : lam / 2 ≤ cx) (hdκ : 8 * (d * κ ^ 2) ≤ lam) (hdκ' : 16 * (d * κ) ≤ lam)
    (haκ : 8 * (a * β * κ) ≤ lam) :
    lam / 4 * (A * exp (-κ * (x - α)) + B * ((1 + x) * exp (κ * (x - β))) + 2 * δ * (1 + x)) ≤
      -d * hotBarrier2 A B κ α β x + a * x * hotBarrier1 A B δ κ α β x +
        cx * hotBarrier A B δ κ α β x := by
  unfold hotBarrier hotBarrier1 hotBarrier2
  set e₁ := exp (-κ * (x - α)) with he₁
  set e₂ := exp (κ * (x - β)) with he₂
  have he₁0 : 0 < e₁ := exp_pos _
  have he₂0 : 0 < e₂ := exp_pos _
  have hlam : 0 ≤ lam := by nlinarith [mul_nonneg hd (sq_nonneg κ)]
  have haxκ : a * x * κ ≤ lam / 8 := by
    have : a * x * κ ≤ a * β * κ := by
      have := mul_le_mul_of_nonneg_left hxβ ha
      exact mul_le_mul_of_nonneg_right this hκ
    linarith
  -- the three pieces
  have p1 : lam / 4 * e₁ ≤ (-d * κ ^ 2 - a * x * κ + cx) * e₁ := by
    apply mul_le_mul_of_nonneg_right _ he₁0.le
    linarith
  have p2 : lam / 4 * ((1 + x) * e₂) ≤
      (-d * (2 * κ + κ ^ 2 * (1 + x)) + a * x * (1 + κ * (1 + x)) + cx * (1 + x)) * e₂ := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ he₂0.le
    have h1 : 0 ≤ a * x * (1 + κ * (1 + x)) := by positivity
    have h2 : d * κ ^ 2 * (1 + x) ≤ lam / 8 * (1 + x) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : lam / 2 * (1 + x) ≤ cx * (1 + x) := mul_le_mul_of_nonneg_right hc (by linarith)
    have h4 : 2 * d * κ ≤ lam / 8 := by linarith
    nlinarith
  have p3 : lam / 4 * (2 * δ * (1 + x)) ≤ δ * (a * x + cx * (1 + x)) := by
    have h1 : 0 ≤ a * x := mul_nonneg ha hx0
    have h3 : lam / 2 * (1 + x) ≤ cx * (1 + x) := mul_le_mul_of_nonneg_right hc (by linarith)
    have : lam / 4 * (2 * δ * (1 + x)) = δ * (lam / 2 * (1 + x)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ
  have hA' := mul_le_mul_of_nonneg_left p1 hA
  have hB' := mul_le_mul_of_nonneg_left p2 hB
  nlinarith

/-- **Comparison with the hot barrier.** -/
theorem hot_comparison {d a lam κ α β A B δ : ℝ} {c y g : ℝ → ℝ} {U : Set ℝ} (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hlam : 0 < lam) (hα0 : 0 ≤ α) (hαβ : α ≤ β)
    (hc : ∀ x ∈ Ioo α β, lam / 2 ≤ c x) (hdκ : 8 * (d * κ ^ 2) ≤ lam)
    (hdκ' : 16 * (d * κ) ≤ lam) (haκ : 8 * (a * β * κ) ≤ lam)
    (hU : IsOpen U) (hIU : Icc α β ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv y) x)
    (heq : ∀ x ∈ Ioo α β, odeOp d (fun x => a * x) c y x = g x)
    (hg : ∀ x ∈ Ioo α β, |g x| ≤ lam / 4 * (A * exp (-κ * (x - α)) +
      B * ((1 + x) * exp (κ * (x - β))) + 2 * δ * (1 + x)))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hyα : |y α| ≤ A) (hyβ : |y β| ≤ B * (1 + β)) :
    ∀ x ∈ Icc α β, |y x| ≤ hotBarrier A B δ κ α β x := by
  have hΩ1 : ∀ x ∈ U, DifferentiableAt ℝ (hotBarrier A B δ κ α β) x := fun x _ =>
    (hotBarrier_hasDerivAt A B δ κ α β x).differentiableAt
  have hdΩ : deriv (hotBarrier A B δ κ α β) = hotBarrier1 A B δ κ α β :=
    funext fun z => (hotBarrier_hasDerivAt A B δ κ α β z).deriv
  have hΩ2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv (hotBarrier A B δ κ α β)) x := by
    intro x _
    rw [hdΩ]
    exact (hotBarrier1_hasDerivAt A B δ κ α β x).differentiableAt
  refine interval_comparison (b := fun x => a * x) hd hU hIU hy1 hy2 hΩ1 hΩ2
    (fun x hx => lt_of_lt_of_le (by positivity) (hc x hx)) (fun x hx => ?_) ?_ ?_
  · rw [heq x hx, odeOp_of_hasDerivAt (hotBarrier_hasDerivAt A B δ κ α β)
      (hotBarrier1_hasDerivAt A B δ κ α β) x]
    exact le_trans (hg x hx) (hotBarrier_super hd ha hκ hA hB hδ (by linarith [hx.1]) hx.2.le
      (hc x hx) hdκ hdκ' haκ)
  · unfold hotBarrier
    have : 0 ≤ B * ((1 + α) * exp (κ * (α - β))) := by
      have := exp_pos (κ * (α - β)); positivity
    have : 0 ≤ δ * (1 + α) := by positivity
    simp only [sub_self, mul_zero, exp_zero, mul_one]
    linarith
  · unfold hotBarrier
    have : 0 ≤ A * exp (-κ * (β - α)) := by have := exp_pos (-κ * (β - α)); positivity
    have : 0 ≤ δ * (1 + β) := by
      have hβ : 0 ≤ β := le_trans hα0 hαβ
      positivity
    simp only [sub_self, mul_zero, exp_zero, mul_one]
    linarith

/-! ### The values on the hot side -/

/-- `e^{−κ(x−α)} ≤ e^{−κ'(x−α)}` and `e^{κ(x−β)} ≤ e^{κ'(x−β)}` for `κ' ≤ κ` on `[α, β]`. -/
lemma hotBarrier_mono_kappa {A B δ κ κ' α β x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ' : κ' ≤ κ)
    (hx : x ∈ Icc α β) (hx0 : -1 ≤ x) :
    hotBarrier A B δ κ α β x ≤ hotBarrier A B δ κ' α β x := by
  unfold hotBarrier
  have h1 : exp (-κ * (x - α)) ≤ exp (-κ' * (x - α)) := by
    rw [exp_le_exp]; nlinarith [hx.1]
  have h2 : exp (κ * (x - β)) ≤ exp (κ' * (x - β)) := by
    rw [exp_le_exp]; nlinarith [hx.2]
  have h3 : (1 + x) * exp (κ * (x - β)) ≤ (1 + x) * exp (κ' * (x - β)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have := mul_le_mul_of_nonneg_left h1 hA
  have := mul_le_mul_of_nonneg_left h3 hB
  linarith

/-- **Lemma `rc9:fastloc`, the hot side (values).** On `[α, β] = [x_Z, X₁]`: from
`(λ − μ + E − A_ν)u = −Efv` with `|Efv| ≤ η(1 + x)`, and `(λ − LEf − A₁)v = LEu` with
`0 ≤ E ≤ E_max`, the boundary bounds `|u(α)| ≤ A`, `|u(β)| ≤ B(1 + β)`, `|v(α)| ≤ A_v`,
`|v(β)| ≤ B_v(1 + β)`:
`|u| ≤ Ae^{−κ(x−α)} + B(1 + x)e^{κ(x−β)} + (2η/λ)(1 + x)` and
`|v| ≤ A'e^{−κ(x−α)/2} + B'(1 + x)e^{κ(x−β)/2} + (4LE_maxη/λ²)(1 + x)` with
`A' = A_v + 4LE_maxA/λ`, `B' = B_v + 4LE_maxB/λ`. -/
theorem fastloc_hot_values {ν a lam μ L Emax κ α β A B Av Bv η : ℝ} {E f u v : ℝ → ℝ}
    {U : Set ℝ} (hν : 0 < ν) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hlam : 0 < lam) (hμ : μ ≤ lam / 2)
    (hL : 0 ≤ L) (hα0 : 0 ≤ α) (hαβ : α ≤ β)
    (hνκ : 8 * (ν * κ ^ 2) ≤ lam) (hνκ' : 16 * (ν * κ) ≤ lam) (haκ : 8 * (a * β * κ) ≤ lam)
    (hκ2 : 2 * κ ^ 2 ≤ lam) (hκ2' : 8 * κ ≤ lam)
    (hU : IsOpen U) (hIU : Icc α β ⊆ U)
    (hu1 : ∀ x ∈ U, DifferentiableAt ℝ u x) (hu2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv u) x)
    (hv1 : ∀ x ∈ U, DifferentiableAt ℝ v x) (hv2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv v) x)
    (hEm : 0 ≤ Emax) (hE : ∀ x ∈ Ioo α β, 0 ≤ E x ∧ E x ≤ Emax)
    (hLEf : ∀ x ∈ Ioo α β, L * (E x * f x) ≤ lam / 2)
    (hequ : ∀ x ∈ Ioo α β,
      odeOp ν (fun x => a * x) (fun x => lam - μ + E x) u x = -(E x * f x * v x))
    (heqv : ∀ x ∈ Ioo α β,
      odeOp 1 (fun x => a * x) (fun x => lam - L * (E x * f x)) v x = L * E x * u x)
    (hsrc : ∀ x ∈ Ioo α β, |E x * f x * v x| ≤ η * (1 + x)) (hη : 0 ≤ η)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (huα : |u α| ≤ A) (huβ : |u β| ≤ B * (1 + β))
    (hAv : 0 ≤ Av) (hBv : 0 ≤ Bv) (hvα : |v α| ≤ Av) (hvβ : |v β| ≤ Bv * (1 + β)) :
    ∀ x ∈ Icc α β, |u x| ≤ hotBarrier A B (2 * η / lam) κ α β x ∧
      |v x| ≤ hotBarrier (Av + 4 * L * Emax * A / lam) (Bv + 4 * L * Emax * B / lam)
        (4 * L * Emax * η / lam ^ 2) (κ / 2) α β x := by
  have hδ : 0 ≤ 2 * η / lam := by positivity
  -- the fuel
  have hU' : ∀ x ∈ Icc α β, |u x| ≤ hotBarrier A B (2 * η / lam) κ α β x := by
    refine hot_comparison (c := fun x => lam - μ + E x) (g := fun x => -(E x * f x * v x))
      hν.le ha hκ hlam hα0 hαβ (fun x hx => by linarith [(hE x hx).1]) hνκ hνκ' haκ hU hIU
      hu1 hu2 hequ (fun x hx => ?_) hA hB hδ huα huβ
    rw [abs_neg]
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have e1 := exp_pos (-κ * (x - α))
    have e2 := exp_pos (κ * (x - β))
    have h1 : 0 ≤ A * exp (-κ * (x - α)) := by positivity
    have h2 : 0 ≤ B * ((1 + x) * exp (κ * (x - β))) := by positivity
    have h3 : lam / 4 * (2 * (2 * η / lam) * (1 + x)) = η * (1 + x) := by field_simp; ring
    have := hsrc x hx
    nlinarith
  refine fun x hx => ⟨hU' x hx, ?_⟩
  -- the temperature, with `κ/2`
  have hκh : 0 ≤ κ / 2 := by positivity
  have hA' : 0 ≤ Av + 4 * L * Emax * A / lam := by positivity
  have hB' : 0 ≤ Bv + 4 * L * Emax * B / lam := by positivity
  have hδ' : 0 ≤ 4 * L * Emax * η / lam ^ 2 := by positivity
  refine hot_comparison (d := 1) (c := fun x => lam - L * (E x * f x))
    (g := fun x => L * E x * u x) zero_le_one ha hκh hlam hα0 hαβ
    (fun x hx => by linarith [hLEf x hx]) (by nlinarith) (by linarith)
    (by nlinarith [mul_nonneg (mul_nonneg ha (le_trans hα0 hαβ)) hκ]) hU hIU hv1 hv2 heqv
    (fun y hy => ?_) hA' hB' hδ' (le_trans hvα (by
      have : 0 ≤ 4 * L * Emax * A / lam := by positivity
      linarith)) (le_trans hvβ (by
      have : 0 ≤ 4 * L * Emax * B / lam := by positivity
      have : 0 ≤ 1 + β := by linarith [le_trans hα0 hαβ]
      nlinarith)) x hx
  have hyI : y ∈ Icc α β := Ioo_subset_Icc_self hy
  have hy0 : 0 ≤ y := le_trans hα0 hy.1.le
  obtain ⟨hE0, hE1⟩ := hE y hy
  have hu := hU' y hyI
  have hmono := hotBarrier_mono_kappa (δ := 2 * η / lam) (κ := κ) (κ' := κ / 2) hA hB (by linarith) hyI
    (by linarith)
  have e1 := exp_pos (-(κ / 2) * (y - α))
  have e2 := exp_pos (κ / 2 * (y - β))
  unfold hotBarrier at hmono hu
  set e₁ := exp (-(κ / 2) * (y - α))
  set e₂ := exp (κ / 2 * (y - β))
  have hLE : |L * E y * u y| ≤ L * Emax * |u y| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hL, abs_of_nonneg hE0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 hL) (abs_nonneg _)
  have hLEm : 0 ≤ L * Emax := mul_nonneg hL hEm
  have hb : |L * E y * u y| ≤ L * Emax * (A * e₁ + B * ((1 + y) * e₂) + 2 * η / lam * (1 + y)) :=
    hLE.trans (mul_le_mul_of_nonneg_left (hu.trans hmono) hLEm)
  have hpos1 : 0 ≤ lam / 4 * (Av * e₁) := by positivity
  have hpos2 : 0 ≤ lam / 4 * (Bv * ((1 + y) * e₂)) := by positivity
  have eq : lam / 4 * ((Av + 4 * L * Emax * A / lam) * e₁ +
      (Bv + 4 * L * Emax * B / lam) * ((1 + y) * e₂) + 2 * (4 * L * Emax * η / lam ^ 2) * (1 + y)) =
      lam / 4 * (Av * e₁) + lam / 4 * (Bv * ((1 + y) * e₂)) +
        L * Emax * (A * e₁ + B * ((1 + y) * e₂) + 2 * η / lam * (1 + y)) := by
    field_simp
    ring
  show |L * E y * u y| ≤ _
  rw [eq]
  linarith

/-! ### The derivatives on the hot side: the flux formula -/

/-- `∫ₓ^∞ e^{−k(t−c)} dt = e^{−k(x−c)}/k`. -/
lemma integral_exp_shift_Ioi {k c x : ℝ} (hk : 0 < k) :
    ∫ t in Ioi x, exp (-k * (t - c)) = exp (-k * (x - c)) / k := by
  have e : ∀ t, exp (-k * (t - c)) = exp (k * c) * exp (-k * t) := fun t => by
    rw [← exp_add]; ring_nf
  simp_rw [e]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -k < 0) x, neg_div_neg_eq]
  ring

lemma integrableOn_exp_shift_Ioi {k c x : ℝ} (hk : 0 < k) :
    IntegrableOn (fun t => exp (-k * (t - c))) (Ioi x) := by
  have e : (fun t => exp (-k * (t - c))) = fun t => exp (k * c) * exp (-k * t) := funext fun t => by
    rw [← exp_add]; ring_nf
  rw [e]
  exact (integrableOn_exp_mul_Ioi (by linarith : -k < 0) x).const_mul _

/-- On `[x, ∞)`, `x ≥ 0`: `m_d(t) ≤ m_d(x)e^{−(ax/d)(t−x)}`, `m_d = e^{−at²/(2d)}`. -/
lemma gmL_le_shift {a d x t : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hx : 0 ≤ x) (ht : x ≤ t) :
    gmL a (1 / d) t ≤ gmL a (1 / d) x * exp (-(a * x / d) * (t - x)) := by
  unfold gmL
  rw [← exp_add, exp_le_exp]
  have h : 2 * x * (t - x) ≤ t ^ 2 - x ^ 2 := by nlinarith
  have hk : 0 ≤ a * (1 / d) := by positivity
  have : a * (1 / d) * (2 * x * (t - x)) ≤ a * (1 / d) * (t ^ 2 - x ^ 2) :=
    mul_le_mul_of_nonneg_left h hk
  have e : -(a * x / d) * (t - x) = -(a * (1 / d) * (2 * x * (t - x))) / 2 := by
    field_simp
  rw [e]
  linarith

/-- **The flux bound for the hot-side derivatives.** If
`d m_d(x)y'(x) = −∫ₓ^∞ m_d g` and `|g(t)| ≤ K₁e^{−κ'(t−α)} + K₂(1 + t)` on `[x, ∞)`, with
`ax ≥ 2d`, then `|y'(x)| ≤ (K₁e^{−κ'(x−α)}/κ' + 2K₂(1 + x)d/(ax))/d`. -/
theorem flux_deriv_bound {d a κ' α x K₁ K₂ y'x : ℝ} {g : ℝ → ℝ} (hd : 0 < d) (ha : 0 < a)
    (hκ' : 0 < κ') (hx0 : 0 < x) (hk : 2 * d ≤ a * x) (hgc : ContinuousOn g (Ici x))
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hg : ∀ t ≥ x, |g t| ≤ K₁ * exp (-κ' * (t - α)) + K₂ * (1 + t))
    (hflux : d * gmL a (1 / d) x * y'x = -∫ t in Ioi x, gmL a (1 / d) t * g t) :
    |y'x| ≤ (K₁ * exp (-κ' * (x - α)) / κ' + K₂ * (2 * (1 + x) * d / (a * x))) / d := by
  set m := gmL a (1 / d) with hm
  have hmc : Continuous m := continuous_gmL a (1 / d)
  have hmx : 0 < m x := gmL_pos _ _ _
  set k := a * x / d with hkdef
  have hk2 : 2 ≤ k := by rw [hkdef, le_div_iff₀ hd]; linarith
  -- the two majorants
  have hmaj1 : ∀ t ∈ Ioi x, m t * exp (-κ' * (t - α)) ≤ m x * exp (-κ' * (t - α)) := by
    intro t ht
    have h1 : m t ≤ m x := by
      have := gmL_le_shift ha.le hd hx0.le ((mem_Ioi.mp ht).le)
      have h2 : exp (-(a * x / d) * (t - x)) ≤ 1 := by
        rw [exp_le_one_iff]
        have : 0 ≤ a * x / d * (t - x) := by
          have := ((mem_Ioi.mp ht).le); positivity
        linarith
      calc m t ≤ m x * exp (-(a * x / d) * (t - x)) := this
        _ ≤ m x * 1 := mul_le_mul_of_nonneg_left h2 hmx.le
        _ = m x := mul_one _
    exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
  have hmaj2 : ∀ t ∈ Ioi x, m t * (1 + t) ≤ m x * (1 + x) * exp (-(k - 1) * (t - x)) := by
    intro t ht
    have h1 := gmL_le_shift ha.le hd hx0.le ((mem_Ioi.mp ht).le)
    have h2 : 1 + t ≤ (1 + x) * exp (t - x) := by
      have := add_one_le_exp (t - x)
      have h3 : 1 + t ≤ (1 + x) * (t - x + 1) := by nlinarith [(mem_Ioi.mp ht).le]
      calc 1 + t ≤ (1 + x) * (t - x + 1) := h3
        _ ≤ (1 + x) * exp (t - x) := mul_le_mul_of_nonneg_left this (by linarith)
    have e : exp (-(a * x / d) * (t - x)) * exp (t - x) = exp (-(k - 1) * (t - x)) := by
      rw [← exp_add, hkdef]; ring_nf
    calc m t * (1 + t) ≤ (m x * exp (-(a * x / d) * (t - x))) * ((1 + x) * exp (t - x)) :=
          mul_le_mul h1 h2 (by linarith [(mem_Ioi.mp ht).le]) (by positivity)
      _ = m x * (1 + x) * (exp (-(a * x / d) * (t - x)) * exp (t - x)) := by ring
      _ = m x * (1 + x) * exp (-(k - 1) * (t - x)) := by rw [e]
  -- integrability
  have hk1 : 0 < k - 1 := by linarith
  have hI1 : IntegrableOn (fun t => m x * exp (-κ' * (t - α))) (Ioi x) :=
    (integrableOn_exp_shift_Ioi hκ').const_mul _
  have hI2 : IntegrableOn (fun t => m x * (1 + x) * exp (-(k - 1) * (t - x))) (Ioi x) :=
    (integrableOn_exp_shift_Ioi hk1).const_mul _
  have hbound : ∀ t ∈ Ioi x, ‖m t * g t‖ ≤
      K₁ * (m x * exp (-κ' * (t - α))) + K₂ * (m x * (1 + x) * exp (-(k - 1) * (t - x))) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gmL_pos _ _ _)]
    have hgt := hg t ((mem_Ioi.mp ht).le)
    have hmt := gmL_pos a (1 / d) t
    calc m t * |g t| ≤ m t * (K₁ * exp (-κ' * (t - α)) + K₂ * (1 + t)) :=
          mul_le_mul_of_nonneg_left hgt hmt.le
      _ = K₁ * (m t * exp (-κ' * (t - α))) + K₂ * (m t * (1 + t)) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hmaj1 t ht) hK₁)
          (mul_le_mul_of_nonneg_left (hmaj2 t ht) hK₂)
  have hmgm : AEStronglyMeasurable (fun t => m t * g t) (volume.restrict (Ioi x)) :=
    ((hmc.continuousOn.mul hgc).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmajI : IntegrableOn (fun t => K₁ * (m x * exp (-κ' * (t - α))) +
      K₂ * (m x * (1 + x) * exp (-(k - 1) * (t - x)))) (Ioi x) :=
    (hI1.const_mul K₁).add (hI2.const_mul K₂)
  have hint : ‖∫ t in Ioi x, m t * g t‖ ≤ ∫ t in Ioi x, (K₁ * (m x * exp (-κ' * (t - α))) +
      K₂ * (m x * (1 + x) * exp (-(k - 1) * (t - x)))) :=
    norm_integral_le_of_norm_le hmajI ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall hbound))
  rw [integral_add (hI1.const_mul K₁) (hI2.const_mul K₂), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_exp_shift_Ioi hκ',
    integral_exp_shift_Ioi hk1, sub_self, mul_zero, exp_zero] at hint
  -- conclude
  have hdm : 0 < d * m x := mul_pos hd hmx
  have hy : ‖∫ t in Ioi x, m t * g t‖ = d * m x * |y'x| := by
    rw [Real.norm_eq_abs, ← abs_neg, ← hflux, abs_mul, abs_of_pos hdm]
  rw [hy] at hint
  rw [show |y'x| = d * m x * |y'x| / (d * m x) by field_simp, div_le_iff₀ hdm]
  have hk1' : 1 / (k - 1) ≤ 2 * d / (a * x) := by
    rw [div_le_div_iff₀ hk1 (by positivity), hkdef]
    have : a * x / d - 1 ≥ a * x / d / 2 := by linarith
    have e : a * x / d / 2 * (2 * d) = a * x := by field_simp
    nlinarith
  have hfin : K₁ * (m x * (exp (-κ' * (x - α)) / κ')) + K₂ * (m x * (1 + x) * (1 / (k - 1))) ≤
      (K₁ * exp (-κ' * (x - α)) / κ' + K₂ * (2 * (1 + x) * d / (a * x))) / d * (d * m x) := by
    have e : (K₁ * exp (-κ' * (x - α)) / κ' + K₂ * (2 * (1 + x) * d / (a * x))) / d * (d * m x) =
        K₁ * (m x * (exp (-κ' * (x - α)) / κ')) + K₂ * (m x * (1 + x) * (2 * d / (a * x))) := by
      field_simp
    rw [e]
    have : m x * (1 + x) * (1 / (k - 1)) ≤ m x * (1 + x) * (2 * d / (a * x)) :=
      mul_le_mul_of_nonneg_left hk1' (by positivity)
    nlinarith
  linarith

end ThermoBlowup
