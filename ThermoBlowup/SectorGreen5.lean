/-
# Task F, part 11: the weighted energy after rotation (Theorem `nativesectorv4:green`, equation
`nativesectorv4:weighted-energy`)

A weight `φ` (`Weight`): continuous, bounded, with a bounded measurable derivative `p` off a
countable set (a bounded truncation of the paper's `φ_y`). If `φ(L) = φ(y) = 0` and

  `16 p(t)² ≤ 15 Re ω (Re(ωW(t)) - δ W₀(t))`           (the two-by-two condition)

then `v = e^φ g_y ∈ V` satisfies (`weighted_energy`)

  `(Re ω/16)‖v'‖² + δ∫W₀|v|² + c_θ|v(L)|² ≤ |g_y(y)|`.

The proof tests the weak equation of `g_y` with `e^{2φ}g_y ∈ V` and uses the pointwise inequality
`weighted_pointwise`: with `|ω| = 1`, the rotated tested form
`Re(ω[conj(X - pF)(X + pF) + W|F|²])` dominates `(Re ω/16)|X|² + δW₀|F|²`
(`X = v'`, `F = v`). This is the paper's "two-by-two quadratic form" computation with the explicit
margin `15/16`.
-/
import ThermoBlowup.SectorGreen4

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.SectorGreen

/-! ### The pointwise inequality -/

/-- `Re(ω conj(X - pF)(X + pF)) + Re(ωW)|F|²` in real coordinates. -/
lemma weighted_expand (X F W ω : ℂ) (p : ℝ) :
    (ω * (conj (X - p * F) * (X + p * F) + W * (conj F * F))).re =
      ω.re * ‖X‖ ^ 2 - ω.re * p ^ 2 * ‖F‖ ^ 2 - 2 * ω.im * p * (conj X * F).im +
        (ω * W).re * ‖F‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    map_sub, map_mul, Complex.conj_ofReal]
  ring

/-- **The pointwise two-by-two inequality**: if `|ω| = 1`, `Re ω > 0` and
`16p² ≤ 15 Re ω (Re(ωW) - δW₀)`, then
`(Re ω/16)|X|² + δW₀|F|² ≤ Re(ω[conj(X - pF)(X + pF) + W|F|²])`. -/
theorem weighted_pointwise {X F W ω : ℂ} {p δ W₀ : ℝ} (hω : ‖ω‖ = 1) (hc : 0 < ω.re)
    (hcond : 16 * p ^ 2 ≤ 15 * ω.re * ((ω * W).re - δ * W₀)) :
    ω.re / 16 * ‖X‖ ^ 2 + δ * W₀ * ‖F‖ ^ 2 ≤
      (ω * (conj (X - p * F) * (X + p * F) + W * (conj F * F))).re := by
  rw [weighted_expand]
  set c := ω.re
  set s := ω.im
  set a := ‖X‖
  set b := ‖F‖
  set m := (conj X * F).im
  set A := (ω * W).re - δ * W₀
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := hω
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm,
      Complex.normSq_apply] at h
    rw [← h]; ring
  have hm : |m| ≤ a * b := by
    calc |m| ≤ ‖conj X * F‖ := Complex.abs_im_le_norm _
      _ = a * b := by rw [norm_mul, Complex.norm_conj]
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  -- `|2spm| ≤ 2|s||p|ab`
  set q := |s| * |p|
  have hq : 0 ≤ q := by positivity
  have hspm : -(2 * s * p * m) ≥ -(2 * q * (a * b)) := by
    have : |s * p * m| ≤ q * (a * b) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hm hq
    have := neg_abs_le (s * p * m)
    linarith [le_abs_self (s * p * m)]
  have hq2 : q ^ 2 = (1 - c ^ 2) * p ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]; nlinarith [hcs]
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s]
  -- the quadratic form `αa² - 2qab + γb²` with `αγ ≥ q²`
  set α := 15 * c / 16
  set γ := A - c * p ^ 2
  have hα : 0 < α := by positivity
  have hdisc : q ^ 2 ≤ α * γ := by
    rw [hq2]
    have : c ^ 2 * p ^ 2 ≥ 0 := by positivity
    have e : α * γ = 15 * c * A / 16 - 15 * c ^ 2 * p ^ 2 / 16 := by ring
    rw [e]; nlinarith
  have hγ : 0 ≤ γ := by
    by_contra hneg
    push Not at hneg
    have : α * γ < 0 := mul_neg_of_pos_of_neg hα hneg
    nlinarith [sq_nonneg q]
  have hQ : 0 ≤ α * a ^ 2 - 2 * q * (a * b) + γ * b ^ 2 := by
    have key : α * (α * a ^ 2 - 2 * q * (a * b) + γ * b ^ 2) =
        (α * a - q * b) ^ 2 + (α * γ - q ^ 2) * b ^ 2 := by ring
    have : 0 ≤ α * (α * a ^ 2 - 2 * q * (a * b) + γ * b ^ 2) := by
      rw [key]; have := sub_nonneg.mpr hdisc; positivity
    exact (mul_nonneg_iff_of_pos_left hα).mp this
  have e2 : c * a ^ 2 - c * p ^ 2 * b ^ 2 - 2 * s * p * m + (ω * W).re * b ^ 2 -
      (c / 16 * a ^ 2 + δ * W₀ * b ^ 2) =
      α * a ^ 2 - 2 * s * p * m + γ * b ^ 2 := by
    simp only [α, γ, A]; ring
  nlinarith

/-! ### Exponential weights -/

/-- **A bounded weight** with bounded derivative off a countable set. -/
structure Weight where
  φ : ℝ → ℝ
  p : ℝ → ℝ
  cont : Continuous φ
  meas : Measurable p
  B : ℝ
  bound : ∀ t, |φ t| ≤ B
  K : ℝ
  boundp : ∀ t, |p t| ≤ K
  sing : Set ℝ
  countable : sing.Countable
  deriv : ∀ t ∉ sing, HasDerivAt φ (p t) t

namespace Weight

variable (Φ : Weight)

lemma B_nonneg : 0 ≤ Φ.B := (abs_nonneg _).trans (Φ.bound 0)

lemma K_nonneg : 0 ≤ Φ.K := (abs_nonneg _).trans (Φ.boundp 0)

lemma exp_le {k : ℝ} (hk : 0 ≤ k) (t : ℝ) : Real.exp (k * Φ.φ t) ≤ Real.exp (k * Φ.B) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Φ.bound t)) hk)

lemma d_bound {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    |k * Φ.p t * Real.exp (k * Φ.φ t)| ≤ k * Φ.K * Real.exp (k * Φ.B) := by
  rw [abs_mul, abs_mul, abs_of_nonneg hk, abs_of_pos (Real.exp_pos _)]
  have h1 := Φ.exp_le hk t
  have h2 := Φ.boundp t
  have h3 : 0 ≤ Φ.K := Φ.K_nonneg
  have h4 := Real.exp_pos (k * Φ.φ t)
  calc k * |Φ.p t| * Real.exp (k * Φ.φ t) ≤ k * Φ.K * Real.exp (k * Φ.B) := by gcongr

lemma d_meas (k : ℝ) : Measurable (fun t => k * Φ.p t * Real.exp (k * Φ.φ t)) :=
  (measurable_const.mul Φ.meas).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul Φ.cont.measurable))

/-- `e^{kφ}` as a multiplier (`k ≥ 0`). -/
noncomputable def expMult (L k : ℝ) (hk : 0 ≤ k) : Robin.Mult L where
  m t := Real.exp (k * Φ.φ t)
  d t := k * Φ.p t * Real.exp (k * Φ.φ t)
  cont := Real.continuous_exp.comp (continuous_const.mul Φ.cont)
  meas := Φ.d_meas k
  K := Real.exp (k * Φ.B)
  bound t := by rw [abs_of_pos (Real.exp_pos _)]; exact Φ.exp_le hk t
  K' := k * Φ.K * Real.exp (k * Φ.B)
  bound' t := Φ.d_bound hk t
  ftc t ht := by
    have hd : ∀ x ∉ Φ.sing, HasDerivAt (fun t => Real.exp (k * Φ.φ t))
        (k * Φ.p x * Real.exp (k * Φ.φ x)) x := by
      intro x hx
      have := ((Φ.deriv x hx).const_mul k).exp
      exact this.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t => k * Φ.p t * Real.exp (k * Φ.φ t)) volume L t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      refine Measure.integrableOn_of_bounded (M := k * Φ.K * Real.exp (k * Φ.B))
        (by simp [Real.volume_Ioc]) (Φ.d_meas k).aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs]; exact Φ.d_bound hk t
    have := integral_eq_of_hasDerivAt_off_countable_of_le (fun t => Real.exp (k * Φ.φ t))
      (fun t => k * Φ.p t * Real.exp (k * Φ.φ t)) ht Φ.countable
      ((Real.continuous_exp.comp (continuous_const.mul Φ.cont)).continuousOn)
      (fun x hx => hd x hx.2) hint
    rw [this]; ring

end Weight

/-! ### The weighted energy -/

lemma exp_two_mul_eq (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
  rw [sq, ← Real.exp_add]; ring_nf

/-- The pointwise identity behind the tested form: with `X = (pρ)U + ρw`, `F = ρU`,
`w̄((2pρ²)U + ρ²w) + WŪ(ρ²U) = conj(X - pF)(X + pF) + W F̄F`. -/
lemma tested_identity (w U W : ℂ) (p ρ : ℝ) :
    conj w * (((2 * p * ρ ^ 2 : ℝ) : ℂ) * U + ((ρ ^ 2 : ℝ) : ℂ) * w) +
        W * (conj U * (((ρ ^ 2 : ℝ) : ℂ) * U)) =
      conj ((((p * ρ : ℝ) : ℂ) * U + (ρ : ℂ) * w) - (p : ℂ) * ((ρ : ℂ) * U)) *
          ((((p * ρ : ℝ) : ℂ) * U + (ρ : ℂ) * w) + (p : ℂ) * ((ρ : ℂ) * U)) +
        W * (conj ((ρ : ℂ) * U) * ((ρ : ℂ) * U)) := by
  simp only [map_add, map_sub, map_mul, Complex.conj_ofReal]
  push_cast
  ring

namespace Problem

open Robin

variable (P : Problem)

lemma re_ω_pos : 0 < P.ω.re := P.cω_pos.trans_le P.reω

/-- **The weighted energy after rotation** (`nativesectorv4:weighted-energy`, for a bounded
truncation of the weight): if `φ(L) = φ(y) = 0` and `16φ'² ≤ 15 Re ω (Re(ωW) - δW₀)`, then
`v = e^φ g_y` satisfies `(Re ω/16)‖v'‖² + δ∫W₀|v|² + c_θ|v(L)|² ≤ |g_y(y)|`. -/
theorem weighted_energy {y : ℝ} (hy : P.S.L ≤ y) (Φ : Weight) (hφL : Φ.φ P.S.L = 0)
    (hφy : Φ.φ y = 0) {δ : ℝ}
    (hcond : ∀ t, 16 * Φ.p t ^ 2 ≤ 15 * P.ω.re * ((P.ω * P.W t).re - δ * P.S.W₀ t)) :
    P.ω.re / 16 * ‖dw (mulH (Φ.expMult P.S.L 1 zero_le_one) (P.green y : P.S.H))‖ ^ 2 +
      δ * ‖fn (mulH (Φ.expMult P.S.L 1 zero_le_one) (P.green y : P.S.H))‖ ^ 2 +
      P.cθ * ‖bv (mulH (Φ.expMult P.S.L 1 zero_le_one) (P.green y : P.S.H))‖ ^ 2 ≤
        ‖rep (P.green y : P.S.H) y‖ := by
  set g : P.S.H := (P.green y : P.S.H) with hgdef
  have hg : g ∈ P.S.V := (P.green y).2
  set M1 := Φ.expMult P.S.L 1 zero_le_one with hM1
  set M2 := Φ.expMult P.S.L 2 (by norm_num) with hM2
  set v := mulH M1 g with hvdef
  set ψ := mulH M2 g with hψdef
  have hψ : ψ ∈ P.S.V := mulH_mem M2 hg
  have hM1m : ∀ t, M1.m t = Real.exp (Φ.φ t) := fun t => by
    simp only [hM1, Weight.expMult, one_mul]
  have hM1d : ∀ t, M1.d t = Φ.p t * Real.exp (Φ.φ t) := fun t => by
    simp only [hM1, Weight.expMult, one_mul]
  have hM2m : ∀ t, M2.m t = Real.exp (Φ.φ t) ^ 2 := fun t => by
    simp only [hM2, Weight.expMult, exp_two_mul_eq]
  have hM2d : ∀ t, M2.d t = 2 * Φ.p t * Real.exp (Φ.φ t) ^ 2 := fun t => by
    simp only [hM2, Weight.expMult, exp_two_mul_eq]
  -- the tested weak equation `𝔞(g, e^{2φ}g) = g(y)`
  have htest : inner ℂ (P.opT g) ψ = rep g y := by
    have h := P.green_spec hy ⟨ψ, hψ⟩
    simp only at h
    rw [h, rep_mulH M2 hg hy, hM2m, hφy, Real.exp_zero]
    simp
  -- boundary values
  have hbvψ : bv ψ = bv g := by
    rw [hψdef, bv_mulH, hM2m, hφL, Real.exp_zero]; simp
  have hbvv : bv v = bv g := by
    rw [hvdef, bv_mulH, hM1m, hφL, Real.exp_zero]; simp
  -- the two integrands
  set f1 : ℝ → ℂ := fun t => conj ((dw g : ℝ → ℂ) t) * (dw ψ : ℝ → ℂ) t with hf1
  set f2 : ℝ → ℂ := fun t => P.W t * (conj ((fn g : ℝ → ℂ) t) * (fn ψ : ℝ → ℂ) t) with hf2
  have hi1 : Integrable f1 P.S.μ₁ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (dw g) (dw ψ)).congr (ae_of_all _ fun t => ?_)
    simp only [hf1, RCLike.inner_apply']
  have hi2 : Integrable f2 P.S.μ₁ := P.integrable_W_mul (fn g) (fn ψ)
  have hinner : inner ℂ (dw g) (dw ψ) = ∫ t, f1 t ∂P.S.μ₁ := by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun t => by simp only [hf1, RCLike.inner_apply'])
  have hsplit : P.ω * inner ℂ (P.opT g) ψ =
      (∫ t, P.ω * (f1 t + f2 t) ∂P.S.μ₁) + P.ω * P.θ * (conj (bv g) * bv g) := by
    rw [form_eq, hinner, hbvψ, integral_const_mul, integral_add hi1 hi2]
    ring
  have hi3 : Integrable (fun t => P.ω * (f1 t + f2 t)) P.S.μ₁ := (hi1.add hi2).const_mul _
  have hre : (∫ t, P.ω * (f1 t + f2 t) ∂P.S.μ₁).re =
      ∫ t, (P.ω * (f1 t + f2 t)).re ∂P.S.μ₁ := by
    have := integral_re hi3
    simpa using this.symm
  -- the pointwise inequality, a.e.
  have hpt : ∀ᵐ t ∂P.S.μ₁, P.ω.re / 16 * ‖(dw v : ℝ → ℂ) t‖ ^ 2 +
      δ * (P.S.W₀ t * ‖(fn v : ℝ → ℂ) t‖ ^ 2) ≤ (P.ω * (f1 t + f2 t)).re := by
    filter_upwards [dw_mulH M1 g, μ₁_ac.ae_le (fn_mulH M1 g), dw_mulH M2 g,
      μ₁_ac.ae_le (fn_mulH M2 g)] with t hX hF hψd hψf
    have hid := tested_identity ((dw g : ℝ → ℂ) t) ((fn g : ℝ → ℂ) t) (P.W t) (Φ.p t)
      (Real.exp (Φ.φ t))
    have e1 : f1 t + f2 t = conj ((dw g : ℝ → ℂ) t) *
        (((2 * Φ.p t * Real.exp (Φ.φ t) ^ 2 : ℝ) : ℂ) * (fn g : ℝ → ℂ) t +
          ((Real.exp (Φ.φ t) ^ 2 : ℝ) : ℂ) * (dw g : ℝ → ℂ) t) +
        P.W t * (conj ((fn g : ℝ → ℂ) t) *
          (((Real.exp (Φ.φ t) ^ 2 : ℝ) : ℂ) * (fn g : ℝ → ℂ) t)) := by
      simp only [hf1, hf2]
      rw [hψd, hψf, hM2d, hM2m]
    rw [e1, hid]
    have hXe : (dw v : ℝ → ℂ) t = ((Φ.p t * Real.exp (Φ.φ t) : ℝ) : ℂ) * (fn g : ℝ → ℂ) t +
        (Real.exp (Φ.φ t) : ℂ) * (dw g : ℝ → ℂ) t := by
      rw [hX, hM1d, hM1m]
    have hFe : (fn v : ℝ → ℂ) t = (Real.exp (Φ.φ t) : ℂ) * (fn g : ℝ → ℂ) t := by
      rw [hF, hM1m]
    rw [← hXe, ← hFe, ← mul_assoc δ]
    exact weighted_pointwise P.normω P.re_ω_pos (hcond t)
  -- integrate
  have hl1 : Integrable (fun t => ‖(dw v : ℝ → ℂ) t‖ ^ 2) P.S.μ₁ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hl2 : Integrable (fun t => P.S.W₀ t * ‖(fn v : ℝ → ℂ) t‖ ^ 2) P.S.μ₁ :=
    integrable_W₀_sq _
  have hl3 : Integrable (fun t => P.ω.re / 16 * ‖(dw v : ℝ → ℂ) t‖ ^ 2 +
      δ * (P.S.W₀ t * ‖(fn v : ℝ → ℂ) t‖ ^ 2)) P.S.μ₁ := (hl1.const_mul _).add (hl2.const_mul _)
  have hl4 : Integrable (fun t => P.ω.re / 16 * ‖(dw v : ℝ → ℂ) t‖ ^ 2) P.S.μ₁ :=
    hl1.const_mul _
  have hl5 : Integrable (fun t => δ * (P.S.W₀ t * ‖(fn v : ℝ → ℂ) t‖ ^ 2)) P.S.μ₁ :=
    hl2.const_mul _
  have hi4 : Integrable (fun t => (P.ω * (f1 t + f2 t)).re) P.S.μ₁ := hi3.re
  have hint := integral_mono_ae hl3 hi4 hpt
  rw [integral_add hl4 hl5, integral_const_mul, integral_const_mul,
    ← norm_sq_eq_integral, ← norm_sq_μ₂] at hint
  -- the boundary term
  have hθ : P.cθ * ‖bv v‖ ^ 2 ≤ (P.ω * P.θ * (conj (bv g) * bv g)).re := by
    rw [hbvv, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_mul_ofReal]
    exact mul_le_mul_of_nonneg_right P.coerθ (sq_nonneg _)
  have hfin : (P.ω * inner ℂ (P.opT g) ψ).re ≤ ‖rep g y‖ := by
    rw [htest]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, P.normω, one_mul]
  rw [hsplit, Complex.add_re, hre] at hfin
  linarith

end Problem

end ThermoBlowup.SectorGreen
