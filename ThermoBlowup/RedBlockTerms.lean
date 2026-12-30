/-
Copyright (c) 2026. All rights reserved.

# The terms of the block estimate (low-annulus reduction `lowv4:reduction`, Step 5)

In the inner variable on `J = [-Z, Z]`:

* **the main term** (`main_term_bound`): if `|ŵ - W₀| ≤ D` on `J`,
  `W₀(η) = ∫_J R₀(η,t)B(t)h(t)dt` and the profile factors `A = e₁w_β`, `B = e₂w_β` satisfy
  `|A - w|, |B - w| ≤ sw` (`s ≤ 1`, `A ≤ 2`), then
  `|∫_J A f̄ ŵ - ⟨f, S₀h⟩| ≤ 2√(2Z)D‖f‖ + 9sC_ρ‖f‖‖h‖`
  (the kernel difference is bounded by the separable `9s g(η)g(t)`, `g = w(1 + η₋)`,
  `R₀ ≤ 3(1 + η₋)(1 + t₋)`);
* **the rank-one term** (`rank_one_bound`): the telescoping
  `ĉŵA_f - c_out B_hB_f = (ĉ - c_out)ŵA_f + c_out(ŵ - B_h)A_f + c_out B_h(A_f - B_f)`.
-/
import ThermoBlowup.RedBlockTransfer
import ThermoBlowup.RedColdGen

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section MainTerm

variable {Z : ℝ}

/-- The cold weight `g = w(1 + η₋)`. -/
noncomputable def gW (t : ℝ) : ℝ := uVec t * (1 + max (-t) 0)

lemma continuous_gW : Continuous gW := by
  unfold gW; exact continuous_uVec.mul (continuous_const.add (continuous_neg.max continuous_const))

lemma gW_nonneg (t : ℝ) : 0 ≤ gW t := by unfold gW uVec; positivity

lemma integral_gW_sq_le (hZ : 0 ≤ Z) : ∫ t in (-Z)..Z, gW t ^ 2 ≤ Crho := by
  have e : ∀ t, gW t ^ 2 = thV t * (1 + max (-t) 0) ^ 2 := by
    intro t; unfold gW uVec; rw [mul_pow, Real.sq_sqrt (thV_pos t).le]
  simp only [e]
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral integrable_thV_rho
    (Eventually.of_forall fun t => mul_nonneg (thV_pos t).le (sq_nonneg _))

/-- `∫_J g|f| ≤ √C_ρ ‖f‖`. -/
lemma integral_gW_norm_le (hZ : 0 ≤ Z) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ t in (-Z)..Z, gW t * ‖f t‖ ≤ Real.sqrt Crho * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) := by
  have hZZ : -Z ≤ Z := by linarith
  refine (integral_mul_le_sqrt hZZ continuous_gW.continuousOn
    (continuous_norm.comp hf).continuousOn (fun t _ => gW_nonneg t) (fun t _ => norm_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (integral_gW_sq_le hZ)) (Real.sqrt_nonneg _)

/-- `∫_J |f| ≤ √(2Z)‖f‖`. -/
lemma integral_norm_le_sqrt2Z (hZ : 0 ≤ Z) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ t in (-Z)..Z, ‖f t‖ ≤ Real.sqrt (2 * Z) * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) := by
  have hZZ : -Z ≤ Z := by linarith
  have := integral_mul_le_sqrt hZZ (continuousOn_const (c := (1 : ℝ)))
    (continuous_norm.comp hf).continuousOn (fun _ _ => zero_le_one) (fun t _ => norm_nonneg _)
  simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
  rw [show Z - -Z = 2 * Z by ring] at this
  exact this

/-- **The main term**: comparison of `∫_J A f̄ ŵ` with `⟨f, S₀h⟩`. -/
theorem main_term_bound {D s : ℝ} {f h w W₀ : ℝ → ℂ} {A B : ℝ → ℝ} (hZ : 0 ≤ Z)
    (hf : Continuous f) (hh : Continuous h) (hw : Continuous w) (hW₀ : Continuous W₀)
    (hA : Continuous A) (hB : Continuous B) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hAw : ∀ t ∈ Icc (-Z) Z, |A t - uVec t| ≤ s * uVec t)
    (hBw : ∀ t ∈ Icc (-Z) Z, |B t - uVec t| ≤ s * uVec t)
    (hA2 : ∀ t ∈ Icc (-Z) Z, 0 ≤ A t ∧ A t ≤ 2)
    (hD : ∀ t ∈ Icc (-Z) Z, ‖w t - W₀ t‖ ≤ D)
    (hW₀rep : ∀ η ∈ Icc (-Z) Z, W₀ η = ∫ t in (-Z)..Z, (R0 η t : ℂ) * ((B t : ℂ) * h t)) :
    ‖(∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * w η)) -
        ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t‖ ≤
      2 * Real.sqrt (2 * Z) * D * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) +
        9 * s * Crho * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) *
          Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
  have hZZ : -Z ≤ Z := by linarith
  set Fn := Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) with hFn
  set Hn := Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) with hHn
  have hR0c : ∀ η, Continuous fun t => R0 η t := continuous_R0_right
  have hR0c2 : Continuous fun p : ℝ × ℝ => R0 p.1 p.2 := continuous_R0
  -- the inner kernels
  set I1 : ℝ → ℂ := fun η => ∫ t in (-Z)..Z, ((A η * R0 η t * B t : ℝ) : ℂ) * h t with hI1
  set I0 : ℝ → ℂ := fun η => ∫ t in (-Z)..Z, S0C (η, t) * h t with hI0
  have hS0e : ∀ η t, S0C (η, t) = ((uVec η * R0 η t * uVec t : ℝ) : ℂ) := by
    intro η t; unfold S0C S0 uVec; push_cast; ring
  -- continuity of the parametric integrals
  have hcont_param : ∀ k : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => k p.1 p.2) →
      Continuous fun η => ∫ t in (-Z)..Z, ((k η t : ℝ) : ℂ) * h t := by
    intro k hk
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (Complex.continuous_ofReal.comp hk).mul (hh.comp continuous_snd)
  have hk1 : Continuous fun p : ℝ × ℝ => A p.1 * R0 p.1 p.2 * B p.2 :=
    ((hA.comp continuous_fst).mul hR0c2).mul (hB.comp continuous_snd)
  have hk0 : Continuous fun p : ℝ × ℝ => uVec p.1 * R0 p.1 p.2 * uVec p.2 :=
    ((continuous_uVec.comp continuous_fst).mul hR0c2).mul (continuous_uVec.comp continuous_snd)
  have hI1c : Continuous I1 := hcont_param (fun η t => A η * R0 η t * B t) hk1
  have hI0c : Continuous I0 := by
    have := hcont_param (fun η t => uVec η * R0 η t * uVec t) hk0
    convert this using 2 with η
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hS0e]
  -- the `W₀` part equals the `I1` part
  have hW₀I : ∀ η ∈ Icc (-Z) Z, (A η : ℂ) * W₀ η = I1 η := by
    intro η hη
    rw [hW₀rep η hη, hI1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast; ring
  -- split the main term
  have hsplit : (∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * w η)) -
      ∫ η in (-Z)..Z, conj (f η) * I0 η =
      (∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * (w η - W₀ η))) +
        ∫ η in (-Z)..Z, conj (f η) * (I1 η - I0 η) := by
    have hc1 : Continuous fun η => (A η : ℂ) * (conj (f η) * w η) :=
      (Complex.continuous_ofReal.comp hA).mul ((Complex.continuous_conj.comp hf).mul hw)
    have hc2 : Continuous fun η => conj (f η) * I0 η := (Complex.continuous_conj.comp hf).mul hI0c
    have hc3 : Continuous fun η => (A η : ℂ) * (conj (f η) * (w η - W₀ η)) :=
      (Complex.continuous_ofReal.comp hA).mul ((Complex.continuous_conj.comp hf).mul (hw.sub hW₀))
    have hc4 : Continuous fun η => conj (f η) * (I1 η - I0 η) :=
      (Complex.continuous_conj.comp hf).mul (hI1c.sub hI0c)
    have hc5 : Continuous fun η => conj (f η) * I1 η := (Complex.continuous_conj.comp hf).mul hI1c
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (hc3.intervalIntegrable _ _) (hc4.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun η hη => ?_
    rw [uIcc_of_le hZZ] at hη
    have := hW₀I η hη
    linear_combination (conj (f η)) * this
  have hI0e : (∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t) =
      ∫ η in (-Z)..Z, conj (f η) * I0 η := rfl
  rw [hI0e, hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the `d` part
    have hle : ∀ η ∈ Icc (-Z) Z, ‖(A η : ℂ) * (conj (f η) * (w η - W₀ η))‖ ≤ 2 * D * ‖f η‖ := by
      intro η hη
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hA2 η hη).1]
      have h1 := hA2 η hη
      have h2 := hD η hη
      have hD0 : 0 ≤ D := le_trans (norm_nonneg _) h2
      calc A η * (‖f η‖ * ‖w η - W₀ η‖) ≤ 2 * (‖f η‖ * D) :=
            mul_le_mul h1.2 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity)
              (by norm_num)
        _ = 2 * D * ‖f η‖ := by ring
    calc ‖∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * (w η - W₀ η))‖
        ≤ ∫ η in (-Z)..Z, 2 * D * ‖f η‖ := by
          refine (intervalIntegral.norm_integral_le_integral_norm hZZ).trans ?_
          refine intervalIntegral.integral_mono_on hZZ ?_ ?_ hle
          · exact ((continuous_norm.comp ((Complex.continuous_ofReal.comp hA).mul
              ((Complex.continuous_conj.comp hf).mul (hw.sub hW₀))))).intervalIntegrable _ _
          · exact (continuous_const.mul (continuous_norm.comp hf)).intervalIntegrable _ _
      _ = 2 * D * ∫ η in (-Z)..Z, ‖f η‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * D * (Real.sqrt (2 * Z) * Fn) := by
          have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD 0 ⟨by linarith, hZ⟩)
          exact mul_le_mul_of_nonneg_left (integral_norm_le_sqrt2Z hZ hf) (by positivity)
      _ = 2 * Real.sqrt (2 * Z) * D * Fn := by ring
  · -- the kernel part
    have hker : ∀ η ∈ Icc (-Z) Z, ∀ t ∈ Icc (-Z) Z,
        |A η * R0 η t * B t - uVec η * R0 η t * uVec t| ≤ 9 * s * (gW η * gW t) := by
      intro η hη t ht
      have hR := R0_pos η t
      have hRle := R0_le_rho η t
      have hua := hAw η hη
      have hub := hBw t ht
      have hwη : 0 ≤ uVec η := by unfold uVec; positivity
      have hwt : 0 ≤ uVec t := by unfold uVec; positivity
      have hBb : |B t| ≤ (1 + s) * uVec t := by
        have := abs_sub_abs_le_abs_sub (B t) (uVec t)
        rw [abs_of_nonneg hwt] at this; linarith
      have e : A η * R0 η t * B t - uVec η * R0 η t * uVec t =
          R0 η t * ((A η - uVec η) * B t + uVec η * (B t - uVec t)) := by ring
      rw [e, abs_mul, abs_of_pos hR]
      have h1 : |(A η - uVec η) * B t + uVec η * (B t - uVec t)| ≤
          s * uVec η * ((1 + s) * uVec t) + uVec η * (s * uVec t) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul hua hBb (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_of_nonneg hwη]; exact mul_le_mul_of_nonneg_left hub hwη
      have h2 : s * uVec η * ((1 + s) * uVec t) + uVec η * (s * uVec t) ≤ 3 * s * (uVec η * uVec t) := by
        have : s * s ≤ s := by nlinarith
        nlinarith [mul_nonneg hwη hwt]
      have h3 : R0 η t * (3 * s * (uVec η * uVec t)) ≤
          3 * (1 + max (-η) 0) * (1 + max (-t) 0) * (3 * s * (uVec η * uVec t)) :=
        mul_le_mul_of_nonneg_right hRle (by positivity)
      have h4 : 3 * (1 + max (-η) 0) * (1 + max (-t) 0) * (3 * s * (uVec η * uVec t)) =
          9 * s * (gW η * gW t) := by unfold gW; ring
      calc R0 η t * |(A η - uVec η) * B t + uVec η * (B t - uVec t)|
          ≤ R0 η t * (3 * s * (uVec η * uVec t)) := mul_le_mul_of_nonneg_left (h1.trans h2) hR.le
        _ ≤ _ := h3
        _ = _ := h4
    have hinner : ∀ η ∈ Icc (-Z) Z, ‖I1 η - I0 η‖ ≤
        9 * s * gW η * (Real.sqrt Crho * Hn) := by
      intro η hη
      have e : I1 η - I0 η = ∫ t in (-Z)..Z,
          ((A η * R0 η t * B t - uVec η * R0 η t * uVec t : ℝ) : ℂ) * h t := by
        rw [hI1, hI0, ← intervalIntegral.integral_sub]
        · refine intervalIntegral.integral_congr fun t _ => ?_
          rw [hS0e]; push_cast; ring
        · exact ((Complex.continuous_ofReal.comp (hk1.comp (Continuous.prodMk continuous_const
            continuous_id))).mul hh).intervalIntegrable _ _
        · exact ((S0C_continuous.comp (Continuous.prodMk continuous_const continuous_id)).mul
            hh).intervalIntegrable _ _
      rw [e]
      have hcontk : Continuous fun t => A η * R0 η t * B t - uVec η * R0 η t * uVec t :=
        ((continuous_const.mul (hR0c η)).mul hB).sub ((continuous_const.mul (hR0c η)).mul continuous_uVec)
      calc ‖∫ t in (-Z)..Z, ((A η * R0 η t * B t - uVec η * R0 η t * uVec t : ℝ) : ℂ) * h t‖
          ≤ ∫ t in (-Z)..Z, (9 * s * gW η * gW t) * ‖h t‖ := by
            refine norm_integral_le_of_le (g := fun t => 9 * s * gW η * gW t) hZZ ?_ ?_ ?_
            · intro t ht
              rw [Complex.norm_real, Real.norm_eq_abs]
              have := hker η hη t ht
              linarith [show 9 * s * (gW η * gW t) = 9 * s * gW η * gW t by ring]
            · exact ((Complex.continuous_ofReal.comp hcontk).mul hh).continuousOn
            · exact ((continuous_const.mul continuous_gW).mul (continuous_norm.comp hh)).continuousOn
        _ = 9 * s * gW η * ∫ t in (-Z)..Z, gW t * ‖h t‖ := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ => ?_
            ring
        _ ≤ 9 * s * gW η * (Real.sqrt Crho * Hn) :=
            mul_le_mul_of_nonneg_left (integral_gW_norm_le hZ hh) (by
              have := gW_nonneg η; positivity)
    calc ‖∫ η in (-Z)..Z, conj (f η) * (I1 η - I0 η)‖
        ≤ ∫ η in (-Z)..Z, (9 * s * (Real.sqrt Crho * Hn) * gW η) * ‖f η‖ := by
          refine (intervalIntegral.norm_integral_le_integral_norm hZZ).trans ?_
          refine intervalIntegral.integral_mono_on hZZ ?_ ?_ fun η hη => ?_
          · exact (continuous_norm.comp ((Complex.continuous_conj.comp hf).mul
              (hI1c.sub hI0c))).intervalIntegrable _ _
          · exact ((continuous_const.mul continuous_gW).mul (continuous_norm.comp hf)).intervalIntegrable _ _
          · rw [norm_mul, Complex.norm_conj]
            have := hinner η hη
            calc ‖f η‖ * ‖I1 η - I0 η‖ ≤ ‖f η‖ * (9 * s * gW η * (Real.sqrt Crho * Hn)) :=
                  mul_le_mul_of_nonneg_left this (norm_nonneg _)
              _ = (9 * s * (Real.sqrt Crho * Hn) * gW η) * ‖f η‖ := by ring
      _ = 9 * s * (Real.sqrt Crho * Hn) * ∫ η in (-Z)..Z, gW η * ‖f η‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun η _ => ?_
          ring
      _ ≤ 9 * s * (Real.sqrt Crho * Hn) * (Real.sqrt Crho * Fn) :=
          mul_le_mul_of_nonneg_left (integral_gW_norm_le hZ hf) (by positivity)
      _ = 9 * s * (Real.sqrt Crho * Real.sqrt Crho) * Fn * Hn := by ring
      _ = 9 * s * Crho * Fn * Hn := by rw [Real.mul_self_sqrt Crho_nonneg]

end MainTerm

end ThermoBlowup

namespace ThermoBlowup

section Hot

/-- `(1 + x²)e^{-x²/4} ≤ 2`. -/
lemma one_add_sq_mul_exp_le (x : ℝ) : (1 + x ^ 2) * Real.exp (-(x ^ 2 / 4)) ≤ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := x ^ 2 / 4) (by positivity)
  have hpos := Real.exp_pos (x ^ 2 / 4)
  have e : Real.exp (-(x ^ 2 / 4)) = (Real.exp (x ^ 2 / 4))⁻¹ := Real.exp_neg _
  rw [e, ← div_eq_mul_inv, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (x ^ 2 - 4)]

/-- **The far Gaussian integral**: `∫_X^∞ (1 + x²)e^{-ax²/4} ≤ (4/(a - 1)X)e^{-(a-1)X²/4}`. -/
lemma far_gauss_integral {a X : ℝ} (ha : 1 < a) (hX : 0 < X) :
    IntegrableOn (fun x => (1 + x ^ 2) * Real.exp (-(a * x ^ 2) / 4)) (Ioi X) ∧
    ∫ x in Ioi X, (1 + x ^ 2) * Real.exp (-(a * x ^ 2) / 4) ≤
      4 / ((a - 1) * X) * Real.exp (-((a - 1) / 4) * X ^ 2) := by
  have hc : 0 < (a - 1) / 4 := by linarith
  have hgi : IntegrableOn (fun x => 2 * Real.exp (-((a - 1) / 4) * x ^ 2)) (Ioi X) :=
    ((integrable_exp_neg_mul_sq hc).const_mul 2).integrableOn
  have hpt : ∀ x, (1 + x ^ 2) * Real.exp (-(a * x ^ 2) / 4) ≤ 2 * Real.exp (-((a - 1) / 4) * x ^ 2) := by
    intro x
    have h1 := one_add_sq_mul_exp_le x
    have e : Real.exp (-(a * x ^ 2) / 4) = Real.exp (-(x ^ 2 / 4)) * Real.exp (-((a - 1) / 4) * x ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hint : IntegrableOn (fun x => (1 + x ^ 2) * Real.exp (-(a * x ^ 2) / 4)) (Ioi X) := by
    refine Integrable.mono' hgi (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt x
  refine ⟨hint, ?_⟩
  calc ∫ x in Ioi X, (1 + x ^ 2) * Real.exp (-(a * x ^ 2) / 4)
      ≤ ∫ x in Ioi X, 2 * Real.exp (-((a - 1) / 4) * x ^ 2) :=
        setIntegral_mono_on hint hgi measurableSet_Ioi fun x _ => hpt x
    _ = 2 * ∫ x in Ioi X, Real.exp (-((a - 1) / 4) * x ^ 2) := integral_const_mul _ _
    _ ≤ 2 * (Real.exp (-((a - 1) / 4) * X ^ 2) / (2 * ((a - 1) / 4) * X)) :=
        mul_le_mul_of_nonneg_left (mills_ratio hc hX) (by norm_num)
    _ = 4 / ((a - 1) * X) * Real.exp (-((a - 1) / 4) * X ^ 2) := by
        field_simp

end Hot

end ThermoBlowup

namespace ThermoBlowup

section ThermalRank

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The thermal adjoint solution at the cut**: for `φ = (z̄ - 𝒜₁)⁻¹F` with `F` vanishing on
`[0, x_c]` and beyond `X₀`, the conjugate `ψ = φ̄` satisfies the exact free Robin condition
`ψ'(x_c) = (H₁'/H₁)(x_c)ψ(x_c)` and, with a recessive `Y`, the Green identity
`∫_{x_c}^∞ mY F̄ = m(x_c)(Yψ' - ψY')(x_c)`. -/
theorem thermal_rank_data (ha : 0 < a) (φ : ouDomain ha) {z : ℂ} {F : 𝓗} {Fr : ℝ → ℂ}
    (hφ : conj z • (φ : 𝓗) - ouGenLin ha φ = F) (hFc : ContinuousOn Fr (Ici 0))
    (hFF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] Fr) {xc X₀ : ℝ} (hxc : 0 < xc)
    (hF0 : ∀ x ∈ Icc 0 xc, Fr x = 0) (hFX : ∀ x, X₀ < x → Fr x = 0) (hxc1 : xc ≤ 1)
    (hser : serSol 1 a 0 (z - a) xc ≠ 0) {Y Y₁ : ℝ → ℂ} (hY : ∀ x ∈ Ici xc, HasDerivAt Y (Y₁ x) x)
    (hY₁ : ∀ x ∈ Ici xc, HasDerivAt Y₁ (((a * x : ℝ) : ℂ) * Y₁ x + z * Y x) x)
    (hY2 : IntegrableOn (fun x => ouW a x * ‖Y x‖ ^ 2) (Ioi xc))
    (hY12 : IntegrableOn (fun x => ouW a x * ‖Y₁ x‖ ^ 2) (Ioi xc)) :
    freeH 1 a (z - a) xc ≠ 0 ∧
      conj (ouRepD ha φ xc) = freeH1 1 a (z - a) xc / freeH 1 a (z - a) xc *
        conj (ouRep ha (φ : 𝓗) xc) ∧
      ∫ x in Ioi xc, (ouW a x : ℂ) * (Y x * conj (Fr x)) =
        (ouW a xc : ℂ) * (Y xc * conj (ouRepD ha φ xc) - conj (ouRep ha (φ : 𝓗) xc) * Y₁ xc) := by
  have hdom := ouRep_domain ha φ
  have hform := mem_formDomain_of_ouDomain ha φ
  have hrep := ouRep_spec ha hform
  set ψ : ℝ → ℂ := fun x => conj (ouRep ha (φ : 𝓗) x) with hψ
  set ψ₁ : ℝ → ℂ := fun x => conj (ouRepD ha φ x) with hψ₁
  have hconjD : ∀ {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}, HasDerivAt g g' x →
      HasDerivAt (fun t => conj (g t)) (conj g') x := by
    intro g g' x hg
    have := hg.star
    simpa [Complex.star_def] using this
  have hψd : ∀ x, 0 < x → HasDerivAt ψ (ψ₁ x) x := fun x hx => hconjD (hdom.2.2.1 x hx)
  have hψ₁d : ∀ x, 0 < x → HasDerivAt ψ₁ (((a * x : ℝ) : ℂ) * ψ₁ x + (z * ψ x - conj (Fr x))) x := by
    intro x hx
    have h := therm_sol_classical ha φ hφ hFc hFF hx
    refine (hconjD h).congr_deriv ?_
    simp only [hψ, hψ₁, map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  have hψc : ContinuousOn ψ (Ici 0) :=
    Complex.continuous_conj.comp_continuousOn hrep.1
  have hψ₁c : ContinuousOn ψ₁ (Ici 0) :=
    Complex.continuous_conj.comp_continuousOn hdom.1
  -- the exact cold Robin condition for `ψ` (for every `z`, through the propagator)
  have hHne : freeH 1 a (z - a) xc ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hser
  have hHb := cold_robin_gen (ν := 1) (a := a) (X := xc) (lam := z) (y := ψ) (y₁ := ψ₁)
    (E := fun _ => (0 : ℝ)) (ε := 0) (L := ‖z‖) (by norm_num) le_rfl ha.le hxc.le hxc1 le_rfl
    (fun x hx => hψd x hx.1)
    (fun x hx => by
      have h := hψ₁d x hx.1
      rw [hF0 x ⟨hx.1.le, hx.2⟩, map_zero, sub_zero] at h
      refine h.congr_deriv ?_
      push_cast; ring)
    (hψc.mono Icc_subset_Ici_self) (hψ₁c.mono Icc_subset_Ici_self) continuousOn_const
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (by simp [hψ₁, hdom.2.1])
    (fun x _ => freeH_hasDerivAt one_pos a _ x)
    (fun x _ => freeH_cold_form one_pos z x)
    (continuous_freeH one_pos a _).continuousOn (continuous_freeH1 one_pos a _).continuousOn
    (freeH1_zero _ _ _) hHne (by simp)
  simp only [mul_zero, zero_mul] at hHb
  have hrob : ψ₁ xc = freeH1 1 a (z - a) xc / freeH 1 a (z - a) xc * ψ xc :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hHb)
  refine ⟨hHne, hrob, ?_⟩
  -- the recessive Green identity for `ψ`
  have hsub : Ioi xc ⊆ Ioi 0 := Ioi_subset_Ioi hxc.le
  obtain ⟨hφ2, hφ12, -⟩ := domain_sq_facts ha φ hxc.le
  have hψ2 : IntegrableOn (fun x => ouW a x * ‖ψ x‖ ^ 2) (Ioi xc) := by
    refine hφ2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [hψ, Complex.norm_conj]
  have hψ12 : IntegrableOn (fun x => ouW a x * ‖ψ₁ x‖ ^ 2) (Ioi xc) := by
    refine hφ12.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [hψ₁, Complex.norm_conj]
  have hg := recessive_green (a := a) (φ := ψ) (φ₁ := ψ₁) (Y := Y) (Y₁ := Y₁)
    (f := fun x => conj (Fr x)) (w := z) (xc := xc) (X₀ := X₀)
    (fun x hx => hψd x (lt_of_lt_of_le hxc hx)) (fun x hx => hψ₁d x (lt_of_lt_of_le hxc hx))
    hY hY₁ ((Complex.continuous_conj.comp_continuousOn hFc).mono (Ici_subset_Ici.mpr hxc.le))
    (fun x hx => by rw [hFX x hx, map_zero]) hY2 hY12 hψ2 hψ12
  exact hg

end ThermalRank

end ThermoBlowup
