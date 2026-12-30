/-
Copyright (c) 2026. All rights reserved.

# Theorem `transv4:theorem`, part 2: the fuel block and the block estimate on `transv4:region`

On the drift transition strip (`Re z ≥ -(a/16)`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²`),
the low-annulus restriction `8 M ≤ a` does not hold, because `|z| ≤ K_z a²` (`K_z = C₀ + 1`).
This file adapts `RedBlockFuel` and `RedBlockP` to `|z| ≤ K_z a²`:

* `trans_fuel_block`: the exact energy comparison of `fuel_block` with `‖z‖ ≤ K_z a²` replacing
  `‖z‖ ≤ a²/8` (`576` becomes `64 (2 K_z + 4)²`, `54` becomes `6 (8 K_z + 5)²`).
* `TransBlockHyp`: the transition-strip profile, window and scale hypotheses (only `E ≤ ε_E` on
  `[0, x_c]`, no `8 M ≤ a` and no `e^{-4 M a}` cold suppression).
* `trans_block_core`: for continuous `f, h` supported in `J = [-Z, Z]`,
  `|⟨f, Š_z h⟩ - ⟨f, S₀ h⟩ - c_out(z)⟨v, h⟩⟨f, u⟩| ≤ transBlockErr · ‖f‖ ‖h‖`, where
  `transBlockErr` is polynomial in `(K_z, a, Z, |c₀|)` over `P` (using `trans_outer_package`,
  `fuel_cold_robin_trans`, `therm_point_L1_trans`, and `trans_fuel_block`).
-/
import ThermoBlowup.TransRed1
import ThermoBlowup.RedBlockP

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.TransRed

/-! ### Transition fuel block (`‖z‖ ≤ K_z a²`) -/

section TransFuel

lemma rho_J_bound_trans {q δ qb t cA : ℝ} {A : ℂ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hqb : |qb - q| ≤ δ * q) (ht : 0 ≤ t) (_hcA : 0 ≤ cA)
    (hA : ‖A‖ ≤ cA * t) (hAre : t / 32 ≤ A.re) :
    ‖((qb - q : ℝ) : ℂ) + A‖ ^ 2 ≤ (4 * δ ^ 2 + 64 * cA ^ 2 * t) * (qb + A.re) := by
  have h1 : ‖((qb - q : ℝ) : ℂ) + A‖ ≤ δ * q + cA * t := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hA)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hqb
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (δ * q + cA * t) ^ 2 ≤ 2 * δ ^ 2 * q ^ 2 + 2 * cA ^ 2 * t ^ 2 := by
    nlinarith [sq_nonneg (δ * q - cA * t)]
  have h4 : (1 - δ) * q ≤ qb := by have := (abs_le.mp hqb).1; nlinarith
  have hδq : δ * q ≤ q / 2 := by nlinarith
  have h5 : q / 2 + t / 32 ≤ qb + A.re := by nlinarith
  have hqq : q ^ 2 ≤ q := by nlinarith
  have h6 : 2 * δ ^ 2 * q ^ 2 + 2 * cA ^ 2 * t ^ 2 ≤
      (4 * δ ^ 2 + 64 * cA ^ 2 * t) * (q / 2 + t / 32) := by
    have k1 : 2 * δ ^ 2 * q ^ 2 ≤ 2 * δ ^ 2 * q := mul_le_mul_of_nonneg_left hqq (by positivity)
    have k2 : 0 ≤ δ ^ 2 * t := by positivity
    have k3 : 0 ≤ cA ^ 2 * t * q := by positivity
    nlinarith
  have h7 : (4 * δ ^ 2 + 64 * cA ^ 2 * t) * (q / 2 + t / 32) ≤
      (4 * δ ^ 2 + 64 * cA ^ 2 * t) * (qb + A.re) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  linarith

lemma rho_out_bound_trans {q qb Qinf u v w cA : ℝ} {A : ℂ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hqb0 : 0 ≤ qb) (hqbQ : qb ≤ Qinf) (hv : 0 < v) (huv : v / 4 ≤ u) (huw : u ≤ w)
    (_hcA : 0 ≤ cA) (hA : ‖A‖ ≤ cA * u) (hAre : u / 2 ≤ A.re) :
    ‖((qb - q : ℝ) : ℂ) + A‖ ^ 2 ≤ (3 * Qinf + 6 / v + 6 * cA ^ 2 * w) * (qb + A.re) := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : ‖((qb - q : ℝ) : ℂ) + A‖ ≤ qb + q + cA * u := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hA)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (qb + q + cA * u) ^ 2 ≤ 3 * qb ^ 2 + 3 * q ^ 2 + 3 * cA ^ 2 * u ^ 2 := by
    nlinarith [sq_nonneg (qb - q), sq_nonneg (qb - cA * u), sq_nonneg (q - cA * u)]
  set R := qb + A.re with hR
  have hR1 : qb + u / 2 ≤ R := by linarith
  have t1 : 3 * qb ^ 2 ≤ 3 * Qinf * R := by
    have : qb ^ 2 ≤ Qinf * qb := by nlinarith
    have : Qinf * qb ≤ Qinf * R := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have t2 : 3 * q ^ 2 ≤ 6 / v * R := by
    have k1 : 3 * q ^ 2 ≤ 3 / 4 := by nlinarith
    have k2 : 6 / v * (v / 8) = 3 / 4 := by field_simp; ring
    have k3 : v / 8 ≤ R := by linarith
    have k4 : 6 / v * (v / 8) ≤ 6 / v * R := mul_le_mul_of_nonneg_left k3 (by positivity)
    linarith
  have t3 : 3 * cA ^ 2 * u ^ 2 ≤ 6 * cA ^ 2 * w * R := by
    have k1 : 3 * cA ^ 2 * u ^ 2 = (6 * cA ^ 2 * u) * (u / 2) := by ring
    have k2 : (6 * cA ^ 2 * u) * (u / 2) ≤ (6 * cA ^ 2 * w) * (u / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huw (by positivity)) (by linarith)
    have hw0 : 0 ≤ w := by linarith
    have k3 : (6 * cA ^ 2 * w) * (u / 2) ≤ (6 * cA ^ 2 * w) * R :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  calc _ ≤ 3 * qb ^ 2 + 3 * q ^ 2 + 3 * cA ^ 2 * u ^ 2 := h2.trans h3
    _ ≤ 3 * Qinf * R + 6 / v * R + 6 * cA ^ 2 * w * R := by linarith
    _ = _ := by ring

/-- Piecewise source weight for the transition fuel block (`‖z‖ ≤ K_z a²`). -/
noncomputable def rhoFT (a P c₀ Z δ Kz Qinf : ℝ) (η : ℝ) : ℝ :=
  if η ≤ Z then 4 * δ ^ 2 + 64 * (2 * Kz + 4) ^ 2 * a ^ 2 / P ^ 2
  else 3 * Qinf + 6 * P ^ 2 / a ^ 2 + 6 * (8 * Kz + 5) ^ 2 * a ^ 2 * xof P c₀ η ^ 2 / P ^ 2

set_option maxHeartbeats 4000000 in
/-- **The fuel block on the transition strip** (`‖z‖ ≤ K_z a²`, `K_z ≥ 1`): identical energy
argument to `fuel_block`, tracking the `K_z` dependence explicitly. -/
theorem trans_fuel_block {a ν μ P c₀ K Z δ κ₀ Kz Qinf ch : ℝ} {z Hc : ℂ} {E : ℝ → ℝ}
    {u u₁ g h : ℝ → ℂ}
    (ha : 64 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hKz : 1 ≤ Kz) (hzre : -(a / 16) ≤ z.re) (hz : ‖z‖ ≤ Kz * a ^ 2)
    (hP : 1 ≤ P) (hK : 0 < K) (hZ : 21 ≤ Z) (hc₀ : |c₀| ≤ Z) (hZP : 4 * Z ≤ P)
    (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x) (hQinf : 0 ≤ Qinf)
    (hEb : ∀ x, E x ≤ ν * P ^ 2 * Qinf) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hq : ∀ η ∈ Icc (-Z) Z, |E (xof P c₀ η) / (ν * P ^ 2) - innerQ η| ≤ δ * innerQ η)
    (hch : 0 < ch) (hmass : ∀ η ∈ Icc 20 (Z + 1), ch ≤ E (xof P c₀ η) / (ν * P ^ 2))
    (hu : ∀ x, 0 < x → HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x, 0 < x → HasDerivAt u₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u₁ x +
      (z - μ + E x) * u x - g x)) x)
    (hu2 : IntegrableOn (fun x => ouW a x * ‖u x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖u₁ x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * u x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hrob : ‖u₁ (xof P c₀ (-Z)) - Hc * u (xof P c₀ (-Z))‖ ≤ κ₀ * ‖u (xof P c₀ (-Z))‖)
    (hκ₀ : 0 ≤ κ₀) (hHc : κ₀ + a * xof P c₀ (-Z) / (2 * ν) ≤ Hc.re)
    (hσc : Continuous (fσ a ν P c₀ K g))
    (hσs : ∀ t, t ∉ Icc (-Z) Z → fσ a ν P c₀ K g t = 0)
    (hσb : ∀ t ∈ Icc (-Z) Z, ‖fσ a ν P c₀ K g t‖ ≤ 2 * uVec t * ‖h t‖) (hhc : Continuous h) :
    ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ K u η - idealSol (fσ a ν P c₀ K g) (-Z) Z η‖ ≤
      ((Real.sqrt ch)⁻¹ + Real.sqrt (2 * Z + 1)) *
        (2 * ((‖Hc‖ / P + a / P + 2 * Real.exp (-(Z / 2)) + κ₀ / P) *
            (6 * (1 + Z) * Real.sqrt Crho * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2))) *
            ((Real.sqrt ch)⁻¹ + Real.sqrt (21 + Z)) +
          Real.sqrt ((4 * δ ^ 2 + 64 * (2 * Kz + 4) ^ 2 * a ^ 2 / P ^ 2) * (2 * Z) *
              (6 * (1 + Z) * Real.sqrt Crho * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) ^ 2 +
            (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z) *
                Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) ^ 2 *
              ((3 * Qinf + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
                324 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) *
                  Real.exp (-(Z / 3))))) := by
  have ha0 : 0 < a := by linarith
  have hν : 0 < ν := by linarith
  have hP0 : 0 < P := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  set H := Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) with hHd
  set σ := fσ a ν P c₀ K g with hσd
  set W := fW a ν P c₀ K u with hWd
  set W₁ := fW₁ a ν P c₀ K u u₁ with hW₁d
  set Q := fQ a ν μ P c₀ z E with hQd
  set xc := xof P c₀ (-Z) with hxcd
  have hxlow : ∀ η, -Z ≤ η → 1 / 2 ≤ xof P c₀ η := by
    intro η hη; unfold xof
    have : -(P / 2) ≤ η - c₀ := by linarith [neg_abs_le c₀, le_abs_self c₀]
    have h2 : -(1 / 2 : ℝ) ≤ (η - c₀) / P := by rw [le_div_iff₀ hP0]; linarith
    linarith
  have hxJ : ∀ η, η ≤ Z → xof P c₀ η ≤ 3 / 2 := by
    intro η hη; unfold xof
    have h2 : (η - c₀) / P ≤ 1 / 2 := by
      rw [div_le_iff₀ hP0]; linarith [neg_abs_le c₀, le_abs_self c₀]
    linarith
  have hxhot : ∀ η, Z ≤ η → 1 ≤ xof P c₀ η := by
    intro η hη; unfold xof
    have : 0 ≤ (η - c₀) / P := div_nonneg (by linarith [le_abs_self c₀]) hP0.le
    linarith
  have hxc1 : xc ≤ 1 := by
    rw [hxcd]; unfold xof
    have : (-Z - c₀) / P ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [neg_abs_le c₀]) hP0.le
    linarith
  have hxc0 : 1 / 2 ≤ xc := hxlow (-Z) le_rfl
  have hode : ∀ η ∈ Ici (-Z), HasDerivAt W (W₁ η) η ∧
      HasDerivAt W₁ (Q η * W η - σ η) η := fun η hη =>
    fuel_eta_ode (K := K) (E := E) (g := g) hν hP0 (hu _ (by linarith [hxlow η hη]))
      (hu₁ _ (by linarith [hxlow η hη]))
  have hQcont : Continuous Q := by rw [hQd]; unfold fQ natQ xof; fun_prop
  -- `‖Q‖ ≤ Qinf + (2 K_z + 1) a² + a² x²`
  have hQn : ∀ η, ‖Q η‖ ≤ Qinf + (2 * Kz + 1) * a ^ 2 + a ^ 2 * xof P c₀ η ^ 2 := by
    intro η
    have e : Q η = ((E (xof P c₀ η) / (ν * P ^ 2) : ℝ) : ℂ) +
        ((z - μ - a / 2) / ν + ((a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) : ℝ) : ℂ)) /
          ((P ^ 2 : ℝ) : ℂ) := by
      rw [hQd]; unfold fQ natQ; push_cast; ring
    rw [e]
    have hB0 : 0 ≤ a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) := by positivity
    have h1 := norm_Aprime_le (z := z) hν hμ0 ha0.le hP0 hB0
    have hq0 : E (xof P c₀ η) / (ν * P ^ 2) ≤ Qinf := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [hEb (xof P c₀ η)]
    have hqn : ‖((E (xof P c₀ η) / (ν * P ^ 2) : ℝ) : ℂ)‖ ≤ Qinf := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := hE0 (xof P c₀ η); positivity)]
      exact hq0
    have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
    have h2 : ((‖z‖ + μ + a / 2) / ν + a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2)) / P ^ 2 ≤
        (2 * Kz + 1) * a ^ 2 + a ^ 2 * xof P c₀ η ^ 2 := by
      have k1 : (‖z‖ + μ + a / 2) / ν ≤ (2 * Kz + 1) * a ^ 2 := by
        rw [div_le_iff₀ hν]
        have := mul_le_mul_of_nonneg_left hν1 (show (0 : ℝ) ≤ (2 * Kz + 1) * a ^ 2 by positivity)
        nlinarith
      have k2 : a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) ≤ a ^ 2 * xof P c₀ η ^ 2 :=
        div_le_self (by positivity) (by nlinarith)
      have k3 : 0 ≤ (‖z‖ + μ + a / 2) / ν + a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) := by positivity
      calc _ ≤ ((‖z‖ + μ + a / 2) / ν + a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2)) / 1 :=
            div_le_div_of_nonneg_left k3 one_pos hP2
        _ ≤ (2 * Kz + 1) * a ^ 2 + a ^ 2 * xof P c₀ η ^ 2 := by rw [div_one]; linarith
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ Qinf + ((2 * Kz + 1) * a ^ 2 + a ^ 2 * xof P c₀ η ^ 2) := add_le_add hqn (h1.trans h2)
      _ = _ := by ring
  have hQre : ∀ η, -Z ≤ η → E (xof P c₀ η) / (ν * P ^ 2) +
      (a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) - (9 * a / 8 + 2)) / P ^ 2 ≤ (Q η).re := by
    intro η _
    rw [hQd, fQ_re]
    have h1 : -(9 * a / 8 + 2) ≤ (z.re - μ - a / 2) / ν := by rw [le_div_iff₀ hν]; nlinarith
    have := div_le_div_of_nonneg_right (show a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) - (9 * a / 8 + 2) ≤
      (z.re - μ - a / 2) / ν + a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) by linarith) (sq_nonneg P)
    linarith
  have hBlow : ∀ η, -Z ≤ η → a ^ 2 / 16 ≤ a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) := by
    intro η hη
    have hx := hxlow η hη
    rw [le_div_iff₀ (by positivity)]
    have k1 : 1 / 4 ≤ xof P c₀ η ^ 2 := by nlinarith
    have k2 : ν ^ 2 ≤ 1 := by nlinarith
    have k3 : a ^ 2 / 16 * (4 * ν ^ 2) ≤ a ^ 2 / 16 * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have k4 : a ^ 2 * (1 / 4) ≤ a ^ 2 * xof P c₀ η ^ 2 := mul_le_mul_of_nonneg_left k1 (sq_nonneg a)
    linarith
  have hQpos : ∀ η ∈ Ioi (-Z), 0 < (Q η).re := by
    intro η hη
    have h1 := hQre η (le_of_lt hη); have h2 := hBlow η (le_of_lt hη)
    have h3 : 0 ≤ E (xof P c₀ η) / (ν * P ^ 2) := by have := hE0 (xof P c₀ η); positivity
    have h4 : 0 < (a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) - (9 * a / 8 + 2)) / P ^ 2 :=
      div_pos (by nlinarith) (by positivity)
    linarith
  have hQmass : ∀ η ∈ Icc 20 (Z + 1), ch ≤ (Q η).re := by
    intro η hη
    have hηZ : -Z ≤ η := by linarith [hη.1]
    have h1 := hQre η hηZ; have h2 := hBlow η hηZ
    have h4 : 0 ≤ (a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) - (9 * a / 8 + 2)) / P ^ 2 :=
      div_nonneg (by nlinarith) (by positivity)
    linarith [hmass η hη]
  -- the source weight `rhoFT`
  set ρJ := 4 * δ ^ 2 + 64 * (2 * Kz + 4) ^ 2 * a ^ 2 / P ^ 2 with hρJ
  have hρ : ∀ η ∈ Ioi (-Z), ‖Q η - innerQ η‖ ^ 2 ≤ rhoFT a P c₀ Z δ Kz Qinf η * (Q η).re := by
    intro η hη
    have hηZ : -Z ≤ η := le_of_lt hη
    set x := xof P c₀ η with hx
    set qb := E x / (ν * P ^ 2) with hqb
    set B := a ^ 2 * x ^ 2 / (4 * ν ^ 2) with hB
    have hqb0 : 0 ≤ qb := by have := hE0 x; positivity
    have hqbQ : qb ≤ Qinf := by rw [div_le_iff₀ (by positivity)]; nlinarith [hEb x]
    have hq0 := innerQ_pos' η; have hq1 := innerQ_le_half η
    have hsplit := fQ_sub_eq (a := a) (ν := ν) (μ := μ) (P := P) (c₀ := c₀) (z := z) (E := E) η
    rw [← hQd] at hsplit
    have hB0 : 0 ≤ B := by positivity
    have hA := norm_Aprime_le (z := z) hν hμ0 ha0.le hP0 hB0
    have hBl := hBlow η hηZ
    have hn0 : (‖z‖ + μ + a / 2) / ν ≤ (2 * Kz + 1) * a ^ 2 := by
      rw [div_le_iff₀ hν]
      have := mul_le_mul_of_nonneg_left hν1 (show (0 : ℝ) ≤ (2 * Kz + 1) * a ^ 2 by positivity)
      nlinarith
    rw [hsplit]
    have hRe_eq : (Q η).re = qb + (((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)).re := by
      have := congrArg Complex.re hsplit
      rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at this
      linarith
    have hAre : (B - (9 * a / 8 + 2)) / P ^ 2 ≤
        (((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)).re := by
      have := hQre η hηZ; rw [hRe_eq] at this; linarith
    rw [hRe_eq]
    unfold rhoFT
    split_ifs with hJ
    · have hxJ' := hxJ η hJ; have hx0 := hxlow η hηZ
      have hB2 : B ≤ 9 * a ^ 2 / 4 := by
        rw [hB, div_le_iff₀ (by positivity)]
        have k1 : x ^ 2 ≤ 9 / 4 := by nlinarith
        have k2 : 1 / 4 ≤ ν ^ 2 := by nlinarith
        have k3 : a ^ 2 * x ^ 2 ≤ a ^ 2 * (9 / 4) := mul_le_mul_of_nonneg_left k1 (sq_nonneg a)
        have k4 : 9 * a ^ 2 / 4 * (1 / 4 * 4) ≤ 9 * a ^ 2 / 4 * (4 * ν ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      set t := a ^ 2 / P ^ 2 with ht
      have ht0 : 0 ≤ t := by positivity
      have hAn : ‖((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)‖ ≤ (2 * Kz + 4) * t := by
        refine hA.trans ?_
        rw [ht, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg a]
      have hAre' : t / 32 ≤ (((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)).re := by
        refine le_trans ?_ hAre
        rw [ht, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : a ^ 2 ≤ (B - (9 * a / 8 + 2)) * 32 := by nlinarith
        nlinarith [sq_nonneg P]
      have key := rho_J_bound_trans hq0 hq1 hδ0 hδ (hq η ⟨hηZ, hJ⟩) ht0 (by linarith) hAn hAre'
      have e : 64 * (2 * Kz + 4) ^ 2 * t = 64 * (2 * Kz + 4) ^ 2 * a ^ 2 / P ^ 2 := by
        rw [ht]; ring
      rw [← e]; exact key
    · push Not at hJ
      have hx1 := hxhot η (le_of_lt hJ)
      have hBa : a ^ 2 / 4 ≤ B := by
        rw [hB, le_div_iff₀ (by positivity)]
        have k1 : 1 ≤ x ^ 2 := by nlinarith
        have k2 : ν ^ 2 ≤ 1 := by nlinarith
        have k3 : a ^ 2 / 4 * (4 * ν ^ 2) ≤ a ^ 2 / 4 * 4 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have k4 : a ^ 2 * 1 ≤ a ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left k1 (sq_nonneg a)
        linarith
      have hBw : B ≤ a ^ 2 * x ^ 2 := by
        rw [hB, div_le_iff₀ (by positivity)]
        have k2 : 1 ≤ 4 * ν ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left k2 (show 0 ≤ a ^ 2 * x ^ 2 by positivity)
        linarith
      set uu := B / P ^ 2 with huu
      have hAn : ‖((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)‖ ≤ (8 * Kz + 5) * uu := by
        refine hA.trans ?_
        rw [huu, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : (2 * Kz + 1) * a ^ 2 ≤ (8 * Kz + 4) * B := by nlinarith
        linarith
      have hAre' : uu / 2 ≤ (((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)).re := by
        refine le_trans ?_ hAre
        rw [huu, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hB4 : 0 ≤ B - (9 * a / 4 + 4) := by nlinarith
        have : 0 ≤ (B - (9 * a / 4 + 4)) * P ^ 2 := mul_nonneg hB4 (sq_nonneg P)
        nlinarith
      have hv : 0 < a ^ 2 / P ^ 2 := by positivity
      have huv : a ^ 2 / P ^ 2 / 4 ≤ uu := by
        rw [huu, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg P]
      have huw : uu ≤ a ^ 2 * x ^ 2 / P ^ 2 := div_le_div_of_nonneg_right hBw (by positivity)
      have key := rho_out_bound_trans hq0 hq1 hqb0 hqbQ hv huv huw (by linarith) hAn hAre'
      have e1 : 6 / (a ^ 2 / P ^ 2) = 6 * P ^ 2 / a ^ 2 := by field_simp
      have e2 : 6 * (8 * Kz + 5) ^ 2 * (a ^ 2 * x ^ 2 / P ^ 2) =
          6 * (8 * Kz + 5) ^ 2 * a ^ 2 * xof P c₀ η ^ 2 / P ^ 2 := by rw [hx]; ring
      rw [e1, e2] at key; exact key
  -- `L²` integrability of `W` and `W₀`
  have hxc0' : 0 < xc := by linarith
  have huc : ContinuousOn u (Ioi xc) := fun x hx =>
    (hu x (lt_trans hxc0' hx)).continuousAt.continuousWithinAt
  have hu₁c : ContinuousOn u₁ (Ioi xc) := fun x hx =>
    (hu₁ x (lt_trans hxc0' hx)).continuousAt.continuousWithinAt
  obtain ⟨hW2, hW12, hxW2⟩ := fuel_eta_L2 (K := K) ha0.le hν hν2 hP0 huc hu₁c hu2 hu12 hxu2
  have hWc : ContinuousOn W (Ioi (-Z)) := fun η hη =>
    (hode η (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hη)))).1.continuousAt.continuousWithinAt
  have hQW : IntegrableOn (fun η => ‖Q η‖ * ‖W η‖ ^ 2) (Ioi (-Z)) := by
    refine Integrable.mono' (hxW2.const_mul (Qinf + (2 * Kz + 1) * a ^ 2 + a ^ 2)) ?_ ?_
    · exact ((continuous_norm.comp hQcont).continuousOn.mul
        ((continuous_norm.comp_continuousOn hWc).pow 2)).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun η _ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 := hQn η
      have h2 : Qinf + (2 * Kz + 1) * a ^ 2 + a ^ 2 * xof P c₀ η ^ 2 ≤
          (Qinf + (2 * Kz + 1) * a ^ 2 + a ^ 2) * (1 + xof P c₀ η ^ 2) := by
        have : 0 ≤ (Qinf + (2 * Kz + 1) * a ^ 2) * xof P c₀ η ^ 2 := by positivity
        nlinarith [sq_nonneg (xof P c₀ η)]
      linarith [mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg ‖W η‖)]
  have hθ2s : ∀ η, Z ≤ η → innerTheta η ^ 2 ≤ Cplus ^ 2 * Real.exp (-(√2 * η)) := by
    intro η hη
    have h1 := innerTheta_le_exp (le_trans hZ0 hη)
    have h2 : innerTheta η ^ 2 ≤ (Cplus * Real.exp (-(η / √2))) ^ 2 :=
      pow_le_pow_left₀ (innerTheta_pos η).le h1 2
    have h3 : Real.exp (-(η / √2)) ^ 2 = Real.exp (-(√2 * η)) := by
      rw [← Real.exp_nat_mul]; congr 1
      have hs : (0 : ℝ) < √2 := by positivity
      field_simp
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      push_cast; nlinarith
    rwa [mul_pow, h3] at h2
  have he1 : ∀ η, 0 ≤ η → Real.exp (-(√2 * η)) ≤ Real.exp (-η) := fun η hη => by
    apply Real.exp_le_exp.mpr
    have : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    nlinarith
  have he2 : ∀ η, 0 ≤ η → Real.exp (η / 3) * Real.exp (-(√2 * η)) ≤ Real.exp (-η) := fun η hη => by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : 4 / 3 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith
  have hθ2 : ∀ η, Z ≤ η → (1 : ℝ) * innerTheta η ^ 2 ≤ Cplus ^ 2 * Real.exp (-η) := fun η hη => by
    rw [one_mul]
    exact (hθ2s η hη).trans (mul_le_mul_of_nonneg_left (he1 η (le_trans hZ0 hη)) (sq_nonneg _))
  obtain ⟨hW02, hW012, -⟩ := idealSol_tail (ω := fun _ => (1 : ℝ)) (K₀ := Cplus ^ 2) hZ0 hσc hσs
    continuous_const (fun _ => zero_le_one) hθ2
  simp only [one_mul] at hW02 hW012
  have hxpoly : ∀ η, Z ≤ η → xof P c₀ η ^ 2 ≤ 18 * (1 + |c₀|) ^ 2 * Real.exp (η / 3) := by
    intro η hη
    have hη0 : 0 ≤ η := le_trans hZ0 hη
    have h1 := xof_le_lin (c₀ := c₀) hP hη0
    have h2 : xof P c₀ η ^ 2 ≤ ((1 + |c₀|) * (1 + η)) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hxhot η hη]) h1 2
    have h3 := one_add_sq_le_exp hη0
    rw [mul_pow] at h2
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (1 + |c₀|))]
  obtain ⟨hQW0, -, -⟩ := idealSol_tail (ω := fun η => ‖Q η‖)
    (K₀ := Cplus ^ 2 * (Qinf + (2 * Kz + 1) * a ^ 2 + 18 * a ^ 2 * (1 + |c₀|) ^ 2)) hZ0 hσc hσs
    (continuous_norm.comp hQcont) (fun _ => norm_nonneg _) (by
      intro η hη
      have hη0 : 0 ≤ η := le_trans hZ0 hη
      have h4 : ‖Q η‖ ≤ (Qinf + (2 * Kz + 1) * a ^ 2) +
          18 * a ^ 2 * (1 + |c₀|) ^ 2 * Real.exp (η / 3) := by
        linarith [hQn η, mul_le_mul_of_nonneg_left (hxpoly η hη) (sq_nonneg a)]
      have h5 := mul_le_mul h4 (hθ2s η hη) (sq_nonneg _) (by positivity)
      have k1 := mul_le_mul_of_nonneg_left (he1 η hη0)
        (show 0 ≤ (Qinf + (2 * Kz + 1) * a ^ 2) * Cplus ^ 2 by positivity)
      have k2 := mul_le_mul_of_nonneg_left (he2 η hη0)
        (show 0 ≤ 18 * a ^ 2 * (1 + |c₀|) ^ 2 * Cplus ^ 2 by positivity)
      calc ‖Q η‖ * innerTheta η ^ 2 ≤ _ := h5
        _ = (Qinf + (2 * Kz + 1) * a ^ 2) * Cplus ^ 2 * Real.exp (-(√2 * η)) +
              18 * a ^ 2 * (1 + |c₀|) ^ 2 * Cplus ^ 2 * (Real.exp (η / 3) * Real.exp (-(√2 * η))) := by
            ring
        _ ≤ (Qinf + (2 * Kz + 1) * a ^ 2) * Cplus ^ 2 * Real.exp (-η) +
              18 * a ^ 2 * (1 + |c₀|) ^ 2 * Cplus ^ 2 * Real.exp (-η) := add_le_add k1 k2
        _ = _ := by ring)
  -- bounds of `W₀` and source energy `∫ ρ |W₀|²`
  obtain ⟨hWJ, hWhot⟩ := idealSol_bounds (h := h) hZ0 hσc hσs hhc hσb
  set Wsup := 6 * (1 + Z) * Real.sqrt Crho * H with hWsup
  set Bh := 2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z) * H with hBh
  set ρo : ℝ → ℝ := fun η =>
    3 * Qinf + 6 * P ^ 2 / a ^ 2 + 6 * (8 * Kz + 5) ^ 2 * a ^ 2 * xof P c₀ η ^ 2 / P ^ 2 with hρo
  have hρoc : Continuous ρo := by rw [hρo]; unfold xof; fun_prop
  have hW₀c : Continuous (idealSol σ (-Z) Z) := continuous_idealSol hσc
  set gtail : ℝ → ℝ := fun η => Bh ^ 2 * ((3 * Qinf + 6 * P ^ 2 / a ^ 2) * Real.exp (-(2 / 3) * η) +
    108 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(1 / 3) * η)) with hgtail
  have hgtail_int : IntegrableOn gtail (Ioi Z) := by
    rw [hgtail]
    exact (((integrableOn_exp_mul_Ioi (by norm_num : -(2 / 3 : ℝ) < 0) Z).const_mul _).add
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 3 : ℝ) < 0) Z).const_mul _)).const_mul _
  have hgtail_val : ∫ η in Ioi Z, gtail η = Bh ^ 2 *
      ((3 * Qinf + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
        324 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3))) := by
    rw [hgtail, integral_const_mul, integral_add
      ((integrableOn_exp_mul_Ioi (by norm_num : -(2 / 3 : ℝ) < 0) Z).const_mul _)
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 3 : ℝ) < 0) Z).const_mul _),
      integral_const_mul, integral_const_mul, integral_exp_mul_Ioi (by norm_num),
      integral_exp_mul_Ioi (by norm_num)]
    congr 1
    have e1 : -Real.exp (-(2 / 3) * Z) / -(2 / 3) = 3 / 2 * Real.exp (-(2 * Z / 3)) := by
      rw [show -(2 / 3) * Z = -(2 * Z / 3) by ring]; field_simp
    have e2 : -Real.exp (-(1 / 3) * Z) / -(1 / 3) = 3 * Real.exp (-(Z / 3)) := by
      rw [show -(1 / 3) * Z = -(Z / 3) by ring]; field_simp
    rw [e1, e2]; ring
  have htailpt : ∀ η ∈ Ioi Z, ρo η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤ gtail η := by
    intro η hη
    have hη' : Z ≤ η := le_of_lt hη
    have hW2b : ‖idealSol σ (-Z) Z η‖ ^ 2 ≤ Bh ^ 2 * Real.exp (-(2 / 3) * η) := by
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (show ‖idealSol σ (-Z) Z η‖ ≤
        Bh * Real.exp (-(η / 3)) by rw [hBh]; linarith [hWhot η hη']) 2
      rw [mul_pow, ← Real.exp_nat_mul] at h3
      have e : ((2 : ℕ) : ℝ) * -(η / 3) = -(2 / 3) * η := by push_cast; ring
      rwa [e] at h3
    have hρ0 : 0 ≤ ρo η := by rw [hρo]; positivity
    have hx2 := hxpoly η hη'
    have hρb : ρo η * Real.exp (-(2 / 3) * η) ≤ (3 * Qinf + 6 * P ^ 2 / a ^ 2) * Real.exp (-(2 / 3) * η) +
        108 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(1 / 3) * η) := by
      rw [hρo]
      have k1 : 6 * (8 * Kz + 5) ^ 2 * a ^ 2 * xof P c₀ η ^ 2 / P ^ 2 ≤
          6 * (8 * Kz + 5) ^ 2 * a ^ 2 * (18 * (1 + |c₀|) ^ 2 * Real.exp (η / 3)) / P ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 (by positivity)) (by positivity)
      have k2 : Real.exp (η / 3) * Real.exp (-(2 / 3) * η) = Real.exp (-(1 / 3) * η) := by
        rw [← Real.exp_add]; ring_nf
      have k3 := mul_le_mul_of_nonneg_right k1 (Real.exp_pos (-(2 / 3) * η)).le
      calc (3 * Qinf + 6 * P ^ 2 / a ^ 2 +
              6 * (8 * Kz + 5) ^ 2 * a ^ 2 * xof P c₀ η ^ 2 / P ^ 2) * Real.exp (-(2 / 3) * η)
          = (3 * Qinf + 6 * P ^ 2 / a ^ 2) * Real.exp (-(2 / 3) * η) +
              6 * (8 * Kz + 5) ^ 2 * a ^ 2 * xof P c₀ η ^ 2 / P ^ 2 * Real.exp (-(2 / 3) * η) := by
            ring
        _ ≤ (3 * Qinf + 6 * P ^ 2 / a ^ 2) * Real.exp (-(2 / 3) * η) +
              6 * (8 * Kz + 5) ^ 2 * a ^ 2 * (18 * (1 + |c₀|) ^ 2 * Real.exp (η / 3)) / P ^ 2 *
                Real.exp (-(2 / 3) * η) := by linarith
        _ = (3 * Qinf + 6 * P ^ 2 / a ^ 2) * Real.exp (-(2 / 3) * η) +
              108 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) *
                (Real.exp (η / 3) * Real.exp (-(2 / 3) * η)) := by ring
        _ = _ := by rw [k2]
    calc ρo η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤ ρo η * (Bh ^ 2 * Real.exp (-(2 / 3) * η)) :=
          mul_le_mul_of_nonneg_left hW2b hρ0
      _ = Bh ^ 2 * (ρo η * Real.exp (-(2 / 3) * η)) := by ring
      _ ≤ gtail η := by rw [hgtail]; exact mul_le_mul_of_nonneg_left hρb (sq_nonneg _)
  have hsplit : Ioi (-Z) = Ioc (-Z) Z ∪ Ioi Z := by
    ext η; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro h0; by_cases hz : η ≤ Z
      · exact Or.inl ⟨h0, hz⟩
      · exact Or.inr (not_le.mp hz)
    · rintro (h0 | h0)
      · exact h0.1
      · linarith
  have hdisj : Disjoint (Ioc (-Z) Z) (Ioi Z) := Set.disjoint_left.mpr fun η h1 h2 => by
    simp only [mem_Ioc, mem_Ioi] at h1 h2; linarith [h1.2]
  have hIoc : IntegrableOn (fun η => rhoFT a P c₀ Z δ Kz Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2)
      (Ioc (-Z) Z) := by
    have h0 : IntegrableOn (fun η => ρJ * ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioc (-Z) Z) :=
      ((continuous_const.mul ((continuous_norm.comp hW₀c).pow 2)).continuousOn.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    refine h0.congr_fun (fun η hη => ?_) measurableSet_Ioc
    simp only [rhoFT, hη.2, ↓reduceIte, hρJ]
  have hIoi : IntegrableOn (fun η => rhoFT a P c₀ Z δ Kz Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2)
      (Ioi Z) := by
    have h0 : IntegrableOn (fun η => ρo η * ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioi Z) := by
      refine Integrable.mono' hgtail_int ((hρoc.mul ((continuous_norm.comp hW₀c).pow 2)).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun η hη => ?_)
      have hρ0 : 0 ≤ ρo η := by rw [hρo]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ0 (sq_nonneg _))]
      exact htailpt η hη
    refine h0.congr_fun (fun η hη => ?_) measurableSet_Ioi
    have hnot : ¬ η ≤ Z := not_le.mpr hη
    simp only [rhoFT, hnot, ↓reduceIte, hρo]
  have hρW0 : IntegrableOn (fun η => rhoFT a P c₀ Z δ Kz Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2)
      (Ioi (-Z)) := by rw [hsplit]; exact hIoc.union hIoi
  have hρint : ∫ η in Ioi (-Z), rhoFT a P c₀ Z δ Kz Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤
      ρJ * (2 * Z) * Wsup ^ 2 + Bh ^ 2 *
        ((3 * Qinf + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
          324 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3))) := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hIoc hIoi]
    have hρJ0 : 0 ≤ ρJ := by rw [hρJ]; positivity
    have h1 : ∫ η in Ioc (-Z) Z, rhoFT a P c₀ Z δ Kz Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤
        ρJ * (2 * Z) * Wsup ^ 2 := by
      calc ∫ η in Ioc (-Z) Z, rhoFT a P c₀ Z δ Kz Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2
          ≤ ∫ η in Ioc (-Z) Z, ρJ * Wsup ^ 2 := by
            refine setIntegral_mono_on hIoc (integrableOn_const (by simp)) measurableSet_Ioc
              fun η hη => ?_
            simp only [rhoFT, hη.2, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hWJ η ⟨le_of_lt hη.1, hη.2⟩) 2) hρJ0
        _ = ρJ * (2 * Z) * Wsup ^ 2 := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring
    have h2 : ∫ η in Ioi Z, rhoFT a P c₀ Z δ Kz Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤
        ∫ η in Ioi Z, gtail η :=
      setIntegral_mono_on hIoi hgtail_int measurableSet_Ioi fun η hη => by
        have hnot : ¬ η ≤ Z := not_le.mpr hη
        simp only [rhoFT, hnot, ↓reduceIte]; exact htailpt η hη
    rw [hgtail_val] at h2
    linarith
  -- Robin boundary condition at `-Z`
  have hnat0 := natW_pos a ν xc
  set θ : ℂ := (Hc - ((a * xc / (2 * ν) : ℝ) : ℂ)) / ((P : ℝ) : ℂ) with hθd
  set κ : ℂ := ((K / P * natW a ν xc : ℝ) : ℂ) * (u₁ xc - Hc * u xc) with hκd
  have hrobW : W₁ (-Z) = θ * W (-Z) + κ := by
    rw [hW₁d, hWd, hθd, hκd]; unfold fW₁ fW; rw [← hxcd]
    have hPC : ((P : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
    push_cast; field_simp; ring
  have hκb : ‖κ‖ ≤ κ₀ / P * ‖W (-Z)‖ := by
    rw [hκd, hWd]; unfold fW
    rw [← hxcd, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    calc K / P * natW a ν xc * ‖u₁ xc - Hc * u xc‖ ≤ K / P * natW a ν xc * (κ₀ * ‖u xc‖) :=
          mul_le_mul_of_nonneg_left hrob (by positivity)
      _ = κ₀ / P * (K * natW a ν xc * ‖u xc‖) := by ring
  have hθre : κ₀ / P ≤ θ.re := by
    rw [hθd, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    exact div_le_div_of_nonneg_right (by linarith) hP0.le
  have hcmp := energy_compare_sup (Q := Q) (σ := σ) (W := W) (W₁ := W₁)
    (ρ := rhoFT a P c₀ Z δ Kz Qinf) (h := 20) (ℓ := 1) (c := ch) (ε := κ₀ / P) (θ := θ) (κ := κ)
    hZ0 (by linarith) (by linarith) one_pos hch (by positivity)
    (fun η hη => (hode η hη).1) (fun η hη => (hode η hη).2) hσc hσs
    hQcont.continuousOn hW2 hW12 hQW hW02 hW012 hQW0 hQpos hQmass hρ hρW0 hrobW hκb hθre
  intro η hη
  refine (hcmp η hη).trans ?_
  have hθn : ‖θ‖ ≤ ‖Hc‖ / P + a / P := by
    rw [hθd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, ← add_div]
    apply div_le_div_of_nonneg_right _ hP0.le
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hu'0, hu'1, -⟩ := uMinus_cold (Z := Z) (by linarith)
  have hθ0 : |uMinus' (-Z) / uMinus (-Z)| ≤ 2 * Real.exp (-(Z / 2)) := by
    have hum := (uMinus_bounds (-Z)).1
    rw [abs_of_nonneg (div_nonneg hu'0 (by linarith)), div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (-(Z / 2))]
  have hW0m : ‖idealSol σ (-Z) Z (-Z)‖ ≤ Wsup := hWJ (-Z) ⟨le_rfl, by linarith⟩
  have hsq1 : Real.sqrt (1 * ch) = Real.sqrt ch := by rw [one_mul]
  have he21 : (20 : ℝ) + 1 - -Z = 21 + Z := by ring
  rw [hsq1, he21]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul (by linarith) hW0m (norm_nonneg _) (by positivity)
  · exact Real.sqrt_le_sqrt hρint

end TransFuel

/-! ### Hypotheses and error constants for the transition block -/

/-- **Hypotheses of the transition block estimate**: profile, window and scale conditions on
`transv4:region` (`Re z ≥ -(a/16)`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²`, `K_z = C₀ + 1`).
Notice that unlike `BlockHyp`, there is no `8 M ≤ a` restriction and `hcold` only asks `E ≤ ε_E`
on `[0, x_c]`. -/
structure TransBlockHyp (a ν μ P c₀ Z δ C₀ Qinf ch εE : ℝ) (z : ℂ) (E F : ℝ → ℝ) : Prop where
  ha : 9216 ≤ a
  hC₀ : 0 ≤ C₀
  hν1 : 1 / 2 ≤ ν
  hν2 : ν < 1
  hμ0 : 0 ≤ μ
  hμ1 : μ ≤ 1
  hzre : -(a / 16) ≤ z.re
  hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖
  hC : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2
  hP : 1 ≤ P
  hZ : 21 ≤ Z
  hc₀ : |c₀| + 1 ≤ Z
  hZP : 8 * Z ≤ P
  hLP : 8 * (4 * (C₀ + 1) + 2) * a * Z ≤ P
  hτP : 18 * a * Z ≤ P
  hδ0 : 0 ≤ δ
  hδ : δ ≤ 1 / 4
  hEc : Continuous E
  hE0 : ∀ x, 0 ≤ E x
  hQinf : 0 ≤ Qinf
  hEb : ∀ x, E x ≤ ν * P ^ 2 * Qinf
  hFc : Continuous F
  hF0 : ∀ x, 0 ≤ F x
  hq : ∀ η ∈ Icc (-Z) Z, |E (xof P c₀ η) / (ν * P ^ 2) - innerQ η| ≤ δ * innerQ η
  hw : ∀ η ∈ Icc (-Z) Z, |Real.sqrt (ν⁻¹ * F (xof P c₀ η)) / P - uVec η| ≤ δ * uVec η
  hch : 0 < ch
  hmass : ∀ η ∈ Icc 20 (Z + 1), ch ≤ E (xof P c₀ η) / (ν * P ^ 2)
  hεE : 0 ≤ εE
  hεEa : 2 * Real.exp a * εE ≤ 1
  hcold : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), E x ≤ εE

namespace TransBlockHyp

variable {a ν μ P c₀ Z δ C₀ Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}
  (B : TransBlockHyp a ν μ P c₀ Z δ C₀ Qinf ch εE z E F)
include B

lemma hP0 : 0 < P := lt_of_lt_of_le one_pos B.hP
lemma hν0 : 0 < ν := by linarith [B.hν1]
lemma ha0 : 0 < a := by linarith [B.ha]
lemma hZ0 : 0 ≤ Z := by linarith [B.hZ]
lemma hKz1 : 1 ≤ C₀ + 1 := by linarith [B.hC₀]

lemma xc_ge34 : 3 / 4 ≤ xof P c₀ (-Z) := by
  unfold xof
  have : -(1 / 4 : ℝ) ≤ (-Z - c₀) / P := by
    rw [le_div_iff₀ B.hP0]; linarith [B.hZP, B.hc₀, le_abs_self c₀]
  linarith

lemma xc_ge : 1 / 2 ≤ xof P c₀ (-Z) := by linarith [B.xc_ge34]
lemma xc_pos : 0 < xof P c₀ (-Z) := by linarith [B.xc_ge34]

lemma xc_le : xof P c₀ (-Z) ≤ 1 := by
  unfold xof
  have : (-Z - c₀) / P ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [B.hc₀, neg_abs_le c₀]) B.hP0.le
  linarith

lemma xZ_ge : 1 ≤ xof P c₀ Z := by
  unfold xof
  have : 0 ≤ (Z - c₀) / P := div_nonneg (by linarith [B.hc₀, le_abs_self c₀]) B.hP0.le
  linarith

lemma xZ_le : xof P c₀ Z ≤ 3 / 2 := by
  unfold xof
  have : (Z - c₀) / P ≤ 1 / 2 := by
    rw [div_le_iff₀ B.hP0]; linarith [B.hZP, B.hc₀, neg_abs_le c₀, B.hZ]
  linarith

lemma one_sub_xc : 1 - xof P c₀ (-Z) ≤ (Z + |c₀|) / P := by
  unfold xof
  have : 1 - (1 + (-Z - c₀) / P) = (Z + c₀) / P := by field_simp; ring
  rw [this]
  exact div_le_div_of_nonneg_right (by linarith [le_abs_self c₀]) B.hP0.le

lemma xof_mono {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) : xof P c₀ η₁ ≤ xof P c₀ η₂ := by
  unfold xof
  linarith [div_le_div_of_nonneg_right (sub_le_sub_right h c₀) B.hP0.le]

lemma xof_sub (η₁ η₂ : ℝ) : xof P c₀ η₁ - xof P c₀ η₂ = (η₁ - η₂) / P := by
  have := B.hP0; unfold xof; field_simp; ring

lemma xZ_sub_xc : xof P c₀ Z - xof P c₀ (-Z) = 2 * Z / P := by
  rw [B.xof_sub]; ring_nf

lemma xof_window {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    xof P c₀ (-Z) ≤ xof P c₀ η ∧ xof P c₀ η ≤ xof P c₀ Z ∧
      xof P c₀ η - xof P c₀ (-Z) ≤ 2 * Z / P := by
  refine ⟨B.xof_mono hη.1, B.xof_mono hη.2, ?_⟩
  rw [B.xof_sub]
  exact div_le_div_of_nonneg_right (by linarith [hη.2]) B.hP0.le

lemma eta_mem {x : ℝ} (hx : x ∈ Icc (xof P c₀ (-Z)) (xof P c₀ Z)) :
    c₀ + P * (x - 1) ∈ Icc (-Z) Z ∧ xof P c₀ (c₀ + P * (x - 1)) = x := by
  have hP := B.hP0
  have h1 := hx.1; have h2 := hx.2
  unfold xof at h1 h2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : (-Z - c₀) / P ≤ x - 1 := by linarith
    rw [div_le_iff₀ hP] at this; linarith
  · have : x - 1 ≤ (Z - c₀) / P := by linarith
    rw [le_div_iff₀ hP] at this; linarith
  · unfold xof; field_simp; ring

lemma tExp_bounds {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    0 ≤ tExp a ν P c₀ Z η ∧ tExp a ν P c₀ Z η ≤ 3 * a * Z / (2 * P) ∧
      tExp a ν P c₀ Z η ≤ 1 / 12 := by
  obtain ⟨h1, h2, h3⟩ := B.xof_window hη
  have hxc := B.xc_ge; have hxZ := B.xZ_le
  unfold tExp
  set x := xof P c₀ η; set xc := xof P c₀ (-Z)
  have hd0 : 0 ≤ x ^ 2 - xc ^ 2 := by nlinarith
  have hd1 : x ^ 2 - xc ^ 2 ≤ 6 * Z / P := by
    have e : x ^ 2 - xc ^ 2 = (x - xc) * (x + xc) := by ring
    rw [e]
    calc (x - xc) * (x + xc) ≤ (2 * Z / P) * 3 :=
          mul_le_mul h3 (by linarith) (by linarith) (by have := B.hZ0; have := B.hP0; positivity)
      _ = 6 * Z / P := by ring
  have hb0 : 0 ≤ bExp a ν :=
    div_nonneg (mul_nonneg B.ha0.le (by linarith [B.hν2])) (by linarith [B.hν0])
  have hb1 : bExp a ν ≤ a / 4 := by
    unfold bExp
    rw [div_le_iff₀ (by linarith [B.hν0])]
    nlinarith [mul_nonneg B.ha0.le (by linarith [B.hν1] : (0 : ℝ) ≤ 2 * ν - 1)]
  have hmain : bExp a ν * (x ^ 2 - xc ^ 2) ≤ 3 * a * Z / (2 * P) :=
    calc bExp a ν * (x ^ 2 - xc ^ 2) ≤ (a / 4) * (6 * Z / P) :=
          mul_le_mul hb1 hd1 hd0 (by linarith [B.ha0])
      _ = 3 * a * Z / (2 * P) := by ring
  refine ⟨mul_nonneg hb0 hd0, hmain, hmain.trans ?_⟩
  rw [div_le_iff₀ (by linarith [B.hP0])]
  linarith [B.hτP]

lemma rG_bounds {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    0 ≤ rG ν P c₀ F η ∧ |rG ν P c₀ F η - uVec η| ≤ δ * uVec η ∧
      rG ν P c₀ F η ≤ 5 / 4 * uVec η ∧ rG ν P c₀ F η ≤ 5 / 4 := by
  have h : |rG ν P c₀ F η - uVec η| ≤ δ * uVec η := B.hw η hη
  have hu0 : 0 ≤ uVec η := Real.sqrt_nonneg _
  have hu1 := uVec_le_one η
  have hr0 : 0 ≤ rG ν P c₀ F η := div_nonneg (Real.sqrt_nonneg _) B.hP0.le
  have h2 : rG ν P c₀ F η ≤ 5 / 4 * uVec η := by
    have h3 := (abs_le.mp h).2
    have h4 : δ * uVec η ≤ 1 / 4 * uVec η := mul_le_mul_of_nonneg_right B.hδ hu0
    linarith
  exact ⟨hr0, h, h2, by linarith⟩

lemma sr_le {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    |Real.sqrt (ν⁻¹ * F (xof P c₀ η))| ≤ 5 / 4 * P := by
  obtain ⟨-, -, -, h⟩ := B.rG_bounds hη
  unfold rG at h
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rwa [div_le_iff₀ B.hP0] at h

lemma s_le : 9 * a * Z / (2 * P) + δ ≤ 1 / 2 := by
  have : 9 * a * Z / (2 * P) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith [B.hP0])]; linarith [B.hτP]
  linarith [B.hδ]

lemma wA_bounds {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    |wA a ν P c₀ Z F η - uVec η| ≤ (9 * a * Z / (2 * P) + δ) * uVec η ∧
      0 ≤ wA a ν P c₀ Z F η ∧ wA a ν P c₀ Z F η ≤ 2 := by
  obtain ⟨ht0, htT, ht1⟩ := B.tExp_bounds hη
  obtain ⟨hr0, hru, -, hr1⟩ := B.rG_bounds hη
  unfold wA
  set t := tExp a ν P c₀ Z η; set r := rG ν P c₀ F η; set u := uVec η
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hE1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have hE2 : Real.exp t ≤ 1 + 2 * t := by linarith [exp_sub_one_le_two_mul ht0 (by linarith)]
  have key : |Real.exp t * r - u| ≤ Real.exp t * |r - u| + (Real.exp t - 1) * u := by
    have e : Real.exp t * r - u = Real.exp t * (r - u) + (Real.exp t - 1) * u := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos t), abs_of_nonneg (mul_nonneg (by linarith) hu0)]
  refine ⟨key.trans ?_, mul_nonneg (Real.exp_pos t).le hr0, ?_⟩
  · have h1 := mul_le_mul hE2 hru (abs_nonneg _) (by linarith)
    have h2 : (Real.exp t - 1) * u ≤ 2 * t * u := mul_le_mul_of_nonneg_right (by linarith) hu0
    have h3 : t * δ * u ≤ t * (1 / 4) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B.hδ ht0) hu0
    have h4 : t * u ≤ 3 * a * Z / (2 * P) * u := mul_le_mul_of_nonneg_right htT hu0
    have h5 : 0 ≤ a * Z / P * u := by have := B.ha0; have := B.hZ0; have := B.hP0; positivity
    have e : (9 * a * Z / (2 * P) + δ) * u - (δ * u + 5 / 2 * (3 * a * Z / (2 * P) * u)) =
        3 / 4 * (a * Z / P * u) := by ring
    have e2 : (1 + 2 * t) * (δ * u) + 2 * t * u = δ * u + 2 * (t * δ * u) + 2 * (t * u) := by ring
    nlinarith
  · calc Real.exp t * r ≤ (1 + 2 * (1 / 12)) * (5 / 4) :=
          mul_le_mul (by linarith) hr1 hr0 (by norm_num)
      _ ≤ 2 := by norm_num

lemma wB_bounds {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    |wB a ν P c₀ Z F η - uVec η| ≤ (9 * a * Z / (2 * P) + δ) * uVec η ∧
      0 ≤ wB a ν P c₀ Z F η ∧ wB a ν P c₀ Z F η ≤ 2 * uVec η := by
  obtain ⟨ht0, htT, -⟩ := B.tExp_bounds hη
  obtain ⟨hr0, hru, hr54, -⟩ := B.rG_bounds hη
  unfold wB
  set t := tExp a ν P c₀ Z η; set r := rG ν P c₀ F η; set u := uVec η
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hE1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hE0 := Real.exp_pos (-t)
  have key : |Real.exp (-t) * r - u| ≤ Real.exp (-t) * |r - u| + (1 - Real.exp (-t)) * u := by
    have e : Real.exp (-t) * r - u = Real.exp (-t) * (r - u) - (1 - Real.exp (-t)) * u := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hE0, abs_of_nonneg (mul_nonneg (by linarith) hu0)]
  refine ⟨key.trans ?_, mul_nonneg hE0.le hr0, ?_⟩
  · have h1 : Real.exp (-t) * |r - u| ≤ δ * u :=
      (mul_le_of_le_one_left (abs_nonneg _) hE1).trans hru
    have h2 : (1 - Real.exp (-t)) * u ≤ t * u := mul_le_mul_of_nonneg_right (by linarith) hu0
    have h4 : t * u ≤ 3 * a * Z / (2 * P) * u := mul_le_mul_of_nonneg_right htT hu0
    have h5 : 0 ≤ a * Z / P * u := by have := B.ha0; have := B.hZ0; have := B.hP0; positivity
    have e : (9 * a * Z / (2 * P) + δ) * u - (δ * u + 3 * a * Z / (2 * P) * u) =
        3 * (a * Z / P * u) := by ring
    nlinarith
  · calc Real.exp (-t) * r ≤ 1 * (5 / 4 * u) := mul_le_mul hE1 hr54 hr0 zero_le_one
      _ ≤ 2 * u := by linarith

lemma u_by_fW (u : ℝ → ℂ) {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    Real.exp (-(a * xof P c₀ η ^ 2) / 4) * ‖u (xof P c₀ η)‖ ≤
      7 / 3 * ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η‖ / Real.sqrt P := by
  have hP := B.hP0; have hsP := Real.sqrt_pos.mpr hP
  obtain ⟨ht0, -, ht1⟩ := B.tExp_bounds hη
  have hW : ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η‖ = ν * Real.sqrt P *
      Real.exp (-(a * xof P c₀ η ^ 2) / 4) * Real.exp (-tExp a ν P c₀ Z η) *
        ‖u (xof P c₀ η)‖ := by
    unfold fW
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Kn_natW B.hν0,
      abs_of_nonneg (by have := B.hν0; positivity)]
  rw [hW]
  set t := tExp a ν P c₀ Z η
  set e4 := Real.exp (-(a * xof P c₀ η ^ 2) / 4)
  set nu := ‖u (xof P c₀ η)‖
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hEt : Real.exp t ≤ 7 / 6 := by
    have := exp_sub_one_le_two_mul ht0 (by linarith); linarith
  have hν := B.hν0; have hν1 := B.hν1
  rw [le_div_iff₀ hsP]
  have key : e4 * nu * Real.sqrt P = (ν * Real.sqrt P * e4 * Real.exp (-t) * nu) *
      (Real.exp t / ν) := by
    rw [show (ν * Real.sqrt P * e4 * Real.exp (-t) * nu) * (Real.exp t / ν) =
      Real.sqrt P * e4 * nu * (Real.exp (-t) * Real.exp t) * (ν / ν) by ring, he,
      div_self hν.ne']; ring
  rw [key]
  have h1 : Real.exp t / ν ≤ 7 / 3 := by rw [div_le_iff₀ hν]; nlinarith
  calc (ν * Real.sqrt P * e4 * Real.exp (-t) * nu) * (Real.exp t / ν)
      ≤ (ν * Real.sqrt P * e4 * Real.exp (-t) * nu) * (7 / 3) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

lemma fW_left (u : ℝ → ℂ) :
    fW a ν P c₀ (Kn a ν P c₀ Z) u (-Z) =
      ((ν * Real.sqrt P * Real.exp (-(a * xof P c₀ (-Z) ^ 2) / 4) : ℝ) : ℂ) *
        u (xof P c₀ (-Z)) := by
  have ht : tExp a ν P c₀ Z (-Z) = 0 := by unfold tExp; ring
  unfold fW
  rw [Kn_natW B.hν0, ht, neg_zero, Real.exp_zero, mul_one]

lemma gaugeSrc_zero_out {g : ℝ → ℂ} (hgv : ∀ t, t ∉ Ioo (-Z) Z → g t = 0) {x : ℝ}
    (hx : x ≤ xof P c₀ (-Z) ∨ xof P c₀ Z ≤ x) : gaugeSrc a ν P c₀ F g x = 0 := by
  have hP := B.hP0
  unfold gaugeSrc
  rw [hgv _ ?_, mul_zero, mul_zero]
  intro hm
  rcases hx with hx | hx
  · unfold xof at hx
    have : x - 1 ≤ (-Z - c₀) / P := by linarith
    rw [le_div_iff₀ hP] at this; linarith [hm.1]
  · unfold xof at hx
    have : (Z - c₀) / P ≤ x - 1 := by linarith
    rw [div_le_iff₀ hP] at this; linarith [hm.2]

lemma src_arg_out {g : ℝ → ℂ} (hgs : ∀ t, t ∉ Icc (-Z) Z → g t = 0) {x : ℝ}
    (hx : x ∉ Icc (xof P c₀ (-Z)) (xof P c₀ Z)) : g (c₀ + P * (x - 1)) = 0 := by
  have hP := B.hP0
  apply hgs; intro hm; apply hx
  constructor
  · unfold xof
    have : (-Z - c₀) / P ≤ x - 1 := by rw [div_le_iff₀ hP]; linarith [hm.1]
    linarith
  · unfold xof
    have : x - 1 ≤ (Z - c₀) / P := by rw [le_div_iff₀ hP]; linarith [hm.2]
    linarith

lemma IY_cov {f : ℝ → ℂ} (hf : Continuous f) (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0)
    (gm : ℝ → ℂ) :
    ∫ x in Ioi (xof P c₀ (-Z)), (ouW a x : ℂ) * ((Real.exp (a * x ^ 2 / 2) : ℂ) * gm x *
        conj (gaugeSrc a ν P c₀ F f x)) =
      (Real.sqrt P : ℂ) *
        ∫ η in (-Z)..Z, (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η)) := by
  have hP := B.hP0
  have hfv : ∀ t, t ∉ Ioo (-Z) Z → f t = 0 := fun t ht => vanish_closed hf hfs ht
  set G : ℝ → ℂ := fun x => (ouW a x : ℂ) * ((Real.exp (a * x ^ 2 / 2) : ℂ) * gm x *
    conj (gaugeSrc a ν P c₀ F f x)) with hG
  have hG0 : ∀ x, x ≤ xof P c₀ (-Z) → G x = 0 := fun x hx => by
    simp only [hG, B.gaugeSrc_zero_out hfv (Or.inl hx), map_zero, mul_zero]
  have hvan : ∀ x, x ∉ Icc (xof P c₀ (-Z)) (xof P c₀ Z) → G x = 0 := fun x hx => by
    simp only [hG]; rw [gaugeSrc_vanish hP hfs hx]; simp
  have h1 : ∫ x in Ioi (xof P c₀ (-Z)), G x = ∫ x, G x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hG0 x (not_lt.mp hx)
  have h2 : ∫ x in Ioi 0, G x = ∫ x, G x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hG0 x (by linarith [not_lt.mp (show ¬ (0 < x) from hx), B.xc_pos])
  rw [h1, ← h2, setIntegral_Ioi_xof hP B.hZ0 B.xc_pos hvan, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun η _ => ?_
  simp only [hG]
  rw [gaugeSrc_xof hP]
  set x := xof P c₀ η; set sx := Real.sqrt (ν⁻¹ * F x)
  have hm1 : ouW a x * Real.exp (a * x ^ 2 / 2) = 1 := by
    unfold ouW; rw [← Real.exp_add, show -(a * x ^ 2 / 2) + a * x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  unfold gY rG
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  calc ((1 / P : ℝ) : ℂ) * ((ouW a x : ℂ) * ((Real.exp (a * x ^ 2 / 2) : ℂ) * gm x *
        ((sx : ℂ) * (((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) * conj (f η)))))
      = ((1 / P * (ouW a x * Real.exp (a * x ^ 2 / 2)) * sx *
          (Real.sqrt P * Real.exp (a * x ^ 2 / 4)) : ℝ) : ℂ) * (gm x * conj (f η)) := by
        push_cast; ring
    _ = ((1 / P * 1 * sx * (Real.sqrt P * Real.exp (a * x ^ 2 / 4)) : ℝ) : ℂ) *
          (gm x * conj (f η)) := by rw [hm1]
    _ = _ := by push_cast; ring

lemma gY_ratio {gm gm1 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hgnz : ∀ x, gm x ≠ 0)
    (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ (4 * (C₀ + 1) + 1) * a)
    {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    ‖gY a gm (xof P c₀ η) / gY a gm (xof P c₀ (-Z)) - 1‖ ≤
      4 * (4 * (C₀ + 1) + 2) * a * Z / P := by
  have hxc := B.xc_ge; have hxZ := B.xZ_le
  set L := (4 * (C₀ + 1) + 2) * a with hLd
  have hL0 : 0 ≤ L := by have := B.ha0; have := B.hC₀; positivity
  obtain ⟨h1, h2, h3⟩ := B.xof_window hη
  have hr := ratio_near_one (g := gY a gm)
    (g1 := fun t => ((Real.exp (a * t ^ 2 / 4) : ℝ) : ℂ) *
      (gm1 t + ((a * t / 2 : ℝ) : ℂ) * gm t))
    (x₀ := xof P c₀ (-Z)) (x₁ := xof P c₀ Z) (L := L) hL0
    (fun t _ => hasDerivAt_gY hm t) (fun t _ => gY_ne hgnz t) ?_ ?_ ⟨h1, h2⟩
  · calc _ ≤ 2 * L * (xof P c₀ η - xof P c₀ (-Z)) := hr
      _ ≤ 2 * L * (2 * Z / P) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = 4 * (4 * (C₀ + 1) + 2) * a * Z / P := by rw [hLd]; ring
  · intro t ht
    have ht0 : 1 / 2 ≤ t := by linarith [ht.1]
    have hgt : gm t ≠ 0 := hgnz t
    have e : ((Real.exp (a * t ^ 2 / 4) : ℝ) : ℂ) * (gm1 t + ((a * t / 2 : ℝ) : ℂ) * gm t) /
        gY a gm t = (gm1 t / gm t + ((a * t : ℝ) : ℂ)) - ((a * t / 2 : ℝ) : ℂ) := by
      unfold gY
      have he : ((Real.exp (a * t ^ 2 / 4) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      field_simp; push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h4 := hgU t ht0
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := B.ha0; positivity)]
    have : a * t / 2 ≤ a := by have := B.ha0; nlinarith [ht.2]
    rw [hLd]; linarith
  · rw [B.xZ_sub_xc]
    rw [show L * (2 * Z / P) = 2 * (4 * (C₀ + 1) + 2) * a * Z / P by rw [hLd]; ring,
      div_le_iff₀ B.hP0]
    have := B.hLP; have := B.hZ0; have := B.ha0; have := B.hC₀
    nlinarith

lemma Af_bounds {gm gm1 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hgnz : ∀ x, gm x ≠ 0)
    (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ (4 * (C₀ + 1) + 1) * a)
    {f : ℝ → ℂ} (hf : Continuous f) :
    ‖(∫ η in (-Z)..Z, (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))) /
        gY a gm (xof P c₀ (-Z))‖ ≤ 2 * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) ∧
      ‖(∫ η in (-Z)..Z, (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))) /
          gY a gm (xof P c₀ (-Z)) - ∫ t in (-Z)..Z, conj (f t) * (uVec t : ℂ)‖ ≤
        (6 * (4 * (C₀ + 1) + 2) * a * Z / P + δ) * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) := by
  have hZ0 := B.hZ0; have hZZ : -Z ≤ Z := by linarith
  have hML : 4 * (4 * (C₀ + 1) + 2) * a * Z / P ≤ 1 / 2 := by
    rw [div_le_iff₀ B.hP0]; linarith [B.hLP]
  set gc := gY a gm (xof P c₀ (-Z))
  set k : ℝ → ℂ := fun η => (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) / gc) with hk
  have hkc : Continuous k := (Complex.continuous_ofReal.comp (continuous_rG B.hFc)).mul
    (((continuous_gY hm).comp continuous_xof).div_const _)
  have hAf : (∫ η in (-Z)..Z, (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))) / gc =
      ∫ η in (-Z)..Z, k η * conj (f η) := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun η _ => ?_; simp only [hk]; ring
  have hcf : Continuous fun t => conj (f t) := Complex.continuous_conj.comp hf
  have hnf : ∀ t, ‖conj (f t)‖ = ‖f t‖ := fun t => Complex.norm_conj _
  have hpt : ∀ η ∈ Icc (-Z) Z, ‖k η‖ ≤ 2 * uVec η ∧
      ‖k η - (uVec η : ℂ)‖ ≤ (6 * (4 * (C₀ + 1) + 2) * a * Z / P + δ) * uVec η := by
    intro η hη
    obtain ⟨hr0, hru, hr54, -⟩ := B.rG_bounds hη
    have hρ := B.gY_ratio hm hgnz hgU hη
    have hu0 : 0 ≤ uVec η := Real.sqrt_nonneg _
    set ρ := gY a gm (xof P c₀ η) / gc
    have hρn : ‖ρ‖ ≤ 3 / 2 := by
      have := norm_sub_norm_le ρ 1; rw [norm_one] at this; linarith
    constructor
    · simp only [hk]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      calc rG ν P c₀ F η * ‖ρ‖ ≤ (5 / 4 * uVec η) * (3 / 2) :=
            mul_le_mul hr54 hρn (norm_nonneg _) (by positivity)
        _ ≤ 2 * uVec η := by linarith
    · have e : k η - (uVec η : ℂ) = (rG ν P c₀ F η : ℂ) * (ρ - 1) +
          ((rG ν P c₀ F η - uVec η : ℝ) : ℂ) := by simp only [hk]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hr0]
      have h1 : rG ν P c₀ F η * ‖ρ - 1‖ ≤
          5 * ((4 * (C₀ + 1) + 2) * a * Z / P * uVec η) := by
        calc rG ν P c₀ F η * ‖ρ - 1‖
            ≤ (5 / 4 * uVec η) * (4 * (4 * (C₀ + 1) + 2) * a * Z / P) :=
              mul_le_mul hr54 hρ (norm_nonneg _) (by positivity)
          _ = 5 * ((4 * (C₀ + 1) + 2) * a * Z / P * uVec η) := by ring
      have h2 : 0 ≤ (4 * (C₀ + 1) + 2) * a * Z / P * uVec η := by
        have := B.hP0; have := B.hZ0; have := B.ha0; have := B.hC₀; positivity
      have e3 : (6 * (4 * (C₀ + 1) + 2) * a * Z / P + δ) * uVec η =
          6 * ((4 * (C₀ + 1) + 2) * a * Z / P * uVec η) + δ * uVec η := by ring
      linarith
  constructor
  · rw [hAf]
    calc ‖∫ η in (-Z)..Z, k η * conj (f η)‖ ≤ ∫ η in (-Z)..Z, (2 * uVec η) * ‖conj (f η)‖ :=
          norm_integral_le_of_le hZZ (fun η hη => (hpt η hη).1) (hkc.mul hcf).continuousOn
            ((continuous_const.mul continuous_uVec).mul (continuous_norm.comp hcf)).continuousOn
      _ = 2 * ∫ η in (-Z)..Z, uVec η * ‖f η‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun η _ => ?_; simp only [hnf]; ring
      _ ≤ 2 * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_uVec_norm_le hZ0 hf) (by norm_num)
  · have hI1 : IntervalIntegrable (fun η => k η * conj (f η)) volume (-Z) Z :=
      (hkc.mul hcf).intervalIntegrable (-Z) Z
    have hI2 : IntervalIntegrable (fun t => conj (f t) * (uVec t : ℂ)) volume (-Z) Z :=
      (hcf.mul (Complex.continuous_ofReal.comp continuous_uVec)).intervalIntegrable (-Z) Z
    rw [hAf, ← intervalIntegral.integral_sub hI1 hI2]
    have e : ∀ η, k η * conj (f η) - conj (f η) * (uVec η : ℂ) =
        (k η - (uVec η : ℂ)) * conj (f η) := fun η => by ring
    simp only [e]
    calc ‖∫ η in (-Z)..Z, (k η - (uVec η : ℂ)) * conj (f η)‖
        ≤ ∫ η in (-Z)..Z, ((6 * (4 * (C₀ + 1) + 2) * a * Z / P + δ) * uVec η) * ‖conj (f η)‖ :=
          norm_integral_le_of_le hZZ (fun η hη => (hpt η hη).2)
            ((hkc.sub (Complex.continuous_ofReal.comp continuous_uVec)).mul hcf).continuousOn
            ((continuous_const.mul continuous_uVec).mul (continuous_norm.comp hcf)).continuousOn
      _ = (6 * (4 * (C₀ + 1) + 2) * a * Z / P + δ) * ∫ η in (-Z)..Z, uVec η * ‖f η‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun η _ => ?_; simp only [hnf]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (integral_uVec_norm_le hZ0 hf) (by
          have := B.hP0; have := B.hZ0; have := B.hδ0; have := B.ha0; have := B.hC₀; positivity)

end TransBlockHyp

/-! ### Transition block error definitions and auxiliary bounds -/

/-- Fuel-comparison constant per unit `‖h‖` on `transv4:region`. -/
noncomputable def transFuelD (a P c₀ Z δ C₀ Qinf ch εE : ℝ) : ℝ :=
  let Kz := C₀ + 1
  let BM := 4 * Kz + 36 * √Kz + 13
  ((Real.sqrt ch)⁻¹ + Real.sqrt (2 * Z + 1)) *
    (2 * (((BM + 2) * a / P + a / P + 2 * Real.exp (-(Z / 2)) + 2 * Real.exp a * εE / P) *
        (6 * (1 + Z) * Real.sqrt Crho)) * ((Real.sqrt ch)⁻¹ + Real.sqrt (21 + Z)) +
      Real.sqrt ((4 * δ ^ 2 + 64 * (2 * Kz + 4) ^ 2 * a ^ 2 / P ^ 2) * (2 * Z) *
          (6 * (1 + Z) * Real.sqrt Crho) ^ 2 +
        (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 *
          ((3 * Qinf + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
            324 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3)))))

lemma transFuelD_nonneg {a ν μ P c₀ Z δ C₀ Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}
    (B : TransBlockHyp a ν μ P c₀ Z δ C₀ Qinf ch εE z E F) :
    0 ≤ transFuelD a P c₀ Z δ C₀ Qinf ch εE := by
  have := B.hZ0; have := B.hP0; have := B.ha0; have := B.hεE; have := B.hC₀; have := B.hQinf
  have := Crho_nonneg
  unfold transFuelD
  positivity

/-- The transition block error `ε_B`, with the `L¹` hot remainder (polynomial over `P`). -/
noncomputable def transBlockErr (a P c₀ Z δ C₀ Qinf ch εE : ℝ) : ℝ :=
  let Kz := C₀ + 1
  let BM := 4 * Kz + 36 * √Kz + 13
  let D := transFuelD a P c₀ Z δ C₀ Qinf ch εE
  let s := 9 * a * Z / (2 * P) + δ
  let W := 6 * (1 + Z) * Real.sqrt Crho
  -- main term
  (2 * Real.sqrt (2 * Z) * D + 9 * s * Crho) +
  -- rank one
  (840 * BM ^ 3 * a * (Z + |c₀|) / P * (W + D) * 3 +
    1536 * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
      Real.sqrt Cvv * (6 * (4 * Kz + 2) * a * Z / P + δ))) +
  -- cold Robin defect
  (5 * Real.sqrt P * (2 * Real.exp a * εE) * (W + D)) +
  -- cold integral
  (15 * εE * P ^ 2) +
  -- hot remainder
  (5 * (3 * Kz + 4) * (3 * √Kz + 2) * a ^ 2 * Real.sqrt (2 * Z) *
    (91 / 6 * Z * (W + D) / P +
      28 / (a - 3 / 2) * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
        Real.sqrt (2 * Z) + D)))

lemma transBlockErr_nonneg {a ν μ P c₀ Z δ C₀ Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}
    (B : TransBlockHyp a ν μ P c₀ Z δ C₀ Qinf ch εE z E F) :
    0 ≤ transBlockErr a P c₀ Z δ C₀ Qinf ch εE := by
  have hD := transFuelD_nonneg B
  have := B.hZ0; have := B.hP0; have := B.ha0; have := B.hεE; have := B.hC₀; have := B.hδ0
  have := Crho_nonneg
  have ha1 : 0 < a - 3 / 2 := by linarith [B.ha]
  simp only [transBlockErr]
  positivity

section TransHelpers

variable {a ν μ P c₀ Z δ C₀ Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Pointwise hot kernel bound on `transv4:region` (`‖z - a‖ ≤ K_z a²`). -/
lemma kt_bound_trans (ha : 64 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Kz : ℝ} (hKz : 1 ≤ Kz) (hza : ‖z - (a : ℂ)‖ ≤ Kz * a ^ 2) {φr φd : ℝ → ℂ} {NF x : ℝ}
    (hx : 1 / 2 ≤ x)
    (h1 : Real.exp (-(a * x ^ 2) / 4) * ‖φr x‖ ≤ 3 * NF)
    (h2 : Real.exp (-(a * x ^ 2) / 4) * ‖φd x‖ ≤ 9 * NF) :
    Real.exp (-(a * x ^ 2) / 4) * ‖(((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (φr x) -
      ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (φd x) - (a : ℂ) * (x : ℂ) * conj (φr x))‖ ≤
      (3 * Kz + 4) * a ^ 2 * NF * (1 + x ^ 2) := by
  set e := Real.exp (-(a * x ^ 2) / 4)
  have he : 0 < e := Real.exp_pos _
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  have hNF : 0 ≤ NF := by have := mul_nonneg he.le (norm_nonneg (φr x)); linarith
  have h1ν : 0 ≤ 1 - ν := by linarith
  have hc1 : ‖((1 - ν : ℝ) : ℂ) * (z - a) - μ‖ ≤ Kz / 2 * a ^ 2 + 1 := by
    calc ‖((1 - ν : ℝ) : ℂ) * (z - a) - μ‖ ≤ ‖((1 - ν : ℝ) : ℂ) * (z - a)‖ + ‖(μ : ℂ)‖ :=
          norm_sub_le _ _
      _ = (1 - ν) * ‖z - (a : ℂ)‖ + μ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ν, abs_of_nonneg hμ0]
      _ ≤ 1 / 2 * (Kz * a ^ 2) + 1 := by
          have := mul_le_mul (by linarith : 1 - ν ≤ 1 / 2) hza (norm_nonneg _) (by norm_num)
          linarith
      _ = Kz / 2 * a ^ 2 + 1 := by ring
  have hc2 : ‖((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ)‖ = (1 - ν) * a * x := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1ν, abs_of_pos ha0,
      abs_of_pos hx0]
  have hd : ‖conj (φd x) - (a : ℂ) * (x : ℂ) * conj (φr x)‖ ≤ ‖φd x‖ + a * x * ‖φr x‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_conj, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha0, abs_of_pos hx0]
  have hk : ‖(((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (φr x) -
      ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (φd x) - (a : ℂ) * (x : ℂ) * conj (φr x))‖ ≤
      (Kz / 2 * a ^ 2 + 1) * ‖φr x‖ + (1 - ν) * a * x * (‖φd x‖ + a * x * ‖φr x‖) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
    · rw [norm_mul, hc2]; exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hcoef : (1 - ν) * a * x ≤ a * x / 2 := by
    have := mul_le_mul_of_nonneg_right (show 1 - ν ≤ 1 / 2 by linarith) (show 0 ≤ a * x by positivity)
    linarith
  calc e * ‖(((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (φr x) -
        ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (φd x) - (a : ℂ) * (x : ℂ) * conj (φr x))‖
      ≤ e * ((Kz / 2 * a ^ 2 + 1) * ‖φr x‖ + (1 - ν) * a * x * (‖φd x‖ + a * x * ‖φr x‖)) :=
        mul_le_mul_of_nonneg_left hk he.le
    _ = (Kz / 2 * a ^ 2 + 1) * (e * ‖φr x‖) +
          (1 - ν) * a * x * (e * ‖φd x‖ + a * x * (e * ‖φr x‖)) := by ring
    _ ≤ (Kz / 2 * a ^ 2 + 1) * (3 * NF) + (a * x / 2) * (9 * NF + a * x * (3 * NF)) := by
        apply add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        exact mul_le_mul hcoef (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (by positivity)))
          (by positivity) (by positivity)
    _ ≤ (3 * Kz + 4) * a ^ 2 * NF * (1 + x ^ 2) := by
        have hpoly : (Kz / 2 * a ^ 2 + 1) * 3 + (a * x / 2) * (9 + a * x * 3) ≤
            (3 * Kz + 4) * a ^ 2 * (1 + x ^ 2) := by
          have h1' : 9 / 2 * (a * x) ≤ a ^ 2 / 2 * (1 + x ^ 2) := by
            have : 9 * x ≤ a * (1 + x ^ 2) := by nlinarith [sq_nonneg (x - 1)]
            nlinarith
          have h2' : 0 ≤ Kz * a ^ 2 * x ^ 2 := by positivity
          have h3' : 0 ≤ Kz * a ^ 2 := by positivity
          nlinarith [sq_nonneg a, sq_nonneg x]
        have := mul_le_mul_of_nonneg_right hpoly hNF
        linarith

/-- Hot remainder of the transition block for general thermal size `N_F`. -/
theorem trans_hot_term_NF (B : TransBlockHyp a ν μ P c₀ Z δ C₀ Qinf ch εE z E F) (ha : 0 < a)
    (φ : ouDomain ha) {NF : ℝ} (hNF0 : 0 ≤ NF)
    (hφ1 : ∀ x, xof P c₀ (-Z) ≤ x →
      Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 * NF)
    (hφ2 : ∀ x, xof P c₀ (-Z) ≤ x →
      Real.exp (-(a * x ^ 2) / 4) * ‖ouRepD ha φ x‖ ≤ 9 * NF)
    {Hn WD RD : ℝ} (_hHn : 0 ≤ Hn) (_hWD : 0 ≤ WD) (_hRD : 0 ≤ RD)
    {ur : ℝ → ℂ} (huc : ContinuousOn ur (Ici (xof P c₀ (-Z))))
    (hmono : ∀ x, xof P c₀ Z ≤ x → Real.exp (-(x ^ 2 / 8)) * ‖ur x‖ ≤
      Real.exp (-(xof P c₀ Z ^ 2 / 8)) * ‖ur (xof P c₀ Z)‖)
    (hfW : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur η‖ ≤ WD * Hn)
    (hfWZ : ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur Z‖ ≤ RD * Hn) :
    ‖∫ x in Ioi (xof P c₀ (-Z)), (ouW a x : ℂ) * (ur x *
        ((((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (ouRep ha (φ : 𝓗) x) -
          ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (ouRepD ha φ x) -
            (a : ℂ) * (x : ℂ) * conj (ouRep ha (φ : 𝓗) x))))‖ ≤
      (3 * (C₀ + 1) + 4) * a ^ 2 * NF * (91 / 6 * Z * WD * Hn / (P * Real.sqrt P) +
        28 / (a - 3 / 2) * RD * Hn / Real.sqrt P) := by
  have hP := B.hP0; have hsP := Real.sqrt_pos.mpr hP
  have hZ0 := B.hZ0; have hZZ : -Z ≤ Z := by linarith
  have hxc0 := B.xc_pos; have hxc12 := B.xc_ge; have hxZ1 := B.xZ_ge; have hxZ32 := B.xZ_le
  have hxcZ : xof P c₀ (-Z) ≤ xof P c₀ Z := by linarith [B.xc_le]
  have hrep := ouRep_spec ha (mem_formDomain_of_ouDomain ha φ)
  have hdom := ouRep_domain ha φ
  have hktc : ContinuousOn (fun x : ℝ => (((1 - ν : ℝ) : ℂ) * (z - a) - μ) *
      conj (ouRep ha (φ : 𝓗) x) - ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) *
        (conj (ouRepD ha φ x) - (a : ℂ) * (x : ℂ) * conj (ouRep ha (φ : 𝓗) x)))
      (Ici (xof P c₀ (-Z))) := by
    have h1 := hrep.1.mono (Ici_subset_Ici.mpr hxc0.le)
    have h2 := hdom.1.mono (Ici_subset_Ici.mpr hxc0.le)
    have hc1 := Complex.continuous_conj.comp_continuousOn h1
    have hc2 := Complex.continuous_conj.comp_continuousOn h2
    have hx : ContinuousOn (fun x : ℝ => (x : ℂ)) (Ici (xof P c₀ (-Z))) :=
      Complex.continuous_ofReal.continuousOn
    exact (continuousOn_const.mul hc1).sub ((continuousOn_const.mul hx).mul
      (hc2.sub ((continuousOn_const.mul hx).mul hc1)))
  have hza : ‖z - (a : ℂ)‖ ≤ (C₀ + 1) * a ^ 2 := by nlinarith [B.hC, sq_nonneg a]
  have hk : ∀ x, xof P c₀ (-Z) ≤ x → Real.exp (-(a * x ^ 2) / 4) *
      ‖(((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (ouRep ha (φ : 𝓗) x) -
        ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (ouRepD ha φ x) -
          (a : ℂ) * (x : ℂ) * conj (ouRep ha (φ : 𝓗) x))‖ ≤
            ((3 * (C₀ + 1) + 4) * a ^ 2 * NF) * (1 + x ^ 2) := fun x hx =>
    kt_bound_trans (by linarith [B.ha]) B.hν1 B.hν2.le B.hμ0 B.hμ1 B.hKz1 hza
      (by linarith) (hφ1 x hx) (hφ2 x hx)
  have hhot := block_hot_gen (a := a) (by linarith [B.ha]) hxc0 hxcZ hxZ1 huc hktc hk hmono
  rw [show a - 1 / 2 - 1 = a - 3 / 2 by ring] at hhot
  refine hhot.trans ?_
  set Kk := (3 * (C₀ + 1) + 4) * a ^ 2 * NF with hKkd
  have hKk0 : 0 ≤ Kk := by have := B.hC₀; positivity
  have hb : ∀ x ∈ Icc (xof P c₀ (-Z)) (xof P c₀ Z), Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ ≤
      7 / 3 * (WD * Hn) / Real.sqrt P := by
    intro x hx
    obtain ⟨hη, hxη⟩ := B.eta_mem hx
    have h1 := B.u_by_fW ur hη; rw [hxη] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hfW _ hη) (by norm_num)) hsP.le)
  set I := ∫ x in (xof P c₀ (-Z))..(xof P c₀ Z), Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hxcZ fun x _ => by positivity
  have hIb : I ≤ (2 * Z / P) * (7 / 3 * (WD * Hn) / Real.sqrt P) := by
    have hc : ContinuousOn (fun x => Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖)
        (Icc (xof P c₀ (-Z)) (xof P c₀ Z)) :=
      (Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        (continuous_norm.comp_continuousOn (huc.mono Icc_subset_Ici_self))
    have := intervalIntegral.integral_mono_on (μ := volume) hxcZ (hc.intervalIntegrable_of_Icc hxcZ)
      (continuousOn_const.intervalIntegrable_of_Icc hxcZ) hb
    rwa [intervalIntegral.integral_const, smul_eq_mul, B.xZ_sub_xc] at this
  set Q := ‖ur (xof P c₀ Z)‖ * Real.exp (-((a - 3 / 2) / 4) * xof P c₀ Z ^ 2) with hQd
  have hQ0 : 0 ≤ Q := by positivity
  have hQb : Q ≤ 7 * (RD * Hn) / Real.sqrt P := by
    have h1 := B.u_by_fW ur (η := Z) ⟨hZZ, le_rfl⟩
    have e : Real.exp (-((a - 3 / 2) / 4) * xof P c₀ Z ^ 2) =
        Real.exp (-(a * xof P c₀ Z ^ 2) / 4) * Real.exp (3 * xof P c₀ Z ^ 2 / 8) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (3 * xof P c₀ Z ^ 2 / 8) ≤ 3 := by
      calc Real.exp (3 * xof P c₀ Z ^ 2 / 8) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    rw [hQd, e]
    calc ‖ur (xof P c₀ Z)‖ * (Real.exp (-(a * xof P c₀ Z ^ 2) / 4) *
          Real.exp (3 * xof P c₀ Z ^ 2 / 8))
        = (Real.exp (-(a * xof P c₀ Z ^ 2) / 4) * ‖ur (xof P c₀ Z)‖) *
            Real.exp (3 * xof P c₀ Z ^ 2 / 8) := by ring
      _ ≤ (7 / 3 * ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur Z‖ / Real.sqrt P) * 3 :=
          mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
      _ ≤ (7 / 3 * (RD * Hn) / Real.sqrt P) * 3 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfWZ (by norm_num)) hsP.le) (by norm_num)
      _ = 7 * (RD * Hn) / Real.sqrt P := by ring
  have ha1 : 0 < a - 3 / 2 := by linarith [B.ha]
  have hfrac : 4 / ((a - 3 / 2) * xof P c₀ Z) ≤ 4 / (a - 3 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) ha1 (by nlinarith)
  have hxZsq : 1 + xof P c₀ Z ^ 2 ≤ 13 / 4 := by nlinarith
  have hP0' : P ≠ 0 := hP.ne'; have hsP0 : Real.sqrt P ≠ 0 := hsP.ne'
  have ha10 : a - 3 / 2 ≠ 0 := ha1.ne'
  calc Kk * (1 + xof P c₀ Z ^ 2) * I + Kk * ‖ur (xof P c₀ Z)‖ *
        (4 / ((a - 3 / 2) * xof P c₀ Z) * Real.exp (-((a - 3 / 2) / 4) * xof P c₀ Z ^ 2))
      = Kk * (1 + xof P c₀ Z ^ 2) * I + Kk * (4 / ((a - 3 / 2) * xof P c₀ Z)) * Q := by
        rw [hQd]; ring
    _ ≤ Kk * (13 / 4) * ((2 * Z / P) * (7 / 3 * (WD * Hn) / Real.sqrt P)) +
          Kk * (4 / (a - 3 / 2)) * (7 * (RD * Hn) / Real.sqrt P) := by
        apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hxZsq hKk0) hIb hI0 (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hfrac hKk0) hQb hQ0 (by positivity)
    _ = Kk * (91 / 6 * Z * WD * Hn / (P * Real.sqrt P) +
          28 / (a - 3 / 2) * RD * Hn / Real.sqrt P) := by field_simp; ring

/-- Far-field gauge monotonicity for `TransBlockHyp`. -/
lemma trans_fuel_far_gauge (B : TransBlockHyp a ν μ P c₀ Z δ C₀ Qinf ch εE z E F) {ur ud g : ℝ → ℂ}
    (hu : ∀ x, 0 < x → HasDerivAt ur (ud x) x)
    (hu₁ : ∀ x, 0 < x → HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x +
      (z - μ + E x) * ur x - g x)) x)
    (hgZ : ∀ x, xof P c₀ Z ≤ x → g x = 0)
    (hu2 : IntegrableOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖ud x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * ur x‖ ^ 2) (Ioi (xof P c₀ (-Z)))) :
    ∀ x, xof P c₀ Z ≤ x → Real.exp (-(x ^ 2 / 8)) * ‖ur x‖ ≤
      Real.exp (-(xof P c₀ Z ^ 2 / 8)) * ‖ur (xof P c₀ Z)‖ := by
  have hxZ1 := B.xZ_ge
  have hxcZ : xof P c₀ (-Z) ≤ xof P c₀ Z := by linarith [B.xc_le]
  have hsub : Ioi (xof P c₀ Z) ⊆ Ioi (xof P c₀ (-Z)) := Ioi_subset_Ioi hxcZ
  obtain ⟨-, -, hzhi, -, -, -, -, -, -, -⟩ :=
    trans_region_facts (cstrip := 1 / 16) (by linarith [B.ha]) B.hν1 B.hν2 (by norm_num)
      (by norm_num) B.hC₀ (by linarith [B.hzre]) B.hM B.hC
  set C := (C₀ + 1) * a ^ 2 + 1 + ν * P ^ 2 * Qinf
  have hcb : ∀ x, ‖z - μ + (E x : ℂ)‖ ≤ C := fun x => by
    have h1 : ‖z - μ + (E x : ℂ)‖ ≤ ‖z‖ + ‖(μ : ℂ)‖ + ‖(E x : ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _ |>.trans_eq (by ring))
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg B.hμ0, abs_of_nonneg (B.hE0 x)] at h1
    linarith [hzhi, B.hμ1, B.hEb x]
  have hcc : Continuous fun x => z - μ + (E x : ℂ) :=
    continuous_const.add (Complex.continuous_ofReal.comp B.hEc)
  have h := far_norm_gauge (a := a) (y := ur) (y₁ := ud) (c := fun x => z - μ + (E x : ℂ))
    (ν := ν) (X := xof P c₀ Z) (γ := a / 16 + 1) (Cc := C) B.hν1 B.hν2
    (by linarith [B.ha]) hxZ1
    (fun x hx => hu x (by linarith [mem_Ici.mp hx]))
    (fun x hx => by have := hu₁ x (by linarith [mem_Ici.mp hx]); rwa [hgZ x hx, sub_zero] at this)
    (fun x _ => by simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]; linarith [B.hzre, B.hμ1, B.hE0 x])
    (by linarith [B.ha]) (fun x _ => hcb x) hcc.continuousOn (hu2.mono_set hsub)
    (hu12.mono_set hsub) (hxu2.mono_set hsub)
  intro x hx; exact h x (mem_Ici.mpr hx)

/-- Fuel comparison with `transFuelD` on `J`. -/
lemma trans_block_fuel (B : TransBlockHyp a ν μ P c₀ Z δ C₀ Qinf ch εE z E F)
    {u u₁ h : ℝ → ℂ} {Hc : ℂ} (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0)
    (hu : ∀ x, 0 < x → HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x, 0 < x → HasDerivAt u₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u₁ x +
      (z - μ + E x) * u x - gaugeSrc a ν P c₀ F h x)) x)
    (hu2 : IntegrableOn (fun x => ouW a x * ‖u x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖u₁ x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * u x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hrob : ‖u₁ (xof P c₀ (-Z)) - Hc * u (xof P c₀ (-Z))‖ ≤
      2 * Real.exp a * εE * ‖u (xof P c₀ (-Z))‖)
    (hHc : 2 * Real.exp a * εE + a * xof P c₀ (-Z) / (2 * ν) ≤ Hc.re)
    (hHcn : ‖Hc‖ ≤ ((4 * (C₀ + 1) + 36 * √(C₀ + 1) + 13) + 2) * a) :
    ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η -
      idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z η‖ ≤
      transFuelD a P c₀ Z δ C₀ Qinf ch εE * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
  obtain ⟨-, -, hzhi, -, -, -, -, -, -, -⟩ :=
    trans_region_facts (cstrip := 1 / 16) (by linarith [B.ha]) B.hν1 B.hν2 (by norm_num)
      (by norm_num) B.hC₀ (by linarith [B.hzre]) B.hM B.hC
  intro η hη
  have hσ : fσ a ν P c₀ (Kn a ν P c₀ Z) (gaugeSrc a ν P c₀ F h) =
      fun t => (wB a ν P c₀ Z F t : ℂ) * h t :=
    funext fun t => fσ_gauge B.hν0 B.hP0 t
  have hσc : Continuous fun t => (wB a ν P c₀ Z F t : ℂ) * h t :=
    (Complex.continuous_ofReal.comp (continuous_wB B.hFc)).mul hh
  have hσs : ∀ t, t ∉ Icc (-Z) Z → (wB a ν P c₀ Z F t : ℂ) * h t = 0 :=
    fun t ht => by rw [hhs t ht, mul_zero]
  have hσb : ∀ t ∈ Icc (-Z) Z, ‖(wB a ν P c₀ Z F t : ℂ) * h t‖ ≤ 2 * uVec t * ‖h t‖ := by
    intro t ht; obtain ⟨-, h0, h2⟩ := B.wB_bounds ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hκ : (0 : ℝ) ≤ 2 * Real.exp a * εE := by have := B.hεE; positivity
  have hfb := trans_fuel_block (a := a) (ν := ν) (μ := μ) (P := P) (c₀ := c₀) (z := z) (E := E)
    (K := Kn a ν P c₀ Z) (Z := Z) (δ := δ) (κ₀ := 2 * Real.exp a * εE) (Kz := C₀ + 1)
    (Qinf := Qinf) (ch := ch) (Hc := Hc) (u := u) (u₁ := u₁) (g := gaugeSrc a ν P c₀ F h) (h := h)
    (by linarith [B.ha]) B.hν1 B.hν2.le B.hμ0 B.hμ1 B.hKz1 B.hzre hzhi B.hP
    (Kn_pos B.hν0 B.hP0) B.hZ (by linarith [B.hc₀]) (by linarith [B.hZP, B.hZ0])
    B.hEc B.hE0 B.hQinf B.hEb B.hδ0 (by linarith [B.hδ]) B.hq B.hch B.hmass
    hu hu₁ hu2 hu12 hxu2 hrob hκ hHc
    (by rw [hσ]; exact hσc) (by rw [hσ]; exact hσs) (by rw [hσ]; exact hσb) hh η hη
  rw [hσ] at hfb
  refine hfb.trans ?_
  unfold transFuelD
  have hP := B.hP0
  have hX : ‖Hc‖ / P + a / P + 2 * Real.exp (-(Z / 2)) + 2 * Real.exp a * εE / P ≤
      ((4 * (C₀ + 1) + 36 * √(C₀ + 1) + 13) + 2) * a / P + a / P + 2 * Real.exp (-(Z / 2)) +
        2 * Real.exp a * εE / P := by
    linarith [div_le_div_of_nonneg_right hHcn hP.le]
  have hX0 : 0 ≤ ‖Hc‖ / P + a / P + 2 * Real.exp (-(Z / 2)) + 2 * Real.exp a * εE / P := by
    have := B.ha0; positivity
  exact fuel_factor (by positivity) (by positivity)
    (mul_nonneg (by linarith [B.hZ]) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) hX hX0

/-- Main term bound for `TransBlockHyp`. -/
lemma trans_block_main (B : TransBlockHyp a ν μ P c₀ Z δ C₀ Qinf ch εE z E F) {ur : ℝ → ℂ}
    (hurc : ContinuousOn ur (Ici 0)) {f h : ℝ → ℂ} (hf : Continuous f)
    (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0) (hh : Continuous h)
    (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0)
    (hfuel : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur η -
      idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z η‖ ≤
      transFuelD a P c₀ Z δ C₀ Qinf ch εE * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) :
    ‖(ν : ℂ) * (∫ x in Ioi 0, (ouW a x : ℂ) * (conj (gaugeSrc a ν P c₀ F f x) * ur x)) -
        ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t‖ ≤
      (2 * Real.sqrt (2 * Z) * transFuelD a P c₀ Z δ C₀ Qinf ch εE +
          9 * (9 * a * Z / (2 * P) + δ) * Crho) *
        Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
  have hZ0 := B.hZ0; have hZZ : -Z ≤ Z := by linarith
  rw [main_cov B.hν0 B.hP0 hZ0 B.xc_pos hfs ur]
  set cl : ℝ → ℝ := fun η => max (-Z) (min η Z) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclm : ∀ η, cl η ∈ Icc (-Z) Z := fun η =>
    ⟨le_max_left _ _, max_le hZZ (min_le_right _ _)⟩
  have hcle : ∀ η ∈ Icc (-Z) Z, cl η = η := fun η hη => by
    simp only [hcl]; rw [min_eq_left hη.2, max_eq_right hη.1]
  set w : ℝ → ℂ := fun η => fW a ν P c₀ (Kn a ν P c₀ Z) ur (cl η) with hwd
  have hwc : Continuous w := by
    have h1 := continuous_xof (P := P) (c₀ := c₀).comp hclc
    have h2 : Continuous fun η => ur (xof P c₀ (cl η)) :=
      hurc.comp_continuous h1 fun η => mem_Ici.mpr (by linarith [(B.xof_window (hclm η)).1, B.xc_pos])
    exact (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_natW'.comp h1))).mul h2
  have hI : ∫ η in (-Z)..Z, (wA a ν P c₀ Z F η : ℂ) * (conj (f η) *
      fW a ν P c₀ (Kn a ν P c₀ Z) ur η) =
      ∫ η in (-Z)..Z, (wA a ν P c₀ Z F η : ℂ) * (conj (f η) * w η) :=
    intervalIntegral.integral_congr fun η hη => by
      rw [uIcc_of_le hZZ] at hη; simp only [hwd, hcle η hη]
  rw [hI]
  set s := 9 * a * Z / (2 * P) + δ
  have hs0 : 0 ≤ s := by have := B.ha0; have := B.hP0; have := B.hδ0; positivity
  have hσc : Continuous fun t => (wB a ν P c₀ Z F t : ℂ) * h t :=
    (Complex.continuous_ofReal.comp (continuous_wB B.hFc)).mul hh
  have hσs : ∀ t, t ∉ Icc (-Z) Z → (wB a ν P c₀ Z F t : ℂ) * h t = 0 :=
    fun t ht => by rw [hhs t ht, mul_zero]
  have hW₀rep : ∀ η ∈ Icc (-Z) Z, idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z η =
      ∫ t in (-Z)..Z, (R0 η t : ℂ) * ((wB a ν P c₀ Z F t : ℂ) * h t) := fun η _ => by
    rw [idealSol_eq_integral hσs hZZ hσc η]
    exact integral_eq_interval_of_supp hZZ fun t ht => by rw [hσs t ht, mul_zero]
  have hD : ∀ t ∈ Icc (-Z) Z, ‖w t - idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z t‖ ≤
      transFuelD a P c₀ Z δ C₀ Qinf ch εE * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := fun t ht => by
    simp only [hwd, hcle t ht]; exact hfuel t ht
  exact (main_term_bound (Z := Z) (D := transFuelD a P c₀ Z δ C₀ Qinf ch εE *
      Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) (s := s) (f := f) (h := h) (w := w)
    (W₀ := idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z)
    (A := wA a ν P c₀ Z F) (B := wB a ν P c₀ Z F) hZ0 hf hh hwc (continuous_idealSol hσc)
    (continuous_wA B.hFc) (continuous_wB B.hFc) hs0 (by linarith [B.s_le])
    (fun t ht => (B.wA_bounds ht).1) (fun t ht => (B.wB_bounds ht).1)
    (fun t ht => ⟨(B.wA_bounds ht).2.1, (B.wA_bounds ht).2.2⟩) hD hW₀rep).trans (le_of_eq (by ring))

/-- Fuel ends bounds for `TransBlockHyp`. -/
lemma trans_fW_ends (B : TransBlockHyp a ν μ P c₀ Z δ C₀ Qinf ch εE z E F)
    {u h : ℝ → ℂ} (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0)
    (hfuel : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η -
      idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z η‖ ≤
      transFuelD a P c₀ Z δ C₀ Qinf ch εE * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) :
    (∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η‖ ≤
      (6 * (1 + Z) * Real.sqrt Crho + transFuelD a P c₀ Z δ C₀ Qinf ch εE) *
        Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) ∧
    ‖fW a ν P c₀ (Kn a ν P c₀ Z) u (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t‖ ≤
      (transFuelD a P c₀ Z δ C₀ Qinf ch εE + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv +
        (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) ∧
    ‖fW a ν P c₀ (Kn a ν P c₀ Z) u Z‖ ≤
      (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) +
        transFuelD a P c₀ Z δ C₀ Qinf ch εE) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
  have hZ0 := B.hZ0; have hZZ : -Z ≤ Z := by linarith
  set Hn := Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)
  set D := transFuelD a P c₀ Z δ C₀ Qinf ch εE
  set σ : ℝ → ℂ := fun t => (wB a ν P c₀ Z F t : ℂ) * h t with hσd
  have hσc : Continuous σ := (Complex.continuous_ofReal.comp (continuous_wB B.hFc)).mul hh
  have hσs : ∀ t, t ∉ Icc (-Z) Z → σ t = 0 := fun t ht => by simp only [hσd]; rw [hhs t ht, mul_zero]
  have hσb : ∀ t ∈ Icc (-Z) Z, ‖σ t‖ ≤ 2 * uVec t * ‖h t‖ := fun t ht => by
    obtain ⟨-, h0, h2⟩ := B.wB_bounds ht
    simp only [hσd]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  obtain ⟨hJ, hR⟩ := idealSol_bounds hZ0 hσc hσs hh hσb
  refine ⟨fun η hη => ?_, ?_, ?_⟩
  · calc ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η‖ ≤ ‖idealSol σ (-Z) Z η‖ +
          ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η - idealSol σ (-Z) Z η‖ := norm_le_insert' _ _
      _ ≤ 6 * (1 + Z) * Real.sqrt Crho * Hn + D * Hn := add_le_add (hJ η hη) (hfuel η hη)
      _ = _ := by ring
  · have hid : idealSol σ (-Z) Z (-Z) = (uMinus (-Z) : ℂ) *
        ∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t := by
      unfold idealSol zeroGreenL zeroGreenR
      rw [intervalIntegral.integral_same, mul_zero, zero_add]
    have hum := uMinus_cold (Z := Z) (by linarith [B.hZ])
    have hu1 := (uMinus_bounds (-Z)).1
    have hcI : Continuous fun t => (innerTheta t : ℂ) * σ t :=
      (Complex.continuous_ofReal.comp continuous_innerTheta).mul hσc
    have hcV : Continuous fun t => (vVec t : ℂ) * h t :=
      (Complex.continuous_ofReal.comp continuous_vVec).mul hh
    have hdiff : idealSol σ (-Z) Z (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t =
        ((uMinus (-Z) - 1 : ℝ) : ℂ) * (∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t) +
          ∫ t in (-Z)..Z, ((innerTheta t * (wB a ν P c₀ Z F t - uVec t) : ℝ) : ℂ) * h t := by
      rw [hid]
      have e3 : (∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t =
          ∫ t in (-Z)..Z, ((innerTheta t * (wB a ν P c₀ Z F t - uVec t) : ℝ) : ℂ) * h t := by
        rw [← intervalIntegral.integral_sub (hcI.intervalIntegrable _ _) (hcV.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [hσd, vVec]; push_cast; unfold uVec; ring
      calc (uMinus (-Z) : ℂ) * (∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t) -
            ∫ t in (-Z)..Z, (vVec t : ℂ) * h t
          = ((uMinus (-Z) - 1 : ℝ) : ℂ) * (∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t) +
              ((∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t) := by
            push_cast; ring
        _ = _ := by rw [e3]
    have hb1 : ‖∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t‖ ≤ 2 * Real.sqrt Cvv * Hn := by
      have e : ∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t =
          ∫ t in (-Z)..Z, ((innerTheta t * wB a ν P c₀ Z F t : ℝ) : ℂ) * h t :=
        intervalIntegral.integral_congr fun t _ => by simp only [hσd]; push_cast; ring
      rw [e]
      refine (norm_integral_le_of_le (g := fun t => 2 * vVec t) hZZ (fun t ht => ?_)
        ((Complex.continuous_ofReal.comp (continuous_innerTheta.mul
            (continuous_wB B.hFc))).mul hh).continuousOn
        ((continuous_const.mul continuous_vVec).mul (continuous_norm.comp hh)).continuousOn).trans ?_
      · obtain ⟨-, h0, h2⟩ := B.wB_bounds ht
        dsimp only [Function.comp_apply, Pi.mul_apply]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (innerTheta_pos t).le h0)]
        unfold vVec
        calc innerTheta t * wB a ν P c₀ Z F t ≤ innerTheta t * (2 * uVec t) :=
              mul_le_mul_of_nonneg_left h2 (innerTheta_pos t).le
          _ = 2 * (innerTheta t * Real.sqrt (thV t)) := by unfold uVec; ring
      · rw [intervalIntegral.integral_congr (g := fun t => 2 * (vVec t * ‖h t‖))
            (fun t _ => by ring), intervalIntegral.integral_const_mul]
        linarith [integral_vVec_norm_le hZ0 hh]
    have hb2 : ‖∫ t in (-Z)..Z, ((innerTheta t * (wB a ν P c₀ Z F t - uVec t) : ℝ) : ℂ) * h t‖ ≤
        (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv * Hn := by
      refine (norm_integral_le_of_le (g := fun t => (9 * a * Z / (2 * P) + δ) * vVec t) hZZ
        (fun t ht => ?_)
        ((Complex.continuous_ofReal.comp (continuous_innerTheta.mul
          ((continuous_wB B.hFc).sub continuous_uVec))).mul hh).continuousOn
        ((continuous_const.mul continuous_vVec).mul (continuous_norm.comp hh)).continuousOn).trans ?_
      · obtain ⟨h1, -, -⟩ := B.wB_bounds ht
        dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (innerTheta_pos t)]
        unfold vVec
        calc innerTheta t * |wB a ν P c₀ Z F t - uVec t| ≤
              innerTheta t * ((9 * a * Z / (2 * P) + δ) * uVec t) :=
              mul_le_mul_of_nonneg_left h1 (innerTheta_pos t).le
          _ = _ := by unfold uVec; ring
      · rw [intervalIntegral.integral_congr (g := fun t => (9 * a * Z / (2 * P) + δ) *
          (vVec t * ‖h t‖)) (fun t _ => by ring), intervalIntegral.integral_const_mul]
        have hs0 : 0 ≤ 9 * a * Z / (2 * P) + δ := by
          have := B.ha0; have := B.hP0; have := B.hδ0; positivity
        calc (9 * a * Z / (2 * P) + δ) * ∫ t in (-Z)..Z, vVec t * ‖h t‖ ≤
            (9 * a * Z / (2 * P) + δ) * (Real.sqrt Cvv * Hn) :=
            mul_le_mul_of_nonneg_left (integral_vVec_norm_le hZ0 hh) hs0
          _ = _ := by ring
    have hum0 : 0 ≤ uMinus (-Z) - 1 := by linarith
    have hum1 : uMinus (-Z) - 1 ≤ (2 + Z) * Real.exp (-(Z / 2)) := by linarith [hum.2.2]
    calc ‖fW a ν P c₀ (Kn a ν P c₀ Z) u (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t‖
        ≤ ‖fW a ν P c₀ (Kn a ν P c₀ Z) u (-Z) - idealSol σ (-Z) Z (-Z)‖ +
            ‖idealSol σ (-Z) Z (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ D * Hn + ((uMinus (-Z) - 1) * (2 * Real.sqrt Cvv * Hn) +
            (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv * Hn) := by
          refine add_le_add (hfuel (-Z) ⟨le_rfl, hZZ⟩) ?_
          rw [hdiff]
          refine (norm_add_le _ _).trans (add_le_add ?_ hb2)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hum0]
          exact mul_le_mul_of_nonneg_left hb1 hum0
      _ ≤ D * Hn + ((2 + Z) * Real.exp (-(Z / 2)) * (2 * Real.sqrt Cvv * Hn) +
            (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv * Hn) := by
          have : 0 ≤ 2 * Real.sqrt Cvv * Hn := by positivity
          nlinarith
      _ = _ := by ring
  · calc ‖fW a ν P c₀ (Kn a ν P c₀ Z) u Z‖ ≤ ‖idealSol σ (-Z) Z Z‖ +
          ‖fW a ν P c₀ (Kn a ν P c₀ Z) u Z - idealSol σ (-Z) Z Z‖ := norm_le_insert' _ _
      _ ≤ 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) * Hn + D * Hn :=
          add_le_add (hR Z le_rfl) (hfuel Z ⟨hZZ, le_rfl⟩)
      _ = _ := by ring

end TransHelpers

/-! ### The transition block estimate (`trans_block_core`) -/

section TransBlock

variable {a ν P c₀ Z δ C₀ Qinf ch εE : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

private lemma trans_deriv_const_le {a Kz x R : ℝ} (ha : 0 < a) (_hKz : 0 ≤ Kz) (hx : 1 / 2 ≤ x)
    (hR0 : 0 < R) (hR : √R ≤ √Kz * a) :
    2 * R / (a * x) * (6 / √R) ≤ 24 * √Kz := by
  have hs0 : 0 < √R := Real.sqrt_pos.mpr hR0
  have hsq : √R * √R = R := Real.mul_self_sqrt hR0.le
  have hx0 : 0 < x := by linarith
  have e : 2 * R / (a * x) * (6 / √R) = 12 * √R / (a * x) := by
    field_simp [hs0.ne', ha.ne', hx0.ne']
    nlinarith [hsq]
  rw [e, div_le_iff₀ (mul_pos ha hx0)]
  have h1 : 12 * √Kz * a ≤ 24 * √Kz * (a * x) := by
    have : 0 ≤ 24 * √Kz * a := by positivity
    nlinarith
  linarith [hR, h1]

set_option maxHeartbeats 4000000 in
/-- **The block estimate of Theorem `transv4:theorem`** (`J × J` pairing):
for continuous `f, h` supported in `[-Z, Z]`, under `TransBlockHyp`,
`‖⟨f, Š_z h⟩ - ⟨f, S₀ h⟩ - c_out(z)⟨v, h⟩⟨f, u⟩‖ ≤ transBlockErr · ‖f‖ ‖h‖`. -/
theorem trans_block_core (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : TransBlockHyp a ν Pr.μ P c₀ Z δ C₀ Qinf ch εE z Pr.E Pr.F)
    {f h : ℝ → ℂ} (hf : Continuous f) (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0)
    (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0) :
    ‖⟪toL2 hf hfs, conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm
        (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) (toL2 hh hhs)⟫_ℂ -
      ⟪toL2 hf hfs, thresholdOp (toL2 hh hhs)⟫_ℂ -
      cOut a ν Pr.μ z * (⟪vL, toL2 hh hhs⟫_ℂ * ⟪toL2 hf hfs, uL⟫_ℂ)‖ ≤
      transBlockErr a P c₀ Z δ C₀ Qinf ch εE * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ := by
  have hν := B.hν0; have hP0 := B.hP0; have hZ0 := B.hZ0; have hZZ : -Z ≤ Z := by linarith
  have ha9 := B.ha; have hεE := B.hεE; have hKz1 := B.hKz1
  set Kz := C₀ + 1 with hKzd
  set BM := 4 * Kz + 36 * √Kz + 13 with hBMd
  have hre' : -((1 / 16 : ℝ) * a) ≤ z.re := by linarith [B.hzre]
  obtain ⟨-, hzlo, hzhi, -, -, hz0, -, h4c, h4a, hR576⟩ :=
    trans_region_facts (by linarith) hν1 hν2 (by norm_num) (by norm_num) B.hC₀ hre' B.hM B.hC
  obtain ⟨hEv, hRob, ⟨gm, gm1, gm2, hm, hm1, hgode, hgnz, hrec, hgU, hden, hlip⟩, -, hc1⟩ :=
    trans_outer_package ha9 hν1 hν2 B.hμ0 B.hμ1 B.hC₀ B.hzre B.hM B.hC
  set μ := Pr.μ with hμd
  set Sr := Pr.Sr hν with hSrd
  set U := gaugeU (a := a) (c₀ := c₀) hP0 with hUd
  set fL := toL2 hf hfs with hfLd
  set hL := toL2 hh hhs with hhLd
  set Fv := Sr.op (U.symm fL) with hFvd
  set Gv := Sr.op (U.symm hL) with hGvd
  set xc := xof P c₀ (-Z) with hxcd
  set xZ := xof P c₀ Z with hxZd
  set Fr : ℝ → ℂ := gaugeSrc a ν P c₀ Pr.F f with hFrd
  set Gr : ℝ → ℂ := gaugeSrc a ν P c₀ Pr.F h with hGrd
  have hZP' : c₀ - P / 2 < -Z := by linarith [B.hZP, B.hc₀, le_abs_self c₀]
  have hFF : (Fv : ℝ → ℂ) =ᵐ[ouMeasure a] Fr := sr_gauge_ae (a := a) hP0 Sr hf hfs hZP'
  have hGG : (Gv : ℝ → ℂ) =ᵐ[ouMeasure a] Gr := sr_gauge_ae (a := a) hP0 Sr hh hhs hZP'
  have hxc34 : 3 / 4 ≤ xc := B.xc_ge34
  have hxc12 : 1 / 2 ≤ xc := B.xc_ge
  have hxc0 : 0 < xc := B.xc_pos
  have hxc1 : xc ≤ 1 := B.xc_le
  have hfv : ∀ t, t ∉ Ioo (-Z) Z → f t = 0 := fun t ht => vanish_closed hf hfs ht
  have hhv : ∀ t, t ∉ Ioo (-Z) Z → h t = 0 := fun t ht => vanish_closed hh hhs ht
  have hFr0 : ∀ x ∈ Icc 0 xc, Fr x = 0 := fun x hx => B.gaugeSrc_zero_out hfv (Or.inl hx.2)
  have hGr0 : ∀ x ∈ Icc 0 xc, Gr x = 0 := fun x hx => B.gaugeSrc_zero_out hhv (Or.inl hx.2)
  have hFrZ : ∀ x, xZ ≤ x → Fr x = 0 := fun x hx => B.gaugeSrc_zero_out hfv (Or.inr hx)
  have hGrZ : ∀ x, xZ ≤ x → Gr x = 0 := fun x hx => B.gaugeSrc_zero_out hhv (Or.inr hx)
  have hFrc : Continuous Fr := continuous_gaugeSrc B.hFc hf
  have hGrc : Continuous Gr := continuous_gaugeSrc B.hFc hh
  -- zone identity
  have htr := inner_conjU_schur U Sr Pr.ME (Γ z) (Φ z) fL hL
  have hVE : ∀ x, Pr.Vm.f x = μ - Pr.ME.f x := fun _ => rfl
  have hVm' : ∀ x, Pr.Vm.f x = μ - Pr.E x := fun _ => rfl
  have hVc : Continuous Pr.Vm.f := continuous_const.sub B.hEc
  have hzone := zone_identity ha hν1 hν2.le hVE hVc B.hEc HΓ HΦ hzΓ hzΓ' hzΦ (G := Gv) (F := Fv)
    hGrc.continuousOn hGG hFrc.continuousOn hFF hxc0 hGr0 hFr0
  -- domain elements
  set u : ouDomain ha := ⟨Φ z Gv, HΦ.mem z hzΦ Gv⟩ with hud
  set φ : ouDomain ha := ⟨Γ (conj z) Fv, HΓ.mem _ hzΓ' Fv⟩ with hφd
  have huG : z • (u : 𝓗) - commonLin ha hν1 hν2.le Pr.Vm u = Gv := HΦ.right z hzΦ Gv
  have hφF : conj z • (φ : 𝓗) - ouGenLin ha φ = Fv := HΓ.right _ hzΓ' Fv
  set ur : ℝ → ℂ := ouRep ha (Φ z Gv)
  set ud : ℝ → ℂ := ouRepD ha (Φ z Gv)
  set φr : ℝ → ℂ := ouRep ha (Γ (conj z) Fv)
  set φd : ℝ → ℂ := ouRepD ha (Γ (conj z) Fv)
  have hrepu := ouRep_spec ha (mem_formDomain_of_ouDomain ha u)
  have hdomu := ouRep_domain ha u
  have hurc : ContinuousOn ur (Ici 0) := hrepu.1
  have hurae : ((Φ z Gv : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] ur := hrepu.2.1
  have hurd' : ∀ x, 0 < x → HasDerivAt ur (ud x) x := hdomu.2.2.1
  have hsq := domain_sq_facts ha u hxc0.le
  have hu₁ : ∀ x, 0 < x → HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x +
      (z - μ + Pr.E x) * ur x - Gr x)) x :=
    fun x hx => fuel_sol_classical ha hν1 hν2.le hVm' hVc u huG hGrc.continuousOn hGG hx
  -- cold Robin condition via `fuel_cold_robin_trans` and `transition_robin`
  have hVx := hEv xc ⟨hxc0.le, hxc1⟩
  set Hν : ℂ := evenV ν a (z - a - μ) xc + ((a * xc / ν : ℝ) : ℂ) with hHνd
  have hrob : ‖ud xc - Hν * ur xc‖ ≤ 2 * Real.exp a * εE * ‖ur xc‖ := by
    have hε1 : εE ≤ 1 := by
      have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha.le
      nlinarith [B.hεEa, mul_le_mul_of_nonneg_right h1 hεE]
    exact fuel_cold_robin_trans ha ha9 hν1 hν2.le B.hμ0 B.hμ1 B.hzre hR576 hVm' hVc B.hEc
      B.hE0 u huG hGrc.continuousOn hGG hxc0 hxc1 hεE hε1 hGr0 B.hcold
  have hRobx := hRob xc ⟨hxc34, hxc1⟩
  have hHc : 2 * Real.exp a * εE + a * xc / (2 * ν) ≤ Hν.re := by
    have hsplit : Hν.re - a * xc / (2 * ν) =
        (evenV ν a (z - a - μ) xc + ((a * xc / (2 * ν) : ℝ) : ℂ)).re := by
      simp only [hHνd, Complex.add_re, Complex.ofReal_re]; ring
    linarith [hRobx.1, B.hεEa]
  have hHcn : ‖Hν‖ ≤ (BM + 2) * a := by
    rw [hHνd]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : a * xc / ν ≤ 2 * a := by rw [div_le_iff₀ hν]; nlinarith
    linarith [hVx.2.2.1]
  -- fuel comparison
  have hfuel := trans_block_fuel B hh hhs hurd' hu₁ hsq.1 hsq.2.1 hsq.2.2 hrob hHc hHcn
  set Fn := Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) with hFnd
  set Hn := Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) with hHnd
  have hFn0 : 0 ≤ Fn := Real.sqrt_nonneg _; have hHn0 : 0 ≤ Hn := Real.sqrt_nonneg _
  set D := transFuelD a P c₀ Z δ C₀ Qinf ch εE with hDd
  have hD0 : 0 ≤ D := transFuelD_nonneg B
  set W := 6 * (1 + Z) * Real.sqrt Crho with hWd
  set s := 9 * a * Z / (2 * P) + δ with hsd
  set Rz := 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) with hRzd
  -- main term and norms
  have hinner : ⟪Fv, Φ z Gv⟫_ℂ = ∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x) :=
    inner_eq_setIntegral Fv (Φ z Gv) hFF hurae
  have hmainb := trans_block_main B hurc hf hfs hh hhs hfuel
  have hthr := inner_toL2_threshold hZZ hf hfs hh hhs
  have hvh := inner_vL_toL2 hZZ hh hhs
  have huf := inner_toL2_uL hZZ hf hfs
  have hFnL : ‖fL‖ = Fn := norm_toL2 hZZ hf hfs
  have hHnL : ‖hL‖ = Hn := norm_toL2 hZZ hh hhs
  have hsrc : Continuous fun x => Real.sqrt (ν⁻¹ * Pr.F x) := (continuous_const.mul B.hFc).sqrt
  have hNF : ‖Fv‖ ≤ 5 / 4 * P * Fn :=
    gauge_src_norm hP0 hZ0 hxc0 (sr := fun x => Real.sqrt (ν⁻¹ * Pr.F x)) (f := f) hFF
      (fun x hx => B.src_arg_out hfs hx) hf hsrc (fun η hη => B.sr_le hη)
  have hNG : ‖Gv‖ ≤ 5 / 4 * P * Hn :=
    gauge_src_norm hP0 hZ0 hxc0 (sr := fun x => Real.sqrt (ν⁻¹ * Pr.F x)) (f := h) hGG
      (fun x hx => B.src_arg_out hhs hx) hh hsrc (fun η hη => B.sr_le hη)
  -- rank-one algebra
  obtain ⟨hY, hY₁, hYnz, hYY, -, hY2, hY12⟩ := recY_facts (z := z) ha
    (M := (4 * Kz + 1) * a) (by positivity) hm hm1 hgode hgnz hgU hxc12
  have htrd := thermal_rank_data ha φ hφF hFrc.continuousOn hFF hxc0 hFr0 (X₀ := xZ)
    (fun x hx => hFrZ x hx.le) hxc1 hVx.2.1
    (Y := fun x => (Real.exp (a * x ^ 2 / 2) : ℂ) * gm x)
    (Y₁ := fun x => (Real.exp (a * x ^ 2 / 2) : ℂ) * (gm1 x + ((a * x : ℝ) : ℂ) * gm x))
    (fun x _ => hY x) (fun x hx => hY₁ x (le_trans hxc12 hx)) hY2 hY12
  obtain ⟨-, hφdc, hIYe⟩ := htrd
  set Yc : ℂ := (Real.exp (a * xc ^ 2 / 2) : ℂ) * gm xc
  set Y₁c : ℂ := (Real.exp (a * xc ^ 2 / 2) : ℂ) * (gm1 xc + ((a * xc : ℝ) : ℂ) * gm xc)
  set IY : ℂ := ∫ x in Ioi xc, (ouW a x : ℂ) * ((Real.exp (a * x ^ 2 / 2) : ℂ) * gm x * conj (Fr x))
  set AfI : ℂ := ∫ η in (-Z)..Z, (rG ν P c₀ Pr.F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))
  have hIYcov : IY = (Real.sqrt P : ℂ) * AfI := B.IY_cov hf hfs gm
  have hρ : freeH1 1 a (z - a) xc / freeH 1 a (z - a) xc =
      evenV 1 a (z - a) xc + ((a * xc : ℝ) : ℂ) := by
    rw [freeH1_div_freeH one_pos hVx.2.1, div_one]; rfl
  have hH : (ν : ℂ) * Hν = (ν : ℂ) * evenV ν a (z - a - μ) xc + ((a * xc : ℝ) : ℂ) := by
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    rw [hHνd]; push_cast; field_simp
  have hVU : evenV 1 a (z - a) xc - gm1 xc / gm xc ≠ 0 := by
    have := hden xc ⟨hxc34, hxc1⟩; intro h0; rw [h0, norm_zero] at this; linarith
  have hrank := rank_algebra (ν' := (ν : ℂ)) (m := (ouW a xc : ℂ)) (φc := conj (φr xc))
    (φdc := conj (φd xc)) (uc := ur xc) (udc := ud xc) (Hν := Hν)
    (Vν := evenV ν a (z - a - μ) xc) (V₁ := evenV 1 a (z - a) xc) (U := gm1 xc / gm xc)
    (Yc := Yc) (Y₁c := Y₁c) (IY := IY) (du := ud xc - Hν * ur xc) (axc := ((a * xc : ℝ) : ℂ))
    hφdc (by ring) hρ hH (hYY xc) hIYe (hYnz xc) hVU
  have hRW := rank_W (ν := ν) (P := P) (a := a) (xc := xc) (uc := ur xc) (hgnz xc) hIYcov
  have hWl := B.fW_left ur
  set ĉ := chatC a ν μ z gm gm1 xc
  set Wl := fW a ν P c₀ (Kn a ν P c₀ Z) ur (-Z)
  set Af := AfI / gY a gm xc
  set κt := (ν : ℂ) * ((ouW a xc : ℂ) * conj (φr xc) * (ud xc - Hν * ur xc))
  have hT : (ν : ℂ) * ((ouW a xc : ℂ) * (conj (φr xc) * ud xc - ur xc * conj (φd xc))) -
      (1 - (ν : ℂ)) * ((a * xc : ℝ) : ℂ) * (ouW a xc : ℂ) * conj (φr xc) * ur xc =
      ĉ * Wl * Af + κt := by
    rw [hrank]
    have e1 : (ν : ℂ) * ur xc * ((evenV ν a (z - a - μ) xc - evenV 1 a (z - a) xc) /
        (evenV 1 a (z - a) xc - gm1 xc / gm xc)) * (IY / Yc) =
        ĉ * ((ν : ℂ) * ur xc * (IY / Yc)) := by unfold ĉ chatC; ring
    rw [e1, hRW, hWl, ← hxcd]
    unfold Af gY
    ring
  have hcast : (((1 - ν) * a * xc : ℝ) : ℂ) = (1 - (ν : ℂ)) * ((a * xc : ℝ) : ℂ) := by
    push_cast; ring
  set Vh := ∫ t in (-Z)..Z, (vVec t : ℂ) * h t
  set Uf := ∫ t in (-Z)..Z, conj (f t) * (uVec t : ℂ)
  set Cd := ∫ x in (0 : ℝ)..xc, (ouW a x : ℂ) * (conj (φr x) * ((Pr.ME.f x : ℂ) * ur x))
  set Ht := ∫ x in Ioi xc, (ouW a x : ℂ) * (ur x *
      ((((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (φr x) -
        ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (φd x) -
          (a : ℂ) * (x : ℂ) * conj (φr x))))
  set Mn := (ν : ℂ) * (∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x)) -
      ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t
  set Rk := ĉ * Wl * Af - cOut a ν μ z * (Vh * Uf)
  rw [htr, hzone, hinner, hthr, hvh, huf, hFnL, hHnL]
  have hdecomp : (ν : ℂ) * (∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x)) +
      (ν : ℂ) * ((ouW a xc : ℂ) * (conj (φr xc) * ud xc - ur xc * conj (φd xc))) -
      (((1 - ν) * a * xc : ℝ) : ℂ) * (ouW a xc : ℂ) * conj (φr xc) * ur xc - Cd + Ht -
      (∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t) -
      cOut a ν μ z * (Vh * Uf) = Mn + Rk + κt - Cd + Ht := by
    linear_combination hT - ((ouW a xc : ℂ) * conj (φr xc) * ur xc) * hcast
  rw [hdecomp]
  refine (norm_five _ _ _ _ _).trans ?_
  -- 1. Rank-one bound
  obtain ⟨hWall, hWV, hWZ⟩ := trans_fW_ends B hh hhs hfuel
  have hWl' : ‖Wl‖ ≤ (W + D) * Hn := hWall (-Z) ⟨le_rfl, hZZ⟩
  have hVh : ‖Vh‖ ≤ Real.sqrt Cvv * Hn := norm_vh_le hZ0 hh
  obtain ⟨hA, hAU⟩ := B.Af_bounds hm hgnz hgU hf
  have hĉ : ‖ĉ - cOut a ν μ z‖ ≤ 840 * BM ^ 3 * a * (Z + |c₀|) / P := by
    refine (hlip xc ⟨hxc34, hxc1⟩).trans ?_
    calc 840 * BM ^ 3 * a * (1 - xc) ≤ 840 * BM ^ 3 * a * ((Z + |c₀|) / P) :=
          mul_le_mul_of_nonneg_left B.one_sub_xc (by positivity)
      _ = 840 * BM ^ 3 * a * (Z + |c₀|) / P := by ring
  have hrkb := rank_bound_G hĉ hc1 (by norm_num) hWl' hWV hVh (by linarith : ‖Af‖ ≤ 3 * Fn) hAU
    hFn0 hHn0 (Real.sqrt_nonneg _)
  -- 2. Cold Robin defect
  have hw8 : -(a / 8) ≤ (conj z).re := by rw [Complex.conj_re]; linarith [B.hzre]
  have hw0 : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
  have hwR : 4 * a ≤ ‖conj z‖ := by rw [Complex.norm_conj]; exact h4a
  have hφc : Real.exp (-(a * xc ^ 2) / 4) * ‖φr xc‖ ≤ 3 * ‖Fv‖ := by
    have := therm_sup_rep_gen ha (by linarith) φ hφF hw8 (ρ := 1) one_pos le_rfl
      (by rw [one_mul, Complex.norm_conj]; linarith) hxc0.le
    rwa [div_one] at this
  have hκb : ‖κt‖ ≤ 5 * Real.sqrt P * (2 * Real.exp a * εE) * (W + D) * Fn * Hn :=
    block_kappa_bound hν hP0 hφc hNF hrob (by positivity) hWl hWl' hFn0
  -- 3. Cold integral
  have hφn : ‖(φ : 𝓗)‖ ≤ 2 / a * ‖Fv‖ := by
    have h1 := therm_norm_gen ha φ hφF hw8 hw0
    rw [Complex.norm_conj] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    calc ‖(φ : 𝓗)‖ * a ≤ ‖z‖ * ‖(φ : 𝓗)‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ 2 * ‖Fv‖ := h1
  have hΦn : ‖Φ z‖ ≤ 4 / ‖z‖ := by
    have hVμ : ∀ x, Pr.Vm.f x ≤ μ := fun x => by show μ - Pr.E x ≤ μ; linarith [B.hE0 x]
    exact (trans_fuel_global (ha := ha) (hν1 := hν1) (hν2 := hν2.le) (V := Pr.Vm.f)
      (hV := Pr.Vm.meas) (K := Pr.Vm.K) (hK0 := Pr.Vm.K0) (hK := Pr.Vm.bound) (μ := μ)
      hVμ (by linarith [B.hμ1]) (c := 1 / 16) (by norm_num) hre' h4c (Φ z)
      (HΦ.mem z hzΦ) (HΦ.right z hzΦ)).1
  have hun : ‖(u : 𝓗)‖ ≤ 4 / a * ‖Gv‖ := by
    have h1 : ‖(u : 𝓗)‖ ≤ ‖Φ z‖ * ‖Gv‖ := (Φ z).le_opNorm Gv
    have h4 : 4 / ‖z‖ ≤ 4 / a := div_le_div_of_nonneg_left (by norm_num) ha (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right (hΦn.trans h4) (norm_nonneg _))
  have hcoldb : ‖Cd‖ ≤ 15 * εE * P ^ 2 * Fn * Hn := by
    have h1 := block_cold ha hxc0 B.hEc B.hE0 B.hcold φ u
    have hφb : ‖(φ : 𝓗)‖ ≤ 3 * P * Fn := by
      calc ‖(φ : 𝓗)‖ ≤ 2 / a * (5 / 4 * P * Fn) := hφn.trans (mul_le_mul_of_nonneg_left hNF (by positivity))
        _ ≤ 3 * P * Fn := by
            have : 2 / a ≤ 1 := by rw [div_le_one ha]; linarith
            have : 0 ≤ P * Fn := by positivity
            nlinarith
    have hub : ‖(u : 𝓗)‖ ≤ 5 * P * Hn := by
      calc ‖(u : 𝓗)‖ ≤ 4 / a * (5 / 4 * P * Hn) := hun.trans (mul_le_mul_of_nonneg_left hNG (by positivity))
        _ ≤ 5 * P * Hn := by
            have : 4 / a ≤ 1 := by rw [div_le_one ha]; linarith
            have : 0 ≤ P * Hn := by positivity
            nlinarith
    calc ‖Cd‖ ≤ εE * ‖(φ : 𝓗)‖ * ‖(u : 𝓗)‖ := h1
      _ ≤ εE * (3 * P * Fn) * (5 * P * Hn) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hφb hεE) hub (norm_nonneg _) (by positivity)
      _ = 15 * εE * P ^ 2 * Fn * Hn := by ring
  -- 4. Hot remainder via `l1_window_le`, `therm_point_L1_trans`, `therm_deriv_L1`
  have hmono := trans_fuel_far_gauge B hurd' hu₁ hGrZ hsq.1 hsq.2.1 hsq.2.2
  have hxcZ : xc ≤ xZ := le_trans hxc1 B.xZ_ge
  obtain ⟨hFint, hL1⟩ := l1_window_le Fv hFF hFrc hxc0 hxcZ fun x hx hxn => by
    rcases not_and_or.mp hxn with h | h
    · exact hFr0 x ⟨hx.le, (lt_of_not_ge h).le⟩
    · exact hFrZ x (lt_of_not_ge h).le
  rw [B.xZ_sub_xc] at hL1
  set L1 := ∫ t in Ioi 0, Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖
  have hL10 : 0 ≤ L1 := setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity
  have hpt : ∀ x, 0 ≤ x → Real.exp (-(a * x ^ 2) / 4) * ‖φr x‖ ≤ 6 / √‖z‖ * L1 := fun x hx => by
    have hn : ‖conjRep ha (φ : 𝓗) x‖ = Real.exp (-(a * x ^ 2) / 4) * ‖φr x‖ := by
      unfold conjRep; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← hn]
    have := therm_point_L1_trans ha φ hφF hFF hw8 hw0 hwR hFint hx
    rwa [Complex.norm_conj] at this
  have hsz : √‖z‖ ≤ √Kz * a := by
    have h1 : √‖z‖ ≤ √(Kz * a ^ 2) := Real.sqrt_le_sqrt hzhi
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le] at h1
  have hsz1 : 1 ≤ √‖z‖ := by
    rw [Real.one_le_sqrt]; linarith only [ha9, h4a]
  have hzpos : 0 < ‖z‖ := by linarith only [ha9, h4a]
  have hder : ∀ x, 1 / 2 ≤ x →
      Real.exp (-(a * x ^ 2) / 4) * ‖φd x‖ ≤ (24 * √Kz + 1) * L1 := by
    intro x hx
    have h := therm_deriv_L1 ha φ hφF hFF hFrc.continuousOn hFint (K := 6 / √‖z‖ * L1) (L := L1)
      (fun t ht => hpt t ht.le) le_rfl (by linarith only [hx])
    refine h.trans ?_
    rw [Complex.norm_conj]
    have h2 : 2 * ‖z‖ / (a * x) * (6 / √‖z‖) ≤ 24 * √Kz :=
      trans_deriv_const_le ha (by linarith only [hKz1]) hx hzpos hsz
    calc 2 * ‖z‖ / (a * x) * (6 / √‖z‖ * L1) + L1
        = (2 * ‖z‖ / (a * x) * (6 / √‖z‖) + 1) * L1 := by ring
      _ ≤ (24 * √Kz + 1) * L1 := mul_le_mul_of_nonneg_right (by linarith only [h2]) hL10
  set NF := (3 * √Kz + 2) * L1
  have hNF0 : 0 ≤ NF := by positivity
  have hφ1 : ∀ x, xc ≤ x → Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 * NF :=
    fun x hx => (hpt x (le_trans hxc0.le hx)).trans (by
      have h6 : 6 / √‖z‖ ≤ 6 := div_le_self (by norm_num) hsz1
      have hKL : 0 ≤ √Kz * L1 := by positivity
      calc 6 / √‖z‖ * L1 ≤ 6 * L1 := mul_le_mul_of_nonneg_right h6 hL10
        _ ≤ 3 * NF := by simp only [NF]; linarith only [hKL])
  have hφ2 : ∀ x, xc ≤ x → Real.exp (-(a * x ^ 2) / 4) * ‖ouRepD ha φ x‖ ≤ 9 * NF :=
    fun x hx => (hder x (le_trans hxc12 hx)).trans (by
      have hKL : 0 ≤ √Kz * L1 := by positivity
      simp only [NF]; linarith only [hKL, hL10])
  have hhot0 := trans_hot_term_NF B ha φ hNF0 hφ1 hφ2 hHn0 (by positivity : (0 : ℝ) ≤ W + D)
    (by positivity : (0 : ℝ) ≤ Rz + D) (hurc.mono (Ici_subset_Ici.mpr hxc0.le)) hmono
    (fun η hη => hWall η hη) hWZ
  have hL1' : L1 ≤ 5 / 4 * Real.sqrt (2 * Z) * Real.sqrt P * Fn := by
    refine hL1.trans ?_
    rw [Real.sqrt_div' _ hP0.le]
    calc Real.sqrt (2 * Z) / Real.sqrt P * ‖Fv‖
        ≤ Real.sqrt (2 * Z) / Real.sqrt P * (5 / 4 * P * Fn) :=
          mul_le_mul_of_nonneg_left hNF (by positivity)
      _ = 5 / 4 * Real.sqrt (2 * Z) * Fn * (P / Real.sqrt P) := by ring
      _ = 5 / 4 * Real.sqrt (2 * Z) * Real.sqrt P * Fn := by rw [Real.div_sqrt]; ring
  have hNFb : NF ≤ 5 / 4 * (3 * √Kz + 2) * Real.sqrt (2 * Z) * Real.sqrt P * Fn := by
    calc NF = (3 * √Kz + 2) * L1 := rfl
      _ ≤ (3 * √Kz + 2) * (5 / 4 * Real.sqrt (2 * Z) * Real.sqrt P * Fn) :=
          mul_le_mul_of_nonneg_left hL1' (by positivity)
      _ = _ := by ring
  have hhotb : ‖Ht‖ ≤ 5 * (3 * Kz + 4) * (3 * √Kz + 2) * a ^ 2 * Real.sqrt (2 * Z) *
      (91 / 6 * Z * (W + D) / P + 28 / (a - 3 / 2) * (Rz + D)) * Fn * Hn := by
    refine hhot0.trans ?_
    have ha32 : 0 < a - 3 / 2 := by linarith only [ha9]
    have hsP0 : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP0).ne'
    have hP0' : P ≠ 0 := hP0.ne'
    have hT0 : 0 ≤ 91 / 6 * Z * (W + D) * Hn / (P * Real.sqrt P) +
        28 / (a - 3 / 2) * (Rz + D) * Hn / Real.sqrt P := by positivity
    calc (3 * Kz + 4) * a ^ 2 * NF * (91 / 6 * Z * (W + D) * Hn / (P * Real.sqrt P) +
          28 / (a - 3 / 2) * (Rz + D) * Hn / Real.sqrt P)
        ≤ (3 * Kz + 4) * a ^ 2 * (5 / 4 * (3 * √Kz + 2) * Real.sqrt (2 * Z) * Real.sqrt P * Fn) *
            (91 / 6 * Z * (W + D) * Hn / (P * Real.sqrt P) +
              28 / (a - 3 / 2) * (Rz + D) * Hn / Real.sqrt P) := by gcongr
      _ = 5 / 4 * (3 * Kz + 4) * (3 * √Kz + 2) * a ^ 2 * Real.sqrt (2 * Z) *
            (91 / 6 * Z * (W + D) / P + 28 / (a - 3 / 2) * (Rz + D)) * Fn * Hn := by
          field_simp
      _ ≤ 5 * (3 * Kz + 4) * (3 * √Kz + 2) * a ^ 2 * Real.sqrt (2 * Z) *
            (91 / 6 * Z * (W + D) / P + 28 / (a - 3 / 2) * (Rz + D)) * Fn * Hn := by
          have hnn : 0 ≤ (3 * Kz + 4) * (3 * √Kz + 2) * a ^ 2 * Real.sqrt (2 * Z) *
              (91 / 6 * Z * (W + D) / P + 28 / (a - 3 / 2) * (Rz + D)) * Fn * Hn := by positivity
          linarith only [hnn]
  refine (add_le_add (add_le_add (add_le_add (add_le_add hmainb hrkb) hκb) hcoldb) hhotb).trans
    (le_of_eq ?_)
  simp only [transBlockErr]
  ring

end TransBlock

end ThermoBlowup.TransRed
