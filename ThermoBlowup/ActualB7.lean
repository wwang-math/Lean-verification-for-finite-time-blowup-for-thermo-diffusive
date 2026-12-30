/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 7: the strip in the inner variable.

With `ξ(η) = 1 + (η - c₀)/P` (`stripX`), `s(η) = ς(ξ(η))`, `s'(η) = ς'(ξ(η))/P`:
* `strip_hasDerivAt_s`, `strip_hasDerivAt_s'`: the chain rule;
* `RowODE.eq_sigma_val`, `strip_ode`: `(directv4:eq:sigma-eta)`
  `s'' + ε̃s' - p̃s = F̃`, `ε̃ = (L - 2)aξ/P`, `p̃ = W(ξ)/P²`, `F̃ = F_ς(ξ)/P²`;
* `strip_p_bounds`: `1/400 ≤ p̃ ≤ 13` on `[20, η(2)]` ((H3)(i), `E ≤ νP²/2`);
* `strip_p_close`: `|p̃ - q(1 - ϑ)| ≤ 5a²/P² + δ(2 + ϑ_max + δ)` on the strip ((H2)).
-/
import ThermoBlowup.ActualB6

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

/-- The strip variable `ξ(η) = 1 + (η - c₀)/P`. -/
noncomputable def stripX (P η : ℝ) : ℝ := 1 + (η - innerC0) / P

lemma hasDerivAt_stripX (P η : ℝ) : HasDerivAt (stripX P) (1 / P) η := by
  have h := (((hasDerivAt_id' η).sub_const innerC0).div_const P).const_add 1
  unfold stripX
  convert h using 1

lemma stripX_eta (P η : ℝ) (hP : P ≠ 0) : innerC0 + P * (stripX P η - 1) = η := by
  unfold stripX; field_simp; ring

section StripODE

variable {a ν lam μ : ℝ} {E F u u' v v' : ℝ → ℝ}

/-- The second derivative of `ς = -u + ν⁻¹v` (`RowODE.hd2s`). -/
noncomputable def rowSig2 (a ν lam μ : ℝ) (E F u u' v v' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(ν⁻¹ * (lam * u x - ν⁻¹ * E x * v x - (μ - E x) * u x +
    (2 * ν - 1) * a * x * u' x + (1 - ν) * a * (a * x ^ 2 - 1) * u x)) +
    ν⁻¹ * (a * x * v' x + (lam * v x - ν⁻¹ * F x * v x + F x * u x))

/-- `(-u' + ν⁻¹v')' = rowSig2` on `(0, ∞)`. -/
lemma RowODE.hd2s' (R : RowODE a ν lam μ E F u u' v v') {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => -u' y + ν⁻¹ * v' y) (rowSig2 a ν lam μ E F u u' v v' x) x :=
  (R.du' x hx).neg.add ((R.dv' x hx).const_mul ν⁻¹)

/-- **Lemma `directv4:lem:sigma` with values**:
`ς'' + (L - 2)axς' - Wς = F_ς`, `W = V₁ + L(E - F)`, `F_ς = L(L - 1)axv' - L(V₁ - λ)v`. -/
lemma eq_sigma_val (hν : 0 < ν) (x : ℝ) :
    rowSig2 a ν lam μ E F u u' v v' x + (ν⁻¹ - 2) * a * x * (-u' x + ν⁻¹ * v' x) -
      ((a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) + ν⁻¹ * (E x - F x)) *
        (-u x + ν⁻¹ * v x) =
      ν⁻¹ * (ν⁻¹ - 1) * a * x * v' x -
        ν⁻¹ * ((a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) - lam) * v x := by
  unfold rowSig2
  field_simp
  ring

/-- The chain rule for `s(η) = ς(ξ(η))`. -/
lemma strip_hasDerivAt_s (R : RowODE a ν lam μ E F u u' v v') {P η : ℝ}
    (hx : 0 < stripX P η) :
    HasDerivAt (fun η => -u (stripX P η) + ν⁻¹ * v (stripX P η))
      ((-u' (stripX P η) + ν⁻¹ * v' (stripX P η)) / P) η := by
  have h := (R.hd1s hx).comp η (hasDerivAt_stripX P η)
  refine h.congr_deriv ?_
  ring

/-- The chain rule for `s'(η) = ς'(ξ(η))/P`. -/
lemma strip_hasDerivAt_s' (R : RowODE a ν lam μ E F u u' v v') {P η : ℝ}
    (hx : 0 < stripX P η) :
    HasDerivAt (fun η => (-u' (stripX P η) + ν⁻¹ * v' (stripX P η)) / P)
      (rowSig2 a ν lam μ E F u u' v v' (stripX P η) / P ^ 2) η := by
  have h := ((R.hd2s' hx).comp η (hasDerivAt_stripX P η)).div_const P
  refine h.congr_deriv ?_
  ring

/-- **`(directv4:eq:sigma-eta)`**: `s'' + ε̃s' - p̃s = F̃` at every `η` (an identity of values). -/
lemma strip_ode (hν : 0 < ν) {P : ℝ} (hP : P ≠ 0) (η : ℝ) :
    rowSig2 a ν lam μ E F u u' v v' (stripX P η) / P ^ 2 =
      (ν⁻¹ * (ν⁻¹ - 1) * a * stripX P η * v' (stripX P η) -
        ν⁻¹ * ((a * (ν⁻¹ - 1) * (a * stripX P η ^ 2 - 1) + ν⁻¹ * (lam - μ)) - lam) *
          v (stripX P η)) / P ^ 2 -
      (ν⁻¹ - 2) * a * stripX P η / P *
        ((-u' (stripX P η) + ν⁻¹ * v' (stripX P η)) / P) +
      ((a * (ν⁻¹ - 1) * (a * stripX P η ^ 2 - 1) + ν⁻¹ * (lam - μ)) +
        ν⁻¹ * (E (stripX P η) - F (stripX P η))) / P ^ 2 *
        (-u (stripX P η) + ν⁻¹ * v (stripX P η)) := by
  have h := eq_sigma_val (a := a) (lam := lam) (μ := μ) (E := E) (F := F) (u := u) (u' := u')
    (v := v) (v' := v') hν (stripX P η)
  have h' : rowSig2 a ν lam μ E F u u' v v' (stripX P η) =
      (ν⁻¹ * (ν⁻¹ - 1) * a * stripX P η * v' (stripX P η) -
        ν⁻¹ * ((a * (ν⁻¹ - 1) * (a * stripX P η ^ 2 - 1) + ν⁻¹ * (lam - μ)) - lam) *
          v (stripX P η)) -
      (ν⁻¹ - 2) * a * stripX P η * (-u' (stripX P η) + ν⁻¹ * v' (stripX P η)) +
      ((a * (ν⁻¹ - 1) * (a * stripX P η ^ 2 - 1) + ν⁻¹ * (lam - μ)) +
        ν⁻¹ * (E (stripX P η) - F (stripX P η))) *
        (-u (stripX P η) + ν⁻¹ * v (stripX P η)) := by linear_combination h
  rw [h']
  field_simp

end StripODE

section StripCoeff

variable {a ν lam μ P Cq : ℝ} {E F f f' : ℝ → ℝ}

/-- **The coefficient `p̃` on `[20, η(2)]`**: `1/400 ≤ p̃ ≤ 13` and `|ε̃| ≤ 2a/P`. -/
lemma strip_p_bounds (H : DirectHyp a ν μ P innerC0 Cq E F f f') (hlam : |lam| ≤ a / 16)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1)) (hμ1 : μ ≤ 1)
    (hP5 : 5 * a ^ 2 ≤ 12 * P ^ 2) {η : ℝ} (hη : η ∈ Icc 20 (innerC0 + P)) :
    1 / 400 ≤ ((a * (ν⁻¹ - 1) * (a * stripX P η ^ 2 - 1) + ν⁻¹ * (lam - μ)) +
        ν⁻¹ * (E (stripX P η) - F (stripX P η))) / P ^ 2 ∧
      ((a * (ν⁻¹ - 1) * (a * stripX P η ^ 2 - 1) + ν⁻¹ * (lam - μ)) +
        ν⁻¹ * (E (stripX P η) - F (stripX P η))) / P ^ 2 ≤ 13 ∧
      |(ν⁻¹ - 2) * a * stripX P η / P| ≤ 2 * a / P := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hL1 : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact H.hν2
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hc := innerC0_bounds
  set ξ := stripX P η with hξ
  have hηξ : innerC0 + P * (ξ - 1) = η := stripX_eta P η hP0.ne'
  have hξ1 : 1 ≤ ξ := by
    have : 0 ≤ P * (ξ - 1) := by linarith [hη.1]
    have := (mul_nonneg_iff_of_pos_left hP0).mp this
    linarith
  have hξ2 : ξ ≤ 2 := by
    have : P * (ξ - 1) ≤ P * 1 := by linarith [hη.2]
    have := le_of_mul_le_mul_left this hP0
    linarith
  have hξ0 : 0 ≤ ξ := by linarith
  have hV := V1_lower (ξ := ξ) ha0 hL1.le hξ1 hlam hcond
  have hV0 : 0 ≤ 1 / 2 * a ^ 2 * (ν⁻¹ - 1) * ξ ^ 2 := by
    have : 0 ≤ ν⁻¹ - 1 := by linarith
    positivity
  have hE := H.hE ξ hξ0
  have hFx := H.hF ξ hξ0
  have hf0 := (H.henv ξ hξ0).1
  have hP2 : 0 < P ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hP2]
    have hh3 := H.hH3i ξ (by rw [hηξ]; exact hη.1) hξ2
    have e : ν⁻¹ * (E ξ - F ξ) = P ^ 2 * (E ξ / (ν * P ^ 2) * (1 - f ξ)) := by
      rw [hFx]; field_simp
    have := mul_le_mul_of_nonneg_left hh3 hP2.le
    linarith
  · rw [div_le_iff₀ hP2]
    have h1 : ν⁻¹ * (E ξ - F ξ) ≤ P ^ 2 / 2 := by
      rw [hFx]
      have h2 : E ξ * f ξ ≥ 0 := mul_nonneg hE.1 hf0.le
      have h3 : ν⁻¹ * E ξ ≤ ν⁻¹ * (ν * P ^ 2 / 2) := mul_le_mul_of_nonneg_left hE.2 (by positivity)
      have e : ν⁻¹ * (ν * P ^ 2 / 2) = P ^ 2 / 2 := by field_simp
      nlinarith
    have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
    have h4 : a * (ν⁻¹ - 1) * (a * ξ ^ 2 - 1) + ν⁻¹ * (lam - μ) ≤ 5 * a ^ 2 := by
      have hlam' := (abs_le.mp hlam).2
      have hL' : ν⁻¹ - 1 ≤ 1 := by linarith
      have hξ4 : ξ ^ 2 ≤ 4 := by nlinarith
      have t1 : a * (ν⁻¹ - 1) * (a * ξ ^ 2 - 1) ≤ a * 1 * (a * 4) := by
        have hξsq : 1 ≤ ξ ^ 2 := by nlinarith
        have : a ≤ a * ξ ^ 2 := le_mul_of_one_le_right ha0.le hξsq
        have : 0 ≤ a * ξ ^ 2 - 1 := by linarith [H.ha]
        have : 0 ≤ ν⁻¹ - 1 := by linarith
        have k1 : a * (ν⁻¹ - 1) ≤ a * 1 := mul_le_mul_of_nonneg_left hL' ha0.le
        have k2 : a * ξ ^ 2 - 1 ≤ a * 4 := by nlinarith
        exact mul_le_mul k1 k2 (by assumption) (by positivity)
      have t2 : ν⁻¹ * (lam - μ) ≤ 2 * (a / 16) := by
        have : lam - μ ≤ a / 16 := by linarith
        have : ν⁻¹ * (lam - μ) ≤ ν⁻¹ * (a / 16) := mul_le_mul_of_nonneg_left this (by linarith)
        have : ν⁻¹ * (a / 16) ≤ 2 * (a / 16) := mul_le_mul_of_nonneg_right hL2 (by positivity)
        linarith
      have ha4 : 4 ≤ a := by linarith [H.ha]
      nlinarith
    nlinarith
  · rw [abs_div, abs_of_pos hP0, abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg hξ0]
    apply div_le_div_of_nonneg_right _ hP0.le
    have h1 : |ν⁻¹ - 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : |ν⁻¹ - 2| * a * ξ ≤ 1 * a * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 ha0.le) hξ2 hξ0 (by positivity)
    linarith

end StripCoeff

end ThermoBlowup
