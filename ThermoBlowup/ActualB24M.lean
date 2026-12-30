import ThermoBlowup.ActualB24
import ThermoBlowup.DirectHypM
import ThermoBlowup.ActualB4M
import ThermoBlowup.ActualB5M
import ThermoBlowup.ActualB6M
import ThermoBlowup.ActualB7M
import ThermoBlowup.ActualB8M
import ThermoBlowup.ActualB9M
import ThermoBlowup.ActualB10M
import ThermoBlowup.ActualB11M
import ThermoBlowup.ActualB12M
import ThermoBlowup.ActualB13M
import ThermoBlowup.ActualB14M
import ThermoBlowup.ActualB15M
import ThermoBlowup.ActualB16M
import ThermoBlowup.ActualB17M
import ThermoBlowup.ActualB18M
import ThermoBlowup.ActualB19M
/-
Copyright (c) 2026. All rights reserved.

Corollary `directv4:cor:239` for the actual amplitude row, part 1: `(directv4:eq:hot2)`.

On the hot interval `[ξ₊, 2]` the coefficient `W = V₁ + LE(1 - f)` of the `ς` equation is at
least `c_hP²` (`actual_W_hotM`, `c_h = 1/400`), and the comparison with
`A₊e^{-c₁P(ξ-ξ₊)} + (A₊ + 3⁵K_h)e^{-c₁P(2-ξ)} + K_h(1 + ξ)⁵`, `c₁ = √c_h/2 = 1/40`
(`hot_sigma_interval`) gives `(directv4:eq:hot2)` for the actual row (`actual_hot2M`,
`actual_hot_package2`).
-/

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {Mc : ℝ}

section HotTwo

variable {a ν lam μ P c₀ Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- **`W ≥ c_hP²` on the hot interval** `[ξ₊, 2]` (`c_h = 1/400`). -/
lemma actual_W_hotM (H : DirectHypM Mc a ν μ P c₀ Cq E F f f') {ξp : ℝ}
    (hξp1 : 1 ≤ ξp) (hξpZ : 20 ≤ c₀ + P * (ξp - 1)) (hlam : |lam| ≤ a / 16)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hfsmall : 23 * exp (-((c₀ + P * (ξp - 1) - 20) / 50)) ≤ 1 / 2) {x : ℝ} (hx : ξp ≤ x)
    (hx2 : x ≤ 2) :
    P ^ 2 / 400 ≤ (a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) + ν⁻¹ * (E x - F x) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hL1 : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact H.hν2
  have hx1 : 1 ≤ x := le_trans hξp1 hx
  have hx0 : 0 ≤ x := by linarith
  have hV := V1_lower (ξ := x) ha0 hL1.le hx1 hlam hcond
  have hLm : 0 < ν⁻¹ - 1 := by linarith
  have hV0 : 0 ≤ 1 / 2 * a ^ 2 * (ν⁻¹ - 1) * x ^ 2 := by positivity
  have hFx := H.hF x hx0
  have hxZ : 20 ≤ c₀ + P * (x - 1) := by
    have : P * (ξp - 1) ≤ P * (x - 1) := mul_le_mul_of_nonneg_left (by linarith) hP0.le
    linarith
  have hf := H.hH3iii x hxZ hx2
  have hexp : exp (-((c₀ + P * (x - 1) - 20) / 50)) ≤ exp (-((c₀ + P * (ξp - 1) - 20) / 50)) := by
    apply exp_le_exp.mpr
    have : P * (ξp - 1) ≤ P * (x - 1) := mul_le_mul_of_nonneg_left (by linarith) hP0.le
    linarith
  have hh3 := H.hH3i x hxZ hx2
  have hLE : P ^ 2 / 400 ≤ ν⁻¹ * (E x - F x) := by
    rw [hFx]
    have e : ν⁻¹ * (E x - E x * f x) = P ^ 2 * (E x / (ν * P ^ 2) * (1 - f x)) := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left hh3 (sq_nonneg P)
    linarith
  linarith

/-- The exponentials of `(directv4:eq:hot2)` in the form of `thmB_hot_piece`. -/
lemma hot2_exp_formsM (c P x ξp : ℝ) :
    exp (-(c * P) * (x - ξp)) = exp (-(c * P * (x - ξp))) ∧
      exp (c * P * (x - 2)) = exp (-(c * P * (2 - x))) := by
  constructor <;> congr 1 <;> ring

/-- **`(directv4:eq:hot2)` for a solution of the adjoint system**: under the hypotheses of
`actual_hot1M (Mc := Mc)` and `80a ≤ 3P`, on `[ξ₊, 2]`
`|ς(ξ)| ≤ A₊e^{-P(ξ-ξ₊)/40} + (A₊ + 3⁵K_h)e^{-P(2-ξ)/40} + K_h(1 + ξ)⁵`. -/
theorem actual_hot2M (R : RowODE a ν lam μ E F u u' v v') (H : DirectHypM Mc a ν μ P c₀ Cq E F f f')
    (G : RowGrowth a ν u u' v v') {ξp S Φ : ℝ}
    (hξp1 : 1 ≤ ξp) (hξp2 : ξp ≤ 2) (hξpZ : 20 ≤ c₀ + P * (ξp - 1))
    (hS0 : 0 ≤ S) (hΦ0 : 0 ≤ Φ) (hlam : |lam| ≤ a / 16) (hμ1 : μ ≤ 1)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hcond4 : 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8)
    (hfsmall : 23 * exp (-((c₀ + P * (ξp - 1) - 20) / 50)) ≤ 1 / 2)
    (hPa : 80 * a ≤ 3 * P)
    (hS : ∀ t ≥ ξp, |v t| ≤ S * (1 + t))
    (hslope : ∀ t ≥ ξp, |v' t| ≤ 3 * |lam| * S / a + Φ) :
    ∀ x ∈ Icc ξp 2, |-u x + ν⁻¹ * v x| ≤
      |-u ξp + ν⁻¹ * v ξp| * exp (-(1 / 40 * P * (x - ξp))) +
      (|-u ξp + ν⁻¹ * v ξp| + 3 ^ 5 * (4 / (1 / 400 * P ^ 2) *
        ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S + ν⁻¹ * (ν⁻¹ - 1) * a * Φ))) *
        exp (-(1 / 40 * P * (2 - x))) +
      4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S +
        ν⁻¹ * (ν⁻¹ - 1) * a * Φ) * (1 + x) ^ 5 := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hL1 : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact H.hν2
  have hL2 : ν⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  -- `(directv4:eq:hot1)` at `ξ = 2`
  have h1 := actual_hot1M (Mc := Mc) R H G hξp1 hξpZ hS0 hΦ0 hlam hμ1 hcond hcond3 hcond4 hfsmall hS hslope
  set L := ν⁻¹ with hLdef
  set K := 4 / (1 / 400 * P ^ 2) * ((3 * L * (L - 1) / 16 + L * 3) * a ^ 2 * S +
    L * (L - 1) * a * Φ) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ L - 1 := by linarith
    positivity
  have hend : |-u 2 + L * v 2| ≤ |-u ξp + L * v ξp| + 3 ^ 5 * K := by
    have h := h1 2 hξp2
    have e : (1 + (2 : ℝ)) ^ 5 = 3 ^ 5 := by norm_num
    rw [e] at h
    linarith
  have hW := fun x (hx : ξp ≤ x) => actual_W_lowerM (Mc := Mc) H hξp1 hξpZ hlam hcond hcond3 hfsmall hx
  -- the forcing bound `(directv4:eq:K)`
  have hFς : ∀ x ≥ ξp, |L * (L - 1) * a * x * v' x -
      L * ((a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) - lam) * v x| ≤
      K / 2 * ((a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) *
        (1 + x) ^ 5 := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have hμ0 : 0 ≤ μ := by
      have := H.hμ.1
      have : 0 ≤ P ^ (-(1 / ν)) / 10 ^ 5 := by positivity
      linarith
    have hV := V1_sub_lam_le (x := x) (by linarith [H.ha]) hL1.le hL2 hlam hμ0 hμ1 hx0
    exact hot_K_bound hL1.le ha1 hx0 hlam hP0 (by norm_num) (by norm_num) hS0 hΦ0 (hS x hx)
      (hslope x hx) hV (hW x hx).2
  have hIU : Icc ξp 2 ⊆ Ioi 0 := fun x hx => mem_Ioi.mpr (lt_of_lt_of_le (by linarith) hx.1)
  have hς1 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun y => -u y + L * v y) x := fun x hx =>
    (R.hd1s hx).differentiableAt
  have hς2 : ∀ x ∈ Ioo ξp 2, DifferentiableAt ℝ (deriv (fun y => -u y + L * v y)) x :=
    fun x hx => (R.hd2s (by linarith [hx.1])).differentiableAt
  have heq : ∀ x ∈ Ioo ξp 2, deriv (deriv (fun y => -u y + L * v y)) x +
      (L - 2) * a * x * deriv (fun y => -u y + L * v y) x -
      (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x *
        (-u x + L * v x) =
      (fun x => L * (L - 1) * a * x * v' x -
        L * ((a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) - lam) * v x) x :=
    fun x hx => R.eq_sigma hν0 (by linarith [hx.1])
  have hW5 : ∀ x ∈ Ioo ξp 2, 20 + 5 * |L - 2| * a ≤
      (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x / 2 := by
    intro x hx
    have h1 := (hW x hx.1.le).1
    have hx1 : 1 ≤ x ^ 2 := by nlinarith [hx.1]
    have hLm : 0 ≤ L - 1 := by linarith
    have h2 : 1 / 4 * a ^ 2 * (L - 1) * 1 ≤ 1 / 4 * a ^ 2 * (L - 1) * x ^ 2 :=
      mul_le_mul_of_nonneg_left hx1 (by positivity)
    simp only
    linarith
  have hWc : ∀ x ∈ Ioo ξp 2, (1 / 40 : ℝ) ^ 2 * P ^ 2 + 2 * |L - 2| * a * (1 / 40) * P ≤
      (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x := by
    intro x hx
    have hWh := actual_W_hotM (Mc := Mc) H hξp1 hξpZ hlam hcond hfsmall hx.1.le hx.2.le
    have habs : |L - 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have k1 : 2 * |L - 2| * a * (1 / 40) * P ≤ 2 * 1 * a * (1 / 40) * P := by
      have : 0 ≤ a * (1 / 40) * P := by positivity
      nlinarith
    have k2 : 2 * 1 * a * (1 / 40) * P ≤ 3 * P ^ 2 / 1600 := by nlinarith
    simp only
    nlinarith
  have hF : ∀ x ∈ Ioo ξp 2, |(fun x => L * (L - 1) * a * x * v' x -
        L * ((a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) - lam) * v x) x| ≤
      K / 2 * (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x *
        (1 + x) ^ 5 := fun x hx => hFς x hx.1.le
  have hcmp := hot_sigma_interval (L := L) (c₁ := 1 / 40) ha0.le (by linarith) (by norm_num)
    hP0.le hK0 isOpen_Ioi hIU hς1 hς2 heq hW5 hWc hF hend
  intro x hx
  have h := hcmp x hx
  obtain ⟨e1, e2⟩ := hot2_exp_formsM (1 / 40) P x ξp
  rw [e1, e2] at h
  exact h

end HotTwo

end ThermoBlowup
