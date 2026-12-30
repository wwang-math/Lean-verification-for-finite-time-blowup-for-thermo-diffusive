/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 5: Lemma `directv4:lem:hot`.

`actual_hot1`: for a solution of the adjoint system under the profile hypotheses, on `[ξ₊, ∞)`
`W = V₁ + LE(1 - f)` satisfies `W ≥ ¼a²(L - 1)ξ²` and `W(1 + ξ)⁵ ≥ ½c_hP²(1 + ξ)³`
(`(directv4:eq:Wlow)`, `c_h = 1/400`), the forcing obeys `(directv4:eq:K)` (`hot_K_bound`), and
the maximum principle (`hot_sigma_bound`) gives `(directv4:eq:hot1)`:
`|ς(ξ)| ≤ |ς(ξ₊)| + K_h(1 + ξ)⁵`.
-/
import ThermoBlowup.ActualB4

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

section Hot

variable {a ν lam μ P c₀ Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- `|V₁ - λ| ≤ 3a²(1 + x)²` for `V₁ = a(L - 1)(ax² - 1) + L(λ - μ)`, `1 ≤ L ≤ 2`, `a ≥ 2`. -/
lemma V1_sub_lam_le {a L lam μ x : ℝ} (ha : 2 ≤ a) (hL1 : 1 ≤ L) (hL2 : L ≤ 2)
    (hlam : |lam| ≤ a / 16) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hx : 0 ≤ x) :
    |(a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) - lam| ≤ 3 * a ^ 2 * (1 + x) ^ 2 := by
  have e : (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) - lam =
      (L - 1) * (a ^ 2 * x ^ 2) - (L - 1) * a + (L - 1) * lam - L * μ := by ring
  rw [e]
  have hL1' : 0 ≤ L - 1 := by linarith
  have hL1'' : L - 1 ≤ 1 := by linarith
  have hax : 0 ≤ a ^ 2 * x ^ 2 := by positivity
  have t1 : (L - 1) * (a ^ 2 * x ^ 2) ≤ 1 * (a ^ 2 * x ^ 2) :=
    mul_le_mul_of_nonneg_right hL1'' hax
  have t1' : 0 ≤ (L - 1) * (a ^ 2 * x ^ 2) := mul_nonneg hL1' hax
  have t2 : (L - 1) * a ≤ 1 * a := mul_le_mul_of_nonneg_right hL1'' (by linarith)
  have t2' : 0 ≤ (L - 1) * a := mul_nonneg hL1' (by linarith)
  have t3 : |(L - 1) * lam| ≤ 1 * |lam| := by
    rw [abs_mul, abs_of_nonneg hL1']; exact mul_le_mul_of_nonneg_right hL1'' (abs_nonneg _)
  have t3' := abs_le.mp t3
  have t4 : L * μ ≤ 2 * 1 := mul_le_mul hL2 hμ1 hμ0 (by norm_num)
  have t4' : 0 ≤ L * μ := by positivity
  have h6 : 0 ≤ 6 * a ^ 2 * x := by positivity
  have e2 : 3 * a ^ 2 * (1 + x) ^ 2 = 3 * a ^ 2 + 3 * (a ^ 2 * x ^ 2) + 6 * a ^ 2 * x := by ring
  have ha2 : 2 * a ≤ a ^ 2 := by nlinarith
  have hlam' := abs_le.mp hlam
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg lam]

/-- **`(directv4:eq:Wlow)` for the actual coefficients** on `[ξ₊, ∞)`. -/
lemma actual_W_lower (H : DirectHyp a ν μ P c₀ Cq E F f f') {ξp : ℝ}
    (hξp1 : 1 ≤ ξp) (hξpZ : 20 ≤ c₀ + P * (ξp - 1)) (hlam : |lam| ≤ a / 16)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hfsmall : 23 * exp (-((c₀ + P * (ξp - 1) - 20) / 50)) ≤ 1 / 2) {x : ℝ} (hx : ξp ≤ x) :
    1 / 4 * a ^ 2 * (ν⁻¹ - 1) * x ^ 2 ≤
        (a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) + ν⁻¹ * (E x - F x) ∧
      1 / 2 * (1 / 400) * P ^ 2 * (1 + x) ^ 3 ≤
        ((a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) + ν⁻¹ * (E x - F x)) *
          (1 + x) ^ 5 := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hL1 : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact H.hν2
  have hx1 : 1 ≤ x := le_trans hξp1 hx
  have hx0 : 0 ≤ x := by linarith
  have hV := V1_lower (ξ := x) ha0 hL1.le hx1 hlam hcond
  have hLm : 0 < ν⁻¹ - 1 := by linarith
  have hV0 : 0 ≤ 1 / 2 * a ^ 2 * (ν⁻¹ - 1) * x ^ 2 := by positivity
  have hE := H.hE x hx0
  have hFx := H.hF x hx0
  have hx5 : 0 ≤ (1 + x) ^ 3 := by positivity
  have h13 : (1 + x) ^ 3 ≤ (1 + x) ^ 5 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  by_cases hx2 : x ≤ 2
  · -- the hot interval: `f ≤ ½`, `LE(1 - f) ≥ c_hP²`
    have hxZ : 20 ≤ c₀ + P * (x - 1) := by
      have : P * (ξp - 1) ≤ P * (x - 1) := mul_le_mul_of_nonneg_left (by linarith) hP0.le
      linarith
    have hf := H.hH3iii x hxZ hx2
    have hexp : exp (-((c₀ + P * (x - 1) - 20) / 50)) ≤ exp (-((c₀ + P * (ξp - 1) - 20) / 50)) := by
      apply exp_le_exp.mpr
      have : P * (ξp - 1) ≤ P * (x - 1) := mul_le_mul_of_nonneg_left (by linarith) hP0.le
      linarith
    have hf2 : f x ≤ 1 / 2 := by linarith
    have hh3 := H.hH3i x hxZ hx2
    have hLE : P ^ 2 / 400 ≤ ν⁻¹ * (E x - F x) := by
      rw [hFx]
      have e : ν⁻¹ * (E x - E x * f x) = P ^ 2 * (E x / (ν * P ^ 2) * (1 - f x)) := by
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hh3 (sq_nonneg P)
      linarith
    have hP2 : 0 ≤ P ^ 2 / 400 := by positivity
    constructor
    · linarith
    · have h1 : P ^ 2 / 400 * (1 + x) ^ 5 ≤
          ((a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) + ν⁻¹ * (E x - F x)) *
            (1 + x) ^ 5 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : 1 / 2 * (1 / 400) * P ^ 2 * (1 + x) ^ 3 ≤ P ^ 2 / 400 * (1 + x) ^ 5 := by
        have h3 := mul_le_mul_of_nonneg_left h13 hP2
        have h4 : 0 ≤ P ^ 2 / 400 * (1 + x) ^ 3 := by positivity
        linarith
      linarith
  · -- the far field: `F ≤ e^{-P/50}/(1 + x) ≤ 1`, `E ≥ P²/(400(1 + x)²)`
    push Not at hx2
    have hF1 : F x ≤ 1 := by
      rw [hFx]
      have h := H.hH3iv x hx2.le
      have h1 : exp (-(P / 50)) / (1 + x) ≤ 1 := by
        rw [div_le_one (by linarith)]
        have : exp (-(P / 50)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
        linarith
      linarith
    have hE2 := (H.hH3ii x hx2.le).1
    have hV2 : 2 * ν⁻¹ ≤ a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ) := by
      have h4 : 4 ≤ x ^ 2 := by nlinarith
      have h5 : 1 / 2 * a ^ 2 * (ν⁻¹ - 1) * 4 ≤ 1 / 2 * a ^ 2 * (ν⁻¹ - 1) * x ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith
    have hLE0 : 0 ≤ ν⁻¹ * E x := mul_nonneg (by linarith) hE.1
    have hLF : ν⁻¹ * F x ≤ ν⁻¹ := by
      have := mul_le_mul_of_nonneg_left hF1 (by linarith : (0 : ℝ) ≤ ν⁻¹)
      linarith
    constructor
    · have e : ν⁻¹ * (E x - F x) = ν⁻¹ * E x - ν⁻¹ * F x := by ring
      rw [e]
      have : 1 / 4 * a ^ 2 * (ν⁻¹ - 1) * x ^ 2 ≤
          1 / 2 * (a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) := by linarith
      linarith
    · have hx1' : 0 < 1 + x := by linarith
      have hLEb : P ^ 2 / (400 * (1 + x) ^ 2) ≤ ν⁻¹ * E x := by
        have : E x ≤ ν⁻¹ * E x := le_mul_of_one_le_left hE.1 hL1.le
        linarith
      have hW : P ^ 2 / (400 * (1 + x) ^ 2) ≤
          (a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) + ν⁻¹ * (E x - F x) := by
        have e : ν⁻¹ * (E x - F x) = ν⁻¹ * E x - ν⁻¹ * F x := by ring
        rw [e]
        linarith
      have h1 := mul_le_mul_of_nonneg_right hW (by positivity : (0 : ℝ) ≤ (1 + x) ^ 5)
      have e2 : P ^ 2 / (400 * (1 + x) ^ 2) * (1 + x) ^ 5 = P ^ 2 / 400 * (1 + x) ^ 3 := by
        field_simp <;> ring
      rw [e2] at h1
      have h3 : 1 / 2 * (1 / 400) * P ^ 2 * (1 + x) ^ 3 ≤ P ^ 2 / 400 * (1 + x) ^ 3 := by
        have : 0 ≤ P ^ 2 / 400 * (1 + x) ^ 3 := by positivity
        linarith
      linarith

/-- **Lemma `directv4:lem:hot`, `(directv4:eq:K)` and `(directv4:eq:hot1)`, for a solution of the
adjoint system**: if `|v| ≤ S(1 + t)` and `|v'| ≤ 3|λ|S/a + Φ` on `[ξ₊, ∞)`, then
`|ς(ξ)| ≤ |ς(ξ₊)| + K_h(1 + ξ)⁵` with
`K_h = 4(c_hP²)⁻¹[(3L(L - 1)/16 + 3L)a²S + L(L - 1)aΦ]`, `c_h = 1/400`. -/
theorem actual_hot1 (R : RowODE a ν lam μ E F u u' v v') (H : DirectHyp a ν μ P c₀ Cq E F f f')
    (G : RowGrowth a ν u u' v v') {ξp S Φ : ℝ}
    (hξp1 : 1 ≤ ξp) (hξpZ : 20 ≤ c₀ + P * (ξp - 1))
    (hS0 : 0 ≤ S) (hΦ0 : 0 ≤ Φ) (hlam : |lam| ≤ a / 16) (hμ1 : μ ≤ 1)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hcond4 : 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8)
    (hfsmall : 23 * exp (-((c₀ + P * (ξp - 1) - 20) / 50)) ≤ 1 / 2)
    (hS : ∀ t ≥ ξp, |v t| ≤ S * (1 + t))
    (hslope : ∀ t ≥ ξp, |v' t| ≤ 3 * |lam| * S / a + Φ) :
    ∀ x ≥ ξp, |-u x + ν⁻¹ * v x| ≤ |-u ξp + ν⁻¹ * v ξp| +
      4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S +
        ν⁻¹ * (ν⁻¹ - 1) * a * Φ) * (1 + x) ^ 5 := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hL1 : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact H.hν2
  have hL2 : ν⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  set L := ν⁻¹ with hLdef
  set K := 4 / (1 / 400 * P ^ 2) * ((3 * L * (L - 1) / 16 + L * 3) * a ^ 2 * S +
    L * (L - 1) * a * Φ) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ L - 1 := by linarith
    positivity
  have hW := fun x (hx : ξp ≤ x) => actual_W_lower H hξp1 hξpZ hlam hcond hcond3 hfsmall hx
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
  -- the maximum principle
  have hIU : Ici ξp ⊆ Ioi 0 := fun x hx => mem_Ioi.mpr (lt_of_lt_of_le (by linarith) hx)
  have hς1 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun y => -u y + L * v y) x := fun x hx =>
    (R.hd1s hx).differentiableAt
  have hς2 : ∀ x ≥ ξp, DifferentiableAt ℝ (deriv (fun y => -u y + L * v y)) x := fun x hx =>
    (R.hd2s (by linarith)).differentiableAt
  have heq : ∀ x ≥ ξp, deriv (deriv (fun y => -u y + L * v y)) x +
      (L - 2) * a * x * deriv (fun y => -u y + L * v y) x -
      (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x *
        (-u x + L * v x) =
      (fun x => L * (L - 1) * a * x * v' x -
        L * ((a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) - lam) * v x) x :=
    fun x hx => R.eq_sigma hν0 (by linarith)
  set γ := (L - 1) / (32 * (1 + |L - 2|)) * a with hγ
  have hγ0 : 0 < γ := by
    have : 0 < 1 + |L - 2| := by positivity
    have : 0 < L - 1 := by linarith
    positivity
  have hW5 : ∀ x ≥ ξp, 20 + 5 * |L - 2| * a ≤
      (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x / 2 := by
    intro x hx
    have h1 := (hW x hx).1
    have hx1 : 1 ≤ x ^ 2 := by nlinarith
    have hLm : 0 ≤ L - 1 := by linarith
    have h2 : 1 / 4 * a ^ 2 * (L - 1) * 1 ≤ 1 / 4 * a ^ 2 * (L - 1) * x ^ 2 :=
      mul_le_mul_of_nonneg_left hx1 (by positivity)
    simp only
    linarith
  have hWg : ∀ x ≥ ξp, 2 * γ + (4 * γ ^ 2 + 2 * (L - 2) * a * γ) * x ^ 2 ≤
      (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x := by
    intro x hx
    exact gaussian_barrier_margin (by linarith) hL1.le (by linarith) (hW x hx).1
  obtain ⟨C, hC⟩ := G.lin
  have hgrowth : ∀ x ≥ ξp, |-u x + L * v x| ≤ (|C| + L * |C|) * (1 + x) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    obtain ⟨c1, c2, -, -⟩ := hC x hx0
    have hCa : C * (1 + x) ≤ |C| * (1 + x) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    calc |-u x + L * v x| ≤ |u x| + L * |v x| := by
          have := abs_add_le (-u x) (L * v x)
          rwa [abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ L)] at this
      _ ≤ |C| * (1 + x) + L * (|C| * (1 + x)) := by
          gcongr
          · exact c1.trans hCa
          · exact c2.trans hCa
      _ = (|C| + L * |C|) * (1 + x) := by ring
  exact hot_sigma_bound ha0.le (by linarith) hγ0 hK0 isOpen_Ioi hIU hς1 hς2 heq hW5 hWg hFς
    hgrowth

end Hot

end ThermoBlowup
