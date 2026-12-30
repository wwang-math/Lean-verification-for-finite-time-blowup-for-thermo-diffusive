/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 3: the hot side.

For a solution of the real adjoint system (`RowODE`) and the profile hypotheses (`DirectHyp`):
* `RowODE.eqA1`, `RowODE.eq_sigma`: `(directv4:eq:A1)` and the `ς` equation
  `(directv4:eq:sigma)` in `deriv` form on `(0, ∞)`;
* `actual_fuelhot`: Lemma `directv4:lem:fuelhot` (`fuelhot_bound`, `fuelhot_sigma`);
* `RowODE.flux_v_tail`: the second form of `(directv4:eq:F1)`;
* `actual_slope_hot`, `actual_v_hot_int`: Lemma `directv4:lem:psiv-hot` and
  `(directv4:eq:psiv-hot-int)`;
* `actual_hot1`: `(directv4:eq:K)` and `(directv4:eq:hot1)` (`hot_K_bound`, `hot_sigma_bound`).
-/
import ThermoBlowup.ActualB2
import ThermoBlowup.DirectHot
import ThermoBlowup.DirectSlopeEta
import ThermoBlowup.StripVariation

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

section Deriv

variable {a ν lam μ : ℝ} {E F u u' v v' : ℝ → ℝ}

lemma RowODE.deriv_u (R : RowODE a ν lam μ E F u u' v v') {x : ℝ} (hx : 0 < x) :
    deriv u =ᶠ[𝓝 x] u' :=
  Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => (R.du y hy).deriv

lemma RowODE.deriv_v (R : RowODE a ν lam μ E F u u' v v') {x : ℝ} (hx : 0 < x) :
    deriv v =ᶠ[𝓝 x] v' :=
  Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => (R.dv y hy).deriv

lemma RowODE.hd2u (R : RowODE a ν lam μ E F u u' v v') {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv u) (ν⁻¹ * (lam * u x - ν⁻¹ * E x * v x - (μ - E x) * u x +
      (2 * ν - 1) * a * x * u' x + (1 - ν) * a * (a * x ^ 2 - 1) * u x)) x :=
  (R.du' x hx).congr_of_eventuallyEq (R.deriv_u hx)

lemma RowODE.hd2v (R : RowODE a ν lam μ E F u u' v v') {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv v) (a * x * v' x + (lam * v x - ν⁻¹ * F x * v x + F x * u x)) x :=
  (R.dv' x hx).congr_of_eventuallyEq (R.deriv_v hx)

/-- The derivative of `ς = -u + ν⁻¹v`. -/
lemma RowODE.hd1s (R : RowODE a ν lam μ E F u u' v v') {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => -u y + ν⁻¹ * v y) (-u' x + ν⁻¹ * v' x) x :=
  (R.du x hx).neg.add ((R.dv x hx).const_mul ν⁻¹)

lemma RowODE.deriv_s (R : RowODE a ν lam μ E F u u' v v') {x : ℝ} (hx : 0 < x) :
    deriv (fun y => -u y + ν⁻¹ * v y) =ᶠ[𝓝 x] fun y => -u' y + ν⁻¹ * v' y :=
  Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => (R.hd1s hy).deriv

lemma RowODE.hd2s (R : RowODE a ν lam μ E F u u' v v') {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (fun y => -u y + ν⁻¹ * v y))
      (-(ν⁻¹ * (lam * u x - ν⁻¹ * E x * v x - (μ - E x) * u x +
        (2 * ν - 1) * a * x * u' x + (1 - ν) * a * (a * x ^ 2 - 1) * u x)) +
        ν⁻¹ * (a * x * v' x + (lam * v x - ν⁻¹ * F x * v x + F x * u x))) x :=
  ((R.du' x hx).neg.add ((R.dv' x hx).const_mul ν⁻¹)).congr_of_eventuallyEq (R.deriv_s hx)

/-- **`(directv4:eq:A1)` in `deriv` form**, with `V₁ = a(L - 1)(ax² - 1) + L(λ - μ)`, `L = ν⁻¹`:
`u'' + (L - 2)axu' - (V₁ + LE)u = -L²Ev`. -/
lemma RowODE.eqA1 (R : RowODE a ν lam μ E F u u' v v') (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    deriv (deriv u) x + (ν⁻¹ - 2) * a * x * deriv u x -
      ((a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) + ν⁻¹ * E x) * u x =
      -(ν⁻¹ ^ 2 * E x * v x) := by
  rw [(R.hd2u hx).deriv, (R.du x hx).deriv]
  field_simp
  ring

/-- **Lemma `directv4:lem:sigma` in `deriv` form**: `ς'' + (L - 2)axς' - Wς = F_ς` with
`W = V₁ + L(E - F)` (`LE(1 - f)`, `F = Ef`) and `F_ς = L(L - 1)axv' - L(V₁ - λ)v`. -/
lemma RowODE.eq_sigma (R : RowODE a ν lam μ E F u u' v v') (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun y => -u y + ν⁻¹ * v y)) x +
        (ν⁻¹ - 2) * a * x * deriv (fun y => -u y + ν⁻¹ * v y) x -
      ((a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) + ν⁻¹ * (E x - F x)) *
        (-u x + ν⁻¹ * v x) =
      ν⁻¹ * (ν⁻¹ - 1) * a * x * v' x -
        ν⁻¹ * ((a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) - lam) * v x := by
  rw [(R.hd2s hx).deriv, (R.hd1s hx).deriv]
  field_simp
  ring

end Deriv

/-! ### Lemma `directv4:lem:fuelhot` -/

section Fuelhot

variable {a ν lam μ : ℝ} {E F u u' v v' : ℝ → ℝ}

/-- **Lemma `directv4:lem:fuelhot` for a solution of the adjoint system**: on `[ξ₊, ∞)`,
`|u| ≤ |u(ξ₊)| + 2LS(1 + ξ)` and `|ς| ≤ |ς(ξ₊)| + 6LS(1 + ξ)` whenever `|v| ≤ S(1 + ξ)`,
`u` has linear growth, `|λ| ≤ a/16` and `a` is large (`hcond`, `hcond2`). -/
theorem actual_fuelhot (R : RowODE a ν lam μ E F u u' v v') (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha : 1 / 2 ≤ a) (hE : ∀ x, 0 ≤ x → 0 ≤ E x) (hlam : |lam| ≤ a / 16)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond2 : |ν⁻¹ - 2| ≤ a * (ν⁻¹ - 1))
    {ξp S Cψ : ℝ} (hξp1 : 1 ≤ ξp) (hξp2 : ξp ≤ 2)
    (hS : ∀ x ≥ ξp, |v x| ≤ S * (1 + x)) (hgrowth : ∀ x ≥ ξp, |u x| ≤ Cψ * (1 + x)) :
    ∀ x ≥ ξp, |u x| ≤ |u ξp| + 2 * ν⁻¹ * S * (1 + x) ∧
      |-u x + ν⁻¹ * v x| ≤ |-u ξp + ν⁻¹ * v ξp| + 6 * ν⁻¹ * S * (1 + x) := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  have hL1 : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact hν2
  have hL0 : 0 ≤ ν⁻¹ := by linarith
  set L := ν⁻¹ with hLdef
  set γ := (L - 1) / (32 * (1 + |L - 2|)) * a with hγ
  have hγ0 : 0 < γ := by
    have : 0 < 1 + |L - 2| := by positivity
    have : 0 < L - 1 := by linarith
    positivity
  have hV : ∀ x ≥ ξp, 1 / 2 * a ^ 2 * (L - 1) * x ^ 2 ≤
      a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) := fun x hx =>
    V1_lower ha0 hL1.le (by linarith) hlam hcond
  have hVpos : ∀ x ≥ ξp, 0 < a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) := fun x hx => by
    have h1 := hV x hx
    have hx0 : 0 < x := by linarith
    have : 0 < 1 / 2 * a ^ 2 * (L - 1) * x ^ 2 := by
      have : 0 < L - 1 := by linarith
      positivity
    linarith
  have hV1 : ∀ x ≥ ξp, |L - 2| * a * x ≤
      (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) * (1 + x) := fun x hx => by
    have h1 := hV x hx
    have hx1 : 1 ≤ x := le_trans hξp1 hx
    have hLm : 0 ≤ L - 1 := by linarith
    have hax : 0 ≤ a * x := by positivity
    have s1 : |L - 2| * (a * x) ≤ a * (L - 1) * (a * x) := mul_le_mul_of_nonneg_right hcond2 hax
    have s2 : 2 * x ≤ x ^ 2 * (1 + x) := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ x) (sub_nonneg.mpr hx1))
        (by linarith : (0 : ℝ) ≤ x + 2)]
    have s3 : a ^ 2 * (L - 1) * (2 * x) ≤ a ^ 2 * (L - 1) * (x ^ 2 * (1 + x)) :=
      mul_le_mul_of_nonneg_left s2 (by positivity)
    have s4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + x)
    have e1 : |L - 2| * a * x = |L - 2| * (a * x) := by ring
    have e2 : a * (L - 1) * (a * x) = a ^ 2 * (L - 1) * (2 * x) / 2 := by ring
    have e3 : 1 / 2 * a ^ 2 * (L - 1) * x ^ 2 * (1 + x) =
        a ^ 2 * (L - 1) * (x ^ 2 * (1 + x)) / 2 := by ring
    linarith
  have hV2 : ∀ x ≥ ξp, 2 * γ + (4 * γ ^ 2 + 2 * (L - 2) * a * γ) * x ^ 2 ≤
      a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) := fun x hx => by
    have h1 := hV x hx
    have h2 : 1 / 4 * a ^ 2 * (L - 1) * x ^ 2 ≤ a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) := by
      have : 0 ≤ 1 / 4 * a ^ 2 * (L - 1) * x ^ 2 := by
        have : 0 ≤ L - 1 := by linarith
        positivity
      linarith
    exact gaussian_barrier_margin ha hL1.le (le_trans hξp1 hx) h2
  have heq : ∀ x ≥ ξp, deriv (deriv u) x + (L - 2) * a * x * deriv u x -
      ((fun x => a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) x + L * E x) * u x =
      -(L ^ 2 * E x * v x) := fun x hx => R.eqA1 hν0 (by linarith)
  have hIU : Ici ξp ⊆ Ioi 0 := fun x hx => mem_Ioi.mpr (lt_of_lt_of_le (by linarith) hx)
  have hψ1 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ u x := fun x hx => (R.du x hx).differentiableAt
  have hψ2 : ∀ x ≥ ξp, DifferentiableAt ℝ (deriv u) x := fun x hx =>
    (R.hd2u (by linarith)).differentiableAt
  have hE' : ∀ x ≥ ξp, 0 ≤ E x := fun x hx => hE x (by linarith)
  have h1 := fuelhot_bound (V₁ := fun x => a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ))
    hL0 ha0.le (by linarith) hγ0 isOpen_Ioi hIU hψ1 hψ2 heq hE' hVpos hV1 hV2 hS hgrowth
  have h2 := fuelhot_sigma (V₁ := fun x => a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ))
    hL0 ha0.le (by linarith) hξp2 hγ0 isOpen_Ioi hIU hψ1 hψ2 heq hE' hVpos hV1 hV2 hS hgrowth
  exact fun x hx => ⟨h1 x hx, h2 x hx⟩

end Fuelhot

end ThermoBlowup
