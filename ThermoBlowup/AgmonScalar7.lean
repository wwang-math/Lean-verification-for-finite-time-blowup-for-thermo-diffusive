/-
# Task B, part 7: the spectral derivatives of the conjugated kernel (milestone M5, equation
`agmonv4:spectral-derivatives`)

The data `ScalarData a` fix `ν ∈ [1/2, 1]`, the bounded potential `V ≤ μ ≤ a`. On the region
`Good z : Re z ≥ -(11/20)|z|, |z| ≥ 10a` the canonical inverse `inv z = Φ_z`, the canonical kernel
rows `row z x` and columns `col z y`, and the conjugated kernel `kernel z x y = √m(x)(col z y)^(x)`
are defined. On the smaller sector `Inner z : Re z ≥ -(2/5)|z|, |z| ≥ 20a` (which contains
`|arg z| ≤ π/2 + δ₀`, `δ₀ < π/8`, `|z| ≥ 20a`, by `sector_of_arg`), a disc of radius `|z|/20`
stays in `Good`, and:

* `resolvent_identity`: `Φ_w = Φ_z + (z - w)Φ_zΦ_w`; `col_transfer`, `row_transfer`, `kernel_sub`;
* `kernel_bound`, `kernel_identity`: the point bound (M3) and the kernel identity for the canonical
  kernel;
* `hasDerivAt_kernel`: `∂_zΦ̂_z(x, y) = -⟨row z x, col z y⟩` (the kernel of `-Φ_z²`);
* `hasDerivAt_kernel1`: `∂_z(-⟨row z x, col z y⟩) = 2⟨row z x, Φ_z col z y⟩`, so
  `∂_z²Φ̂_z(x, y) = 2⟨row z x, Φ_z col z y⟩` (the kernel of `2Φ_z³`).

The bounds of the derivatives are in `AgmonScalar8.lean`. The derivatives are computed exactly
from the resolvent identity and the transfer of the rows and columns, so no Cauchy estimate on a
larger sector (the paper's route through `transition_cauchy`) is needed.
-/
import ThermoBlowup.AgmonScalar6

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

/-- The data of the scalar problem: `ν ∈ [1/2, 1]`, a bounded measurable `V` with `V ≤ μ ≤ a`
(`V = μ - E`, `E ≥ 0`). -/
structure ScalarData (a : ℝ) where
  ha : 0 < a
  ν : ℝ
  hν1 : 1 / 2 ≤ ν
  hν2 : ν ≤ 1
  V : ℝ → ℝ
  hV : Measurable V
  K : ℝ
  hK0 : 0 ≤ K
  hK : ∀ x, |V x| ≤ K
  μ : ℝ
  hVμ : ∀ x, V x ≤ μ
  hμa : μ ≤ a

namespace ScalarData

variable {a : ℝ} (D : ScalarData a)

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The scalar operator `T = ν∂² - ax∂ + V`. -/
local notation "𝐓" => commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK

/-- The region of the estimates. -/
def Good (_ : ScalarData a) (z : ℂ) : Prop := -(11 / 20 * ‖z‖) ≤ z.re ∧ 10 * a ≤ ‖z‖

/-- The smaller sector (interior points of `Good` with a disc of radius `|z|/20`). -/
def Inner (_ : ScalarData a) (z : ℂ) : Prop := -(2 / 5 * ‖z‖) ≤ z.re ∧ 20 * a ≤ ‖z‖

variable {D}

lemma Good.pos {z : ℂ} (h : D.Good z) : 0 < ‖z‖ := by have := D.ha; linarith [h.2]

lemma Good.ne_zero {z : ℂ} (h : D.Good z) : z ≠ 0 := norm_pos_iff.mp h.pos

/-- The disc of radius `|z|/20` about a point of the smaller sector lies in `Good`. -/
lemma Inner.good_of_dist {z w : ℂ} (hz : D.Inner z) (hw : ‖w - z‖ ≤ ‖z‖ / 20) : D.Good w ∧
    19 / 20 * ‖z‖ ≤ ‖w‖ := by
  have h1 : ‖z‖ - ‖w - z‖ ≤ ‖w‖ := by
    have := norm_sub_norm_le z (z - w)
    rw [sub_sub_cancel, norm_sub_rev] at this
    linarith
  have h2 : 19 / 20 * ‖z‖ ≤ ‖w‖ := by linarith
  have h3 : |w.re - z.re| ≤ ‖w - z‖ := by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  refine ⟨⟨?_, ?_⟩, h2⟩
  · have := (abs_le.mp h3).1
    nlinarith [hz.1, norm_nonneg w]
  · linarith [hz.2, D.ha.le]

lemma Inner.good {z : ℂ} (hz : D.Inner z) : D.Good z :=
  (hz.good_of_dist (by simp; positivity)).1

variable (D)

lemma exists_inv {z : ℂ} (h : D.Good z) : ∃ Φ : 𝓗 →L[ℂ] 𝓗, ∃ hm : ∀ g, Φ g ∈ ouDomain D.ha,
    ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g :=
  sector_inverse_exists (hν1 := D.hν1) (hν2 := D.hν2) (hK0 := D.hK0) (hK := D.hK) D.hVμ D.hμa
    h.1 h.2 h.ne_zero

open Classical in
/-- **The scalar inverse** `Φ_z = (z - T)⁻¹` on `Good` (zero elsewhere). -/
noncomputable def inv (z : ℂ) : 𝓗 →L[ℂ] 𝓗 :=
  if h : D.Good z then Classical.choose (D.exists_inv h) else 0

variable {D}

lemma inv_spec {z : ℂ} (h : D.Good z) : ∃ hm : ∀ g, D.inv z g ∈ ouDomain D.ha,
    ∀ g, z • D.inv z g - 𝐓 ⟨D.inv z g, hm g⟩ = g := by
  have e : D.inv z = Classical.choose (D.exists_inv h) := dite_eq_left h
  rw [e]
  exact Classical.choose_spec (D.exists_inv h)

lemma inv_mem {z : ℂ} (h : D.Good z) (g : 𝓗) : D.inv z g ∈ ouDomain D.ha := (inv_spec h).fst g

lemma inv_eq {z : ℂ} (h : D.Good z) (g : 𝓗) :
    z • D.inv z g - 𝐓 ⟨D.inv z g, inv_mem h g⟩ = g := (inv_spec h).snd g

lemma inv_norm {z : ℂ} (h : D.Good z) : ‖D.inv z‖ ≤ 16 / ‖z‖ :=
  (sector_inverse_bounds (hν1 := D.hν1) (hν2 := D.hν2) (hK0 := D.hK0) (hK := D.hK) D.hVμ D.hμa
    h.1 h.2 h.ne_zero (D.inv z) (inv_mem h) (inv_eq h)).1

lemma inj {z : ℂ} (h : D.Good z) (u : ouDomain D.ha) (hu : z • (u : 𝓗) - 𝐓 u = 0) :
    (u : 𝓗) = 0 :=
  sector_injective (hν1 := D.hν1) (hν2 := D.hν2) (hK0 := D.hK0) (hK := D.hK) D.hVμ D.hμa h.1 h.2
    h.ne_zero u hu

/-- **The resolvent identity** `Φ_w = Φ_z + (z - w)Φ_zΦ_w` on `Good`. -/
theorem resolvent_identity {z w : ℂ} (hz : D.Good z) (hw : D.Good w) (g : 𝓗) :
    D.inv w g = D.inv z g + (z - w) • D.inv z (D.inv w g) := by
  set A : ouDomain D.ha := ⟨D.inv w g, inv_mem hw g⟩ with hAdef
  set Bz : ouDomain D.ha := ⟨D.inv z g, inv_mem hz g⟩ with hBdef
  set C : ouDomain D.ha := ⟨D.inv z (D.inv w g), inv_mem hz _⟩ with hCdef
  have hA : w • (A : 𝓗) - 𝐓 A = g := inv_eq hw g
  have hB : z • (Bz : 𝓗) - 𝐓 Bz = g := inv_eq hz g
  have hC : z • (C : 𝓗) - 𝐓 C = (A : 𝓗) := inv_eq hz (D.inv w g)
  have eA : 𝐓 A = w • (A : 𝓗) - g := by rw [← hA]; abel
  have eB : 𝐓 Bz = z • (Bz : 𝓗) - g := by rw [← hB]; abel
  have eC : 𝐓 C = z • (C : 𝓗) - (A : 𝓗) := by rw [← hC]; abel
  set u : ouDomain D.ha := A - Bz - (z - w) • C with hu
  have hu' : (u : 𝓗) = (A : 𝓗) - (Bz : 𝓗) - (z - w) • (C : 𝓗) := rfl
  have h0 : z • (u : 𝓗) - 𝐓 u = 0 := by
    have eT : 𝐓 u = 𝐓 A - 𝐓 Bz - (z - w) • 𝐓 C := by
      rw [hu, commonOp_sub, commonOp_sub, commonOp_smul]
    rw [eT, hu', eA, eB, eC]
    module
  have h1 := inj hz u h0
  rw [hu', sub_sub, sub_eq_zero] at h1
  exact h1

/-- `‖Φ_w - Φ_z‖ ≤ |z - w|(16/|z|)(16/|w|)`. -/
lemma inv_sub_norm {z w : ℂ} (hz : D.Good z) (hw : D.Good w) :
    ‖D.inv w - D.inv z‖ ≤ ‖z - w‖ * (16 / ‖z‖) * (16 / ‖w‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := hz.pos; have := hw.pos; positivity)
    fun g => ?_
  rw [sub_apply, resolvent_identity hz hw g, add_sub_cancel_left, norm_smul]
  calc ‖z - w‖ * ‖D.inv z (D.inv w g)‖ ≤ ‖z - w‖ * (16 / ‖z‖ * (16 / ‖w‖ * ‖g‖)) := by
        gcongr
        calc ‖D.inv z (D.inv w g)‖ ≤ ‖D.inv z‖ * ‖D.inv w g‖ := (D.inv z).le_opNorm _
          _ ≤ 16 / ‖z‖ * (16 / ‖w‖ * ‖g‖) := by
              gcongr
              · exact inv_norm hz
              · exact ((D.inv w).le_opNorm g).trans
                  (mul_le_mul_of_nonneg_right (inv_norm hw) (norm_nonneg _))
    _ = ‖z - w‖ * (16 / ‖z‖) * (16 / ‖w‖) * ‖g‖ := by ring

/-! ### Rows, columns and the kernel -/

variable (D)

lemma exists_row {z : ℂ} (h : D.Good z) {x : ℝ} (hx : 0 ≤ x) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤ 2 ^ 24 / ‖z‖ ^ 3 ∧ (∀ g, conjRep D.ha (D.inv z g) x = inner ℂ k g) ∧
      Integrable (fun t => Real.exp (2 * (√‖z‖ / 65) * |t - x|) * ‖k t‖ ^ 2) (ouMeasure a) ∧
      (∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - x|) * ‖k t‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤
        2 ^ 24 / ‖z‖ ^ 3 :=
  weighted_row (hν1 := D.hν1) (hν2 := D.hν2) (hK0 := D.hK0) (hK := D.hK) D.hVμ D.hμa h.1 h.2
    (D.inv z) (inv_mem h) (inv_eq h) hx

lemma exists_col {z : ℂ} (h : D.Good z) {y : ℝ} (hy : 0 ≤ y) :
    ∃ j : 𝓗, ‖j‖ ^ 4 ≤ 2 ^ 24 / ‖z‖ ^ 3 ∧
      (∀ g, conjRep D.ha (ContinuousLinearMap.adjoint (D.inv z) g) y = inner ℂ j g) ∧
      Integrable (fun t => Real.exp (2 * (√‖z‖ / 65) * |t - y|) * ‖j t‖ ^ 2) (ouMeasure a) ∧
      (∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - y|) * ‖j t‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤
        2 ^ 24 / ‖z‖ ^ 3 ∧ j ∈ formDomain D.ha ∧
      ∀ x, 0 ≤ x → (Real.exp (√‖z‖ / 65 * |x - y|) * ‖conjRep D.ha j x‖) ^ 8 ≤ 2 ^ 53 / ‖z‖ ^ 4 := by
  obtain ⟨j, h4, hj, hi, hb⟩ := weighted_col (hν1 := D.hν1) (hν2 := D.hν2) (hK0 := D.hK0)
    (hK := D.hK) D.hVμ D.hμa h.1 h.2 h.ne_zero (D.inv z) (inv_mem h) (inv_eq h) hy
  obtain ⟨j', hf, hj', hp⟩ := weighted_point_kernel (hν1 := D.hν1) (hν2 := D.hν2) (hK0 := D.hK0)
    (hK := D.hK) D.hVμ D.hμa h.1 h.2 h.ne_zero (D.inv z) (inv_mem h) (inv_eq h) hy
  have e : j' = j := ext_inner_right ℂ fun g => by rw [← hj', ← hj]
  rw [e] at hf hp
  exact ⟨j, h4, hj, hi, hb, hf, hp⟩

open Classical in
/-- **The kernel row** `k_x` of `Φ_z` at `x`: `√m(x)(Φ_zg)^(x) = ⟨k_x, g⟩`. -/
noncomputable def row (z : ℂ) (x : ℝ) : 𝓗 :=
  if h : D.Good z ∧ 0 ≤ x then Classical.choose (D.exists_row h.1 h.2) else 0

open Classical in
/-- **The kernel column** `j_y` of `Φ_z` at `y`: `√m(y)(Φ_z*g)^(y) = ⟨j_y, g⟩`. -/
noncomputable def col (z : ℂ) (y : ℝ) : 𝓗 :=
  if h : D.Good z ∧ 0 ≤ y then Classical.choose (D.exists_col h.1 h.2) else 0

/-- **The conjugated kernel** `Φ̂_z(x, y) = √m(x)(j_y)^(x)`. -/
noncomputable def kernel (z : ℂ) (x y : ℝ) : ℂ := conjRep D.ha (D.col z y) x

variable {D}

lemma row_spec {z : ℂ} (h : D.Good z) {x : ℝ} (hx : 0 ≤ x) :
    ‖D.row z x‖ ^ 4 ≤ 2 ^ 24 / ‖z‖ ^ 3 ∧
      (∀ g, conjRep D.ha (D.inv z g) x = inner ℂ (D.row z x) g) ∧
      Integrable (fun t => Real.exp (2 * (√‖z‖ / 65) * |t - x|) * ‖(D.row z x : 𝓗) t‖ ^ 2)
        (ouMeasure a) ∧
      (∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - x|) * ‖(D.row z x : 𝓗) t‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤
        2 ^ 24 / ‖z‖ ^ 3 := by
  have e : D.row z x = Classical.choose (D.exists_row h hx) := dite_eq_left ⟨h, hx⟩
  rw [e]
  exact Classical.choose_spec (D.exists_row h hx)

lemma col_spec {z : ℂ} (h : D.Good z) {y : ℝ} (hy : 0 ≤ y) :
    ‖D.col z y‖ ^ 4 ≤ 2 ^ 24 / ‖z‖ ^ 3 ∧
      (∀ g, conjRep D.ha (ContinuousLinearMap.adjoint (D.inv z) g) y = inner ℂ (D.col z y) g) ∧
      Integrable (fun t => Real.exp (2 * (√‖z‖ / 65) * |t - y|) * ‖(D.col z y : 𝓗) t‖ ^ 2)
        (ouMeasure a) ∧
      (∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - y|) * ‖(D.col z y : 𝓗) t‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤
        2 ^ 24 / ‖z‖ ^ 3 ∧ D.col z y ∈ formDomain D.ha ∧
      ∀ x, 0 ≤ x → (Real.exp (√‖z‖ / 65 * |x - y|) * ‖conjRep D.ha (D.col z y) x‖) ^ 8 ≤
        2 ^ 53 / ‖z‖ ^ 4 := by
  have e : D.col z y = Classical.choose (D.exists_col h hy) := dite_eq_left ⟨h, hy⟩
  rw [e]
  exact Classical.choose_spec (D.exists_col h hy)

/-- **M3 for the canonical kernel**: `(e^{c√R|x - y|}|Φ̂_z(x, y)|)⁸ ≤ 2⁵³/R⁴`. -/
theorem kernel_bound {z : ℂ} (h : D.Good z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.exp (√‖z‖ / 65 * |x - y|) * ‖D.kernel z x y‖) ^ 8 ≤ 2 ^ 53 / ‖z‖ ^ 4 :=
  (col_spec h hy).2.2.2.2.2 x hx

/-- **The kernel identity**: `Φ̂_z(x, y)` is the Lebesgue kernel of the conjugated inverse, in the
form `√m(y)(Φ_z*g)^(y) = ∫_0^∞ conj(Φ̂_z(x, y)) √m(x)g(x) dx` (the kernel of `Φ̂_z*` at `(y, x)` is
`conj Φ̂_z(x, y)`). -/
theorem kernel_identity {z : ℂ} (h : D.Good z) {y : ℝ} (hy : 0 ≤ y) (g : 𝓗) :
    conjRep D.ha (ContinuousLinearMap.adjoint (D.inv z) g) y =
      ∫ x in Ioi 0, conj (D.kernel z x y) * ((Real.exp (-(a * x ^ 2) / 4) : ℂ) * g x) := by
  rw [(col_spec h hy).2.1 g, inner_eq_integral_conjRep D.ha (col_spec h hy).2.2.2.2.1 g]
  rfl

lemma adj_mem_form {z : ℂ} (h : D.Good z) (g : 𝓗) :
    ContinuousLinearMap.adjoint (D.inv z) g ∈ formDomain D.ha := by
  obtain ⟨hS, -⟩ := adj_facts (hν1 := D.hν1) (hν2 := D.hν2) (hK0 := D.hK0) (hK := D.hK) D.hVμ
    D.hμa h.1 h.2 h.ne_zero (D.inv z) (inv_mem h) (inv_eq h)
  exact mem_formDomain_of_ouDomain D.ha ⟨_, hS g⟩

/-- **The transfer of the columns**: `j^w = j^z + (z - w)Φ_z j^w`. -/
theorem col_transfer {z w : ℂ} (hz : D.Good z) (hw : D.Good w) {y : ℝ} (hy : 0 ≤ y) :
    D.col w y = D.col z y + (z - w) • D.inv z (D.col w y) :=
  column_transfer D.ha (D.inv w) (D.inv z) w z (resolvent_identity hz hw) (adj_mem_form hw)
    (adj_mem_form hz) hy (col_spec hw hy).2.1 (col_spec hz hy).2.1

/-- **The transfer of the rows**: `k^w = k^z + conj(z - w)Φ_w*k^z`. -/
theorem row_transfer {z w : ℂ} (hz : D.Good z) (hw : D.Good w) {x : ℝ} (hx : 0 ≤ x) :
    D.row w x = D.row z x + (conj (z - w)) • ContinuousLinearMap.adjoint (D.inv w) (D.row z x) := by
  refine ext_inner_right ℂ fun g => ?_
  have hf1 : D.inv z g ∈ formDomain D.ha := mem_formDomain_of_ouDomain D.ha ⟨_, inv_mem hz g⟩
  have hf2 : (z - w) • D.inv z (D.inv w g) ∈ formDomain D.ha := by
    rw [← map_smul]; exact mem_formDomain_of_ouDomain D.ha ⟨_, inv_mem hz _⟩
  have hf3 : D.inv z g + (z - w) • D.inv z (D.inv w g) ∈ formDomain D.ha := by
    rw [← map_smul, ← map_add]; exact mem_formDomain_of_ouDomain D.ha ⟨_, inv_mem hz _⟩
  have hf4 : D.inv z (D.inv w g) ∈ formDomain D.ha :=
    mem_formDomain_of_ouDomain D.ha ⟨_, inv_mem hz _⟩
  have lhs : inner ℂ (D.row w x) g = conjRep D.ha (D.inv z g) x +
      (z - w) * conjRep D.ha (D.inv z (D.inv w g)) x := by
    rw [← (row_spec hw hx).2.1]
    conv_lhs => rw [resolvent_identity hz hw g]
    rw [conjRep_add_of_mem D.ha hf1 hf2 hf3 hx, conjRep_smul_of_mem D.ha (z - w) hf4 hf2 hx]
  rw [lhs, inner_add_left, inner_smul_left, Complex.conj_conj,
    ContinuousLinearMap.adjoint_inner_left, (row_spec hz hx).2.1, (row_spec hz hx).2.1]

/-- **The kernel difference**: `Φ̂_w(x, y) - Φ̂_z(x, y) = (z - w)⟨k^z_x, j^w_y⟩`. -/
theorem kernel_sub {z w : ℂ} (hz : D.Good z) (hw : D.Good w) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    D.kernel w x y - D.kernel z x y = (z - w) * inner ℂ (D.row z x) (D.col w y) := by
  have hfz := (col_spec hz hy).2.2.2.2.1
  have hfi : D.inv z (D.col w y) ∈ formDomain D.ha :=
    mem_formDomain_of_ouDomain D.ha ⟨_, inv_mem hz _⟩
  have hfs : (z - w) • D.inv z (D.col w y) ∈ formDomain D.ha := by
    rw [← map_smul]; exact mem_formDomain_of_ouDomain D.ha ⟨_, inv_mem hz _⟩
  have hsum : D.col z y + (z - w) • D.inv z (D.col w y) ∈ formDomain D.ha := by
    rw [← col_transfer hz hw hy]; exact (col_spec hw hy).2.2.2.2.1
  have e : D.kernel w x y = conjRep D.ha (D.col z y) x +
      (z - w) * inner ℂ (D.row z x) (D.col w y) := by
    show conjRep D.ha (D.col w y) x = _
    conv_lhs => rw [col_transfer hz hw hy]
    rw [conjRep_add_of_mem D.ha hfz hfs hsum hx, conjRep_smul_of_mem D.ha (z - w) hfi hfs hx,
      (row_spec hz hx).2.1]
  rw [e]
  show conjRep D.ha (D.col z y) x + (z - w) * inner ℂ (D.row z x) (D.col w y) -
    conjRep D.ha (D.col z y) x = _
  ring

/-! ### The derivatives -/

/-- Continuity of the columns: `‖j^w - j^z‖ ≤ |z - w|(16/|z|)‖j^w‖`. -/
lemma col_sub_norm {z w : ℂ} (hz : D.Good z) (hw : D.Good w) {y : ℝ} (hy : 0 ≤ y) :
    ‖D.col w y - D.col z y‖ ≤ ‖z - w‖ * (16 / ‖z‖) * ‖D.col w y‖ := by
  conv_lhs => rw [col_transfer hz hw hy]
  rw [add_sub_cancel_left, norm_smul, mul_assoc]
  gcongr
  exact ((D.inv z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (inv_norm hz) (norm_nonneg _))

/-- A uniform bound on the columns near `z`. -/
lemma col_norm_le {w : ℂ} (hw : D.Good w) {y : ℝ} (hy : 0 ≤ y) :
    ‖D.col w y‖ ≤ 1 + 2 ^ 24 / ‖w‖ ^ 3 := by
  have h4 := (col_spec hw hy).1
  have ht : ‖D.col w y‖ ≤ 1 + ‖D.col w y‖ ^ 4 := by
    rcases le_total ‖D.col w y‖ 1 with h | h
    · have := pow_nonneg (norm_nonneg (D.col w y)) 4
      linarith
    · have : ‖D.col w y‖ ≤ ‖D.col w y‖ ^ 4 := by
        calc ‖D.col w y‖ = ‖D.col w y‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖D.col w y‖ ^ 4 := pow_le_pow_right₀ h (by norm_num)
      linarith
  linarith

/-- `j^w → j^z` as `w → z` inside the smaller sector. -/
lemma tendsto_col {z : ℂ} (hz : D.Inner z) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun w => D.col w y) (𝓝 z) (𝓝 (D.col z y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzpos := hz.good.pos
  set C : ℝ := 16 / ‖z‖ * (1 + 2 ^ 24 / (19 / 20 * ‖z‖) ^ 3) with hC
  have hC0 : 0 ≤ C := by positivity
  refine squeeze_zero' (g := fun w => ‖z - w‖ * C) (Eventually.of_forall fun w => norm_nonneg _) ?_ ?_
  · have hball : ∀ᶠ w in 𝓝 z, ‖w - z‖ ≤ ‖z‖ / 20 := by
      filter_upwards [Metric.closedBall_mem_nhds z (by positivity : (0 : ℝ) < ‖z‖ / 20)] with w hw
      rwa [Metric.mem_closedBall, dist_eq_norm] at hw
    filter_upwards [hball] with w hw
    obtain ⟨hgw, hwz⟩ := hz.good_of_dist hw
    have h1 := col_sub_norm hz.good hgw hy
    have h2 := col_norm_le hgw hy
    have h3 : 1 + 2 ^ 24 / ‖w‖ ^ 3 ≤ 1 + 2 ^ 24 / (19 / 20 * ‖z‖) ^ 3 := by
      gcongr
    calc ‖D.col w y - D.col z y‖ ≤ ‖z - w‖ * (16 / ‖z‖) * ‖D.col w y‖ := h1
      _ ≤ ‖z - w‖ * (16 / ‖z‖) * (1 + 2 ^ 24 / (19 / 20 * ‖z‖) ^ 3) := by
          gcongr; exact h2.trans h3
      _ = ‖z - w‖ * C := by rw [hC]; ring
  · have : Tendsto (fun w => ‖z - w‖) (𝓝 z) (𝓝 0) := by
      have h0 : Tendsto (fun w => ‖z - w‖) (𝓝 z) (𝓝 ‖z - z‖) :=
        (tendsto_const_nhds.sub tendsto_id).norm
      simpa using h0
    simpa using this.mul_const C

/-- `Φ_w → Φ_z` in operator norm. -/
lemma tendsto_inv {z : ℂ} (hz : D.Inner z) :
    Tendsto (fun w => D.inv w) (𝓝 z) (𝓝 (D.inv z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzpos := hz.good.pos
  refine squeeze_zero' (g := fun w => ‖z - w‖ * (16 / ‖z‖) * (16 / (19 / 20 * ‖z‖)))
    (Eventually.of_forall fun w => norm_nonneg _) ?_ ?_
  · have hball : ∀ᶠ w in 𝓝 z, ‖w - z‖ ≤ ‖z‖ / 20 := by
      filter_upwards [Metric.closedBall_mem_nhds z (by positivity : (0 : ℝ) < ‖z‖ / 20)] with w hw
      rwa [Metric.mem_closedBall, dist_eq_norm] at hw
    filter_upwards [hball] with w hw
    obtain ⟨hgw, hwz⟩ := hz.good_of_dist hw
    refine (inv_sub_norm hz.good hgw).trans ?_
    gcongr
  · have : Tendsto (fun w => ‖z - w‖) (𝓝 z) (𝓝 0) := by
      have h0 : Tendsto (fun w => ‖z - w‖) (𝓝 z) (𝓝 ‖z - z‖) :=
        (tendsto_const_nhds.sub tendsto_id).norm
      simpa using h0
    simpa using (this.mul_const (16 / ‖z‖)).mul_const (16 / (19 / 20 * ‖z‖))

/-- A local `HasDerivAt` criterion: if `f w = f z + (w - z)g(w)` near `z` and `g` is continuous at
`z`, then `f'(z) = g(z)`. -/
lemma hasDerivAt_of_factor {f g : ℂ → ℂ} {z : ℂ} (hfg : ∀ᶠ w in 𝓝 z, f w = f z + (w - z) * g w)
    (hg : ContinuousAt g z) : HasDerivAt f (g z) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with w hw hne
  rw [slope_def_field, hw]
  have : w - z ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  ring

/-- **The first spectral derivative of the kernel**: on the smaller sector,
`∂_zΦ̂_z(x, y) = -⟨k_x, j_y⟩` (the kernel of `-Φ_z²`). -/
theorem hasDerivAt_kernel {z : ℂ} (hz : D.Inner z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivAt (fun w => D.kernel w x y) (-inner ℂ (D.row z x) (D.col z y)) z := by
  have hzpos := hz.good.pos
  have hball : ∀ᶠ w in 𝓝 z, ‖w - z‖ ≤ ‖z‖ / 20 := by
    filter_upwards [Metric.closedBall_mem_nhds z (by positivity : (0 : ℝ) < ‖z‖ / 20)] with w hw
    rwa [Metric.mem_closedBall, dist_eq_norm] at hw
  have hfg : ∀ᶠ w in 𝓝 z, D.kernel w x y =
      D.kernel z x y + (w - z) * (-inner ℂ (D.row z x) (D.col w y)) := by
    filter_upwards [hball] with w hw
    have hgw := (hz.good_of_dist hw).1
    have := kernel_sub hz.good hgw hx hy
    linear_combination this
  have hg : ContinuousAt (fun w => -inner ℂ (D.row z x) (D.col w y)) z :=
    (tendsto_const_nhds.inner (tendsto_col hz hy)).neg
  exact hasDerivAt_of_factor (f := fun w => D.kernel w x y)
    (g := fun w => -inner ℂ (D.row z x) (D.col w y)) hfg hg

/-- **The second spectral derivative of the kernel**: on the smaller sector,
`∂_z(-⟨k_x, j_y⟩) = 2⟨k_x, Φ_zj_y⟩`, so `∂_z²Φ̂_z(x, y) = 2⟨k_x, Φ_zj_y⟩` (the kernel of `2Φ_z³`). -/
theorem hasDerivAt_kernel1 {z : ℂ} (hz : D.Inner z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivAt (fun w => -inner ℂ (D.row w x) (D.col w y))
      (2 * inner ℂ (D.row z x) (D.inv z (D.col z y))) z := by
  have hzpos := hz.good.pos
  have hball : ∀ᶠ w in 𝓝 z, ‖w - z‖ ≤ ‖z‖ / 20 := by
    filter_upwards [Metric.closedBall_mem_nhds z (by positivity : (0 : ℝ) < ‖z‖ / 20)] with w hw
    rwa [Metric.mem_closedBall, dist_eq_norm] at hw
  have hfg : ∀ᶠ w in 𝓝 z, -inner ℂ (D.row w x) (D.col w y) =
      -inner ℂ (D.row z x) (D.col z y) + (w - z) * (inner ℂ (D.row z x) (D.inv w (D.col w y)) +
        inner ℂ (D.row z x) (D.inv z (D.col w y))) := by
    filter_upwards [hball] with w hw
    have hgw := (hz.good_of_dist hw).1
    have hr := row_transfer hz.good hgw hx
    have hc := col_transfer hz.good hgw hy
    have e1 : inner ℂ (D.row w x) (D.col w y) = inner ℂ (D.row z x) (D.col w y) +
        (z - w) * inner ℂ (D.row z x) (D.inv w (D.col w y)) := by
      rw [hr, inner_add_left, inner_smul_left, Complex.conj_conj,
        ContinuousLinearMap.adjoint_inner_left]
    have e2 : inner ℂ (D.row z x) (D.col w y) = inner ℂ (D.row z x) (D.col z y) +
        (z - w) * inner ℂ (D.row z x) (D.inv z (D.col w y)) := by
      conv_lhs => rw [hc]
      rw [inner_add_right, inner_smul_right]
    rw [e1, e2]
    ring
  have h1 : Tendsto (fun w => D.inv w (D.col w y)) (𝓝 z) (𝓝 (D.inv z (D.col z y))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (D.inv z, D.col z y)).comp
      ((tendsto_inv hz).prodMk_nhds (tendsto_col hz hy))
  have h2 : Tendsto (fun w => D.inv z (D.col w y)) (𝓝 z) (𝓝 (D.inv z (D.col z y))) :=
    ((D.inv z).continuous.tendsto _).comp (tendsto_col hz hy)
  have hg : ContinuousAt (fun w => inner ℂ (D.row z x) (D.inv w (D.col w y)) +
      inner ℂ (D.row z x) (D.inv z (D.col w y))) z :=
    (tendsto_const_nhds.inner h1).add (tendsto_const_nhds.inner h2)
  have h : HasDerivAt (fun w => -inner ℂ (D.row w x) (D.col w y))
      (inner ℂ (D.row z x) (D.inv z (D.col z y)) + inner ℂ (D.row z x) (D.inv z (D.col z y))) z :=
    hasDerivAt_of_factor hfg hg
  exact h.congr_deriv (by ring)

end ScalarData

end ThermoBlowup.AgmonScalar
