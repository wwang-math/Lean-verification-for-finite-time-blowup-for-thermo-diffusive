/-
Copyright (c) 2026. All rights reserved.

# The even-root estimate for the complex Riccati equation (`outv4:theorem`,
`nativesectorv4:robin`, `largeinterv4:cold`)

For `dg'' + axg' = λg`, `g(0) = 1`, `g'(0) = 0`, with `λ` in the sector `Re λ ≥ -s|λ|`
(`s ≤ 1/48`) and `|λ| ≥ 8a`, put `Q(x) = (a²x² + 4dλ)^{1/2}` (principal root) and
`v₊ = (-ax + Q)/(2d)`. Then `g` has no zero, and the error `e = g'/g - v₊` obeys
`e' = -(V + (Q + ax)/(2d))e + av₊/Q`; the cone property, the bootstrap `|e| ≤ 4|Q|/d` and the
variation-of-constants bound give

`|g'/g - v₊| ≤ (|Q(0)|/(2d))e^{-κx} + 16a/√(2d|λ|)`, `κ = √(2d|λ|)/(8d)`

on `[0, X]` (`riccati_even_root`), the estimate `(nativesectorv4:even-root)` and the bootstrap of
the proof of `outv4:theorem`.
-/
import ThermoBlowup.RiccatiRoot

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

/-- A positive real plus a sector element stays in the sector and is comparable in size. -/
lemma sector_sum {A s : ℝ} {B : ℂ} (hA : 0 ≤ A) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hB : -(s * ‖B‖) ≤ B.re) :
    -(s * ‖(A : ℂ) + B‖) ≤ ((A : ℂ) + B).re ∧ (A + ‖B‖) / 2 ≤ ‖(A : ℂ) + B‖ := by
  have hre : ((A : ℂ) + B).re = A + B.re := by simp
  have him : ((A : ℂ) + B).im = B.im := by simp
  have hnw : ‖(A : ℂ) + B‖ ^ 2 = (A + B.re) ^ 2 + B.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hnB : ‖B‖ ^ 2 = B.re ^ 2 + B.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hB0 := norm_nonneg B
  constructor
  · have h1 : ‖B‖ ≤ ‖(A : ℂ) + B‖ + A := by
      have := norm_sub_norm_le B (-(A : ℂ))
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA, sub_neg_eq_add,
        add_comm] at this
      linarith
    have h2 : s * ‖B‖ ≤ s * (‖(A : ℂ) + B‖ + A) := mul_le_mul_of_nonneg_left h1 hs0
    have h3 : s * A ≤ A := by nlinarith
    rw [hre]
    nlinarith
  · have h2 : ((A + ‖B‖) / 2) ^ 2 ≤ ‖(A : ℂ) + B‖ ^ 2 := by
      have h4 : s * ‖B‖ ≤ ‖B‖ / 2 := by nlinarith
      have h5 : -(‖B‖ / 2) ≤ B.re := by linarith
      rw [hnw]
      nlinarith [sq_nonneg (A - ‖B‖), mul_le_mul_of_nonneg_left h5 hA]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h2

/-- Facts on the principal square root in a sector. -/
lemma sqrt_sector {w : ℂ} {s : ℝ} (hs1 : s ≤ 1 / 2) (hw : -(s * ‖w‖) ≤ w.re) :
    (w ^ (2⁻¹ : ℂ)) ^ 2 = w ∧ ‖w ^ (2⁻¹ : ℂ)‖ ^ 2 = ‖w‖ ∧
      ‖w ^ (2⁻¹ : ℂ)‖ / 2 ≤ (w ^ (2⁻¹ : ℂ)).re := by
  have hsq : (w ^ (2⁻¹ : ℂ)) ^ 2 = w := by
    simp
  have hn : ‖w ^ (2⁻¹ : ℂ)‖ ^ 2 = ‖w‖ := by rw [← norm_pow, hsq]
  refine ⟨hsq, hn, ?_⟩
  rw [Complex.cpow_inv_two_re]
  have hQ : ‖w ^ (2⁻¹ : ℂ)‖ = √‖w‖ := by
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  rw [hQ]
  have hw0 := norm_nonneg w
  have h1 : s * ‖w‖ ≤ ‖w‖ / 2 := by nlinarith
  apply (Real.le_sqrt (by positivity) (by linarith)).mpr
  rw [div_pow, Real.sq_sqrt hw0]
  linarith

/-- A nonzero sector element lies in the slit plane. -/
lemma mem_slitPlane_of_sector {w : ℂ} {s : ℝ} (hs1 : s < 1) (hw0 : w ≠ 0)
    (hw : -(s * ‖w‖) ≤ w.re) : w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨hre, him⟩ := h
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hn : ‖w‖ ^ 2 = w.re ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, him]; ring
  have hn' : ‖w‖ = -w.re := by
    have h1 : ‖w‖ = |w.re| := by
      rw [← Real.sqrt_sq (norm_nonneg w), hn, Real.sqrt_sq_eq_abs]
    rw [h1, abs_of_nonpos hre]
  have : (1 - s) * ‖w‖ ≤ 0 := by nlinarith
  have : 0 < (1 - s) * ‖w‖ := mul_pos (by linarith) hpos
  linarith

/-- A sector element other than `0` is not a nonpositive real. -/
lemma sector_not_nonpos {lam : ℂ} {s : ℝ} (hs1 : s < 1) (hlam0 : lam ≠ 0)
    (hsec : -(s * ‖lam‖) ≤ lam.re) : lam.im ≠ 0 ∨ 0 < lam.re := by
  have := mem_slitPlane_of_sector hs1 hlam0 hsec
  rw [Complex.mem_slitPlane_iff] at this
  tauto

/-- The radicand `w(x) = a²x² + 4dλ`. -/
noncomputable def rootW (a d : ℝ) (lam : ℂ) (x : ℝ) : ℂ := (((a * x) ^ 2 : ℝ) : ℂ) + 4 * d * lam

/-- The root `Q(x) = (a²x² + 4dλ)^{1/2}`. -/
noncomputable def rootQ (a d : ℝ) (lam : ℂ) (x : ℝ) : ℂ := rootW a d lam x ^ (2⁻¹ : ℂ)

/-- The frozen root `v₊ = (-ax + Q)/(2d)`. -/
noncomputable def rootV (a d : ℝ) (lam : ℂ) (x : ℝ) : ℂ := (-((a * x : ℝ) : ℂ) + rootQ a d lam x) / (2 * d)

section Root

variable {a d s : ℝ} {lam : ℂ}

lemma rootW_sector (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (x : ℝ) :
    -(s * ‖rootW a d lam x‖) ≤ (rootW a d lam x).re ∧
      ((a * x) ^ 2 + 4 * d * ‖lam‖) / 2 ≤ ‖rootW a d lam x‖ := by
  have hB : -(s * ‖(4 * d : ℂ) * lam‖) ≤ ((4 * d : ℂ) * lam).re := by
    have e1 : ‖(4 * d : ℂ) * lam‖ = 4 * d * ‖lam‖ := by
      rw [norm_mul]
      have : ‖(4 * d : ℂ)‖ = 4 * d := by
        rw [show (4 * d : ℂ) = ((4 * d : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [this]
    have e2 : ((4 * d : ℂ) * lam).re = 4 * d * lam.re := by
      rw [show (4 * d : ℂ) = ((4 * d : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hsec (by positivity : (0 : ℝ) ≤ 4 * d)
    linarith
  have h := sector_sum (A := (a * x) ^ 2) (sq_nonneg _) hs0 hs1 hB
  have e1 : ‖(4 * d : ℂ) * lam‖ = 4 * d * ‖lam‖ := by
    rw [norm_mul]
    have : ‖(4 * d : ℂ)‖ = 4 * d := by
      rw [show (4 * d : ℂ) = ((4 * d : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [this]
  rw [e1] at h
  unfold rootW
  rw [show (4 : ℂ) * d * lam = (4 * d : ℂ) * lam by ring]
  exact h

lemma rootW_ne_zero (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (x : ℝ) : rootW a d lam x ≠ 0 := by
  intro h
  have := (rootW_sector (a := a) hd hs0 hs1 hsec x).2
  rw [h, norm_zero] at this
  have : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  nlinarith [sq_nonneg (a * x)]

lemma rootQ_facts (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (x : ℝ) :
    rootQ a d lam x ^ 2 = rootW a d lam x ∧ ‖rootQ a d lam x‖ ^ 2 = ‖rootW a d lam x‖ ∧
      ‖rootQ a d lam x‖ / 2 ≤ (rootQ a d lam x).re :=
  sqrt_sector hs1 (rootW_sector hd hs0 hs1 hsec x).1

lemma rootQ_norm_lower (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (x : ℝ) :
    √(2 * d * ‖lam‖) ≤ ‖rootQ a d lam x‖ ∧ a * |x| ≤ √2 * ‖rootQ a d lam x‖ := by
  obtain ⟨-, hn, -⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec x
  have hw := (rootW_sector (a := a) hd hs0 hs1 hsec x).2
  have hl := norm_nonneg lam
  constructor
  · apply Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [hn]; nlinarith [sq_nonneg (a * x)]
  · rcases le_or_gt 0 a with ha | ha
    · have h1 : (a * |x|) ^ 2 ≤ (√2 * ‖rootQ a d lam x‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hn, sq_abs]
        have : (a * x) ^ 2 = a ^ 2 * x ^ 2 := by ring
        nlinarith [sq_nonneg (a * x)]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp h1
    · have : a * |x| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (abs_nonneg x)
      have : 0 ≤ √2 * ‖rootQ a d lam x‖ := by positivity
      linarith

lemma rootQ_hasDerivAt (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (x : ℝ) :
    HasDerivAt (rootQ a d lam) (((a ^ 2 * x : ℝ) : ℂ) / rootQ a d lam x) x := by
  have hw0 := rootW_ne_zero (a := a) hd hs0 hs1 hsec hlam0 x
  have hslit : rootW a d lam x ∈ Complex.slitPlane :=
    mem_slitPlane_of_sector (by linarith) hw0 (rootW_sector hd hs0 hs1 hsec x).1
  have hwd : HasDerivAt (rootW a d lam) (((2 * a ^ 2 * x : ℝ) : ℂ)) x := by
    have h1 : HasDerivAt (fun x : ℝ => (a * x) ^ 2) (2 * a ^ 2 * x) x := by
      have := ((hasDerivAt_id' x).const_mul a).pow 2
      refine this.congr_deriv ?_
      simp; ring
    exact (h1.ofReal_comp).add_const (4 * d * lam)
  have hc : HasDerivAt (fun z : ℂ => z ^ (2⁻¹ : ℂ))
      ((2⁻¹ : ℂ) * rootW a d lam x ^ ((2⁻¹ : ℂ) - 1)) (rootW a d lam x) :=
    (Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt
  have h := hc.comp x hwd
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = rootW a d lam x ^ (2⁻¹ : ℂ) := ⟨_, rfl⟩
  obtain ⟨hsq, -, -⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec x
  have hsq' : Q ^ 2 = rootW a d lam x := by rw [hQdef]; exact hsq
  have hQ0 : Q ≠ 0 := by intro h0; apply hw0; rw [← hsq', h0]; ring
  have hrQ : rootQ a d lam x = Q := hQdef.symm
  rw [Complex.cpow_sub _ _ hw0, Complex.cpow_one, ← hQdef] at h
  rw [hrQ]
  refine h.congr_deriv ?_
  rw [← hsq']
  field_simp
  push_cast
  ring

lemma rootQ_continuous (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) : Continuous (rootQ a d lam) :=
  continuous_iff_continuousAt.mpr fun x =>
    (rootQ_hasDerivAt hd hs0 hs1 hsec hlam0 x).continuousAt

/-- The frozen root solves `dv² + axv = λ`. -/
lemma rootV_quadratic (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (x : ℝ) :
    (d : ℂ) * rootV a d lam x ^ 2 + ((a * x : ℝ) : ℂ) * rootV a d lam x = lam := by
  obtain ⟨hsq, -, -⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec x
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hv : (2 * d : ℂ) * rootV a d lam x = -((a * x : ℝ) : ℂ) + rootQ a d lam x := by
    unfold rootV; field_simp
  have h4 : (4 * d : ℂ) * ((d : ℂ) * rootV a d lam x ^ 2 + ((a * x : ℝ) : ℂ) * rootV a d lam x
      - lam) = 0 := by
    unfold rootW at hsq
    push_cast at hsq hv ⊢
    linear_combination hsq + (2 * d * rootV a d lam x + a * x + rootQ a d lam x) * hv
  have h4d : (4 * d : ℂ) ≠ 0 := by
    have : (4 * d : ℂ) = ((4 * d : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h4d)

lemma rootV_hasDerivAt (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (x : ℝ) :
    HasDerivAt (rootV a d lam) (-(a : ℂ) * rootV a d lam x / rootQ a d lam x) x := by
  have hQd := rootQ_hasDerivAt (a := a) hd hs0 hs1 hsec hlam0 x
  have hw0 := rootW_ne_zero (a := a) hd hs0 hs1 hsec hlam0 x
  obtain ⟨hsq, -, -⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec x
  have hQ0 : rootQ a d lam x ≠ 0 := by
    intro h0; apply hw0; rw [← hsq, h0]; ring
  have hlin : HasDerivAt (fun x : ℝ => -(((a * x : ℝ)) : ℂ)) (-(a : ℂ)) x := by
    have := ((hasDerivAt_id' x).const_mul a).ofReal_comp.neg
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp
  have h := (hlin.add hQd).div_const (2 * d : ℂ)
  unfold rootV
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  field_simp
  push_cast
  ring

lemma rootV_norm_le (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) {x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    ‖rootV a d lam x‖ ≤ 2 * ‖rootQ a d lam x‖ / d := by
  have h := (rootQ_norm_lower (a := a) hd hs0 hs1 hsec x).2
  rw [abs_of_nonneg hx] at h
  unfold rootV
  rw [norm_div]
  have h2 : ‖(2 * d : ℂ)‖ = 2 * d := by
    rw [show (2 * d : ℂ) = ((2 * d : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2, div_le_div_iff₀ (by positivity) hd]
  have h3 : ‖-(((a * x : ℝ)) : ℂ) + rootQ a d lam x‖ ≤ a * x + ‖rootQ a d lam x‖ := by
    calc _ ≤ ‖-(((a * x : ℝ)) : ℂ)‖ + ‖rootQ a d lam x‖ := norm_add_le _ _
      _ = a * x + ‖rootQ a d lam x‖ := by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hs2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hQ := norm_nonneg (rootQ a d lam x)
  have h5 : √2 * ‖rootQ a d lam x‖ ≤ 3 / 2 * ‖rootQ a d lam x‖ :=
    mul_le_mul_of_nonneg_right hs2 hQ
  have h4 : ‖-(((a * x : ℝ)) : ℂ) + rootQ a d lam x‖ ≤ 4 * ‖rootQ a d lam x‖ := by linarith
  have h6 := mul_le_mul_of_nonneg_right h4 hd.le
  linarith

lemma rootQ_ne_zero (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (x : ℝ) : rootQ a d lam x ≠ 0 := by
  have hw0 := rootW_ne_zero (a := a) hd hs0 hs1 hsec hlam0 x
  obtain ⟨hsq, -, -⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec x
  intro h0; apply hw0; rw [← hsq, h0]; ring

lemma rootV_continuous (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) : Continuous (rootV a d lam) :=
  continuous_iff_continuousAt.mpr fun x =>
    (rootV_hasDerivAt hd hs0 hs1 hsec hlam0 x).continuousAt

lemma rootQ_norm_sq_zero (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) : ‖rootQ a d lam 0‖ ^ 2 = 4 * d * ‖lam‖ := by
  obtain ⟨-, hn, -⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec 0
  rw [hn]
  unfold rootW
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Complex.ofReal_zero, zero_add]
  rw [norm_mul]
  have : ‖(4 * d : ℂ)‖ = 4 * d := by
    rw [show (4 * d : ℂ) = ((4 * d : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [this]

/-- The phase `Φ(y) = ∫₀^y (Q(t) + at)/(2d) dt` of the integrating factor. -/
noncomputable def rootPhase (a d : ℝ) (lam : ℂ) (y : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..y, (rootQ a d lam t + ((a * t : ℝ) : ℂ)) / (2 * d)

lemma rootPhase_hasDerivAt (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (y : ℝ) :
    HasDerivAt (rootPhase a d lam) ((rootQ a d lam y + ((a * y : ℝ) : ℂ)) / (2 * d)) y := by
  have hQc := rootQ_continuous (a := a) hd hs0 hs1 hsec hlam0
  have hc : Continuous (fun t : ℝ => (rootQ a d lam t + ((a * t : ℝ) : ℂ)) / (2 * d)) :=
    (hQc.add (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).div_const _
  exact (hc.integral_hasStrictDerivAt 0 y).hasDerivAt

end Root

/-! ### The error equation and the integrating factor -/

/-- The algebra of the Riccati error equation `e' = -(V + (Q + ax)/(2d))e + av₊/Q + E/d`. -/
lemma riccati_error_algebra {G G1 G2 v Q lam : ℂ} {d ay E : ℝ} (hG : G ≠ 0) (hd : d ≠ 0)
    (hode : (d : ℂ) * G2 + (ay : ℂ) * G1 - (E : ℂ) * G = lam * G)
    (hQv : (2 * d : ℂ) * v = -(ay : ℂ) + Q)
    (hquad : (d : ℂ) * v ^ 2 + (ay : ℂ) * v = lam) :
    (G2 * G - G1 * G1) / G ^ 2 =
      -(G1 / G + (Q + ay) / (2 * d)) * (G1 / G - v) + (E : ℂ) / d := by
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have e1 : (G2 * G - G1 * G1) / G ^ 2 = G2 / G - (G1 / G) ^ 2 := by
    field_simp
  have e2 : G2 / G = (lam + E - ay * (G1 / G)) / d := by
    field_simp
    linear_combination hode
  have hQ : Q = 2 * d * v + ay := by linear_combination -hQv
  rw [e1, e2, hQ]
  generalize G1 / G = V
  field_simp
  linear_combination (-2 : ℂ) * hquad

section EvenRoot

variable {a d s : ℝ} {lam : ℂ} {g g1 g2 : ℝ → ℂ} {E : ℝ → ℝ}

/-- The error `e = g'/g - v₊` solves `e' = -ωe + f`. -/
lemma riccati_error_hasDerivAt {y : ℝ} (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (hg : HasDerivAt g (g1 y) y) (hg1 : HasDerivAt g1 (g2 y) y) (hgy : g y ≠ 0)
    (hode : (d : ℂ) * g2 y + (a * y : ℝ) * g1 y - (E y : ℂ) * g y = lam * g y) :
    HasDerivAt (fun x => g1 x / g x - rootV a d lam x)
      (-(g1 y / g y + (rootQ a d lam y + ((a * y : ℝ) : ℂ)) / (2 * d)) *
          (g1 y / g y - rootV a d lam y) +
        ((a : ℂ) * rootV a d lam y / rootQ a d lam y + (E y : ℂ) / d)) y := by
  have hV := hg1.div hg hgy
  have hv := rootV_hasDerivAt (a := a) hd hs0 hs1 hsec hlam0 y
  have h := hV.sub hv
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hQv : (2 * d : ℂ) * rootV a d lam y = -((a * y : ℝ) : ℂ) + rootQ a d lam y := by
    unfold rootV
    field_simp
  have hquad := rootV_quadratic (a := a) hd hs0 hs1 hsec y
  have key := riccati_error_algebra (E := E y) hgy hd.ne' hode hQv hquad
  rw [key]
  ring

/-- The integrating factor `I = g e^{Φ}` solves `I' = ωI`. -/
lemma riccati_factor_hasDerivAt {y : ℝ} (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (hg : HasDerivAt g (g1 y) y) (hgy : g y ≠ 0) :
    HasDerivAt (fun x => g x * Complex.exp (rootPhase a d lam x))
      ((g1 y / g y + (rootQ a d lam y + ((a * y : ℝ) : ℂ)) / (2 * d)) *
        (g y * Complex.exp (rootPhase a d lam y))) y := by
  have hΦ := rootPhase_hasDerivAt (a := a) hd hs0 hs1 hsec hlam0 y
  have h := hg.mul hΦ.cexp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  field_simp

/-- **One variation-of-constants step** under the bootstrap hypothesis `|e| ≤ 4|Q|/d`: the cone
bound `Re V ≥ -s|V|`, `s ≤ 1/48`, gives `Re ω ≥ |Q|/(8d) ≥ κ`. -/
lemma riccati_even_step {ε X x : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 48) (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) (hEc : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) (hEε : ∀ x, E x ≤ ε)
    (hode : ∀ x ∈ Icc 0 X, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E x : ℂ) * g x = lam * g x)
    (hnz : ∀ x ∈ Icc 0 X, g x ≠ 0)
    (hcone : ∀ x ∈ Icc 0 X, -(s * ‖g1 x / g x‖) ≤ (g1 x / g x).re)
    (hx : x ∈ Icc 0 X)
    (hboot : ∀ y ∈ Icc 0 x, ‖g1 y / g y - rootV a d lam y‖ ≤ 4 * (‖rootQ a d lam y‖ / d)) :
    ‖g1 x / g x - rootV a d lam x‖ ≤
      ‖g1 0 / g 0 - rootV a d lam 0‖ * Real.exp (-(√(2 * d * ‖lam‖) / (8 * d) * (x - 0))) +
        (2 * a + ε) / d / (√(2 * d * ‖lam‖) / (8 * d)) := by
  have hsub : ∀ y ∈ Icc 0 x, y ∈ Icc 0 X := fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
  have hs1 : s ≤ 1 / 2 := by linarith
  have hlampos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  have hκ : 0 < √(2 * d * ‖lam‖) / (8 * d) :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hQc := rootQ_continuous (a := a) hd hs0 hs1 hsec hlam0
  have hVc := rootV_continuous (a := a) hd hs0 hs1 hsec hlam0
  have hQ0 := rootQ_ne_zero (a := a) hd hs0 hs1 hsec hlam0
  apply vc_bound (e := fun y => g1 y / g y - rootV a d lam y)
    (ω := fun y => g1 y / g y + (rootQ a d lam y + ((a * y : ℝ) : ℂ)) / (2 * d))
    (f := fun y => (a : ℂ) * rootV a d lam y / rootQ a d lam y + (E y : ℂ) / d)
    (I := fun y => g y * Complex.exp (rootPhase a d lam y)) hx.1 hκ
  · intro y hy
    exact riccati_error_hasDerivAt hd hs0 hs1 hsec hlam0 (hg y) (hg1 y) (hnz y (hsub y hy))
      (hode y (hsub y hy))
  · intro y hy
    exact riccati_factor_hasDerivAt hd hs0 hs1 hsec hlam0 (hg y) (hnz y (hsub y hy))
  · intro y hy
    exact mul_ne_zero (hnz y (hsub y hy)) (Complex.exp_ne_zero _)
  · have : Continuous (fun y => (a : ℂ) * rootV a d lam y / rootQ a d lam y + (E y : ℂ) / d) :=
      ((continuous_const.mul hVc).div hQc hQ0).add
        ((Complex.continuous_ofReal.comp hEc).div_const _)
    exact this.continuousOn
  · intro y hy
    have hyX := hsub y hy
    have hVy := hcone y hyX
    have hb := hboot y hy
    have hvn := rootV_norm_le (a := a) hd hs0 hs1 hsec hy.1 ha
    obtain ⟨-, -, hQre⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec y
    have hQl := (rootQ_norm_lower (a := a) hd hs0 hs1 hsec y).1
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖rootQ a d lam y‖ / d := ⟨_, rfl⟩
    have hV : ‖g1 y / g y‖ ≤ 6 * u := by
      have h1 := norm_sub_norm_le (g1 y / g y) (rootV a d lam y)
      have h2 : ‖rootV a d lam y‖ ≤ 2 * u := by rw [hu, ← mul_div_assoc]; exact hvn
      rw [← hu] at hb
      linarith
    have hre : (g1 y / g y + (rootQ a d lam y + ((a * y : ℝ) : ℂ)) / (2 * d)).re =
        (g1 y / g y).re + ((rootQ a d lam y).re + a * y) / (2 * d) := by
      rw [Complex.add_re, show (2 * d : ℂ) = ((2 * d : ℝ) : ℂ) by push_cast; ring,
        Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re]
    show √(2 * d * ‖lam‖) / (8 * d) ≤
      (g1 y / g y + (rootQ a d lam y + ((a * y : ℝ) : ℂ)) / (2 * d)).re
    rw [hre]
    have h1 : u / 4 ≤ ((rootQ a d lam y).re + a * y) / (2 * d) := by
      have hay : 0 ≤ a * y := mul_nonneg ha hy.1
      calc u / 4 = (‖rootQ a d lam y‖ / 2) / (2 * d) := by rw [hu]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : √(2 * d * ‖lam‖) / (8 * d) ≤ u / 8 := by
      rw [hu]
      calc √(2 * d * ‖lam‖) / (8 * d) ≤ ‖rootQ a d lam y‖ / (8 * d) :=
            div_le_div_of_nonneg_right hQl (by positivity)
        _ = ‖rootQ a d lam y‖ / d / 8 := by ring
    have h3 : s * ‖g1 y / g y‖ ≤ 1 / 48 * (6 * u) :=
      mul_le_mul hs hV (norm_nonneg _) (by norm_num)
    linarith
  · intro y hy
    have hvn := rootV_norm_le (a := a) hd hs0 hs1 hsec hy.1 ha
    have hQpos : 0 < ‖rootQ a d lam y‖ := norm_pos_iff.mpr (hQ0 y)
    have hd' : d ≠ 0 := hd.ne'
    have e1 : ‖(a : ℂ) * rootV a d lam y / rootQ a d lam y‖ =
        a * ‖rootV a d lam y‖ / ‖rootQ a d lam y‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    have e2 : a * ‖rootV a d lam y‖ / ‖rootQ a d lam y‖ ≤ 2 * a / d := by
      rw [div_le_div_iff₀ hQpos hd]
      have h1 := mul_le_mul_of_nonneg_left hvn ha
      have h2 := mul_le_mul_of_nonneg_right h1 hd.le
      have h3 : a * (2 * ‖rootQ a d lam y‖ / d) * d = 2 * a * ‖rootQ a d lam y‖ := by
        rw [mul_assoc, div_mul_cancel₀ _ hd']; ring
      linarith
    have e3 : ‖(E y : ℂ) / d‖ ≤ ε / d := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hE0 y), abs_of_pos hd]
      exact div_le_div_of_nonneg_right (hEε y) hd.le
    calc ‖(a : ℂ) * rootV a d lam y / rootQ a d lam y + (E y : ℂ) / d‖
        ≤ ‖(a : ℂ) * rootV a d lam y / rootQ a d lam y‖ + ‖(E y : ℂ) / d‖ := norm_add_le _ _
      _ ≤ 2 * a / d + ε / d := by rw [e1]; linarith
      _ = (2 * a + ε) / d := by ring

/-- Closing the bootstrap: the variation-of-constants bound is at most `2|Q(x)|/d` when
`|λ| ≥ 8a + 4ε`. -/
lemma riccati_close {ε q0 qx en κx : ℝ} (hd : 0 < d) (hlampos : 0 < ‖lam‖)
    (hlam : 8 * a + 4 * ε ≤ ‖lam‖) (hq0 : q0 ^ 2 = 4 * d * ‖lam‖) (hq0n : 0 ≤ q0)
    (hqx : √(2 * d * ‖lam‖) ≤ qx) (hen : en = q0 / (2 * d)) (hκx : 0 ≤ κx) :
    en * Real.exp (-κx) + (2 * a + ε) / d / (√(2 * d * ‖lam‖) / (8 * d)) ≤ 2 * (qx / d) := by
  obtain ⟨r, hr⟩ : ∃ r, r = √(2 * d * ‖lam‖) := ⟨_, rfl⟩
  rw [← hr] at hqx ⊢
  have hrpos : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 2 * d * ‖lam‖ := by rw [hr]; exact Real.sq_sqrt (by positivity)
  have hqxpos : 0 < qx := lt_of_lt_of_le hrpos hqx
  have hq02 : q0 ≤ 2 * qx := by
    have h1 : q0 ^ 2 ≤ (2 * qx) ^ 2 := by
      have : r ^ 2 ≤ qx ^ 2 := pow_le_pow_left₀ hrpos.le hqx 2
      nlinarith
    exact (sq_le_sq₀ hq0n (by positivity)).mp h1
  have hexp : Real.exp (-κx) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hen0 : 0 ≤ en := by rw [hen]; positivity
  have t1 : en * Real.exp (-κx) ≤ qx / d := by
    calc en * Real.exp (-κx) ≤ en * 1 := mul_le_mul_of_nonneg_left hexp hen0
      _ = q0 / (2 * d) := by rw [hen, mul_one]
      _ ≤ 2 * qx / (2 * d) := div_le_div_of_nonneg_right hq02 (by positivity)
      _ = qx / d := by field_simp
  have t2 : (2 * a + ε) / d / (r / (8 * d)) ≤ qx / d := by
    have e : (2 * a + ε) / d / (r / (8 * d)) = 8 * (2 * a + ε) / r := by
      field_simp
    rw [e]
    calc 8 * (2 * a + ε) / r ≤ r / d := by
          rw [div_le_div_iff₀ hrpos hd, ← sq, hr2]
          nlinarith
      _ ≤ qx / d := div_le_div_of_nonneg_right hqx hd.le
  linarith

/-- **The even-root estimate** (`nativesectorv4:even-root`). Let `d > 0`, `a ≥ 0`, `λ ≠ 0` in the
sector `Re λ ≥ -s|λ|` with `0 ≤ s ≤ 1/48`, `0 ≤ E ≤ ε` continuous, and `|λ| ≥ 8a + 4ε`. If `g`
solves `dg'' + axg' = (λ + E)g` on `[0, X]` with `g(0) = 1`, `g'(0) = 0`, then on `[0, X]`
`g` has no zero, `|g'/g - v₊| ≤ 4|Q|/d`, and

`|g'/g - v₊| ≤ √(|λ|/d) e^{-κx} + 8(2a + ε)/√(2d|λ|)`, `κ = √(2d|λ|)/(8d)`,

where `Q = (a²x² + 4dλ)^{1/2}` and `v₊ = (-ax + Q)/(2d)` (principal root). -/
theorem riccati_even_root {ε X : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 48) (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (hlam : 8 * a + 4 * ε ≤ ‖lam‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1) (hEc : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) (hEε : ∀ x, E x ≤ ε)
    (hode : ∀ x ∈ Icc 0 X, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E x : ℂ) * g x = lam * g x)
    (hneu : g1 0 = 0) (hg0 : g 0 = 1) :
    ∀ x ∈ Icc 0 X, g x ≠ 0 ∧
      ‖g1 x / g x - rootV a d lam x‖ ≤ 4 * (‖rootQ a d lam x‖ / d) ∧
      ‖g1 x / g x - rootV a d lam x‖ ≤
        √(‖lam‖ / d) * Real.exp (-(√(2 * d * ‖lam‖) / (8 * d) * x)) +
          8 * (2 * a + ε) / √(2 * d * ‖lam‖) := by
  have hs1 : s ≤ 1 / 2 := by linarith
  have hlampos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  -- zero-freeness and the cone
  have hode' : ∀ x ∈ Icc 0 X, (d : ℂ) * g2 x - ((-a) * x : ℝ) * g1 x - (E x : ℂ) * g x =
      lam * g x := by
    intro x hx
    have := hode x hx
    push_cast at this ⊢
    linear_combination this
  have hlam' := sector_not_nonpos (by linarith : s < 1) hlam0 hsec
  have hnz := cone_nonvanishing hd hg hg1 hgc hg1c hEc hE0 hode' hneu
    (by rw [hg0]; exact one_ne_zero) hlam'
  have hcone : ∀ x ∈ Icc 0 X, -(s * ‖g1 x / g x‖) ≤ (g1 x / g x).re := by
    intro x hx
    obtain ⟨s', t, hs', ht, heq⟩ :=
      cone_logDeriv hd hg hg1 hgc hg1c hEc hE0 hode' hneu hx (hnz x hx)
    rw [heq]
    exact cone_sector_re hs0 (by linarith) hsec hs' ht
  -- the initial error
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have he0 : g1 0 / g 0 - rootV a d lam 0 = -(rootQ a d lam 0 / (2 * d)) := by
    rw [hneu, hg0]
    unfold rootV
    push_cast
    ring
  have hQ0sq := rootQ_norm_sq_zero (a := a) hd hs0 hs1 hsec
  have hQ0 := rootQ_ne_zero (a := a) hd hs0 hs1 hsec hlam0
  have hen : ‖g1 0 / g 0 - rootV a d lam 0‖ = ‖rootQ a d lam 0‖ / (2 * d) := by
    rw [he0, norm_neg, norm_div]
    congr 1
    rw [show (2 * d : ℂ) = ((2 * d : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hQc := rootQ_continuous (a := a) hd hs0 hs1 hsec hlam0
  have hVc := rootV_continuous (a := a) hd hs0 hs1 hsec hlam0
  -- the step bound, closed
  have hclose : ∀ x ∈ Icc 0 X,
      (∀ y ∈ Icc 0 x, ‖g1 y / g y - rootV a d lam y‖ ≤ 4 * (‖rootQ a d lam y‖ / d)) →
      ‖g1 x / g x - rootV a d lam x‖ ≤ 4 / 2 * (‖rootQ a d lam x‖ / d) := by
    intro x hx hb
    have hstep := riccati_even_step hd ha hs0 hs hsec hlam0 hg hg1 hEc hE0 hEε hode hnz hcone
      hx hb
    have hκx : 0 ≤ √(2 * d * ‖lam‖) / (8 * d) * (x - 0) := by
      have : 0 ≤ x - 0 := by linarith [hx.1]
      positivity
    have := riccati_close (lam := lam) (a := a) (ε := ε) hd hlampos hlam hQ0sq (norm_nonneg _)
      (rootQ_norm_lower (a := a) hd hs0 hs1 hsec x).1 hen hκx
    linarith
  rcases lt_or_ge X 0 with hXn | hX
  · intro x hx
    exact absurd (hx.1.trans hx.2) (not_le.mpr hXn)
  have hboot := first_exit_bootstrap (e := fun y => g1 y / g y - rootV a d lam y)
    (q := fun y => ‖rootQ a d lam y‖ / d) (B := 4) hX (by norm_num)
    ((hg1c.continuousOn.div hgc.continuousOn hnz).sub hVc.continuousOn)
    (hQc.norm.div_const d).continuousOn
    (fun x _ => div_pos (norm_pos_iff.mpr (hQ0 x)) hd)
    (by
      show ‖g1 0 / g 0 - rootV a d lam 0‖ < 4 * (‖rootQ a d lam 0‖ / d)
      rw [hen]
      have : 0 < ‖rootQ a d lam 0‖ := norm_pos_iff.mpr (hQ0 0)
      rw [div_lt_iff₀ (by positivity)]
      have e : 4 * (‖rootQ a d lam 0‖ / d) * (2 * d) = 8 * ‖rootQ a d lam 0‖ := by
        field_simp; ring
      rw [e]; linarith)
    hclose
  intro x hx
  refine ⟨hnz x hx, hboot x hx, ?_⟩
  have hstep := riccati_even_step hd ha hs0 hs hsec hlam0 hg hg1 hEc hE0 hEε hode hnz hcone
    hx (fun y hy => hboot y ⟨hy.1, hy.2.trans hx.2⟩)
  have hsq : ‖rootQ a d lam 0‖ / (2 * d) = √(‖lam‖ / d) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖rootQ a d lam 0‖ / (2 * d))]
    congr 1
    rw [div_pow, hQ0sq]
    field_simp
    ring
  have hF : (2 * a + ε) / d / (√(2 * d * ‖lam‖) / (8 * d)) =
      8 * (2 * a + ε) / √(2 * d * ‖lam‖) := by
    field_simp
  rw [hen, hsq, hF, sub_zero] at hstep
  exact hstep

/-- **Cold size** (`nativesectorv4:cold-size`, the bootstrap of `largeinterv4:cold`):
`|g'/g| ≤ 6|Q|/d ≤ 6√(a²x² + 4d|λ|)/d`. -/
theorem riccati_even_size {ε X : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 48) (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (hlam : 8 * a + 4 * ε ≤ ‖lam‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1) (hEc : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) (hEε : ∀ x, E x ≤ ε)
    (hode : ∀ x ∈ Icc 0 X, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E x : ℂ) * g x = lam * g x)
    (hneu : g1 0 = 0) (hg0 : g 0 = 1) :
    ∀ x ∈ Icc 0 X, ‖g1 x / g x‖ ≤ 6 * √((a * x) ^ 2 + 4 * d * ‖lam‖) / d := by
  intro x hx
  obtain ⟨-, hb, -⟩ := riccati_even_root hd ha hs0 hs hsec hlam0 hlam hg hg1 hgc hg1c hEc hE0
    hEε hode hneu hg0 x hx
  have hs1 : s ≤ 1 / 2 := by linarith
  have hvn := rootV_norm_le (a := a) hd hs0 hs1 hsec hx.1 ha
  obtain ⟨-, hn, -⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec x
  have hQ : ‖rootQ a d lam x‖ ≤ √((a * x) ^ 2 + 4 * d * ‖lam‖) := by
    apply Real.le_sqrt_of_sq_le
    rw [hn]
    unfold rootW
    have e2 : ‖(4 : ℂ) * d * lam‖ = 4 * d * ‖lam‖ := by
      rw [show (4 : ℂ) * d * lam = ((4 * d : ℝ) : ℂ) * lam by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ‖(((a * x) ^ 2 : ℝ) : ℂ) + 4 * d * lam‖
        ≤ ‖(((a * x) ^ 2 : ℝ) : ℂ)‖ + ‖(4 : ℂ) * d * lam‖ := norm_add_le _ _
      _ = (a * x) ^ 2 + 4 * d * ‖lam‖ := by
          rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hQd : ‖rootQ a d lam x‖ / d ≤ √((a * x) ^ 2 + 4 * d * ‖lam‖) / d :=
    div_le_div_of_nonneg_right hQ hd.le
  have h1 := norm_sub_norm_le (g1 x / g x) (rootV a d lam x)
  rw [mul_div_assoc] at hvn ⊢
  linarith

/-- **Cold growth** (`nativesectorv4:cold-growth`): with `r = √(2d|λ|)` and `κ = r/(8d)`, if
`|λ| ≥ 128(2a + ε)`, `κx ≥ 8` and `4ax ≤ r`, then `Re(g'/g)(x) ≥ r/(16d)`. -/
theorem riccati_even_growth {ε X : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 48) (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (hlam : 128 * (2 * a + ε) ≤ ‖lam‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1) (hEc : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) (hEε : ∀ x, E x ≤ ε)
    (hode : ∀ x ∈ Icc 0 X, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E x : ℂ) * g x = lam * g x)
    (hneu : g1 0 = 0) (hg0 : g 0 = 1) :
    ∀ x ∈ Icc 0 X, 8 ≤ √(2 * d * ‖lam‖) / (8 * d) * x → 4 * (a * x) ≤ √(2 * d * ‖lam‖) →
      ‖g1 x / g x - rootV a d lam x‖ ≤ √(2 * d * ‖lam‖) / (16 * d) ∧
      √(2 * d * ‖lam‖) / (16 * d) ≤ (g1 x / g x).re := by
  intro x hx hκx hax
  have hε : 0 ≤ ε := (hE0 0).trans (hEε 0)
  have hlam8 : 8 * a + 4 * ε ≤ ‖lam‖ := by nlinarith
  have hs1 : s ≤ 1 / 2 := by linarith
  have hlampos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  obtain ⟨-, -, hb⟩ := riccati_even_root hd ha hs0 hs hsec hlam0 hlam8 hg hg1 hgc hg1c hEc
    hE0 hEε hode hneu hg0 x hx
  have hQl := (rootQ_norm_lower (a := a) hd hs0 hs1 hsec x).1
  obtain ⟨-, -, hQre⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec x
  obtain ⟨r, hr⟩ : ∃ r, r = √(2 * d * ‖lam‖) := ⟨_, rfl⟩
  rw [← hr] at hκx hax hb hQl ⊢
  have hrpos : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 2 * d * ‖lam‖ := by rw [hr]; exact Real.sq_sqrt (by positivity)
  obtain ⟨w, hw⟩ : ∃ w, w = r / d := ⟨_, rfl⟩
  have hwpos : 0 < w := by rw [hw]; positivity
  -- `Re v₊ ≥ r/(8d)`
  have hvre : (rootV a d lam x).re = (-(a * x) + (rootQ a d lam x).re) / (2 * d) := by
    unfold rootV
    rw [show (2 * d : ℂ) = ((2 * d : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re,
      Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  have h1 : w / 8 ≤ (rootV a d lam x).re := by
    rw [hvre]
    calc w / 8 = (r / 2 - r / 4) / (2 * d) := by rw [hw]; field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  -- the exponential factor
  have hexp : Real.exp (-(r / (8 * d) * x)) ≤ 1 / 81 := by
    obtain ⟨k, hk⟩ : ∃ k, k = r / (8 * d) * x := ⟨_, rfl⟩
    rw [← hk] at hκx ⊢
    have e1 : 3 ≤ Real.exp (k / 4) := by linarith [Real.add_one_le_exp (k / 4)]
    have e2 : Real.exp k = Real.exp (k / 4) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : 81 ≤ Real.exp k := by
      rw [e2]
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) e1 4
      norm_num at this ⊢
      linarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) e3
  have hsq : √(‖lam‖ / d) ≤ w := by
    have : ‖lam‖ / d ≤ w ^ 2 := by
      rw [hw, div_pow, hr2, div_le_div_iff₀ hd (by positivity)]
      nlinarith
    calc √(‖lam‖ / d) ≤ √(w ^ 2) := Real.sqrt_le_sqrt this
      _ = w := Real.sqrt_sq hwpos.le
  have h2 : √(‖lam‖ / d) * Real.exp (-(r / (8 * d) * x)) ≤ w * (1 / 81) :=
    mul_le_mul hsq hexp (Real.exp_pos _).le hwpos.le
  have h3 : 8 * (2 * a + ε) / r ≤ w / 32 := by
    rw [hw, div_div, div_le_div_iff₀ hrpos (by positivity)]
    have := mul_le_mul_of_nonneg_left hlam hd.le
    nlinarith [hr2]
  have hrd : r / (16 * d) = w / 16 := by rw [hw]; field_simp
  have he : ‖g1 x / g x - rootV a d lam x‖ ≤ w / 16 := by linarith
  refine ⟨by rw [hrd]; exact he, ?_⟩
  have h4 := Complex.abs_re_le_norm (g1 x / g x - rootV a d lam x)
  rw [Complex.sub_re] at h4
  have h5 := (abs_le.mp h4).1
  rw [hrd]
  linarith

end EvenRoot

end ThermoBlowup
