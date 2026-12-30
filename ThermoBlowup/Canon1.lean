/-
Copyright (c) 2026. All rights reserved.

# Track R (Task R0): Canonical Named Objects and Uniqueness/Identification API (`ThermoBlowup.Canon`)

This file gives every parameter-dependent object of Parts III–IV a total `noncomputable def`
in namespace `ThermoBlowup.Canon`, paired with characterization, uniqueness, and identification
lemmas so that downstream headline statements quantify existentially over constants and proofs
only (Rule 5 of Round 11):

1. **Abstract uniqueness & normalization primitives**:
   `H2`, `hilbNormSq`, `hilbNorm`, `clmInv`, `isResolventOn_unique`, `HasCanonSign`
   (lexicographic first nonzero real Hermite coefficient positive), `rankOneDual`.
2. **Single-parameter natural-space objects (`X_β²`)**:
   `Canon.a`, `Canon.mu`, `Canon.Pb`, `Canon.Ps` (maximizer-independent), `Canon.prof`
   (`CoupledProfile` with `E = profE`, `μ = mMu`, `F = E · f`), `Canon.L`, `Canon.res`
   (unconditional global compact holomorphic resolvent), `Canon.innerOmega1`, the five
   eigenvalues `Canon.lamS`, `Canon.lamA`, `Canon.lam1`, `Canon.lam2`, `Canon.lamF`, the
   Riesz projections `Canon.rieszS`, `Canon.rieszA`, `Canon.rieszAN0`, `Canon.rieszC`,
   `Canon.riesz1`, `Canon.riesz2`, `Canon.rieszF`, the normalized columns and dual rows
   `Canon.phiS`, `Canon.psiS`, `Canon.phiA`, `Canon.psiA`, `Canon.phi1`/`Phi1`/`psi1`/`ell1`,
   `Canon.phi2`/`Phi2`/`psi2`/`ell2`, `Canon.phiF`/`PhiF`/`psiF`/`ellF`, and the geometric
   columns and pin `Canon.Fa`, `Canon.F0`, `Canon.Sdot`, `Canon.G`, `Canon.pinRaw`, `Canon.pin`.
3. **Fixed-base-space moving families near `β₀` (`𝓗₀ = X_{β₀}²`, `𝒟₀ = dom0Submodule ha₀`)**:
   `Canon.Ldom`, `Canon.LdomDeriv`, `Canon.Rdom` (unique two-sided inverse of `z - Ldom t`),
   `Canon.rieszDom` (contour integral `(2πi)⁻¹ ∮ Rdom t z dz`), all moving Riesz projections
   `Canon.PiS`, `Canon.PiA`, `Canon.PiA0`, `Canon.PiC`, `Canon.Pi1`, `Canon.Pi2`, `Canon.PiF`,
   the moving Gaussian norm `Canon.movingNormSq`, the explicit moving real unit-norm column
   construction `Canon.movingUnitCol`, moving columns `Canon.phiSdom`, `Canon.phiAdom`,
   `Canon.phi1dom`/`Phi1dom`, `Canon.phi2dom`/`Phi2dom`, `Canon.phiFdom`/`PhiFdom`, moving dual
   rows `Canon.psiSdom`, `Canon.ellAdom`, `Canon.ell1dom`, `Canon.ell2dom`, `Canon.ellFdom`,
   moving geometric columns and pin `Canon.FaDom`, `Canon.F0Dom`, `Canon.pinRawDom`,
   `Canon.pinDom`, and modal pairings / Gram matrix / geometric row `Canon.bDom`, `Canon.bDomRe`,
   `Canon.cDom`, `Canon.cDomRe`, `Canon.sigmaDom`, `Canon.gramDeltaDom`, `Canon.gramDeltaDomRe`,
   `Canon.gramMatDom`, `Canon.gramMatDomRe`, `Canon.gramMatInvDom`, `Canon.gramMatInvDomRe`.
4. **Identification and uniqueness lemmas**:
   fixed-space `Rdom`/`rieszDom` vs `leftPertInt`, `rieszP`, and base `Canon.res`; fixed-space
   moving columns (`phiAdom`, `phiSdom`) vs natural-space columns (`phiA`, `phiS`) via continuous
   representatives `ouRep`; fixed-space dual rows (`ellAdom`, `psiSdom`) vs Gaussian-density
   reweighted natural-space rows; and `FaDom`/`F0Dom`/`pinDom` vs `Fa`/`F0`/`pin`.
-/
import ThermoBlowup.R10Defs
import ThermoBlowup.Wave2_W7
import ThermoBlowup.Wave2_W11
import ThermoBlowup.SpecChain10

open MeasureTheory Set Filter Topology Metric Complex ThermoBlowup.Wave2
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Canon

/-! ### Section 1: Abstract Hilbert norm, inverses, canonical sign, and rank-one dual rows -/

section AbstractTools

/-- The product Gaussian Hilbert space `X_a² = L²(m_a) × L²(m_a)` over `ℂ`. -/
noncomputable abbrev H2 (a : ℝ) : Type :=
  Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)

/-- Squared Hilbert norm `‖U‖_{X_a²}² = ‖U.1‖² + ‖U.2‖²` on `X_a²`. -/
noncomputable def hilbNormSq {a : ℝ} (U : H2 a) : ℝ :=
  ‖U.1‖ ^ 2 + ‖U.2‖ ^ 2

/-- Hilbert norm `‖U‖_{X_a²} = √(‖U.1‖² + ‖U.2‖²)` on `X_a²`. -/
noncomputable def hilbNorm {a : ℝ} (U : H2 a) : ℝ :=
  Real.sqrt (hilbNormSq U)

lemma hilbNormSq_nonneg {a : ℝ} (U : H2 a) : 0 ≤ hilbNormSq U := by
  unfold hilbNormSq; positivity

lemma hilbNorm_nonneg {a : ℝ} (U : H2 a) : 0 ≤ hilbNorm U :=
  Real.sqrt_nonneg _

lemma hilbNorm_sq {a : ℝ} (U : H2 a) : hilbNorm U ^ 2 = hilbNormSq U :=
  Real.sq_sqrt (hilbNormSq_nonneg U)

lemma hilbNormSq_smul {a : ℝ} (c : ℂ) (U : H2 a) :
    hilbNormSq (c • U) = ‖c‖ ^ 2 * hilbNormSq U := by
  unfold hilbNormSq
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow]
  ring

lemma hilbNorm_smul {a : ℝ} (c : ℂ) (U : H2 a) :
    hilbNorm (c • U) = ‖c‖ * hilbNorm U := by
  unfold hilbNorm
  rw [hilbNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

lemma hilbNormSq_star {a : ℝ} (U : H2 a) :
    hilbNormSq (star U) = hilbNormSq U := by
  unfold hilbNormSq
  change ‖star U.1‖ ^ 2 + ‖star U.2‖ ^ 2 = ‖U.1‖ ^ 2 + ‖U.2‖ ^ 2
  rw [Lp_norm_star, Lp_norm_star]

lemma norm_le_hilbNorm {a : ℝ} (U : H2 a) : ‖U‖ ≤ hilbNorm U := by
  rw [Prod.norm_def, hilbNorm]
  refine max_le ?_ ?_
  · rw [← Real.sqrt_sq (norm_nonneg U.1)]
    exact Real.sqrt_le_sqrt (by unfold hilbNormSq; linarith [sq_nonneg ‖U.2‖])
  · rw [← Real.sqrt_sq (norm_nonneg U.2)]
    exact Real.sqrt_le_sqrt (by unfold hilbNormSq; linarith [sq_nonneg ‖U.1‖])

lemma hilbNorm_le_sqrt_two_mul_norm {a : ℝ} (U : H2 a) :
    hilbNorm U ≤ Real.sqrt 2 * ‖U‖ := by
  unfold hilbNorm hilbNormSq
  have h1 : ‖U.1‖ ≤ ‖U‖ := norm_fst_le U
  have h2 : ‖U.2‖ ≤ ‖U‖ := norm_snd_le U
  have hsq : ‖U.1‖ ^ 2 + ‖U.2‖ ^ 2 ≤ 2 * ‖U‖ ^ 2 := by
    nlinarith [norm_nonneg U.1, norm_nonneg U.2, norm_nonneg U]
  calc Real.sqrt (‖U.1‖ ^ 2 + ‖U.2‖ ^ 2)
      ≤ Real.sqrt (2 * ‖U‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * Real.sqrt (‖U‖ ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * ‖U‖ := by rw [Real.sqrt_sq (norm_nonneg U)]

lemma hilbNormSq_eq_zero_iff {a : ℝ} (U : H2 a) : hilbNormSq U = 0 ↔ U = 0 := by
  constructor
  · intro h
    unfold hilbNormSq at h
    have h1 : ‖U.1‖ = 0 := by nlinarith [norm_nonneg U.1, norm_nonneg U.2]
    have h2 : ‖U.2‖ = 0 := by nlinarith [norm_nonneg U.1, norm_nonneg U.2]
    exact Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2)
  · rintro rfl; simp [hilbNormSq]

lemma hilbNorm_pos_of_ne_zero {a : ℝ} {U : H2 a} (hU : U ≠ 0) : 0 < hilbNorm U := by
  unfold hilbNorm
  apply Real.sqrt_pos.mpr
  exact lt_of_le_of_ne (hilbNormSq_nonneg U) (Ne.symm (mt (hilbNormSq_eq_zero_iff U).mp hU))

/-- The unique two-sided continuous linear inverse of `A : X →L[ℂ] Y`, returning `0` if none exists. -/
noncomputable def clmInv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : X →L[ℂ] Y) : Y →L[ℂ] X := by
  classical
  exact if h : ∃ B : Y →L[ℂ] X, (∀ y, A (B y) = y) ∧ (∀ x, B (A x) = x) then h.choose else 0

lemma clmInv_unique {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {A : X →L[ℂ] Y} {B₁ B₂ : Y →L[ℂ] X}
    (h1r : ∀ y, A (B₁ y) = y) (h2l : ∀ x, B₂ (A x) = x) : B₁ = B₂ := by
  ext y
  calc B₁ y = B₂ (A (B₁ y)) := (h2l (B₁ y)).symm
    _ = B₂ y := by rw [h1r y]

lemma clmInv_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {A : X →L[ℂ] Y} {B : Y →L[ℂ] X}
    (hr : ∀ y, A (B y) = y) (hl : ∀ x, B (A x) = x) : clmInv A = B := by
  classical
  have hex : ∃ B' : Y →L[ℂ] X, (∀ y, A (B' y) = y) ∧ (∀ x, B' (A x) = x) := ⟨B, hr, hl⟩
  simp only [clmInv, hex, ↓reduceDIte]
  exact clmInv_unique hex.choose_spec.1 hl

lemma clmInv_right {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {A : X →L[ℂ] Y}
    (hex : ∃ B : Y →L[ℂ] X, (∀ y, A (B y) = y) ∧ (∀ x, B (A x) = x)) (y : Y) :
    A (clmInv A y) = y := by
  obtain ⟨B, hr, hl⟩ := hex
  rw [clmInv_eq hr hl, hr]

lemma clmInv_left {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {A : X →L[ℂ] Y}
    (hex : ∃ B : Y →L[ℂ] X, (∀ y, A (B y) = y) ∧ (∀ x, B (A x) = x)) (x : X) :
    clmInv A (A x) = x := by
  obtain ⟨B, hr, hl⟩ := hex
  rw [clmInv_eq hr hl, hl]

/-- Uniqueness of resolvents on a common set `U`: any two operators satisfying `IsResolventOn T U`
agree at every `z ∈ U`. -/
lemma isResolventOn_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R₁ R₂ : ℂ → E →L[ℂ] E}
    (H₁ : IsResolventOn T U R₁) (H₂ : IsResolventOn T U R₂) {z : ℂ} (hz : z ∈ U) :
    R₁ z = R₂ z := by
  ext g
  have h1 := H₁.right z hz g
  have h2 := H₂.left z hz ⟨R₁ z g, H₁.mem z hz g⟩
  simpa [h1] using h2.symm

/-- Every Hermite basis vector `hermiteBasis ha n` is real (`star h_n = h_n`). -/
lemma hermiteBasis_star {a : ℝ} (ha : 0 < a) (n : ℕ) :
    star (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)) = hermiteBasis ha n := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)),
    hermiteBasis_apply ha n] with x hst hfn
  rw [hst, Pi.star_apply, hfn, RCLike.star_def, Complex.conj_ofReal]

/-- The inner product of a real Hermite basis vector with a real vector in `L²(m_a)` is real. -/
lemma inner_hermiteBasis_real_im_zero {a : ℝ} (ha : 0 < a) (n : ℕ)
    {u : Lp ℂ 2 (ouMeasure a)} (hu : star u = u) :
    (inner ℂ (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)) u).im = 0 := by
  rw [L2.inner_def]
  have hreal : (fun x => inner ℂ ((hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)) x) (u x)) =ᵐ[ouMeasure a]
      fun x => ((hermFun a n x * (u x).re : ℝ) : ℂ) := by
    have hu_ae : (fun x => star ((u : ℝ → ℂ) x)) =ᵐ[ouMeasure a] (u : ℝ → ℂ) := by
      filter_upwards [Lp.coeFn_star u, Lp.ext_iff.mp hu] with x h1 h2
      exact h1.symm.trans h2
    filter_upwards [hermiteBasis_apply ha n, hu_ae] with x hfn hur
    rw [hfn, RCLike.inner_apply', Complex.conj_ofReal]
    have him : (u x).im = 0 := by
      have hconj : star ((u : ℝ → ℂ) x) = (u : ℝ → ℂ) x := hur
      rw [RCLike.star_def] at hconj
      have := congrArg Complex.im hconj
      simp only [Complex.conj_im] at this
      linarith
    apply Complex.ext
    · simp [him]
    · simp [him]
  rw [integral_congr_ae hreal]
  have hofR : (∫ x, ((hermFun a n x * (u x).re : ℝ) : ℂ) ∂ouMeasure a) =
      ((∫ x, hermFun a n x * (u x).re ∂ouMeasure a : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofR, Complex.ofReal_im]

/-- Canonical deterministic sign rule on nonzero real vectors `U ∈ X_a²`:
at the least Hermite index `n` where `(⟨h_n, U.1⟩, ⟨h_n, U.2⟩) ≠ (0, 0)`, the first nonzero
component has strictly positive real part. -/
def HasCanonSign {a : ℝ} (ha : 0 < a) (U : H2 a) : Prop :=
  ∃ n : ℕ,
    (∀ k < n,
      inner ℂ (hermiteBasis ha k : Lp ℂ 2 (ouMeasure a)) U.1 = 0 ∧
      inner ℂ (hermiteBasis ha k : Lp ℂ 2 (ouMeasure a)) U.2 = 0) ∧
    (0 < (inner ℂ (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)) U.1).re ∨
      (inner ℂ (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)) U.1 = 0 ∧
       0 < (inner ℂ (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)) U.2).re))

lemma hasCanonSign_not_neg {a : ℝ} {ha : 0 < a} {U : H2 a} (h : HasCanonSign ha U) :
    ¬ HasCanonSign ha (-U) := by
  rintro ⟨m, hm_lt, hm_pos⟩
  obtain ⟨n, hn_lt, hn_pos⟩ := h
  have hnm : n = m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := hm_lt n hlt
      simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_right, neg_eq_zero] at h0
      rcases hn_pos with h1 | ⟨_, h2⟩
      · rw [h0.1] at h1; simp at h1
      · rw [h0.2] at h2; simp at h2
    · have h0 := hn_lt m hgt
      simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_right] at hm_pos
      rcases hm_pos with h1 | ⟨_, h2⟩
      · rw [h0.1] at h1; simp at h1
      · rw [h0.2] at h2; simp at h2
  subst hnm
  simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_right, neg_eq_zero, Complex.neg_re] at hm_pos
  rcases hn_pos with h1 | ⟨h10, h2⟩
  · rcases hm_pos with hm1 | ⟨hm10, _⟩
    · linarith
    · rw [hm10] at h1; simp at h1
  · rcases hm_pos with hm1 | ⟨_, hm2⟩
    · rw [h10] at hm1; simp at hm1
    · linarith

lemma hasCanonSign_or_neg {a : ℝ} {ha : 0 < a} {U : H2 a}
    (hreal : star U = U) (hne : U ≠ 0) :
    HasCanonSign ha U ∨ HasCanonSign ha (-U) := by
  classical
  have h1r : star U.1 = U.1 := congrArg Prod.fst hreal
  have h2r : star U.2 = U.2 := congrArg Prod.snd hreal
  have hex : ∃ n : ℕ,
      inner ℂ (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)) U.1 ≠ 0 ∨
      inner ℂ (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)) U.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have hu1 : U.1 = 0 := (hermiteBasis ha).repr.injective (by
      rw [map_zero]
      ext n
      simpa [(hermiteBasis ha).repr_apply_apply] using (hall n).1)
    have hu2 : U.2 = 0 := (hermiteBasis ha).repr.injective (by
      rw [map_zero]
      ext n
      simpa [(hermiteBasis ha).repr_apply_apply] using (hall n).2)
    exact Prod.ext hu1 hu2
  let n := Nat.find hex
  have hn_spec := Nat.find_spec hex
  have hn_lt : ∀ k < n,
      inner ℂ (hermiteBasis ha k : Lp ℂ 2 (ouMeasure a)) U.1 = 0 ∧
      inner ℂ (hermiteBasis ha k : Lp ℂ 2 (ouMeasure a)) U.2 = 0 := by
    intro k hk
    have hnot := Nat.find_min hex hk
    push Not at hnot
    exact hnot
  have him1 := inner_hermiteBasis_real_im_zero ha n h1r
  have him2 := inner_hermiteBasis_real_im_zero ha n h2r
  by_cases hc1 : inner ℂ (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)) U.1 = 0
  · have hc2 : inner ℂ (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)) U.2 ≠ 0 :=
      hn_spec.resolve_left (not_not.mpr hc1)
    have hre2_ne : (inner ℂ (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)) U.2).re ≠ 0 := by
      intro h0; exact hc2 (Complex.ext h0 him2)
    rcases lt_or_gt_of_ne hre2_ne with hneg | hpos
    · right
      refine ⟨n, fun k hk => ?_, Or.inr ⟨?_, ?_⟩⟩
      · simp [(hn_lt k hk).1, (hn_lt k hk).2]
      · simp [hc1]
      · simp only [Prod.snd_neg, inner_neg_right, Complex.neg_re]; linarith
    · left
      exact ⟨n, hn_lt, Or.inr ⟨hc1, hpos⟩⟩
  · have hre1_ne : (inner ℂ (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)) U.1).re ≠ 0 := by
      intro h0; exact hc1 (Complex.ext h0 him1)
    rcases lt_or_gt_of_ne hre1_ne with hneg | hpos
    · right
      refine ⟨n, fun k hk => ?_, Or.inl ?_⟩
      · simp [(hn_lt k hk).1, (hn_lt k hk).2]
      · simp only [Prod.fst_neg, inner_neg_right, Complex.neg_re]; linarith
    · left
      exact ⟨n, hn_lt, Or.inl hpos⟩

lemma hasCanonSign_smul_pos {a : ℝ} {ha : 0 < a} {U : H2 a} {c : ℝ} (hc : 0 < c)
    (h : HasCanonSign ha U) : HasCanonSign ha ((c : ℂ) • U) := by
  obtain ⟨n, hn_lt, hn_pos⟩ := h
  refine ⟨n, fun k hk => ?_, ?_⟩
  · constructor
    · rw [Prod.smul_fst, inner_smul_right, (hn_lt k hk).1, mul_zero]
    · rw [Prod.smul_snd, inner_smul_right, (hn_lt k hk).2, mul_zero]
  · rcases hn_pos with h1 | ⟨h10, h2⟩
    · left
      rw [Prod.smul_fst, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos hc h1
    · right
      refine ⟨by rw [Prod.smul_fst, inner_smul_right, h10, mul_zero], ?_⟩
      rw [Prod.smul_snd, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos hc h2

lemma Prod_Lp_star_neg {a : ℝ} (U : H2 a) : star (-U) = -star U := by
  have h := Prod_Lp_star_smul (-1 : ℂ) U
  simpa using h

/-- Any two real unit-Hilbert-norm vectors in a 1-dimensional complex subspace `V` satisfying
`HasCanonSign ha` are equal. -/
lemma unique_real_unit_canonSign {a : ℝ} {ha : 0 < a} {V : Submodule ℂ (H2 a)}
    (hdim : Module.finrank ℂ V = 1) {U₁ U₂ : H2 a}
    (h1V : U₁ ∈ V) (h2V : U₂ ∈ V)
    (h1r : star U₁ = U₁) (h2r : star U₂ = U₂)
    (h1n : hilbNormSq U₁ = 1) (h2n : hilbNormSq U₂ = 1)
    (h1s : HasCanonSign ha U₁) (h2s : HasCanonSign ha U₂) :
    U₁ = U₂ := by
  have h2ne : U₂ ≠ 0 := by
    intro h0; rw [h0, (hilbNormSq_eq_zero_iff 0).mpr rfl] at h2n; norm_num at h2n
  have hneV : (⟨U₂, h2V⟩ : V) ≠ 0 := fun h0 => h2ne (congrArg Subtype.val h0)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hneV).mp hdim ⟨U₁, h1V⟩
  have hsc : U₁ = t • U₂ := (congrArg Subtype.val ht).symm
  have ht_real : conj t = t := by
    have hst : star U₁ = conj t • star U₂ := by rw [hsc, Prod_Lp_star_smul]
    rw [h1r, h2r, hsc] at hst
    have hsub : (t - conj t) • U₂ = 0 := by rw [sub_smul, hst, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact (sub_eq_zero.mp h0).symm
    · exact absurd h0 h2ne
  have ht_im : t.im = 0 := by
    have := congrArg Complex.im ht_real
    simp only [Complex.conj_im] at this
    linarith
  have ht_norm : ‖t‖ = 1 := by
    have h := congrArg hilbNormSq hsc
    rw [h1n, hilbNormSq_smul, h2n, mul_one] at h
    have hsq : ‖t‖ ^ 2 = 1 := h.symm
    nlinarith [norm_nonneg t]
  have ht_re_sq : t.re ^ 2 = 1 := by
    have h1 : ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [ht_norm, ht_im] at h1
    linarith
  have ht_cases : t = 1 ∨ t = -1 := by
    have hre : t.re = 1 ∨ t.re = -1 := sq_eq_one_iff.mp ht_re_sq
    rcases hre with hr | hr
    · left; exact Complex.ext hr ht_im
    · right; exact Complex.ext hr ht_im
  rcases ht_cases with rfl | rfl
  · simpa using hsc
  · rw [neg_one_smul] at hsc
    rw [hsc] at h1s
    exact absurd h1s (hasCanonSign_not_neg h2s)

/-- Every 1-dimensional complex subspace `V` containing a nonzero real vector contains a unique
real Hilbert-unit vector satisfying `HasCanonSign ha`. -/
lemma exists_unique_real_unit_canonSign {a : ℝ} {ha : 0 < a} {V : Submodule ℂ (H2 a)}
    (hdim : Module.finrank ℂ V = 1) {U₀ : H2 a} (hU₀V : U₀ ∈ V) (hU₀r : star U₀ = U₀)
    (hU₀ne : U₀ ≠ 0) :
    ∃! U : H2 a, U ∈ V ∧ star U = U ∧ hilbNormSq U = 1 ∧ HasCanonSign ha U := by
  have hn_pos : 0 < hilbNorm U₀ := hilbNorm_pos_of_ne_zero hU₀ne
  set U₁ : H2 a := (((hilbNorm U₀)⁻¹ : ℝ) : ℂ) • U₀
  have h1V : U₁ ∈ V := V.smul_mem _ hU₀V
  have h1r : star U₁ = U₁ := by
    dsimp only [U₁]
    rw [Prod_Lp_star_smul, Complex.conj_ofReal, hU₀r]
  have h1n : hilbNormSq U₁ = 1 := by
    simp only [U₁, hilbNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn_pos), inv_pow, ← hilbNorm_sq U₀]
    field_simp [hn_pos.ne']
  have h1ne : U₁ ≠ 0 := by
    intro h0; rw [h0, (hilbNormSq_eq_zero_iff 0).mpr rfl] at h1n; norm_num at h1n
  rcases hasCanonSign_or_neg (ha := ha) h1r h1ne with hs | hs
  · refine ⟨U₁, ⟨h1V, h1r, h1n, hs⟩, fun U hU =>
      unique_real_unit_canonSign hdim hU.1 h1V hU.2.1 h1r hU.2.2.1 h1n hU.2.2.2 hs⟩
  · refine ⟨-U₁, ⟨V.neg_mem h1V, by rw [Prod_Lp_star_neg, h1r], by
      have : -U₁ = (-1 : ℂ) • U₁ := (neg_one_smul ℂ U₁).symm
      rw [this, hilbNormSq_smul, norm_neg, norm_one, one_pow, one_mul, h1n], hs⟩,
      fun U hU => unique_real_unit_canonSign hdim hU.1 (V.neg_mem h1V) hU.2.1
        (by rw [Prod_Lp_star_neg, h1r]) hU.2.2.1
        (by
          have : -U₁ = (-1 : ℂ) • U₁ := (neg_one_smul ℂ U₁).symm
          rw [this, hilbNormSq_smul, norm_neg, norm_one, one_pow, one_mul, h1n])
        hU.2.2.2 hs⟩

/-- The unique dual functional `ψ : E →L[ℂ] ℂ` representing a rank-one operator `P = φ ⊗ ψ`
(`∀ g, P g = ψ g • φ`), returning `0` if none exists. -/
noncomputable def rankOneDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E →L[ℂ] E) (φ : E) : E →L[ℂ] ℂ := by
  classical
  exact if h : ∃ ψ : E →L[ℂ] ℂ, ∀ g, P g = ψ g • φ then h.choose else 0

lemma rankOneDual_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E →L[ℂ] E} {φ : E} (hφ : φ ≠ 0) {ψ₁ ψ₂ : E →L[ℂ] ℂ}
    (h1 : ∀ g, P g = ψ₁ g • φ) (h2 : ∀ g, P g = ψ₂ g • φ) : ψ₁ = ψ₂ := by
  ext g
  have hsub : (ψ₁ g - ψ₂ g) • φ = 0 := by rw [sub_smul, ← h1 g, ← h2 g, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφ)

lemma rankOneDual_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E →L[ℂ] E} {φ : E} (hφ : φ ≠ 0) {ψ : E →L[ℂ] ℂ}
    (hψ : ∀ g, P g = ψ g • φ) : rankOneDual P φ = ψ := by
  classical
  have hex : ∃ ψ' : E →L[ℂ] ℂ, ∀ g, P g = ψ' g • φ := ⟨ψ, hψ⟩
  simp only [rankOneDual, hex, ↓reduceDIte]
  exact rankOneDual_unique hφ hex.choose_spec hψ

lemma rankOneDual_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E →L[ℂ] E} {φ : E} (hex : ∃ ψ : E →L[ℂ] ℂ, ∀ g, P g = ψ g • φ) (g : E) :
    P g = rankOneDual P φ g • φ := by
  classical
  simp only [rankOneDual, hex, ↓reduceDIte]
  exact hex.choose_spec g

lemma rankOneDual_apply_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E →L[ℂ] E} {φ : E} (hφ : φ ≠ 0) (hfix : P φ = φ)
    (hex : ∃ ψ : E →L[ℂ] ℂ, ∀ g, P g = ψ g • φ) :
    rankOneDual P φ φ = 1 := by
  have h1 : rankOneDual P φ φ • φ = (1 : ℂ) • φ := by
    rw [← rankOneDual_spec hex φ, hfix, one_smul]
  have hsub : (rankOneDual P φ φ - 1) • φ = 0 := by rw [sub_smul, h1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφ)

lemma rankOneDual_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E →L[ℂ] E} {φ : E} (hφ : φ ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hex : ∃ ψ : E →L[ℂ] ℂ, ∀ g, P g = ψ g • φ) :
    rankOneDual P (c • φ) = c⁻¹ • rankOneDual P φ := by
  have hcφ : c • φ ≠ 0 := smul_ne_zero hc hφ
  refine rankOneDual_eq hcφ fun g => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_smul,
    mul_assoc, mul_comm (rankOneDual P φ g) c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  exact rankOneDual_spec hex g

lemma comp_circleIntegral {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (L : Y →L[ℂ] Z) {f : ℂ → X →L[ℂ] Y} {c : ℂ} {r : ℝ} (hf : CircleIntegrable f c r) :
    (∮ z in C(c, r), L.comp (f z)) = L.comp (∮ z in C(c, r), f z) :=
  clm_circleIntegral ((ContinuousLinearMap.compL ℂ X Y Z) L) hf

lemma comp_smul_clm {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (L : Y →L[ℂ] Z) (c : ℂ) (f : X →L[ℂ] Y) :
    L.comp (c • f) = c • (L.comp f) := by
  apply ContinuousLinearMap.ext; intro x
  exact map_smul L c (f x)

end AbstractTools

/-! ### Section 2: Single-parameter canonical objects in the natural space `X_β²` -/

section SingleParam

variable (K K' : ℝ → ℝ → ℝ)

/-- Canonical drift parameter `a(β) = (mZero K K' β ν).2.2.2.1` (definitionally equal to
`famA K K' ν β` and `ProfileC1.refA K K' ν β`). -/
noncomputable abbrev a (ν β : ℝ) : ℝ := ProfileC1.refA K K' ν β

/-- Canonical fuel-loss constant `μ(β) = mMu K ν (a β) (η_z β)` (definitionally equal to
`famMu K K' ν β` and `ProfileC1.refMu K K' ν β`). -/
noncomputable abbrev mu (ν β : ℝ) : ℝ := ProfileC1.refMu K K' ν β

/-- Canonical explicit scale `P_b(β) = P_*(a(β))`. -/
noncomputable abbrev Pb (ν β : ℝ) : ℝ := Pstar (Canon.a K K' ν β)

/-- Canonical maximum-defined scale `P_s(β) = asmP K K' β ν (mZero K K' β ν) ξ_m` at any
maximizer `ξ_m ≥ 0` of `asmW K K' β ν (mZero K K' β ν)` on `[0, ∞)` (independent of `ξ_m`). -/
noncomputable def Ps (ν β : ℝ) : ℝ := by
  classical
  exact if h : ∃ ξm ≥ 0, ∀ ξ ≥ 0,
      asmW K K' β ν (mZero K K' β ν) ξ ≤ asmW K K' β ν (mZero K K' β ν) ξm
    then asmP K K' β ν (mZero K K' β ν) h.choose
    else 0

/-- `Canon.Ps` does not depend on the choice of maximizer `ξ_m ≥ 0` of `asmW`. -/
lemma Ps_eq_of_maximizer {K K' : ℝ → ℝ → ℝ} {ν β ξm : ℝ} (hξm : 0 ≤ ξm)
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤ asmW K K' β ν (mZero K K' β ν) ξm) :
    Canon.Ps K K' ν β = asmP K K' β ν (mZero K K' β ν) ξm := by
  classical
  have hex : ∃ ξm' ≥ 0, ∀ ξ ≥ 0,
      asmW K K' β ν (mZero K K' β ν) ξ ≤ asmW K K' β ν (mZero K K' β ν) ξm' :=
    ⟨ξm, hξm, hmax⟩
  simp only [Canon.Ps, hex, ↓reduceDIte]
  obtain ⟨hξc0, hmaxc⟩ := hex.choose_spec
  have hWeq : asmW K K' β ν (mZero K K' β ν) hex.choose =
      asmW K K' β ν (mZero K K' β ν) ξm :=
    le_antisymm (hmax hex.choose hξc0) (hmaxc ξm hξm)
  unfold asmP
  rw [hWeq]

/-- Trivial fallback `CoupledProfile` used only outside the valid parameter regime. -/
private noncomputable def zeroCoupledProfile : CoupledProfile where
  E := 0
  F := 0
  μ := 0
  hE := measurable_const
  hF := measurable_const
  KE := 0
  KF := 0
  hE0 := fun _ => le_rfl
  hEb := fun _ => le_rfl
  hF0 := fun _ => le_rfl
  hFb := fun _ => le_rfl

/-- Predicate identifying a `CoupledProfile` with the constructed family's `(E, F, μ)` at `(ν, β)`. -/
def IsCanonProf (ν β : ℝ) (Pr : CoupledProfile) : Prop :=
  Pr.E = profE K K' β ν (mZero K K' β ν) ∧
  Pr.μ = Canon.mu K K' ν β ∧
  Pr.F = fun x => profE K K' β ν (mZero K K' β ν) x *
    asmF K K' β ν (mZero K K' β ν) (max x 0)

/-- The canonical `CoupledProfile` of the constructed family at `(ν, β)`. -/
noncomputable def prof (ν β : ℝ) : CoupledProfile := by
  classical
  exact if h : ∃ Pr : CoupledProfile, IsCanonProf K K' ν β Pr
    then h.choose else zeroCoupledProfile

lemma isCanonProf_of_exists {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} {Pr : CoupledProfile}
    (hE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hμ : Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0)) :
    IsCanonProf K K' ν β (Canon.prof K K' ν β) := by
  classical
  have hex : ∃ Pr' : CoupledProfile, IsCanonProf K K' ν β Pr' :=
    ⟨Pr, hE, hμ, funext hF⟩
  simp only [Canon.prof, hex, ↓reduceDIte]
  exact hex.choose_spec

lemma prof_E {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (h : IsCanonProf K K' ν β (Canon.prof K K' ν β)) :
    (Canon.prof K K' ν β).E = profE K K' β ν (mZero K K' β ν) := h.1

lemma prof_mu {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (h : IsCanonProf K K' ν β (Canon.prof K K' ν β)) :
    (Canon.prof K K' ν β).μ = Canon.mu K K' ν β := h.2.1

lemma prof_F {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (h : IsCanonProf K K' ν β (Canon.prof K K' ν β)) (x : ℝ) :
    (Canon.prof K K' ν β).F x =
      profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) :=
  congrFun h.2.2 x

/-- The canonical coupled linear operator `𝓛_β = coupledLin` at `(ν, β)` on `X_β²`. -/
noncomputable def L (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] H2 (Canon.a K K' ν β) :=
  let Pr := Canon.prof K K' ν β
  coupledLin ha hν1 hν2 Pr.Vm Pr.Bm
    (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
    (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))

/-- Any `CoupledProfile` with the constructed family's `(E, F, μ)` defines the exact same
operator `coupledLin` as `Canon.L`. -/
lemma coupledLin_eq_canonL {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 < Canon.a K K' ν β)
    {Pr : CoupledProfile}
    (hE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hμ : Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0)) :
    coupledLin ha hν1 hν2 Pr.Vm Pr.Bm
      (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) =
      Canon.L K K' ν β hν1 hν2 ha := by
  have hc := isCanonProf_of_exists hE hμ hF
  ext1 w
  exact CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2
    (hE.trans hc.1.symm) (fun x => (hF x).trans (congrFun hc.2.2 x).symm)
    (hμ.trans hc.2.1.symm) w

lemma coupledOp_eq_canonL {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 < Canon.a K K' ν β)
    {Pr : CoupledProfile}
    (hE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hμ : Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0))
    (w : (ouDomain ha).prod (ouDomain ha)) :
    coupledOp ha hν1 hν2 Pr.Vm Pr.Bm
      (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w =
      Canon.L K K' ν β hν1 hν2 ha w :=
  congrArg (fun T => T w) (coupledLin_eq_canonL hν1 hν2 ha hE hμ hF)

/-- `Pr.SE.op` depends only on `Pr.E`, hence matches `(Canon.prof ...).SE.op`. -/
lemma seOp_eq_canonProf {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} {a' : ℝ}
    {Pr : CoupledProfile}
    (hE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hμ : Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0)) :
    (Pr.SE.op : Lp ℂ 2 (ouMeasure a') →L[ℂ] Lp ℂ 2 (ouMeasure a')) =
      ((Canon.prof K K' ν β).SE.op : Lp ℂ 2 (ouMeasure a') →L[ℂ] Lp ℂ 2 (ouMeasure a')) := by
  have hc := isCanonProf_of_exists hE hμ hF
  ext1 g
  apply Lp.ext
  filter_upwards [Pr.SE.op_ae g, (Canon.prof K K' ν β).SE.op_ae g] with x h1 h2
  rw [h1, h2]
  simp only [CoupledProfile.SE, hE, hc.1]

lemma y0Norm_eq_canonProf {K K' : ℝ → ℝ → ℝ} {ν β P M : ℝ}
    (ha : 0 < Canon.a K K' ν β) {Pr : CoupledProfile}
    (hE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hμ : Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0))
    (U : H2 (Canon.a K K' ν β)) :
    R10.y0Norm ha Pr P M U = R10.y0Norm ha (Canon.prof K K' ν β) P M U := by
  unfold R10.y0Norm
  rw [seOp_eq_canonProf hE hμ hF]

lemma burnSource_eq_canonProf {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} {a' : ℝ}
    {Pr : CoupledProfile}
    (hE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hμ : Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0)) :
    R10.burnSource (a := a') ν Pr = R10.burnSource (a := a') ν (Canon.prof K K' ν β) := by
  unfold R10.burnSource
  rw [seOp_eq_canonProf hE hμ hF]

/-- The canonical global holomorphic compact resolvent `R_β(z) = (z - 𝓛_β)⁻¹` of `Canon.L` on
`nonEig (Canon.L ...)`. -/
noncomputable def res (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    ℂ → H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  (coupled_resolvent ha hν1 hν2 (Canon.prof K K' ν β).Vm (Canon.prof K K' ν β).Bm
    ((Canon.prof K K' ν β).Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
    ((Canon.prof K K' ν β).Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))).choose

lemma res_spec {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    IsResolventOn (Canon.L K K' ν β hν1 hν2 ha) (nonEig (Canon.L K K' ν β hν1 hν2 ha))
      (Canon.res K K' ν β hν1 hν2 ha) ∧
    DifferentiableOn ℂ (Canon.res K K' ν β hν1 hν2 ha) (nonEig (Canon.L K K' ν β hν1 hν2 ha)) ∧
    IsOpen (nonEig (Canon.L K K' ν β hν1 hν2 ha)) ∧
    ∀ z, IsCompactOperator (Canon.res K K' ν β hν1 hν2 ha z) :=
  (coupled_resolvent ha hν1 hν2 (Canon.prof K K' ν β).Vm (Canon.prof K K' ν β).Bm
    ((Canon.prof K K' ν β).Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
    ((Canon.prof K K' ν β).Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))).choose_spec

lemma res_isResolventOn {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    IsResolventOn (Canon.L K K' ν β hν1 hν2 ha) (nonEig (Canon.L K K' ν β hν1 hν2 ha))
      (Canon.res K K' ν β hν1 hν2 ha) := (res_spec hν1 hν2 ha).1

lemma res_differentiableOn {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    DifferentiableOn ℂ (Canon.res K K' ν β hν1 hν2 ha) (nonEig (Canon.L K K' ν β hν1 hν2 ha)) :=
  (res_spec hν1 hν2 ha).2.1

lemma nonEig_L_isOpen {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    IsOpen (nonEig (Canon.L K K' ν β hν1 hν2 ha)) := (res_spec hν1 hν2 ha).2.2.1

lemma res_isCompact {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) (z : ℂ) :
    IsCompactOperator (Canon.res K K' ν β hν1 hν2 ha z) := (res_spec hν1 hν2 ha).2.2.2 z

lemma res_eq_of_isResolventOn {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) {U : Set ℂ}
    {R : ℂ → H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β)}
    (HR : IsResolventOn (Canon.L K K' ν β hν1 hν2 ha) U R)
    {z : ℂ} (hzU : z ∈ U) (hzN : z ∈ nonEig (Canon.L K K' ν β hν1 hν2 ha)) :
    R z = Canon.res K K' ν β hν1 hν2 ha z := by
  apply ContinuousLinearMap.ext; intro g
  have h1 := HR.right z hzU g
  have h2 := (res_isResolventOn hν1 hν2 ha).left z hzN ⟨R z g, HR.mem z hzU g⟩
  simpa [h1] using h2.symm

lemma rieszP_res_eq {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β)
    {R : ℂ → H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β)}
    (HR : IsResolventOn (Canon.L K K' ν β hν1 hν2 ha) (nonEig (Canon.L K K' ν β hν1 hν2 ha)) R)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hS : sphere c r ⊆ nonEig (Canon.L K K' ν β hν1 hν2 ha)) :
    rieszP R c r = rieszP (Canon.res K K' ν β hν1 hν2 ha) c r :=
  rieszP_congr_res HR (res_isResolventOn hν1 hν2 ha) hr hS

/-! #### The Five Canonical Eigenvalues -/

/-- The unique limiting inner eigenvalue `Ω₁(ν) > 0` in `{Re Ω ≥ 0}` of `InnerCount`. -/
noncomputable def innerOmega1 (ν : ℝ) : ℝ := by
  classical
  exact if h : ∃ Ω₁ : ℝ, 0 < Ω₁ ∧
      (∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue ν⁻¹ Ω ↔ Ω = (Ω₁ : ℂ)))
    then h.choose else 0

lemma innerOmega1_eq {ν Ω₁ : ℝ} (hΩ₁ : 0 < Ω₁)
    (huniq : ∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue ν⁻¹ Ω ↔ Ω = (Ω₁ : ℂ))) :
    innerOmega1 ν = Ω₁ := by
  classical
  have hex : ∃ Ω' : ℝ, 0 < Ω' ∧
      (∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue ν⁻¹ Ω ↔ Ω = (Ω' : ℂ))) :=
    ⟨Ω₁, hΩ₁, huniq⟩
  simp only [innerOmega1, hex, ↓reduceDIte]
  obtain ⟨hpos, huniq'⟩ := hex.choose_spec
  have hmem : InnerCount.IsInnerEigenvalue ν⁻¹ (hex.choose : ℂ) :=
    (huniq' _ (by exact_mod_cast hpos.le)).mpr rfl
  exact Complex.ofReal_injective ((huniq _ (by exact_mod_cast hpos.le)).mp hmem)

/-- Canonical weak eigenvalue `λ_s(β)` (reusing `Wave2_W7.actualLamS`). -/
noncomputable abbrev lamS (ν β : ℝ) : ℝ := actualLamS K K' ν β

/-- Canonical amplitude eigenvalue `λ_amp(β)` (reusing `Wave2_W7.actualLamA` at `pocketN0`,
independent of `N₀ ≥ pocketN0` for all large `β`). -/
noncomputable abbrev lamA (ν β : ℝ) : ℝ := actualLamA K K' ν pocketN0 β

/-- Predicate characterizing the first frame eigenvalue `λ_1 ∈ (a - a/8, a + a/8)`. -/
def IsActualLam1 (ν β lam1 : ℝ) : Prop :=
  ∃ (ha : 0 < Canon.a K K' ν β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (w : (ouDomain ha).prod (ouDomain ha)),
    (w : H2 (Canon.a K K' ν β)) ≠ 0 ∧
    Canon.L K K' ν β hν1 hν2 ha w = (lam1 : ℂ) • (w : H2 (Canon.a K K' ν β)) ∧
    dist (lam1 : ℂ) (Canon.a K K' ν β : ℂ) < Canon.a K K' ν β / 8

/-- Predicate characterizing the second frame eigenvalue `λ_2 ∈ (2a - a/8, 2a + a/8)`. -/
def IsActualLam2 (ν β lam2 : ℝ) : Prop :=
  ∃ (ha : 0 < Canon.a K K' ν β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (w : (ouDomain ha).prod (ouDomain ha)),
    (w : H2 (Canon.a K K' ν β)) ≠ 0 ∧
    Canon.L K K' ν β hν1 hν2 ha w = (lam2 : ℂ) • (w : H2 (Canon.a K K' ν β)) ∧
    dist (lam2 : ℂ) (2 * (Canon.a K K' ν β : ℂ)) < Canon.a K K' ν β / 8

/-- Predicate characterizing the fast eigenvalue `λ_f ≥ 2 a² > 0`. -/
def IsActualLamF (ν β lamF : ℝ) : Prop :=
  ∃ (ha : 0 < Canon.a K K' ν β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (w : (ouDomain ha).prod (ouDomain ha)),
    (w : H2 (Canon.a K K' ν β)) ≠ 0 ∧
    Canon.L K K' ν β hν1 hν2 ha w = (lamF : ℂ) • (w : H2 (Canon.a K K' ν β)) ∧
    0 < lamF ∧ 2 * Canon.a K K' ν β ^ 2 ≤ lamF

/-- Canonical first frame eigenvalue `λ_1(β)`. -/
noncomputable def lam1 (ν β : ℝ) : ℝ := by
  classical
  exact if h : ∃ l : ℝ, IsActualLam1 K K' ν β l then h.choose else 0

/-- Canonical second frame eigenvalue `λ_2(β)`. -/
noncomputable def lam2 (ν β : ℝ) : ℝ := by
  classical
  exact if h : ∃ l : ℝ, IsActualLam2 K K' ν β l then h.choose else 0

/-- Canonical fast eigenvalue `λ_f(β)`. -/
noncomputable def lamF (ν β : ℝ) : ℝ := by
  classical
  exact if h : ∃ l : ℝ, IsActualLamF K K' ν β l then h.choose else 0

lemma lamS_eq {K K' : ℝ → ℝ → ℝ} {ν β lamS : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {ha : 0 < Canon.a K K' ν β}
    (hc : IsCanonProf K K' ν β (Canon.prof K K' ν β))
    (hex : ∃ w : (ouDomain ha).prod (ouDomain ha),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 ∧
      Canon.L K K' ν β hν1 hν2 ha w = (lamS : ℂ) • (w : H2 (Canon.a K K' ν β)))
    (hdist : dist (lamS : ℂ) (pocketZ0 (Canon.a K K' ν β) ν) <
      1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖)
    (honly : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 →
      Canon.L K K' ν β hν1 hν2 ha w = μ • (w : H2 (Canon.a K K' ν β)) →
      dist μ (pocketZ0 (Canon.a K K' ν β) ν) < 1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖ →
      μ = (lamS : ℂ)) :
    Canon.lamS K K' ν β = lamS :=
  actualLamS_eq hν1 hν2 hc.1 hc.2.1 (fun x => congrFun hc.2.2 x) hex hdist honly

lemma lamA_eq {K K' : ℝ → ℝ → ℝ} {ν β lamA : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {ha : 0 < Canon.a K K' ν β}
    (hc : IsCanonProf K K' ν β (Canon.prof K K' ν β))
    (hex : ∃ w : (ouDomain ha).prod (ouDomain ha),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 ∧
      Canon.L K K' ν β hν1 hν2 ha w = (lamA : ℂ) • (w : H2 (Canon.a K K' ν β)))
    (habs : |lamA| < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2))
    (honly : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 →
      Canon.L K K' ν β hν1 hν2 ha w = μ • (w : H2 (Canon.a K K' ν β)) →
      ‖μ‖ < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) →
      μ = (lamA : ℂ)) :
    Canon.lamA K K' ν β = lamA :=
  actualLamA_eq hν1 hν2 hc.1 hc.2.1 (fun x => congrFun hc.2.2 x) hex habs honly

/-- Independence of `actualLamA` from `N₀ ≥ pocketN0` whenever the unique eigenvalue in the
`N₀`-disc actually lies in the `pocketN0`-disc. -/
lemma actualLamA_eq_lamA {K K' : ℝ → ℝ → ℝ} {ν N₀ β lamA : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hN₀ : pocketN0 ≤ N₀)
    {ha : 0 < Canon.a K K' ν β}
    (hc : IsCanonProf K K' ν β (Canon.prof K K' ν β))
    (hex : ∃ w : (ouDomain ha).prod (ouDomain ha),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 ∧
      Canon.L K K' ν β hν1 hν2 ha w = (lamA : ℂ) • (w : H2 (Canon.a K K' ν β)))
    (habs0 : |lamA| < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2))
    (honlyN : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 →
      Canon.L K K' ν β hν1 hν2 ha w = μ • (w : H2 (Canon.a K K' ν β)) →
      ‖μ‖ < 2 * Canon.a K K' ν β * N₀ / kumG (Canon.a K K' ν β / 2) →
      μ = (lamA : ℂ)) :
    actualLamA K K' ν N₀ β = Canon.lamA K K' ν β := by
  have hkg : 0 < kumG (Canon.a K K' ν β / 2) := kumG_pos (half_pos ha)
  have hrad_le : 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) ≤
      2 * Canon.a K K' ν β * N₀ / kumG (Canon.a K K' ν β / 2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN₀ (by positivity)) hkg.le
  have h1 : actualLamA K K' ν N₀ β = lamA :=
    actualLamA_eq hν1 hν2 hc.1 hc.2.1 (fun x => congrFun hc.2.2 x) hex
      (lt_of_lt_of_le habs0 hrad_le) honlyN
  have h2 : Canon.lamA K K' ν β = lamA :=
    lamA_eq hν1 hν2 hc hex habs0 fun w μ hne heig hlt =>
      honlyN w μ hne heig (lt_of_lt_of_le hlt hrad_le)
  rw [h1, h2]

lemma lam1_eq {K K' : ℝ → ℝ → ℝ} {ν β l : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {ha : 0 < Canon.a K K' ν β}
    (hex : ∃ w : (ouDomain ha).prod (ouDomain ha),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 ∧
      Canon.L K K' ν β hν1 hν2 ha w = (l : ℂ) • (w : H2 (Canon.a K K' ν β)))
    (hdist : dist (l : ℂ) (Canon.a K K' ν β : ℂ) < Canon.a K K' ν β / 8)
    (honly : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 →
      Canon.L K K' ν β hν1 hν2 ha w = μ • (w : H2 (Canon.a K K' ν β)) →
      dist μ (Canon.a K K' ν β : ℂ) < Canon.a K K' ν β / 8 → μ = (l : ℂ)) :
    Canon.lam1 K K' ν β = l := by
  classical
  obtain ⟨w0, hw0_ne, hw0_eig⟩ := hex
  have hex' : ∃ l' : ℝ, IsActualLam1 K K' ν β l' := ⟨l, ha, hν1, hν2, w0, hw0_ne, hw0_eig, hdist⟩
  simp only [Canon.lam1, hex', ↓reduceDIte]
  obtain ⟨_, _, _, w', hw'_ne, hw'_eig, hdist'⟩ := hex'.choose_spec
  exact Complex.ofReal_injective (honly w' _ hw'_ne hw'_eig hdist')

lemma lam2_eq {K K' : ℝ → ℝ → ℝ} {ν β l : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {ha : 0 < Canon.a K K' ν β}
    (hex : ∃ w : (ouDomain ha).prod (ouDomain ha),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 ∧
      Canon.L K K' ν β hν1 hν2 ha w = (l : ℂ) • (w : H2 (Canon.a K K' ν β)))
    (hdist : dist (l : ℂ) (2 * (Canon.a K K' ν β : ℂ)) < Canon.a K K' ν β / 8)
    (honly : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 →
      Canon.L K K' ν β hν1 hν2 ha w = μ • (w : H2 (Canon.a K K' ν β)) →
      dist μ (2 * (Canon.a K K' ν β : ℂ)) < Canon.a K K' ν β / 8 → μ = (l : ℂ)) :
    Canon.lam2 K K' ν β = l := by
  classical
  obtain ⟨w0, hw0_ne, hw0_eig⟩ := hex
  have hex' : ∃ l' : ℝ, IsActualLam2 K K' ν β l' := ⟨l, ha, hν1, hν2, w0, hw0_ne, hw0_eig, hdist⟩
  simp only [Canon.lam2, hex', ↓reduceDIte]
  obtain ⟨_, _, _, w', hw'_ne, hw'_eig, hdist'⟩ := hex'.choose_spec
  exact Complex.ofReal_injective (honly w' _ hw'_ne hw'_eig hdist')

lemma lamF_eq {K K' : ℝ → ℝ → ℝ} {ν β l : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {ha : 0 < Canon.a K K' ν β}
    (hex : ∃ w : (ouDomain ha).prod (ouDomain ha),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 ∧
      Canon.L K K' ν β hν1 hν2 ha w = (l : ℂ) • (w : H2 (Canon.a K K' ν β)))
    (hl_pos : 0 < l) (hl_ge : 2 * Canon.a K K' ν β ^ 2 ≤ l)
    (honly : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 →
      Canon.L K K' ν β hν1 hν2 ha w = μ • (w : H2 (Canon.a K K' ν β)) →
      0 ≤ μ.re → 2 * Canon.a K K' ν β ^ 2 ≤ ‖μ‖ → μ = (l : ℂ)) :
    Canon.lamF K K' ν β = l := by
  classical
  obtain ⟨w0, hw0_ne, hw0_eig⟩ := hex
  have hex' : ∃ l' : ℝ, IsActualLamF K K' ν β l' :=
    ⟨l, ha, hν1, hν2, w0, hw0_ne, hw0_eig, hl_pos, hl_ge⟩
  simp only [Canon.lamF, hex', ↓reduceDIte]
  obtain ⟨_, _, _, w', hw'_ne, hw'_eig, hl'_pos, hl'_ge⟩ := hex'.choose_spec
  have hre : (0 : ℝ) ≤ (hex'.choose : ℂ).re := by simp [hl'_pos.le]
  have hnorm : 2 * Canon.a K K' ν β ^ 2 ≤ ‖(hex'.choose : ℂ)‖ := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl'_pos]
  exact Complex.ofReal_injective (honly w' _ hw'_ne hw'_eig hre hnorm)

/-! #### The Five Riesz Projections at One Parameter `β` -/

/-- Canonical weak Riesz projection `Π_s` on `X_β²`. -/
noncomputable def rieszS (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  rieszP (Canon.res K K' ν β hν1 hν2 ha)
    (pocketZ0 (Canon.a K K' ν β) ν) (1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖)

/-- Canonical amplitude Riesz projection `Π_amp` on `X_β²` (using `pocketN0`). -/
noncomputable def rieszA (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  rieszP (Canon.res K K' ν β hν1 hν2 ha)
    0 (2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2))

/-- Amplitude Riesz projection on the circle of radius `2 a N₀ / ℰ_a` (equals `Canon.rieszA`
whenever both circles are rank-1 around `λ_amp`). -/
noncomputable def rieszAN0 (ν N₀ β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  rieszP (Canon.res K K' ν β hν1 hν2 ha)
    0 (2 * Canon.a K K' ν β * N₀ / kumG (Canon.a K K' ν β / 2))

/-- Canonical rank-2 central Riesz projection `Π_c = Π_s + Π_amp` on `sphere 0 (a / 32)`. -/
noncomputable def rieszC (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  rieszP (Canon.res K K' ν β hν1 hν2 ha) 0 (1 / 32 * Canon.a K K' ν β)

/-- Canonical first frame Riesz projection `Π_1` on `sphere a (a / 8)`. -/
noncomputable def riesz1 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  rieszP (Canon.res K K' ν β hν1 hν2 ha) (Canon.a K K' ν β : ℂ) (Canon.a K K' ν β / 8)

/-- Canonical second frame Riesz projection `Π_2` on `sphere (2a) (a / 8)`. -/
noncomputable def riesz2 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  rieszP (Canon.res K K' ν β hν1 hν2 ha) (2 * (Canon.a K K' ν β : ℂ)) (Canon.a K K' ν β / 8)

/-- Canonical fast Riesz projection `Π_f` on `sphere (Ps² Ω₁) (ρ_f Ps²)`. -/
noncomputable def rieszF (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) (ρ_f : ℝ) :
    H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  rieszP (Canon.res K K' ν β hν1 hν2 ha)
    (((Canon.Ps K K' ν β ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β ^ 2)

/-- Two rank-1 Riesz projections of `T` enclosing the same simple eigenvalue `lam` are equal. -/
lemma rieszP_eq_of_same_simple_eigen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ}
    {R : ℂ → E →L[ℂ] E} (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z))
    {c₁ c₂ lam : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hS₁ : sphere c₁ r₁ ⊆ U) (hS₂ : sphere c₂ r₂ ⊆ U)
    (hk₁ : Module.finrank ℂ (LinearMap.range (rieszP R c₁ r₁ : E →ₗ[ℂ] E)) = 1)
    (hk₂ : Module.finrank ℂ (LinearMap.range (rieszP R c₂ r₂ : E →ₗ[ℂ] E)) = 1)
    (honly₁ : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c₁ < r₁ → μ = lam)
    (honly₂ : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c₂ < r₂ → μ = lam)
    (hin₁ : dist lam c₁ < r₁) (hin₂ : dist lam c₂ < r₂)
    {φ : D} (hφ0 : (φ : E) ≠ 0) (hφ : T φ = lam • (φ : E)) :
    rieszP R c₁ r₁ = rieszP R c₂ r₂ := by
  obtain ⟨ψ₁, hψ₁_eq, hψ₁_1, hψ₁_eig, hψ₁_uniq⟩ :=
    rank_one_eigenrow H hU hRd hcpt hr₁ hS₁ hk₁ honly₁ hin₁ φ hφ0 hφ
  obtain ⟨ψ₂, hψ₂_eq, hψ₂_1, hψ₂_eig, _⟩ :=
    rank_one_eigenrow H hU hRd hcpt hr₂ hS₂ hk₂ honly₂ hin₂ φ hφ0 hφ
  have hψ_eq : ψ₂ = ψ₁ := by
    have := hψ₁_uniq ψ₂ hψ₂_eig
    rwa [hψ₂_1, one_smul] at this
  ext g
  rw [hψ₁_eq g, hψ₂_eq g, hψ_eq]

/-! #### The Five Canonical Columns and Dual Rows at One Parameter `β` -/

/-- Helper selecting the unique real Hilbert-unit eigenvector of `Canon.L` for eigenvalue `lam`
satisfying `HasCanonSign ha`, returning `0` if none exists. -/
noncomputable def canonUnitEigen (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) (lam : ℝ) : (ouDomain ha).prod (ouDomain ha) := by
  classical
  exact if h : ∃ φ : (ouDomain ha).prod (ouDomain ha),
      Canon.L K K' ν β hν1 hν2 ha φ = (lam : ℂ) • (φ : H2 (Canon.a K K' ν β)) ∧
      star (φ : H2 (Canon.a K K' ν β)) = φ ∧
      hilbNormSq (φ : H2 (Canon.a K K' ν β)) = 1 ∧
      HasCanonSign ha (φ : H2 (Canon.a K K' ν β))
    then h.choose else 0

lemma canonUnitEigen_spec {K K' : ℝ → ℝ → ℝ} {ν β lam : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β)
    (hex : ∃ φ : (ouDomain ha).prod (ouDomain ha),
      Canon.L K K' ν β hν1 hν2 ha φ = (lam : ℂ) • (φ : H2 (Canon.a K K' ν β)) ∧
      star (φ : H2 (Canon.a K K' ν β)) = φ ∧
      (φ : H2 (Canon.a K K' ν β)) ≠ 0) :
    let φ := canonUnitEigen K K' ν β hν1 hν2 ha lam
    Canon.L K K' ν β hν1 hν2 ha φ = (lam : ℂ) • (φ : H2 (Canon.a K K' ν β)) ∧
    star (φ : H2 (Canon.a K K' ν β)) = φ ∧
    hilbNormSq (φ : H2 (Canon.a K K' ν β)) = 1 ∧
    HasCanonSign ha (φ : H2 (Canon.a K K' ν β)) := by
  classical
  obtain ⟨φ₀, hφ₀_eig, hφ₀_r, hφ₀_ne⟩ := hex
  have hn_pos : 0 < hilbNorm (φ₀ : H2 (Canon.a K K' ν β)) := hilbNorm_pos_of_ne_zero hφ₀_ne
  let c : ℝ := (hilbNorm (φ₀ : H2 (Canon.a K K' ν β)))⁻¹
  let φ₁ : (ouDomain ha).prod (ouDomain ha) := (c : ℂ) • φ₀
  have h1_eig : Canon.L K K' ν β hν1 hν2 ha φ₁ = (lam : ℂ) • (φ₁ : H2 (Canon.a K K' ν β)) := by
    change Canon.L K K' ν β hν1 hν2 ha ((c : ℂ) • φ₀) =
      (lam : ℂ) • ((c : ℂ) • (φ₀ : H2 (Canon.a K K' ν β)))
    rw [map_smul, hφ₀_eig, smul_comm]
  have h1_r : star (φ₁ : H2 (Canon.a K K' ν β)) = φ₁ := by
    change star ((c : ℂ) • (φ₀ : H2 (Canon.a K K' ν β))) = (c : ℂ) • (φ₀ : H2 (Canon.a K K' ν β))
    rw [Prod_Lp_star_smul, Complex.conj_ofReal, hφ₀_r]
  have h1_n : hilbNormSq (φ₁ : H2 (Canon.a K K' ν β)) = 1 := by
    change hilbNormSq ((c : ℂ) • (φ₀ : H2 (Canon.a K K' ν β))) = 1
    rw [hilbNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn_pos), inv_pow, ← hilbNorm_sq]
    field_simp [hn_pos.ne']
  have h1_ne : (φ₁ : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0; rw [h0, (hilbNormSq_eq_zero_iff 0).mpr rfl] at h1_n; norm_num at h1_n
  have hex_unit : ∃ φ : (ouDomain ha).prod (ouDomain ha),
      Canon.L K K' ν β hν1 hν2 ha φ = (lam : ℂ) • (φ : H2 (Canon.a K K' ν β)) ∧
      star (φ : H2 (Canon.a K K' ν β)) = φ ∧
      hilbNormSq (φ : H2 (Canon.a K K' ν β)) = 1 ∧
      HasCanonSign ha (φ : H2 (Canon.a K K' ν β)) := by
    rcases hasCanonSign_or_neg (ha := ha) h1_r h1_ne with hs | hs
    · exact ⟨φ₁, h1_eig, h1_r, h1_n, hs⟩
    · refine ⟨-φ₁, ?_, ?_, ?_, hs⟩
      · simp only [map_neg, Submodule.coe_neg, h1_eig, smul_neg]
      · simp only [Submodule.coe_neg, Prod_Lp_star_neg, h1_r]
      · simp only [Submodule.coe_neg]
        have : -(φ₁ : H2 (Canon.a K K' ν β)) = (-1 : ℂ) • (φ₁ : H2 (Canon.a K K' ν β)) :=
          (neg_one_smul _ _).symm
        rw [this, hilbNormSq_smul, norm_neg, norm_one, one_pow, one_mul, h1_n]
  simp only [canonUnitEigen, hex_unit, ↓reduceDIte]
  exact hex_unit.choose_spec

lemma canonUnitEigen_eq {K K' : ℝ → ℝ → ℝ} {ν β lam : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ nonEig (Canon.L K K' ν β hν1 hν2 ha))
    (hrank : Module.finrank ℂ (LinearMap.range
      (rieszP (Canon.res K K' ν β hν1 hν2 ha) c r :
        H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β))) = 1)
    (hin : dist (lam : ℂ) c < r)
    {φ : (ouDomain ha).prod (ouDomain ha)}
    (hφ_eig : Canon.L K K' ν β hν1 hν2 ha φ = (lam : ℂ) • (φ : H2 (Canon.a K K' ν β)))
    (hφ_r : star (φ : H2 (Canon.a K K' ν β)) = φ)
    (hφ_n : hilbNormSq (φ : H2 (Canon.a K K' ν β)) = 1)
    (hφ_s : HasCanonSign ha (φ : H2 (Canon.a K K' ν β))) :
    canonUnitEigen K K' ν β hν1 hν2 ha lam = φ := by
  have hφ_ne : (φ : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0; rw [h0, (hilbNormSq_eq_zero_iff 0).mpr rfl] at hφ_n; norm_num at hφ_n
  obtain ⟨hc_eig, hc_r, hc_n, hc_s⟩ :=
    canonUnitEigen_spec hν1 hν2 ha ⟨φ, hφ_eig, hφ_r, hφ_ne⟩
  obtain ⟨-, -, -, -, -, hfix, -⟩ :=
    riesz_package (res_isResolventOn hν1 hν2 ha) (nonEig_L_isOpen hν1 hν2 ha)
      (res_differentiableOn hν1 hν2 ha) (res_isCompact hν1 hν2 ha) hr hS
  have h1V : (canonUnitEigen K K' ν β hν1 hν2 ha lam : H2 (Canon.a K K' ν β)) ∈
      LinearMap.range (rieszP (Canon.res K K' ν β hν1 hν2 ha) c r :
        H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β)) :=
    ⟨_, hfix _ (lam : ℂ) hc_eig hin⟩
  have h2V : (φ : H2 (Canon.a K K' ν β)) ∈
      LinearMap.range (rieszP (Canon.res K K' ν β hν1 hν2 ha) c r :
        H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β)) :=
    ⟨_, hfix φ (lam : ℂ) hφ_eig hin⟩
  exact Subtype.ext (unique_real_unit_canonSign hrank h1V h2V hc_r hφ_r hc_n hφ_n hc_s hφ_s)

/-- Any real eigenvector `φ` inside a rank-1 Riesz circle is a nonzero real scalar multiple of
`canonUnitEigen`. -/
lemma real_eigen_eq_smul_canonUnitEigen {K K' : ℝ → ℝ → ℝ} {ν β lam : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 < Canon.a K K' ν β)
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ nonEig (Canon.L K K' ν β hν1 hν2 ha))
    (hrank : Module.finrank ℂ (LinearMap.range
      (rieszP (Canon.res K K' ν β hν1 hν2 ha) c r :
        H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β))) = 1)
    (hin : dist (lam : ℂ) c < r)
    {φ : (ouDomain ha).prod (ouDomain ha)}
    (hφ_eig : Canon.L K K' ν β hν1 hν2 ha φ = (lam : ℂ) • (φ : H2 (Canon.a K K' ν β)))
    (hφ_r : star (φ : H2 (Canon.a K K' ν β)) = φ)
    (hφ_ne : (φ : H2 (Canon.a K K' ν β)) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (φ : H2 (Canon.a K K' ν β)) =
        ((s * hilbNorm (φ : H2 (Canon.a K K' ν β)) : ℝ) : ℂ) •
          (canonUnitEigen K K' ν β hν1 hν2 ha lam : H2 (Canon.a K K' ν β)) := by
  have hn_pos : 0 < hilbNorm (φ : H2 (Canon.a K K' ν β)) := hilbNorm_pos_of_ne_zero hφ_ne
  let u : (ouDomain ha).prod (ouDomain ha) := (((hilbNorm (φ : H2 (Canon.a K K' ν β)))⁻¹ : ℝ) : ℂ) • φ
  have hu_eig : Canon.L K K' ν β hν1 hν2 ha u = (lam : ℂ) • (u : H2 (Canon.a K K' ν β)) := by
    change Canon.L K K' ν β hν1 hν2 ha ((((hilbNorm (φ : H2 (Canon.a K K' ν β)))⁻¹ : ℝ) : ℂ) • φ) =
      (lam : ℂ) • ((((hilbNorm (φ : H2 (Canon.a K K' ν β)))⁻¹ : ℝ) : ℂ) • (φ : H2 (Canon.a K K' ν β)))
    rw [map_smul, hφ_eig, smul_comm]
  have hu_r : star (u : H2 (Canon.a K K' ν β)) = u := by
    change star ((((hilbNorm (φ : H2 (Canon.a K K' ν β)))⁻¹ : ℝ) : ℂ) • (φ : H2 (Canon.a K K' ν β))) =
      (((hilbNorm (φ : H2 (Canon.a K K' ν β)))⁻¹ : ℝ) : ℂ) • (φ : H2 (Canon.a K K' ν β))
    rw [Prod_Lp_star_smul, Complex.conj_ofReal, hφ_r]
  have hu_n : hilbNormSq (u : H2 (Canon.a K K' ν β)) = 1 := by
    change hilbNormSq ((((hilbNorm (φ : H2 (Canon.a K K' ν β)))⁻¹ : ℝ) : ℂ) • (φ : H2 (Canon.a K K' ν β))) = 1
    rw [hilbNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn_pos), inv_pow, ← hilbNorm_sq]
    field_simp [hn_pos.ne']
  have hu_ne : (u : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0; rw [h0, (hilbNormSq_eq_zero_iff 0).mpr rfl] at hu_n; norm_num at hu_n
  rcases hasCanonSign_or_neg (ha := ha) hu_r hu_ne with hs | hs
  · have heq := canonUnitEigen_eq hν1 hν2 ha hr hS hrank hin hu_eig hu_r hu_n hs
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [heq, one_mul]
    simp only [u, Submodule.coe_smul, smul_smul]
    have hmul : ((hilbNorm (φ : H2 (Canon.a K K' ν β)) : ℝ) : ℂ) *
        (((hilbNorm (φ : H2 (Canon.a K K' ν β)))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hn_pos.ne', Complex.ofReal_one]
    rw [hmul, one_smul]
  · have hnu_eig : Canon.L K K' ν β hν1 hν2 ha (-u) = (lam : ℂ) • ((-u : (ouDomain ha).prod (ouDomain ha)) : H2 (Canon.a K K' ν β)) := by
      simp only [map_neg, Submodule.coe_neg, hu_eig, smul_neg]
    have hnu_r : star ((-u : (ouDomain ha).prod (ouDomain ha)) : H2 (Canon.a K K' ν β)) = -u := by
      simp only [Submodule.coe_neg, Prod_Lp_star_neg, hu_r]
    have hnu_n : hilbNormSq ((-u : (ouDomain ha).prod (ouDomain ha)) : H2 (Canon.a K K' ν β)) = 1 := by
      simp only [Submodule.coe_neg]
      have : -(u : H2 (Canon.a K K' ν β)) = (-1 : ℂ) • (u : H2 (Canon.a K K' ν β)) := (neg_one_smul _ _).symm
      rw [this, hilbNormSq_smul, norm_neg, norm_one, one_pow, one_mul, hu_n]
    have heq := canonUnitEigen_eq hν1 hν2 ha hr hS hrank hin hnu_eig hnu_r hnu_n hs
    refine ⟨-1, Or.inr rfl, ?_⟩
    rw [heq]
    simp only [u, Submodule.coe_neg, Submodule.coe_smul, smul_neg, smul_smul, neg_one_mul,
      Complex.ofReal_neg]
    have hmul : ((hilbNorm (φ : H2 (Canon.a K K' ν β)) : ℝ) : ℂ) *
        (((hilbNorm (φ : H2 (Canon.a K K' ν β)))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hn_pos.ne', Complex.ofReal_one]
    rw [neg_mul, neg_smul, neg_neg, hmul, one_smul]

/-- Canonical weak column `φ_s(β)` (real, `‖φ_s‖_{X_β²} = 1`, canonical sign `HasCanonSign`). -/
noncomputable def phiS (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : (ouDomain ha).prod (ouDomain ha) :=
  canonUnitEigen K K' ν β hν1 hν2 ha (Canon.lamS K K' ν β)

/-- Canonical weak dual row `ψ_s(β)` defined by `Π_s = φ_s ⊗ ψ_s`. -/
noncomputable def psiS (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
  rankOneDual (Canon.rieszS K K' ν β hν1 hν2 ha) (Canon.phiS K K' ν β hν1 hν2 ha : H2 _)

/-- Canonical amplitude column `φ_amp(β)` (unique eigenvector for `λ_amp(β)` with `φ_{amp,u}(0) = 1`). -/
noncomputable def phiA (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : (ouDomain ha).prod (ouDomain ha) := by
  classical
  exact if h : ∃ φ : (ouDomain ha).prod (ouDomain ha),
      Canon.L K K' ν β hν1 hν2 ha φ = (Canon.lamA K K' ν β : ℂ) • (φ : H2 (Canon.a K K' ν β)) ∧
      ouRep ha (φ : H2 (Canon.a K K' ν β)).1 0 = 1
    then h.choose else 0

lemma phiA_eq {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha : 0 < Canon.a K K' ν β)
    (hSa : sphere (0 : ℂ) (2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2)) ⊆
      nonEig (Canon.L K K' ν β hν1 hν2.le ha))
    (hka : Module.finrank ℂ (LinearMap.range
      (Canon.rieszA K K' ν β hν1 hν2.le ha :
        H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β))) = 1)
    (hlamA : |Canon.lamA K K' ν β| <
      2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2))
    {φ : (ouDomain ha).prod (ouDomain ha)}
    (hφ_eig : Canon.L K K' ν β hν1 hν2.le ha φ =
      (Canon.lamA K K' ν β : ℂ) • (φ : H2 (Canon.a K K' ν β)))
    (hφ0 : ouRep ha (φ : H2 (Canon.a K K' ν β)).1 0 = 1) :
    Canon.phiA K K' ν β hν1 hν2.le ha = φ := by
  classical
  have hex : ∃ φ' : (ouDomain ha).prod (ouDomain ha),
      Canon.L K K' ν β hν1 hν2.le ha φ' =
        (Canon.lamA K K' ν β : ℂ) • (φ' : H2 (Canon.a K K' ν β)) ∧
      ouRep ha (φ' : H2 (Canon.a K K' ν β)).1 0 = 1 := ⟨φ, hφ_eig, hφ0⟩
  simp only [Canon.phiA, hex, ↓reduceDIte]
  have hra : 0 < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) := by
    have hkg : 0 < kumG (Canon.a K K' ν β / 2) := kumG_pos (half_pos ha)
    have hN0 : 0 < pocketN0 := lt_of_lt_of_le (by norm_num) four_le_pocketN0
    exact div_pos (mul_pos (mul_pos two_pos ha) hN0) hkg
  exact Subtype.ext (ampparamv4_ampCol_unique ha hν1 hν2 (res_isResolventOn hν1 hν2.le ha)
    hra hSa hka hex.choose_spec.1 hφ_eig hex.choose_spec.2 hφ0 hlamA hlamA)

/-- Canonical amplitude dual row `ψ_amp(β)` defined by `Π_amp = φ_amp ⊗ ψ_amp`. -/
noncomputable def psiA (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
  rankOneDual (Canon.rieszA K K' ν β hν1 hν2 ha) (Canon.phiA K K' ν β hν1 hν2 ha : H2 _)

/-- Natural outer column scale factors `n_1^* = n_2^* = a^{-1/4} P_b^{-1/2}`, `n_f^* = a^{1/4} P_b^{-1}`
(paper lines 18181–18186). -/
noncomputable def outerScale1 (a Pb : ℝ) : ℝ := a ^ (-(1 / 4 : ℝ)) * Pb ^ (-(1 / 2 : ℝ))
noncomputable def outerScale2 (a Pb : ℝ) : ℝ := a ^ (-(1 / 4 : ℝ)) * Pb ^ (-(1 / 2 : ℝ))
noncomputable def outerScaleF (a Pb : ℝ) : ℝ := a ^ (1 / 4 : ℝ) * Pb ^ (-(1 : ℝ))

lemma outerScale1_pos {a Pb : ℝ} (ha : 0 < a) (hP : 0 < Pb) : 0 < outerScale1 a Pb :=
  mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hP _)

lemma outerScale2_pos {a Pb : ℝ} (ha : 0 < a) (hP : 0 < Pb) : 0 < outerScale2 a Pb :=
  mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hP _)

lemma outerScaleF_pos {a Pb : ℝ} (ha : 0 < a) (hP : 0 < Pb) : 0 < outerScaleF a Pb :=
  mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hP _)

/-- Unit-norm real outer columns `φ_1, φ_2, φ_f` (Hilbert unit norm, canonical sign). -/
noncomputable def phi1 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : (ouDomain ha).prod (ouDomain ha) :=
  canonUnitEigen K K' ν β hν1 hν2 ha (Canon.lam1 K K' ν β)

noncomputable def phi2 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : (ouDomain ha).prod (ouDomain ha) :=
  canonUnitEigen K K' ν β hν1 hν2 ha (Canon.lam2 K K' ν β)

noncomputable def phiF (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : (ouDomain ha).prod (ouDomain ha) :=
  canonUnitEigen K K' ν β hν1 hν2 ha (Canon.lamF K K' ν β)

/-- Naturally normalized outer columns `Φ_j = n_j^* φ_j` (`j = 1, 2, f`, paper lines 18181–18186). -/
noncomputable def Phi1 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : (ouDomain ha).prod (ouDomain ha) :=
  ((outerScale1 (Canon.a K K' ν β) (Canon.Pb K K' ν β) : ℝ) : ℂ) •
    Canon.phi1 K K' ν β hν1 hν2 ha

noncomputable def Phi2 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : (ouDomain ha).prod (ouDomain ha) :=
  ((outerScale2 (Canon.a K K' ν β) (Canon.Pb K K' ν β) : ℝ) : ℂ) •
    Canon.phi2 K K' ν β hν1 hν2 ha

noncomputable def PhiF (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : (ouDomain ha).prod (ouDomain ha) :=
  ((outerScaleF (Canon.a K K' ν β) (Canon.Pb K K' ν β) : ℝ) : ℂ) •
    Canon.phiF K K' ν β hν1 hν2 ha

/-- Unit-column dual outer rows `ψ_j` (`Π_j = φ_j ⊗ ψ_j`). -/
noncomputable def psi1 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
  rankOneDual (Canon.riesz1 K K' ν β hν1 hν2 ha) (Canon.phi1 K K' ν β hν1 hν2 ha : H2 _)

noncomputable def psi2 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
  rankOneDual (Canon.riesz2 K K' ν β hν1 hν2 ha) (Canon.phi2 K K' ν β hν1 hν2 ha : H2 _)

noncomputable def psiF (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) (ρ_f : ℝ) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
  rankOneDual (Canon.rieszF K K' ν β hν1 hν2 ha ρ_f) (Canon.phiF K K' ν β hν1 hν2 ha : H2 _)

/-- Natural-normalization dual outer rows `ℓ_j` (`Π_j = Φ_j ⊗ ℓ_j`, `ℓ_j Φ_j = 1`, paper line 18187). -/
noncomputable def ell1 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
  rankOneDual (Canon.riesz1 K K' ν β hν1 hν2 ha) (Canon.Phi1 K K' ν β hν1 hν2 ha : H2 _)

noncomputable def ell2 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
  rankOneDual (Canon.riesz2 K K' ν β hν1 hν2 ha) (Canon.Phi2 K K' ν β hν1 hν2 ha : H2 _)

noncomputable def ellF (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) (ρ_f : ℝ) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
  rankOneDual (Canon.rieszF K K' ν β hν1 hν2 ha ρ_f) (Canon.PhiF K K' ν β hν1 hν2 ha : H2 _)

/-! #### Geometric Columns (`F_a`, `F₀`, `Ṡ`, `G`) and Pin (`ℓ`) at One Parameter `β` -/

/-- Canonical reference scaling column `F_a(β) = (-x f', -x w' - 2)` in `X_β²`. -/
noncomputable def Fa (ν β : ℝ) : H2 (Canon.a K K' ν β) :=
  R10.refCol (Canon.a K K' ν β) (asmF' K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν))

/-- Canonical fuel column `F₀(β) = (f_β, 0)` in `X_β²`. -/
noncomputable def F0 (ν β : ℝ) : H2 (Canon.a K K' ν β) :=
  (R10.toLpOU (Canon.a K K' ν β) (fun x => ((asmF K K' β ν (mZero K K' β ν) x : ℝ) : ℂ)), 0)

/-- Canonical profile derivative `∂_β S(β) = (∂_β f, ∂_β w)` in `X_β²`. -/
noncomputable def Sderiv (ν β : ℝ) : H2 (Canon.a K K' ν β) :=
  (R10.toLpOU (Canon.a K K' ν β)
      (fun x => ((deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β : ℝ) : ℂ)),
   R10.toLpOU (Canon.a K K' ν β)
      (fun x => ((deriv (fun b => asmW K K' b ν (mZero K K' b ν) x) β : ℝ) : ℂ)))

/-- Canonical geometric family column `G(β) = β ∂_β S + (β ȧ / (2a)) F_a` in `X_β²`. -/
noncomputable def G (ν β : ℝ) : H2 (Canon.a K K' ν β) :=
  (β : ℂ) • Canon.Sderiv K K' ν β +
    ((β * deriv (Canon.a K K' ν) β / (2 * Canon.a K K' ν β) : ℝ) : ℂ) • Canon.Fa K K' ν β

/-- Total raw pin functional `ℓ_{raw,β} : X_β² →L[ℂ] ℂ` for test weight `ω`. -/
noncomputable def pinRaw (ω : ℝ → ℝ) (ν β : ℝ) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ := by
  classical
  let P_b := Canon.Pb K K' ν β
  exact if h : 0 < P_b ∧ Continuous ω ∧ (∀ η, 1 ≤ |η| → ω η = 0) then
    R10.pinRawCLM (Canon.a K K' ν β) ω P_b h.1 h.2.1 h.2.2
  else 0

/-- Total normalized pin functional `ℓ_β : X_β² →L[ℂ] ℂ` for test weight `ω`. -/
noncomputable def pin (ω : ℝ → ℝ) (ν β : ℝ) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
  (((R10.pinNormDenom ω (Canon.Pb K K' ν β) (asmW' K K' β ν (mZero K K' β ν)))⁻¹ : ℝ) : ℂ) •
    Canon.pinRaw K K' ω ν β

lemma pinRaw_eq_pinRawCLM {K K' : ℝ → ℝ → ℝ} {ω : ℝ → ℝ} {ν β : ℝ}
    (hP : 0 < Canon.Pb K K' ν β) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) :
    Canon.pinRaw K K' ω ν β = R10.pinRawCLM (Canon.a K K' ν β) ω (Canon.Pb K K' ν β) hP hω hωs := by
  classical
  unfold Canon.pinRaw
  dsimp only
  split_ifs with h'
  · rfl
  · exact absurd ⟨hP, hω, hωs⟩ h'

lemma pin_eq_pinCLM {K K' : ℝ → ℝ → ℝ} {ω : ℝ → ℝ} {ν β : ℝ}
    (hP : 0 < Canon.Pb K K' ν β) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) :
    Canon.pin K K' ω ν β =
      R10.pinCLM (Canon.a K K' ν β) ω (Canon.Pb K K' ν β)
        (asmW' K K' β ν (mZero K K' β ν)) hP hω hωs := by
  unfold Canon.pin R10.pinCLM
  rw [pinRaw_eq_pinRawCLM hP hω hωs]

lemma pin_eq_pinX {K K' : ℝ → ℝ → ℝ} {ω : ℝ → ℝ} {ν β : ℝ}
    (ha : 0 < Canon.a K K' ν β) (hP : 0 < Canon.Pb K K' ν β)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    {U : H2 (Canon.a K K' ν β)} (hU2 : U.2 ∈ formDomain ha) :
    Canon.pin K K' ω ν β U =
      R10.pinX ha ω (Canon.Pb K K' ν β) (asmW' K K' β ν (mZero K K' β ν)) U := by
  rw [pin_eq_pinCLM hP hω hωs, R10.pinX_eq_pinCLM hP hω hωs hU2]

end SingleParam

/-! ### Section 3: Fixed-base-space moving families near `β₀` (`𝓗₀ = X_{β₀}²`, `𝒟₀ = dom0Submodule ha₀`) -/

section FixedBase

variable (K K' : ℝ → ℝ → ℝ)

/-- The physical operator family `t ↦ 𝓛_t : 𝒟₀ →L[ℂ] 𝓗₀` in the fixed base space at `β₀`. -/
noncomputable def Ldom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) :
    dom0Submodule ha₀ →L[ℂ] H2 (Canon.a K K' ν β₀) :=
  let Pr₀ := Canon.prof K K' ν β₀
  physOpDom K K' β₀ ha₀ hν1 hν2 Pr₀.Vm Pr₀.Bm
    (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
    (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) t

/-- The parameter derivative `∂_t 𝓛_t : 𝒟₀ →L[ℂ] 𝓗₀` in the fixed base space at `β₀`. -/
noncomputable abbrev LdomDeriv (ν β₀ : ℝ) (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) :
    dom0Submodule ha₀ →L[ℂ] H2 (Canon.a K K' ν β₀) :=
  physOpDomDeriv K K' ν ha₀ t

lemma Ldom_eq_physOpDom {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) {Pr₀ : CoupledProfile}
    (hE : Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν))
    (hμ : Pr₀.μ = mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1)
    (hF : ∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
      asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) (t : ℝ) :
    Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t =
      physOpDom K K' β₀ ha₀ hν1 hν2 Pr₀.Vm Pr₀.Bm
        (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) t := by
  ext1 w
  simp only [Canon.Ldom, physOpDom_apply_eq_driftFamily, driftFamily,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, ContinuousLinearMap.coe_coe]
  rw [coupledLin_eq_canonL hν1 hν2 ha₀ hE hμ hF]
  rfl

lemma Ldom_self {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (w : dom0Submodule ha₀) :
    Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ β₀ w =
      Canon.L K K' ν β₀ hν1 hν2 ha₀ (dom0ToDom ha₀ w) := by
  simp only [Canon.Ldom, physOpDom_apply_eq_driftFamily, driftFamily,
    LinearMap.add_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
    ProfileC1.refA, sub_self, Complex.ofReal_zero, zero_smul, sub_zero,
    physMultPert_self, zero_apply, add_zero]
  rfl

/-- Canonical fixed-space resolvent `R_dom(t, z) = (z - 𝓛_t)⁻¹ : 𝓗₀ →L[ℂ] 𝒟₀`, defined as the
unique two-sided continuous linear inverse of `z • dom0Incl ha₀ - Ldom t`. -/
noncomputable def Rdom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) (z : ℂ) :
    H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀ :=
  clmInv (z • dom0Incl ha₀ - Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t)

lemma Rdom_eq_of_two_sided_inv {K K' : ℝ → ℝ → ℝ} {ν β₀ t : ℝ} {z : ℂ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha₀ : 0 < Canon.a K K' ν β₀)
    {B : H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀}
    (hr : ∀ g, z • dom0Incl ha₀ (B g) - Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t (B g) = g)
    (hl : ∀ w : dom0Submodule ha₀,
      B (z • dom0Incl ha₀ w - Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t w) = w) :
    Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z = B :=
  clmInv_eq hr hl

lemma Rdom_self {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} {z : ℂ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha₀ : 0 < Canon.a K K' ν β₀)
    (hz : z ∈ nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀)) :
    Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ β₀ z =
      dom0Lift ha₀ (Canon.res K K' ν β₀ hν1 hν2 ha₀ z)
        ((res_isResolventOn hν1 hν2 ha₀).mem z hz) := by
  refine Rdom_eq_of_two_sided_inv hν1 hν2 ha₀ (fun g => ?_) (fun w => ?_)
  · have hi : dom0Incl ha₀ (dom0Lift ha₀ (Canon.res K K' ν β₀ hν1 hν2 ha₀ z)
        ((res_isResolventOn hν1 hν2 ha₀).mem z hz) g) =
        Canon.res K K' ν β₀ hν1 hν2 ha₀ z g :=
      congrArg (fun T : H2 _ →L[ℂ] H2 _ => T g)
        (dom0Incl_comp_dom0Lift ha₀ _ ((res_isResolventOn hν1 hν2 ha₀).mem z hz))
    rw [Ldom_self, hi]
    have hto : dom0ToDom ha₀ (dom0Lift ha₀ (Canon.res K K' ν β₀ hν1 hν2 ha₀ z)
        ((res_isResolventOn hν1 hν2 ha₀).mem z hz) g) =
        ⟨Canon.res K K' ν β₀ hν1 hν2 ha₀ z g, (res_isResolventOn hν1 hν2 ha₀).mem z hz g⟩ :=
      Subtype.ext hi
    rw [hto]
    exact (res_isResolventOn hν1 hν2 ha₀).right z hz g
  · apply dom0Incl_injective ha₀
    have hi : dom0Incl ha₀ (dom0Lift ha₀ (Canon.res K K' ν β₀ hν1 hν2 ha₀ z)
        ((res_isResolventOn hν1 hν2 ha₀).mem z hz)
          (z • dom0Incl ha₀ w - Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ β₀ w)) =
        Canon.res K K' ν β₀ hν1 hν2 ha₀ z
          (z • dom0Incl ha₀ w - Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ β₀ w) :=
      congrArg (fun T : H2 _ →L[ℂ] H2 _ => T _)
        (dom0Incl_comp_dom0Lift ha₀ _ ((res_isResolventOn hν1 hν2 ha₀).mem z hz))
    rw [hi, Ldom_self]
    exact (res_isResolventOn hν1 hν2 ha₀).left z hz (dom0ToDom ha₀ w)

lemma dom0Incl_comp_Rdom_self {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} {z : ℂ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha₀ : 0 < Canon.a K K' ν β₀)
    (hz : z ∈ nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀)) :
    (dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ β₀ z) =
      Canon.res K K' ν β₀ hν1 hν2 ha₀ z := by
  rw [Rdom_self hν1 hν2 ha₀ hz, dom0Incl_comp_dom0Lift]

/-- General moving Riesz projection into `𝒟₀` defined directly as the contour integral
`(2πi)⁻¹ ∮_{C(c, r)} Rdom(t, z) dz : 𝓗₀ →L[ℂ] 𝒟₀`. -/
noncomputable def rieszDom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (c : ℂ) (r : ℝ) (t : ℝ) :
    H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z

/-- Identification of `rieszDom` with `R₀_dom.comp (leftPertInt ...)` whenever `Rdom t z` agrees
with the Neumann perturbation formula on `sphere c r`. -/
lemma rieszDom_eq_leftPertInt {K K' : ℝ → ℝ → ℝ} {ν β₀ t : ℝ} {c z₀ : ℂ} {r : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha₀ : 0 < Canon.a K K' ν β₀) (hr : 0 ≤ r)
    {R₀ : ℂ → H2 (Canon.a K K' ν β₀) →L[ℂ] H2 (Canon.a K K' ν β₀)}
    (R₀_dom : H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀)
    (X : H2 (Canon.a K K' ν β₀) →L[ℂ] H2 (Canon.a K K' ν β₀))
    (hRc : ContinuousOn R₀ (sphere c r))
    (hsm : ∀ z ∈ sphere c r, ‖relComp R₀ X z₀ z‖ < 1)
    (hRdom_eq : ∀ z ∈ sphere c r,
      Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z =
        R₀_dom.comp ((1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ X z₀ z))) :
    Canon.rieszDom K K' ν β₀ hν1 hν2 ha₀ c r t =
      R₀_dom.comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ X z₀ c r) := by
  have hcont_inner : ContinuousOn
      (fun z => (1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ X z₀ z)) (sphere c r) := by
    have hL : ContinuousOn (fun z => 1 + (z₀ - z) • R₀ z) (sphere c r) :=
      continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
    have hinv : ContinuousOn (fun z => Ring.inverse (1 - relComp R₀ X z₀ z)) (sphere c r) := by
      intro z hz
      obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one (hsm z hz)
      have h1 : ContinuousWithinAt (fun w => 1 - relComp R₀ X z₀ w) (sphere c r) z :=
        continuousWithinAt_const.sub (continuousWithinAt_const.mul (hL z hz))
      have h2 : ContinuousAt Ring.inverse (1 - relComp R₀ X z₀ z) := by
        rw [← hu]; exact NormedRing.inverse_continuousAt u
      exact ContinuousAt.comp_continuousWithinAt
        (g := Ring.inverse) (f := fun w => 1 - relComp R₀ X z₀ w) h2 h1
    exact hL.mul hinv
  have hint : CircleIntegrable
      (fun z => (1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ X z₀ z)) c r :=
    hcont_inner.circleIntegrable hr
  have hcongr : (∮ z in C(c, r), Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z) =
      ∮ z in C(c, r), R₀_dom.comp ((1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ X z₀ z)) :=
    circleIntegral.integral_congr hr fun z hz => hRdom_eq z hz
  have hpull := comp_circleIntegral R₀_dom hint
  unfold Canon.rieszDom leftPertInt
  rw [hcongr, hpull, comp_smul_clm]

/-- Pushing `rieszDom` back to `𝓗₀` gives `rieszP` of the fixed-space resolvent `z ↦ dom0Incl ∘ Rdom t z`. -/
lemma dom0Incl_comp_rieszDom_eq_rieszP {K K' : ℝ → ℝ → ℝ} {ν β₀ t : ℝ} {c : ℂ} {r : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha₀ : 0 < Canon.a K K' ν β₀)
    (hint : CircleIntegrable (fun z => Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z) c r) :
    (dom0Incl ha₀).comp (Canon.rieszDom K K' ν β₀ hν1 hν2 ha₀ c r t) =
      rieszP (fun z => (dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z)) c r := by
  have hpull := comp_circleIntegral (dom0Incl ha₀) hint
  unfold Canon.rieszDom rieszP cInt
  have h1 : (∮ z in C(c, r), (1 : ℂ) • (dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z)) =
      ∮ z in C(c, r), (dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z) := by
    simp only [one_smul]
  rw [h1, comp_smul_clm, ← hpull]

/-- At the base parameter `t = β₀`, `dom0Incl ∘ rieszDom c r β₀ = rieszP (Canon.res β₀) c r`. -/
lemma rieszDom_self {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} {c : ℂ} {r : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha₀ : 0 < Canon.a K K' ν β₀) (hr : 0 ≤ r)
    (hS : sphere c r ⊆ nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀)) :
    (dom0Incl ha₀).comp (Canon.rieszDom K K' ν β₀ hν1 hν2 ha₀ c r β₀) =
      rieszP (Canon.res K K' ν β₀ hν1 hν2 ha₀) c r := by
  have hz₀ : c + (r : ℂ) ∈ nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀) := by
    apply hS
    rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  set z₀ : ℂ := c + (r : ℂ)
  let R₀ := Canon.res K K' ν β₀ hν1 hν2 ha₀
  let R₀_dom := dom0Lift ha₀ (R₀ z₀) ((res_isResolventOn hν1 hν2 ha₀).mem z₀ hz₀)
  have hRc : ContinuousOn R₀ (sphere c r) := (res_differentiableOn hν1 hν2 ha₀).continuousOn.mono hS
  have hreb_eq : ∀ z ∈ sphere c r, R₀ z = R₀ z₀ * (1 + (z₀ - z) • R₀ z) := fun z hz => by
    have hreb := pertRes_rebase (res_isResolventOn hν1 hν2 ha₀) hz₀ (hS hz) (0 : H2 _ →L[ℂ] H2 _)
    have hzero : relComp R₀ 0 z₀ z = 0 := by unfold relComp; simp
    have hpert0 : pertRes R₀ 0 z₀ z = R₀ z := by unfold pertRes; simp [hzero]
    rw [hzero, sub_zero, Ring.inverse_one, mul_one] at hreb
    exact hpert0.symm.trans hreb
  have hRdom_eq : ∀ z ∈ sphere c r,
      Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ β₀ z =
        R₀_dom.comp ((1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ 0 z₀ z)) := by
    intro z hz
    have hzero : relComp R₀ 0 z₀ z = 0 := by unfold relComp; simp
    rw [hzero, sub_zero, Ring.inverse_one, mul_one]
    apply dom0Incl_injective_comp
    rw [dom0Incl_comp_Rdom_self hν1 hν2 ha₀ (hS hz),
      ← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]
    exact hreb_eq z hz
  rw [rieszDom_eq_leftPertInt hν1 hν2 ha₀ hr R₀_dom 0 hRc
      (fun z _ => by unfold relComp; simp) hRdom_eq]
  have hzero : ∀ z, relComp R₀ 0 z₀ z = 0 := fun z => by unfold relComp; simp
  have hcomp : (dom0Incl ha₀).comp (R₀_dom.comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ 0 z₀ c r)) =
      (R₀ z₀).comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ 0 z₀ c r) := by
    rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]
  rw [hcomp]
  unfold leftPertInt rieszP cInt
  have hLcont : ContinuousOn (fun z => 1 + (z₀ - z) • R₀ z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  have hint : CircleIntegrable (fun z => (1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ 0 z₀ z)) c r := by
    simpa [hzero] using hLcont.circleIntegrable hr
  have hpull := comp_circleIntegral (R₀ z₀) hint
  rw [comp_smul_clm, ← hpull]
  congr 1
  refine circleIntegral.integral_congr hr fun z hz => ?_
  simp only [hzero, sub_zero, Ring.inverse_one, mul_one, one_smul]
  exact (hreb_eq z hz).symm
where
  dom0Incl_injective_comp {A B : H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀}
      (h : (dom0Incl ha₀).comp A = (dom0Incl ha₀).comp B) : A = B := by
    apply ContinuousLinearMap.ext; intro g
    exact dom0Incl_injective ha₀ (congrArg (fun T : H2 _ →L[ℂ] H2 _ => T g) h)

/-! #### Named Moving Riesz Projections (`𝓗₀ →L[ℂ] 𝒟₀`) -/

/-- Moving weak Riesz projection `Π_s(t) : 𝓗₀ →L[ℂ] 𝒟₀`. -/
noncomputable def PiS (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) :
    H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀ :=
  Canon.rieszDom K K' ν β₀ hν1 hν2 ha₀
    (pocketZ0 (Canon.a K K' ν β₀) ν) (1 / 4 * ‖pocketZ0 (Canon.a K K' ν β₀) ν‖) t

/-- Moving amplitude Riesz projection `Π_amp(t) : 𝓗₀ →L[ℂ] 𝒟₀` on the `N₀`-circle. -/
noncomputable def PiA (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) :
    H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀ :=
  Canon.rieszDom K K' ν β₀ hν1 hν2 ha₀
    0 (2 * Canon.a K K' ν β₀ * N₀ / kumG (Canon.a K K' ν β₀ / 2)) t

/-- Moving amplitude Riesz projection at `N₀ = pocketN0`. -/
noncomputable abbrev PiA0 (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) :
    H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀ :=
  Canon.PiA K K' ν pocketN0 β₀ hν1 hν2 ha₀ t

/-- Moving rank-2 central Riesz projection `Π_c(t) : 𝓗₀ →L[ℂ] 𝒟₀` on `sphere 0 (a₀ / 32)`. -/
noncomputable def PiC (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) :
    H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀ :=
  Canon.rieszDom K K' ν β₀ hν1 hν2 ha₀ 0 (1 / 32 * Canon.a K K' ν β₀) t

/-- Moving first frame Riesz projection `Π_1(t) : 𝓗₀ →L[ℂ] 𝒟₀`. -/
noncomputable def Pi1 (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) :
    H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀ :=
  Canon.rieszDom K K' ν β₀ hν1 hν2 ha₀ (Canon.a K K' ν β₀ : ℂ) (Canon.a K K' ν β₀ / 8) t

/-- Moving second frame Riesz projection `Π_2(t) : 𝓗₀ →L[ℂ] 𝒟₀`. -/
noncomputable def Pi2 (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) :
    H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀ :=
  Canon.rieszDom K K' ν β₀ hν1 hν2 ha₀ (2 * (Canon.a K K' ν β₀ : ℂ)) (Canon.a K K' ν β₀ / 8) t

/-- Moving fast Riesz projection `Π_f(t) : 𝓗₀ →L[ℂ] 𝒟₀`. -/
noncomputable def PiF (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (ρ_f : ℝ) (t : ℝ) :
    H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀ :=
  Canon.rieszDom K K' ν β₀ hν1 hν2 ha₀
    (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β₀ ^ 2) t

lemma PiS_self {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hS : sphere (pocketZ0 (Canon.a K K' ν β₀) ν) (1 / 4 * ‖pocketZ0 (Canon.a K K' ν β₀) ν‖) ⊆
      nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀)) :
    (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ β₀) =
      Canon.rieszS K K' ν β₀ hν1 hν2 ha₀ :=
  rieszDom_self hν1 hν2 ha₀ (by positivity) hS

lemma PiA_self {K K' : ℝ → ℝ → ℝ} {ν N₀ β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (hN₀ : 0 ≤ N₀)
    (hS : sphere (0 : ℂ) (2 * Canon.a K K' ν β₀ * N₀ / kumG (Canon.a K K' ν β₀ / 2)) ⊆
      nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀)) :
    (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ β₀) =
      Canon.rieszAN0 K K' ν N₀ β₀ hν1 hν2 ha₀ :=
  rieszDom_self hν1 hν2 ha₀
    (div_nonneg (mul_nonneg (mul_nonneg two_pos.le ha₀.le) hN₀) (kumG_pos (half_pos ha₀)).le) hS

lemma PiC_self {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hS : sphere (0 : ℂ) (1 / 32 * Canon.a K K' ν β₀) ⊆
      nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀)) :
    (dom0Incl ha₀).comp (Canon.PiC K K' ν β₀ hν1 hν2 ha₀ β₀) =
      Canon.rieszC K K' ν β₀ hν1 hν2 ha₀ :=
  rieszDom_self hν1 hν2 ha₀ (by positivity) hS

lemma Pi1_self {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hS : sphere (Canon.a K K' ν β₀ : ℂ) (Canon.a K K' ν β₀ / 8) ⊆
      nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀)) :
    (dom0Incl ha₀).comp (Canon.Pi1 K K' ν β₀ hν1 hν2 ha₀ β₀) =
      Canon.riesz1 K K' ν β₀ hν1 hν2 ha₀ :=
  rieszDom_self hν1 hν2 ha₀ (by positivity) hS

lemma Pi2_self {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hS : sphere (2 * (Canon.a K K' ν β₀ : ℂ)) (Canon.a K K' ν β₀ / 8) ⊆
      nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀)) :
    (dom0Incl ha₀).comp (Canon.Pi2 K K' ν β₀ hν1 hν2 ha₀ β₀) =
      Canon.riesz2 K K' ν β₀ hν1 hν2 ha₀ :=
  rieszDom_self hν1 hν2 ha₀ (by positivity) hS

lemma PiF_self {K K' : ℝ → ℝ → ℝ} {ν β₀ ρ_f : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (hρ : 0 ≤ ρ_f)
    (hS : sphere (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ))
        (ρ_f * Canon.Ps K K' ν β₀ ^ 2) ⊆
      nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀)) :
    (dom0Incl ha₀).comp (Canon.PiF K K' ν β₀ hν1 hν2 ha₀ ρ_f β₀) =
      Canon.rieszF K K' ν β₀ hν1 hν2 ha₀ ρ_f :=
  rieszDom_self hν1 hν2 ha₀ (mul_nonneg hρ (sq_nonneg _)) hS

/-! #### Moving Columns and Dual Rows in Fixed Base Space (`𝒟₀` and `𝓗₀ →L[ℂ] ℂ`) -/

/-- Squared moving Gaussian Hilbert norm `∫₀^∞ (|u(x)|² + |v(x)|²) e^{-a(t)x²/2} dx` for
`w ∈ 𝒟₀` at parameter `t`. -/
noncomputable def movingNormSq (ν β₀ : ℝ) (ha₀ : 0 < Canon.a K K' ν β₀)
    (t : ℝ) (w : dom0Submodule ha₀) : ℝ :=
  ∫ x in Ioi (0 : ℝ),
    (‖ouRep ha₀ (dom0Incl ha₀ w).1 x‖ ^ 2 + ‖ouRep ha₀ (dom0Incl ha₀ w).2 x‖ ^ 2) *
      gw (Canon.a K K' ν t) x

lemma movingNormSq_self {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} (ha₀ : 0 < Canon.a K K' ν β₀)
    (w : dom0Submodule ha₀) :
    Canon.movingNormSq K K' ν β₀ ha₀ β₀ w = hilbNormSq (dom0Incl ha₀ w) := by
  unfold Canon.movingNormSq hilbNormSq
  have h1 : (dom0Incl ha₀ w).1 ∈ formDomain ha₀ :=
    mem_formDomain_of_ouDomain ha₀ ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
  have h2 : (dom0Incl ha₀ w).2 ∈ formDomain ha₀ :=
    mem_formDomain_of_ouDomain ha₀ ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
  have hou_gw : ∀ x, ouW (Canon.a K K' ν β₀) x = gw (Canon.a K K' ν β₀) x := fun x => by
    unfold ouW gw; congr 1; ring
  have hi1 : ‖(dom0Incl ha₀ w).1‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (dom0Incl ha₀ w).1 x‖ ^ 2 * gw (Canon.a K K' ν β₀) x := by
    rw [norm_sq_eq_integral, integral_congr_ae (by
      filter_upwards [(ouRep_spec ha₀ h1).2.1] with x hx; rw [hx]), integral_ouMeasure]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [smul_eq_mul, hou_gw, mul_comm]
  have hi2 : ‖(dom0Incl ha₀ w).2‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (dom0Incl ha₀ w).2 x‖ ^ 2 * gw (Canon.a K K' ν β₀) x := by
    rw [norm_sq_eq_integral, integral_congr_ae (by
      filter_upwards [(ouRep_spec ha₀ h2).2.1] with x hx; rw [hx]), integral_ouMeasure]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [smul_eq_mul, hou_gw, mul_comm]
  have hint1 : IntegrableOn (fun x => ‖ouRep ha₀ (dom0Incl ha₀ w).1 x‖ ^ 2 * gw (Canon.a K K' ν β₀) x)
      (Ioi (0 : ℝ)) := by
    have hm : Integrable (fun x => ‖((dom0Incl ha₀ w).1 : ℝ → ℂ) x‖ ^ 2) (ouMeasure (Canon.a K K' ν β₀)) :=
      (Lp.memLp (dom0Incl ha₀ w).1).integrable_norm_pow (by norm_num)
    have hm' : Integrable (fun x => ‖ouRep ha₀ (dom0Incl ha₀ w).1 x‖ ^ 2) (ouMeasure (Canon.a K K' ν β₀)) :=
      hm.congr (by filter_upwards [(ouRep_spec ha₀ h1).2.1] with x hx; rw [hx])
    have hm'' : IntegrableOn (fun x => ‖ouRep ha₀ (dom0Incl ha₀ w).1 x‖ ^ 2 *
        (ENNReal.ofReal (ouW (Canon.a K K' ν β₀) x)).toReal) (Ioi (0 : ℝ)) := by
      unfold ouMeasure at hm'
      exact (integrable_withDensity_iff (measurable_ouDensity _)
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hm'
    refine hm''.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    rw [ENNReal.toReal_ofReal (ouW_pos _ x).le, hou_gw]
  have hint2 : IntegrableOn (fun x => ‖ouRep ha₀ (dom0Incl ha₀ w).2 x‖ ^ 2 * gw (Canon.a K K' ν β₀) x)
      (Ioi (0 : ℝ)) := by
    have hm : Integrable (fun x => ‖((dom0Incl ha₀ w).2 : ℝ → ℂ) x‖ ^ 2) (ouMeasure (Canon.a K K' ν β₀)) :=
      (Lp.memLp (dom0Incl ha₀ w).2).integrable_norm_pow (by norm_num)
    have hm' : Integrable (fun x => ‖ouRep ha₀ (dom0Incl ha₀ w).2 x‖ ^ 2) (ouMeasure (Canon.a K K' ν β₀)) :=
      hm.congr (by filter_upwards [(ouRep_spec ha₀ h2).2.1] with x hx; rw [hx])
    have hm'' : IntegrableOn (fun x => ‖ouRep ha₀ (dom0Incl ha₀ w).2 x‖ ^ 2 *
        (ENNReal.ofReal (ouW (Canon.a K K' ν β₀) x)).toReal) (Ioi (0 : ℝ)) := by
      unfold ouMeasure at hm'
      exact (integrable_withDensity_iff (measurable_ouDensity _)
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hm'
    refine hm''.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    rw [ENNReal.toReal_ofReal (ouW_pos _ x).le, hou_gw]
  rw [hi1, hi2, ← integral_add hint1 hint2]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring

lemma movingNormSq_smul {K K' : ℝ → ℝ → ℝ} {ν β₀ t : ℝ} (ha₀ : 0 < Canon.a K K' ν β₀)
    (c : ℂ) (w : dom0Submodule ha₀) :
    Canon.movingNormSq K K' ν β₀ ha₀ t (c • w) =
      ‖c‖ ^ 2 * Canon.movingNormSq K K' ν β₀ ha₀ t w := by
  unfold Canon.movingNormSq
  rw [← integral_const_mul]
  have hfm1 : (dom0Incl ha₀ w).1 ∈ formDomain ha₀ :=
    mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
  have hfm2 : (dom0Incl ha₀ w).2 ∈ formDomain ha₀ :=
    mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
  rw [map_smul, Prod.smul_fst, Prod.smul_snd,
    ouRep_smul_of_mem ha₀ c hfm1 (smul_mem_formDomain ha₀ c hfm1) hx0,
    ouRep_smul_of_mem ha₀ c hfm2 (smul_mem_formDomain ha₀ c hfm2) hx0,
    norm_mul, norm_mul, mul_pow, mul_pow]
  ring

/-- Real-symmetrized section `t ↦ ½(P(t) V₀ + star(P(t) V₀))` into `𝒟₀`. -/
noncomputable def movingRealSection {a₀ : ℝ} (ha₀ : 0 < a₀)
    (P : ℝ → H2 a₀ →L[ℂ] dom0Submodule ha₀) (V₀ : dom0Submodule ha₀) (t : ℝ) :
    dom0Submodule ha₀ :=
  ((1 / 2 : ℝ) : ℂ) • (P t (dom0Incl ha₀ V₀) + dom0StarL ha₀ (P t (dom0Incl ha₀ V₀)))

lemma dom0StarL_movingRealSection {a₀ : ℝ} (ha₀ : 0 < a₀)
    (P : ℝ → H2 a₀ →L[ℂ] dom0Submodule ha₀) (V₀ : dom0Submodule ha₀) (t : ℝ) :
    dom0StarL ha₀ (movingRealSection ha₀ P V₀ t) = movingRealSection ha₀ P V₀ t := by
  unfold movingRealSection
  apply dom0Incl_injective ha₀
  rw [dom0Incl_dom0StarL, map_smul, map_add, Prod_Lp_star_smul, Prod_Lp_star_add,
    Complex.conj_ofReal]
  have hst : star (dom0Incl ha₀ (dom0StarL ha₀ (P t (dom0Incl ha₀ V₀)))) =
      dom0Incl ha₀ (P t (dom0Incl ha₀ V₀)) := by
    rw [dom0Incl_dom0StarL, star_star]
  rw [hst, add_comm, ← dom0Incl_dom0StarL]

/-- Explicit moving real unit-norm column in `𝒟₀` obtained by projecting a real base vector `V₀`
via `P(t)`, real-symmetrizing, and normalizing by the moving Gaussian norm `movingNormSq`. -/
noncomputable def movingUnitCol (ν β₀ : ℝ) (ha₀ : 0 < Canon.a K K' ν β₀)
    (P : ℝ → H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀)
    (V₀ : dom0Submodule ha₀) (t : ℝ) : dom0Submodule ha₀ :=
  let v := movingRealSection ha₀ P V₀ t
  (((Real.sqrt (Canon.movingNormSq K K' ν β₀ ha₀ t v))⁻¹ : ℝ) : ℂ) • v

lemma dom0StarL_movingUnitCol {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} (ha₀ : 0 < Canon.a K K' ν β₀)
    (P : ℝ → H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀)
    (V₀ : dom0Submodule ha₀) (t : ℝ) :
    dom0StarL ha₀ (Canon.movingUnitCol K K' ν β₀ ha₀ P V₀ t) =
      Canon.movingUnitCol K K' ν β₀ ha₀ P V₀ t := by
  unfold Canon.movingUnitCol
  apply dom0Incl_injective ha₀
  rw [dom0Incl_dom0StarL, map_smul, Prod_Lp_star_smul, Complex.conj_ofReal,
    ← dom0Incl_dom0StarL, dom0StarL_movingRealSection]

lemma movingUnitCol_self {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} (ha₀ : 0 < Canon.a K K' ν β₀)
    {P : ℝ → H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀}
    {V₀ : dom0Submodule ha₀}
    (hfix : P β₀ (dom0Incl ha₀ V₀) = V₀)
    (hreal : dom0StarL ha₀ V₀ = V₀)
    (hnorm : hilbNormSq (dom0Incl ha₀ V₀) = 1) :
    Canon.movingUnitCol K K' ν β₀ ha₀ P V₀ β₀ = V₀ := by
  have hv : movingRealSection ha₀ P V₀ β₀ = V₀ := by
    unfold movingRealSection
    rw [hfix, hreal, ← two_smul ℂ V₀, smul_smul]
    norm_num
  unfold Canon.movingUnitCol
  dsimp only
  rw [hv, movingNormSq_self ha₀ V₀, hnorm, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]

/-- Moving real weak column `φ_s(t) ∈ 𝒟₀` with moving Gaussian unit norm and continuous sign. -/
noncomputable def phiSdom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : dom0Submodule ha₀ :=
  Canon.movingUnitCol K K' ν β₀ ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀)
    (dom0OfDom ha₀ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀)) t

/-- Moving core-normalized amplitude column `φ_amp(t) ∈ 𝒟₀` (`φ_{amp,u}(t, 0) = 1`). -/
noncomputable def phiAdom (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : dom0Submodule ha₀ :=
  let v := Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t (Canon.phiA K K' ν β₀ hν1 hν2 ha₀ : H2 _)
  (dom0EvalU0 ha₀ v)⁻¹ • v

/-- Moving unit outer columns `φ_1(t), φ_2(t), φ_f(t) ∈ 𝒟₀` and naturally scaled columns
`Φ_j(t) = n_j^*(t) φ_j(t)` (`j = 1, 2, f`, paper lines 18181–18187). -/
noncomputable def phi1dom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : dom0Submodule ha₀ :=
  Canon.movingUnitCol K K' ν β₀ ha₀ (Canon.Pi1 K K' ν β₀ hν1 hν2 ha₀)
    (dom0OfDom ha₀ (Canon.phi1 K K' ν β₀ hν1 hν2 ha₀)) t

noncomputable def phi2dom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : dom0Submodule ha₀ :=
  Canon.movingUnitCol K K' ν β₀ ha₀ (Canon.Pi2 K K' ν β₀ hν1 hν2 ha₀)
    (dom0OfDom ha₀ (Canon.phi2 K K' ν β₀ hν1 hν2 ha₀)) t

noncomputable def phiFdom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (ρ_f : ℝ) (t : ℝ) : dom0Submodule ha₀ :=
  Canon.movingUnitCol K K' ν β₀ ha₀ (Canon.PiF K K' ν β₀ hν1 hν2 ha₀ ρ_f)
    (dom0OfDom ha₀ (Canon.phiF K K' ν β₀ hν1 hν2 ha₀)) t

noncomputable def Phi1dom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : dom0Submodule ha₀ :=
  ((outerScale1 (Canon.a K K' ν t) (Canon.Pb K K' ν t) : ℝ) : ℂ) •
    Canon.phi1dom K K' ν β₀ hν1 hν2 ha₀ t

noncomputable def Phi2dom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : dom0Submodule ha₀ :=
  ((outerScale2 (Canon.a K K' ν t) (Canon.Pb K K' ν t) : ℝ) : ℂ) •
    Canon.phi2dom K K' ν β₀ hν1 hν2 ha₀ t

noncomputable def PhiFdom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (ρ_f : ℝ) (t : ℝ) : dom0Submodule ha₀ :=
  ((outerScaleF (Canon.a K K' ν t) (Canon.Pb K K' ν t) : ℝ) : ℂ) •
    Canon.phiFdom K K' ν β₀ hν1 hν2 ha₀ ρ_f t

/-- Moving physical weak dual row `ψ_{s,phys}(t) : 𝓗₀ →L[ℂ] ℂ` determined by
`Π_s(t) g = ψ_{s,phys}(t)(g) • φ_s(t)`. -/
noncomputable def psiSdom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ :=
  rankOneDual ((dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t))
    (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t))

/-- Moving physical amplitude dual row `ℓ_amp(t) = ev₀ ∘ Π_amp(t) : 𝓗₀ →L[ℂ] ℂ`. -/
noncomputable def ellAdom (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ :=
  (dom0EvalU0 ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t)

/-- Moving physical outer dual rows `ℓ_j(t) : 𝓗₀ →L[ℂ] ℂ` (`Π_j(t) = Φ_j(t) ⊗ ℓ_j(t)`). -/
noncomputable def ell1dom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ :=
  rankOneDual ((dom0Incl ha₀).comp (Canon.Pi1 K K' ν β₀ hν1 hν2 ha₀ t))
    (dom0Incl ha₀ (Canon.Phi1dom K K' ν β₀ hν1 hν2 ha₀ t))

noncomputable def ell2dom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ :=
  rankOneDual ((dom0Incl ha₀).comp (Canon.Pi2 K K' ν β₀ hν1 hν2 ha₀ t))
    (dom0Incl ha₀ (Canon.Phi2dom K K' ν β₀ hν1 hν2 ha₀ t))

noncomputable def ellFdom (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (ρ_f : ℝ) (t : ℝ) : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ :=
  rankOneDual ((dom0Incl ha₀).comp (Canon.PiF K K' ν β₀ hν1 hν2 ha₀ ρ_f t))
    (dom0Incl ha₀ (Canon.PhiFdom K K' ν β₀ hν1 hν2 ha₀ ρ_f t))

/-! #### Moving Pin, Geometric Columns, Modal Pairings `b`, `c`, `σ`, and Gram Matrix `G` -/

/-- Total moving raw pin functional `t ↦ ℓ_{raw,t} : 𝓗₀ →L[ℂ] ℂ` in the fixed base space `𝓗₀`. -/
noncomputable def pinRawDom (ω : ℝ → ℝ) (ν β₀ t : ℝ) : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ := by
  classical
  let P_t := Canon.Pb K K' ν t
  exact if h : 0 < P_t ∧ Continuous ω ∧ (∀ η, 1 ≤ |η| → ω η = 0) then
    R10.pinRawCLM (Canon.a K K' ν β₀) ω P_t h.1 h.2.1 h.2.2
  else 0

/-- Total moving normalized pin functional `t ↦ ℓ_t : 𝓗₀ →L[ℂ] ℂ` in the fixed base space `𝓗₀`. -/
noncomputable def pinDom (ω : ℝ → ℝ) (ν β₀ t : ℝ) : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ :=
  (((R10.pinNormDenom ω (Canon.Pb K K' ν t) (asmW' K K' t ν (mZero K K' t ν)))⁻¹ : ℝ) : ℂ) •
    Canon.pinRawDom K K' ω ν β₀ t

/-- Moving reference scaling column `t ↦ F_a(t) ∈ 𝓗₀`. -/
noncomputable def FaDom (ν β₀ t : ℝ) : H2 (Canon.a K K' ν β₀) :=
  R10.refCol (Canon.a K K' ν β₀) (asmF' K K' t ν (mZero K K' t ν)) (asmW' K K' t ν (mZero K K' t ν))

/-- Moving fuel column `t ↦ F₀(t) = (f_t, 0) ∈ 𝓗₀`. -/
noncomputable def F0Dom (ν β₀ t : ℝ) : H2 (Canon.a K K' ν β₀) :=
  (R10.toLpOU (Canon.a K K' ν β₀) (fun x => ((asmF K K' t ν (mZero K K' t ν) x : ℝ) : ℂ)), 0)

/-- Moving geometric modal pairings `b_i(t) = ψ_i(t)(F_a(t))` (`0 = s`, `1 = amp`). -/
noncomputable def bDom (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) (i : Fin 2) : ℂ :=
  match i with
  | 0 => Canon.psiSdom K K' ν β₀ hν1 hν2 ha₀ t (Canon.FaDom K K' ν β₀ t)
  | 1 => Canon.ellAdom K K' ν N₀ β₀ hν1 hν2 ha₀ t (Canon.FaDom K K' ν β₀ t)

/-- Real part of `Canon.bDom`. -/
noncomputable def bDomRe (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) (i : Fin 2) : ℝ :=
  (Canon.bDom K K' ν N₀ β₀ hν1 hν2 ha₀ t i).re

/-- Moving pin modal coefficients `c_i(t) = ℓ_t(φ_i(t))` (`0 = s`, `1 = amp`). -/
noncomputable def cDom (ω : ℝ → ℝ) (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) (i : Fin 2) : ℂ :=
  match i with
  | 0 => Canon.pinDom K K' ω ν β₀ t (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t))
  | 1 => Canon.pinDom K K' ω ν β₀ t (dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2 ha₀ t))

/-- Real part of `Canon.cDom`. -/
noncomputable def cDomRe (ω : ℝ → ℝ) (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) (i : Fin 2) : ℝ :=
  (Canon.cDom K K' ω ν N₀ β₀ hν1 hν2 ha₀ t i).re

/-- Moving central geometric row `σ(t) = ℓ_t ∘ (Π_s(t) + Π_amp(t)) : 𝓗₀ →L[ℂ] ℂ`. -/
noncomputable def sigmaDom (ω : ℝ → ℝ) (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ :=
  (Canon.pinDom K K' ω ν β₀ t).comp
    ((dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t +
      Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t))

/-- Moving central Gram determinant `δ(t) = 1 - ∑_i c_i(t) b_i(t)` (complex and real). -/
noncomputable def gramDeltaDom (ω : ℝ → ℝ) (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : ℂ :=
  1 - ∑ i : Fin 2, Canon.cDom K K' ω ν N₀ β₀ hν1 hν2 ha₀ t i *
    Canon.bDom K K' ν N₀ β₀ hν1 hν2 ha₀ t i

noncomputable def gramDeltaDomRe (ω : ℝ → ℝ) (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : ℝ :=
  1 - ∑ i : Fin 2, Canon.cDomRe K K' ω ν N₀ β₀ hν1 hν2 ha₀ t i *
    Canon.bDomRe K K' ν N₀ β₀ hν1 hν2 ha₀ t i

/-- Moving central Gram matrix `G(t) = I - b(t) c(t)ᵀ` and its inverse `I + δ(t)⁻¹ b(t) c(t)ᵀ`
(complex and real). -/
noncomputable def gramMatDom (ω : ℝ → ℝ) (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) -
      Canon.bDom K K' ν N₀ β₀ hν1 hν2 ha₀ t i * Canon.cDom K K' ω ν N₀ β₀ hν1 hν2 ha₀ t j

noncomputable def gramMatInvDom (ω : ℝ → ℝ) (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) +
      (Canon.gramDeltaDom K K' ω ν N₀ β₀ hν1 hν2 ha₀ t)⁻¹ *
        (Canon.bDom K K' ν N₀ β₀ hν1 hν2 ha₀ t i * Canon.cDom K K' ω ν N₀ β₀ hν1 hν2 ha₀ t j)

noncomputable def gramMatDomRe (ω : ℝ → ℝ) (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) -
      Canon.bDomRe K K' ν N₀ β₀ hν1 hν2 ha₀ t i * Canon.cDomRe K K' ω ν N₀ β₀ hν1 hν2 ha₀ t j

noncomputable def gramMatInvDomRe (ω : ℝ → ℝ) (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) +
      (Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2 ha₀ t)⁻¹ *
        (Canon.bDomRe K K' ν N₀ β₀ hν1 hν2 ha₀ t i * Canon.cDomRe K K' ω ν N₀ β₀ hν1 hν2 ha₀ t j)

end FixedBase

/-! ### Section 4: Base-Point, Uniqueness, and Cross-Parameter Identification Lemmas -/

section Identification

variable {K K' : ℝ → ℝ → ℝ}

lemma pinRawDom_self (ω : ℝ → ℝ) (ν β₀ : ℝ) :
    Canon.pinRawDom K K' ω ν β₀ β₀ = Canon.pinRaw K K' ω ν β₀ := rfl

lemma pinDom_self (ω : ℝ → ℝ) (ν β₀ : ℝ) :
    Canon.pinDom K K' ω ν β₀ β₀ = Canon.pin K K' ω ν β₀ := rfl

lemma FaDom_self (ν β₀ : ℝ) : Canon.FaDom K K' ν β₀ β₀ = Canon.Fa K K' ν β₀ := rfl

lemma F0Dom_self (ν β₀ : ℝ) : Canon.F0Dom K K' ν β₀ β₀ = Canon.F0 K K' ν β₀ := rfl

lemma pinRawDom_eq_pinRawCLM {ω : ℝ → ℝ} {ν β₀ t : ℝ}
    (hP : 0 < Canon.Pb K K' ν t) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) :
    Canon.pinRawDom K K' ω ν β₀ t =
      R10.pinRawCLM (Canon.a K K' ν β₀) ω (Canon.Pb K K' ν t) hP hω hωs := by
  classical
  unfold Canon.pinRawDom
  dsimp only
  split_ifs with h'
  · rfl
  · exact absurd ⟨hP, hω, hωs⟩ h'

lemma pinDom_eq_pinCLM {ω : ℝ → ℝ} {ν β₀ t : ℝ}
    (hP : 0 < Canon.Pb K K' ν t) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) :
    Canon.pinDom K K' ω ν β₀ t =
      R10.pinCLM (Canon.a K K' ν β₀) ω (Canon.Pb K K' ν t)
        (asmW' K K' t ν (mZero K K' t ν)) hP hω hωs := by
  unfold Canon.pinDom R10.pinCLM
  rw [pinRawDom_eq_pinRawCLM hP hω hωs]

/-- Cross-parameter identification of the pin functional: whenever `U₀ ∈ 𝓗₀` and `U_t ∈ X_t²` lie in
the form domains and have the same continuous representative `ouRep` for their second component on
`[0, ∞)`, `Canon.pinDom ω ν β₀ t U₀ = Canon.pin ω ν t U_t`. -/
lemma pinDom_eq_pin_of_ouRep_eq {ω : ℝ → ℝ} {ν β₀ t : ℝ}
    (ha₀ : 0 < Canon.a K K' ν β₀) (ha_t : 0 < Canon.a K K' ν t)
    (hP : 0 < Canon.Pb K K' ν t) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    {U₀ : H2 (Canon.a K K' ν β₀)} {U_t : H2 (Canon.a K K' ν t)}
    (hU₀2 : U₀.2 ∈ formDomain ha₀) (hUt2 : U_t.2 ∈ formDomain ha_t)
    (hrep : ∀ x ≥ 0, ouRep ha₀ U₀.2 x = ouRep ha_t U_t.2 x) :
    Canon.pinDom K K' ω ν β₀ t U₀ = Canon.pin K K' ω ν t U_t := by
  rw [pinDom_eq_pinCLM hP hω hωs, ← R10.pinX_eq_pinCLM hP hω hωs hU₀2,
    pin_eq_pinX ha_t hP hω hωs hUt2]
  unfold R10.pinX R10.pinRawX R10.pinRawC
  have hint : (∫ x in Ioi (0 : ℝ), (ω (innerC0 + Canon.Pb K K' ν t * (x - 1)) : ℂ) * ouRep ha₀ U₀.2 x) =
      ∫ x in Ioi (0 : ℝ), (ω (innerC0 + Canon.Pb K K' ν t * (x - 1)) : ℂ) * ouRep ha_t U_t.2 x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [hrep x (mem_Ioi.mp hx).le]
  rw [hint]

/-- At `t = β₀`, `Canon.phiSdom ... β₀ = dom0OfDom ha₀ (Canon.phiS ...)`. -/
lemma phiSdom_self {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hS : sphere (pocketZ0 (Canon.a K K' ν β₀) ν) (1 / 4 * ‖pocketZ0 (Canon.a K K' ν β₀) ν‖) ⊆
      nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀))
    (hdist : dist (Canon.lamS K K' ν β₀ : ℂ) (pocketZ0 (Canon.a K K' ν β₀) ν) <
      1 / 4 * ‖pocketZ0 (Canon.a K K' ν β₀) ν‖)
    (hφS_eig : Canon.L K K' ν β₀ hν1 hν2 ha₀ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀) =
      (Canon.lamS K K' ν β₀ : ℂ) • (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 (Canon.a K K' ν β₀)))
    (hφS_r : star (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 (Canon.a K K' ν β₀)) =
      (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 (Canon.a K K' ν β₀)))
    (hφS_n : hilbNormSq (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 (Canon.a K K' ν β₀)) = 1) :
    Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ β₀ =
      dom0OfDom ha₀ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀) := by
  have hr : 0 < 1 / 4 * ‖pocketZ0 (Canon.a K K' ν β₀) ν‖ := by
    have : 0 ≤ dist (Canon.lamS K K' ν β₀ : ℂ) (pocketZ0 (Canon.a K K' ν β₀) ν) := dist_nonneg
    linarith
  obtain ⟨-, -, -, -, -, hfix, -⟩ :=
    riesz_package (res_isResolventOn hν1 hν2 ha₀) (nonEig_L_isOpen hν1 hν2 ha₀)
      (res_differentiableOn hν1 hν2 ha₀) (res_isCompact hν1 hν2 ha₀) hr hS
  refine movingUnitCol_self ha₀ ?_ ?_ ?_
  · apply dom0Incl_injective ha₀
    have h1 := congrArg (fun T : H2 _ →L[ℂ] H2 _ => T (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 _))
      (PiS_self hν1 hν2 ha₀ hS)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [dom0Incl_dom0OfDom, h1]
    exact hfix _ _ hφS_eig hdist
  · apply dom0Incl_injective ha₀
    rw [dom0Incl_dom0StarL, dom0Incl_dom0OfDom, hφS_r]
  · rw [dom0Incl_dom0OfDom]; exact hφS_n

/-- At `t = β₀`, `Canon.phiAdom ... β₀ = dom0OfDom ha₀ (Canon.phiA ...)`. -/
lemma phiAdom_self {ν N₀ β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (hN₀ : 0 < N₀)
    (hS : sphere (0 : ℂ) (2 * Canon.a K K' ν β₀ * N₀ / kumG (Canon.a K K' ν β₀ / 2)) ⊆
      nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀))
    (habs : |Canon.lamA K K' ν β₀| < 2 * Canon.a K K' ν β₀ * N₀ / kumG (Canon.a K K' ν β₀ / 2))
    (hφA_eig : Canon.L K K' ν β₀ hν1 hν2 ha₀ (Canon.phiA K K' ν β₀ hν1 hν2 ha₀) =
      (Canon.lamA K K' ν β₀ : ℂ) • (Canon.phiA K K' ν β₀ hν1 hν2 ha₀ : H2 _))
    (hφA0 : ouRep ha₀ (Canon.phiA K K' ν β₀ hν1 hν2 ha₀ : H2 _).1 0 = 1) :
    Canon.phiAdom K K' ν N₀ β₀ hν1 hν2 ha₀ β₀ =
      dom0OfDom ha₀ (Canon.phiA K K' ν β₀ hν1 hν2 ha₀) := by
  have hr : 0 < 2 * Canon.a K K' ν β₀ * N₀ / kumG (Canon.a K K' ν β₀ / 2) :=
    div_pos (mul_pos (mul_pos two_pos ha₀) hN₀) (kumG_pos (half_pos ha₀))
  obtain ⟨-, -, -, -, -, hfix, -⟩ :=
    riesz_package (res_isResolventOn hν1 hν2 ha₀) (nonEig_L_isOpen hν1 hν2 ha₀)
      (res_differentiableOn hν1 hν2 ha₀) (res_isCompact hν1 hν2 ha₀) hr hS
  have hdist : dist (Canon.lamA K K' ν β₀ : ℂ) 0 <
      2 * Canon.a K K' ν β₀ * N₀ / kumG (Canon.a K K' ν β₀ / 2) := by
    rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have hPi : Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ β₀ (Canon.phiA K K' ν β₀ hν1 hν2 ha₀ : H2 _) =
      dom0OfDom ha₀ (Canon.phiA K K' ν β₀ hν1 hν2 ha₀) := by
    apply dom0Incl_injective ha₀
    have h1 := congrArg (fun T : H2 _ →L[ℂ] H2 _ => T (Canon.phiA K K' ν β₀ hν1 hν2 ha₀ : H2 _))
      (PiA_self hν1 hν2 ha₀ hN₀.le hS)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1, dom0Incl_dom0OfDom]
    exact hfix _ _ hφA_eig hdist
  unfold Canon.phiAdom
  dsimp only
  rw [hPi, dom0EvalU0_apply, dom0Incl_dom0OfDom, hφA0, inv_one, one_smul]

/-- At `t = β₀`, `Canon.psiSdom ... β₀ = Canon.psiS ...`. -/
lemma psiSdom_self {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hS : sphere (pocketZ0 (Canon.a K K' ν β₀) ν) (1 / 4 * ‖pocketZ0 (Canon.a K K' ν β₀) ν‖) ⊆
      nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀))
    (hdist : dist (Canon.lamS K K' ν β₀ : ℂ) (pocketZ0 (Canon.a K K' ν β₀) ν) <
      1 / 4 * ‖pocketZ0 (Canon.a K K' ν β₀) ν‖)
    (hφS_eig : Canon.L K K' ν β₀ hν1 hν2 ha₀ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀) =
      (Canon.lamS K K' ν β₀ : ℂ) • (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 (Canon.a K K' ν β₀)))
    (hφS_r : star (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 (Canon.a K K' ν β₀)) =
      (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 (Canon.a K K' ν β₀)))
    (hφS_n : hilbNormSq (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 (Canon.a K K' ν β₀)) = 1) :
    Canon.psiSdom K K' ν β₀ hν1 hν2 ha₀ β₀ = Canon.psiS K K' ν β₀ hν1 hν2 ha₀ := by
  unfold Canon.psiSdom Canon.psiS
  rw [PiS_self hν1 hν2 ha₀ hS,
    phiSdom_self hν1 hν2 ha₀ hS hdist hφS_eig hφS_r hφS_n, dom0Incl_dom0OfDom]

lemma evalU0_of_rank_one_riesz {a₀ : ℝ} (ha₀ : 0 < a₀)
    {Pi : H2 a₀ →L[ℂ] dom0Submodule ha₀} {R : H2 a₀ →L[ℂ] H2 a₀}
    {φ : (ouDomain ha₀).prod (ouDomain ha₀)}
    (hself : (dom0Incl ha₀).comp Pi = R)
    (hφ0 : ouRep ha₀ (φ : H2 a₀).1 0 = 1)
    (hex : ∃ ψ : H2 a₀ →L[ℂ] ℂ, ∀ g, R g = ψ g • (φ : H2 a₀)) :
    (dom0EvalU0 ha₀).comp Pi = rankOneDual R (φ : H2 a₀) := by
  apply ContinuousLinearMap.ext; intro g
  change dom0EvalU0 ha₀ (Pi g) = rankOneDual R (φ : H2 a₀) g
  rw [dom0EvalU0_apply]
  have h1 : dom0Incl ha₀ (Pi g) = R g := congrArg (fun T : H2 a₀ →L[ℂ] H2 a₀ => T g) hself
  rw [h1, rankOneDual_spec hex g]
  have hfm : (φ : H2 a₀).1 ∈ formDomain ha₀ :=
    mem_formDomain_of_ouDomain ha₀ ⟨(φ : H2 a₀).1, (Submodule.mem_prod.mp φ.2).1⟩
  rw [Prod.smul_fst, ouRep_smul_of_mem ha₀ _ hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl,
    hφ0, mul_one]

/-- At `t = β₀`, `Canon.ellAdom ... β₀ = Canon.psiA ...` when both circles are rank-1 around `λ_amp`. -/
lemma ellAdom_self {ν N₀ β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (hN₀ : 0 < N₀)
    (hS : sphere (0 : ℂ) (2 * Canon.a K K' ν β₀ * N₀ / kumG (Canon.a K K' ν β₀ / 2)) ⊆
      nonEig (Canon.L K K' ν β₀ hν1 hν2 ha₀))
    (hPiA_eq : Canon.rieszAN0 K K' ν N₀ β₀ hν1 hν2 ha₀ = Canon.rieszA K K' ν β₀ hν1 hν2 ha₀)
    (hφA0 : ouRep ha₀ (Canon.phiA K K' ν β₀ hν1 hν2 ha₀ : H2 (Canon.a K K' ν β₀)).1 0 = 1)
    (hex : ∃ ψ : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ,
      ∀ g, Canon.rieszA K K' ν β₀ hν1 hν2 ha₀ g =
        ψ g • (Canon.phiA K K' ν β₀ hν1 hν2 ha₀ : H2 (Canon.a K K' ν β₀))) :
    Canon.ellAdom K K' ν N₀ β₀ hν1 hν2 ha₀ β₀ = Canon.psiA K K' ν β₀ hν1 hν2 ha₀ :=
  evalU0_of_rank_one_riesz ha₀ ((PiA_self hν1 hν2 ha₀ hN₀.le hS).trans hPiA_eq) hφA0 hex

/-- Uniqueness of `Canon.phiAdom ... t` in the fixed base space: whenever `PiA t` has rank 1,
maps into the `lam` eigenspace, and fixes every `lam`-eigenvector, ANY `w ∈ 𝒟₀` solving
`Ldom t w = lam • dom0Incl w` with `dom0EvalU0 ha₀ w = 1` equals `Canon.phiAdom ... t` (provided
`dom0EvalU0 ha₀ (PiA t phiA₀) ≠ 0`). -/
lemma phiAdom_unique_at {ν N₀ β₀ t lam : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hrank : Module.finrank ℂ (LinearMap.range
      (((dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t)) :
        H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))) = 1)
    (hfix : ∀ u : dom0Submodule ha₀,
      Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t u = (lam : ℂ) • dom0Incl ha₀ u →
        Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t (dom0Incl ha₀ u) = u)
    (hnondeg : dom0EvalU0 ha₀
      (Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t (Canon.phiA K K' ν β₀ hν1 hν2 ha₀ : H2 _)) ≠ 0)
    {w : dom0Submodule ha₀}
    (hw_eig : Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t w = (lam : ℂ) • dom0Incl ha₀ w)
    (hw0 : dom0EvalU0 ha₀ w = 1) :
    Canon.phiAdom K K' ν N₀ β₀ hν1 hν2 ha₀ t = w := by
  let P := (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t)
  let V := LinearMap.range (P : H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))
  have hw_fix : P (dom0Incl ha₀ w) = dom0Incl ha₀ w := by
    simp only [P, ContinuousLinearMap.comp_apply, hfix w hw_eig]
  have hw_ne : dom0Incl ha₀ w ≠ 0 := by
    intro h0
    have := hw0; rw [dom0EvalU0_apply, h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at this
    exact zero_ne_one this
  have hneV : (⟨dom0Incl ha₀ w, ⟨dom0Incl ha₀ w, hw_fix⟩⟩ : V) ≠ 0 :=
    fun h0 => hw_ne (congrArg Subtype.val h0)
  let v := Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t (Canon.phiA K K' ν β₀ hν1 hν2 ha₀ : H2 _)
  have hvV : dom0Incl ha₀ v ∈ V := ⟨Canon.phiA K K' ν β₀ hν1 hν2 ha₀, rfl⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hneV).mp hrank ⟨dom0Incl ha₀ v, hvV⟩
  have hvw : v = c • w :=
    dom0Incl_injective ha₀ (by rw [map_smul]; exact (congrArg Subtype.val hc).symm)
  have hcv : dom0EvalU0 ha₀ v = c := by rw [hvw, map_smul, hw0, smul_eq_mul, mul_one]
  have hc_ne : c ≠ 0 := by rwa [← hcv]
  unfold Canon.phiAdom
  dsimp only
  change (dom0EvalU0 ha₀ v)⁻¹ • v = w
  rw [hcv, hvw, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]

/-- Rank-one factorization of `PiA t` through `ellAdom t` and `phiAdom t`. -/
lemma PiA_eq_ellAdom_smul_phiAdom {ν N₀ β₀ t : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hrank : Module.finrank ℂ (LinearMap.range
      (((dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t)) :
        H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))) = 1)
    (hnondeg : dom0EvalU0 ha₀
      (Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t (Canon.phiA K K' ν β₀ hν1 hν2 ha₀ : H2 _)) ≠ 0)
    (g : H2 (Canon.a K K' ν β₀)) :
    Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t g =
      Canon.ellAdom K K' ν N₀ β₀ hν1 hν2 ha₀ t g • Canon.phiAdom K K' ν N₀ β₀ hν1 hν2 ha₀ t := by
  let P := (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t)
  let V := LinearMap.range (P : H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))
  let v := Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t (Canon.phiA K K' ν β₀ hν1 hν2 ha₀ : H2 _)
  have hv_ne : dom0Incl ha₀ v ≠ 0 := by
    intro h0
    apply hnondeg
    rw [dom0EvalU0_apply, h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl]
  have hvV : (⟨dom0Incl ha₀ v, ⟨Canon.phiA K K' ν β₀ hν1 hν2 ha₀, rfl⟩⟩ : V) ≠ 0 :=
    fun h0 => hv_ne (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hvV).mp hrank ⟨P g, ⟨g, rfl⟩⟩
  have hPg : Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t g = c • v :=
    dom0Incl_injective ha₀ (by rw [map_smul]; exact (congrArg Subtype.val hc).symm)
  have hell : Canon.ellAdom K K' ν N₀ β₀ hν1 hν2 ha₀ t g = c * dom0EvalU0 ha₀ v := by
    unfold Canon.ellAdom
    simp only [ContinuousLinearMap.comp_apply, hPg, map_smul, smul_eq_mul]
  rw [hPg, hell]
  unfold Canon.phiAdom
  dsimp only
  change c • v = (c * dom0EvalU0 ha₀ v) • ((dom0EvalU0 ha₀ v)⁻¹ • v)
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnondeg, mul_one]

set_option maxHeartbeats 800000 in
/-- Uniqueness of `Canon.phiSdom ... t` in the fixed base space: any real eigenvector `w ∈ 𝒟₀`
of `Ldom t` for `lam` with moving unit norm and positive real inner product with the base weak
column `phiS β₀` equals `Canon.phiSdom ... t`. -/
lemma phiSdom_unique_at {ν β₀ t lam : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hrank : Module.finrank ℂ (LinearMap.range
      (((dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t)) :
        H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))) = 1)
    (hrange : ∀ g, Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t g) =
      (lam : ℂ) • dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t g))
    (hfix : ∀ u : dom0Submodule ha₀,
      Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t u = (lam : ℂ) • dom0Incl ha₀ u →
        Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t (dom0Incl ha₀ u) = u)
    (hstar_comm : ∀ u : dom0Submodule ha₀,
      Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t (dom0StarL ha₀ u) =
        star (Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t u))
    (hN_pos : 0 < Canon.movingNormSq K K' ν β₀ ha₀ t
      (movingRealSection ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀)
        (dom0OfDom ha₀ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀)) t))
    (hsign_can : 0 < (inner ℂ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 _).1
        (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t)).1 +
      inner ℂ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 _).2
        (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t)).2).re)
    {w : dom0Submodule ha₀}
    (hw_eig : Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t w = (lam : ℂ) • dom0Incl ha₀ w)
    (hw_real : dom0StarL ha₀ w = w)
    (hw_norm : Canon.movingNormSq K K' ν β₀ ha₀ t w = 1)
    (hw_sign : 0 < (inner ℂ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 _).1 (dom0Incl ha₀ w).1 +
      inner ℂ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 _).2 (dom0Incl ha₀ w).2).re) :
    Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t = w := by
  let P := (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t)
  let V := LinearMap.range (P : H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))
  let v := movingRealSection ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀)
    (dom0OfDom ha₀ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀)) t
  have hv_eig : Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t v = (lam : ℂ) • dom0Incl ha₀ v := by
    unfold v movingRealSection
    rw [map_smul, map_add, hstar_comm, hrange, Prod_Lp_star_smul,
      Complex.conj_ofReal, ← dom0Incl_dom0StarL, ← smul_add, smul_comm]
    simp only [map_smul, map_add]
  have hφ_eig : Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t) =
      (lam : ℂ) • dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t) := by
    unfold Canon.phiSdom Canon.movingUnitCol
    dsimp only
    rw [map_smul, hv_eig, map_smul, smul_comm]
  have hφ_V : dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t) ∈ V :=
    ⟨dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t), by
      change dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t
        (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t))) = _
      rw [hfix _ hφ_eig]⟩
  have hw_V : dom0Incl ha₀ w ∈ V :=
    ⟨dom0Incl ha₀ w, by
      change dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t (dom0Incl ha₀ w)) = _
      rw [hfix w hw_eig]⟩
  have hw_ne : dom0Incl ha₀ w ≠ 0 := by
    intro h0
    have hzero : w = 0 := dom0Incl_injective ha₀ (by simpa using h0)
    rw [hzero] at hw_norm
    unfold Canon.movingNormSq at hw_norm
    have h0' : (∫ x in Ioi (0 : ℝ),
        (‖ouRep ha₀ (dom0Incl ha₀ (0 : dom0Submodule ha₀)).1 x‖ ^ 2 +
          ‖ouRep ha₀ (dom0Incl ha₀ (0 : dom0Submodule ha₀)).2 x‖ ^ 2) *
          gw (Canon.a K K' ν t) x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      simp [CentralSp.ouRep_zero ha₀ (mem_Ioi.mp hx).le]
    linarith
  have hneV : (⟨dom0Incl ha₀ w, hw_V⟩ : V) ≠ 0 := fun h0 => hw_ne (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hneV).mp hrank ⟨_, hφ_V⟩
  have hsc : Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t = c • w :=
    dom0Incl_injective ha₀ (by rw [map_smul]; exact (congrArg Subtype.val hc).symm)
  have hc_real : conj c = c := by
    have h1 := dom0StarL_movingUnitCol (K := K) (K' := K') (ν := ν) (β₀ := β₀) ha₀
      (Canon.PiS K K' ν β₀ hν1 hν2 ha₀) (dom0OfDom ha₀ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀)) t
    change dom0StarL ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t) =
      Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t at h1
    have h2 := congrArg (dom0Incl ha₀) h1
    rw [dom0Incl_dom0StarL, hsc, map_smul, Prod_Lp_star_smul, ← dom0Incl_dom0StarL, hw_real] at h2
    have hsub : (conj c - c) • dom0Incl ha₀ w = 0 := by rw [sub_smul, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw_ne)
  have hc_im : c.im = 0 := by
    have := congrArg Complex.im hc_real
    simp only [Complex.conj_im] at this
    linarith
  have hφ_norm : Canon.movingNormSq K K' ν β₀ ha₀ t (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t) = 1 := by
    unfold Canon.phiSdom Canon.movingUnitCol
    dsimp only
    rw [movingNormSq_smul ha₀, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hN_pos.le]
    exact inv_mul_cancel₀ hN_pos.ne'
  have hcw_norm : Canon.movingNormSq K K' ν β₀ ha₀ t (c • w) = ‖c‖ ^ 2 * 1 := by
    rw [movingNormSq_smul ha₀, hw_norm]
  rw [hsc] at hφ_norm hsign_can
  have hcn1 : ‖c‖ = 1 := by
    have : ‖c‖ ^ 2 = 1 := by linarith [hφ_norm, hcw_norm]
    nlinarith [norm_nonneg c]
  have hcre_sq : c.re ^ 2 = 1 := by
    have h1 : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hcn1, hc_im] at h1; linarith
  have hsign_mul : (inner ℂ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 _).1 (dom0Incl ha₀ (c • w)).1 +
      inner ℂ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 _).2 (dom0Incl ha₀ (c • w)).2).re =
      c.re * (inner ℂ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 _).1 (dom0Incl ha₀ w).1 +
        inner ℂ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀ : H2 _).2 (dom0Incl ha₀ w).2).re := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, inner_smul_right, ← mul_add,
      Complex.mul_re, hc_im, zero_mul, sub_zero]
  rw [hsign_mul] at hsign_can
  have hcre_pos : 0 < c.re := by nlinarith
  have hcre1 : c.re = 1 := by
    rcases sq_eq_one_iff.mp hcre_sq with h1 | hm1
    · exact h1
    · linarith
  have hc1 : c = 1 := Complex.ext hcre1 hc_im
  rw [hsc, hc1, one_smul]

set_option maxHeartbeats 800000 in
/-- Cross-parameter identification of `Canon.phiSdom ... t` with the natural-space column
`Canon.phiS ... t`: when the natural-space column `Canon.phiS ... t` embeds as a `lam`-eigenvector
`w_emb ∈ 𝒟₀` with the same continuous representatives `ouRep` on `[0, ∞)` and realness,
`Canon.phiSdom ... t` has the same continuous representatives on `[0, ∞)` up to a sign `σ ∈ {1, -1}`
(with `σ = 1` at `t = β₀`). -/
lemma phiSdom_ouRep_eq_sign_phiS {ν β₀ t lam : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (ha_t : 0 < Canon.a K K' ν t)
    (hrank : Module.finrank ℂ (LinearMap.range
      (((dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t)) :
        H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))) = 1)
    (hrange : ∀ g, Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t g) =
      (lam : ℂ) • dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t g))
    (hfix : ∀ u : dom0Submodule ha₀,
      Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t u = (lam : ℂ) • dom0Incl ha₀ u →
        Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t (dom0Incl ha₀ u) = u)
    (hstar_comm : ∀ u : dom0Submodule ha₀,
      Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t (dom0StarL ha₀ u) =
        star (Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t u))
    (hN_pos : 0 < Canon.movingNormSq K K' ν β₀ ha₀ t
      (movingRealSection ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀)
        (dom0OfDom ha₀ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀)) t))
    {w_emb : dom0Submodule ha₀}
    (hw_eig : Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t w_emb = (lam : ℂ) • dom0Incl ha₀ w_emb)
    (hw_real : dom0StarL ha₀ w_emb = w_emb)
    (hw_rep1 : ∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ w_emb).1 x =
      ouRep ha_t (Canon.phiS K K' ν t hν1 hν2 ha_t : H2 _).1 x)
    (hw_rep2 : ∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ w_emb).2 x =
      ouRep ha_t (Canon.phiS K K' ν t hν1 hν2 ha_t : H2 _).2 x)
    (hφt_norm : hilbNormSq (Canon.phiS K K' ν t hν1 hν2 ha_t : H2 (Canon.a K K' ν t)) = 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t)).1 x =
        (σ : ℂ) * ouRep ha_t (Canon.phiS K K' ν t hν1 hν2 ha_t : H2 _).1 x) ∧
      (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t)).2 x =
        (σ : ℂ) * ouRep ha_t (Canon.phiS K K' ν t hν1 hν2 ha_t : H2 _).2 x) := by
  have hw_norm : Canon.movingNormSq K K' ν β₀ ha₀ t w_emb = 1 := by
    unfold Canon.movingNormSq
    have hcongr : (∫ x in Ioi (0 : ℝ),
        (‖ouRep ha₀ (dom0Incl ha₀ w_emb).1 x‖ ^ 2 +
          ‖ouRep ha₀ (dom0Incl ha₀ w_emb).2 x‖ ^ 2) * gw (Canon.a K K' ν t) x) =
        Canon.movingNormSq K K' ν t ha_t t (dom0OfDom ha_t (Canon.phiS K K' ν t hν1 hν2 ha_t)) := by
      unfold Canon.movingNormSq
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [dom0Incl_dom0OfDom, hw_rep1 x (mem_Ioi.mp hx).le, hw_rep2 x (mem_Ioi.mp hx).le]
    rw [hcongr, movingNormSq_self ha_t, dom0Incl_dom0OfDom, hφt_norm]
  let P := (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t)
  let V := LinearMap.range (P : H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))
  let v := movingRealSection ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀)
    (dom0OfDom ha₀ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀)) t
  have hv_eig : Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t v = (lam : ℂ) • dom0Incl ha₀ v := by
    unfold v movingRealSection
    rw [map_smul, map_add, hstar_comm, hrange, Prod_Lp_star_smul,
      Complex.conj_ofReal, ← dom0Incl_dom0StarL, ← smul_add, smul_comm]
    simp only [map_smul, map_add]
  have hφ_eig : Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t) =
      (lam : ℂ) • dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t) := by
    unfold Canon.phiSdom Canon.movingUnitCol
    dsimp only
    rw [map_smul, hv_eig, map_smul, smul_comm]
  have hφ_V : dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t) ∈ V :=
    ⟨dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t), by
      change dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t
        (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t))) = _
      rw [hfix _ hφ_eig]⟩
  have hw_V : dom0Incl ha₀ w_emb ∈ V :=
    ⟨dom0Incl ha₀ w_emb, by
      change dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t (dom0Incl ha₀ w_emb)) = _
      rw [hfix w_emb hw_eig]⟩
  have hw_ne : dom0Incl ha₀ w_emb ≠ 0 := by
    intro h0
    have hzero : w_emb = 0 := dom0Incl_injective ha₀ (by simpa using h0)
    rw [hzero] at hw_norm
    unfold Canon.movingNormSq at hw_norm
    have h0' : (∫ x in Ioi (0 : ℝ),
        (‖ouRep ha₀ (dom0Incl ha₀ (0 : dom0Submodule ha₀)).1 x‖ ^ 2 +
          ‖ouRep ha₀ (dom0Incl ha₀ (0 : dom0Submodule ha₀)).2 x‖ ^ 2) *
          gw (Canon.a K K' ν t) x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      simp [CentralSp.ouRep_zero ha₀ (mem_Ioi.mp hx).le]
    linarith
  have hneV : (⟨dom0Incl ha₀ w_emb, hw_V⟩ : V) ≠ 0 := fun h0 => hw_ne (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hneV).mp hrank ⟨_, hφ_V⟩
  have hsc : Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t = c • w_emb :=
    dom0Incl_injective ha₀ (by rw [map_smul]; exact (congrArg Subtype.val hc).symm)
  have hc_real : conj c = c := by
    have h1 := dom0StarL_movingUnitCol (K := K) (K' := K') (ν := ν) (β₀ := β₀) ha₀
      (Canon.PiS K K' ν β₀ hν1 hν2 ha₀) (dom0OfDom ha₀ (Canon.phiS K K' ν β₀ hν1 hν2 ha₀)) t
    change dom0StarL ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t) =
      Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t at h1
    have h2 := congrArg (dom0Incl ha₀) h1
    rw [dom0Incl_dom0StarL, hsc, map_smul, Prod_Lp_star_smul, ← dom0Incl_dom0StarL, hw_real] at h2
    have hsub : (conj c - c) • dom0Incl ha₀ w_emb = 0 := by rw [sub_smul, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw_ne)
  have hc_im : c.im = 0 := by
    have := congrArg Complex.im hc_real
    simp only [Complex.conj_im] at this
    linarith
  have hφ_norm : Canon.movingNormSq K K' ν β₀ ha₀ t (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t) = 1 := by
    unfold Canon.phiSdom Canon.movingUnitCol
    dsimp only
    rw [movingNormSq_smul ha₀, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hN_pos.le]
    exact inv_mul_cancel₀ hN_pos.ne'
  have hcw_norm : Canon.movingNormSq K K' ν β₀ ha₀ t (c • w_emb) = ‖c‖ ^ 2 * 1 := by
    rw [movingNormSq_smul ha₀, hw_norm]
  rw [hsc] at hφ_norm
  have hcn1 : ‖c‖ = 1 := by
    have : ‖c‖ ^ 2 = 1 := by linarith [hφ_norm, hcw_norm]
    nlinarith [norm_nonneg c]
  have hcre_sq : c.re ^ 2 = 1 := by
    have h1 : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hcn1, hc_im] at h1; linarith
  set σ : ℝ := c.re
  have hc_ofReal : c = (σ : ℂ) := Complex.ext rfl hc_im
  refine ⟨σ, sq_eq_one_iff.mp hcre_sq, fun x hx => ?_, fun x hx => ?_⟩
  · have hfm1 : (dom0Incl ha₀ w_emb).1 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ w_emb).2).1⟩
    rw [hsc, hc_ofReal, map_smul, Prod.smul_fst,
      ouRep_smul_of_mem ha₀ (σ : ℂ) hfm1 (smul_mem_formDomain ha₀ _ hfm1) hx, hw_rep1 x hx]
  · have hfm2 : (dom0Incl ha₀ w_emb).2 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ w_emb).2).2⟩
    rw [hsc, hc_ofReal, map_smul, Prod.smul_snd,
      ouRep_smul_of_mem ha₀ (σ : ℂ) hfm2 (smul_mem_formDomain ha₀ _ hfm2) hx, hw_rep2 x hx]

set_option maxHeartbeats 800000 in
/-- Cross-parameter identification of a rank-one physical dual row in the fixed base space:
if `Pi` is a rank-one Riesz projection of `Ldom t` around `lam` with `Pi = φ ⊗ ψ_dom`, and
`ψ_phys : 𝓗₀ →L[ℂ] ℂ` is any bounded eigenrow of `Ldom t` for `lam` (such as the natural-space
row multiplied by the Gaussian density ratio `m_t / m_{a₀}`) normalized by `ψ_phys φ = 1`, then
`ψ_dom = ψ_phys`. -/
lemma dual_row_eq_of_eigenrow {ν β₀ t lam : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    {Pi : H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀}
    {φ : dom0Submodule ha₀} {ψ_dom ψ_phys : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ}
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hres : ∀ z ∈ sphere c r,
      (∀ g, z • dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z g) -
        Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t (Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z g) = g) ∧
      (∀ w, Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z
        (z • dom0Incl ha₀ w - Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t w) = w))
    (hPi_eq : Pi = Canon.rieszDom K K' ν β₀ hν1 hν2 ha₀ c r t)
    (hint : CircleIntegrable (fun z => Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z) c r)
    (hin : dist (lam : ℂ) c < r)
    (hfac : ∀ g, dom0Incl ha₀ (Pi g) = ψ_dom g • dom0Incl ha₀ φ)
    (hψ_eig : ∀ w : dom0Submodule ha₀,
      ψ_phys (Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t w) = (lam : ℂ) * ψ_phys (dom0Incl ha₀ w))
    (hψ_1 : ψ_phys (dom0Incl ha₀ φ) = 1) :
    ψ_dom = ψ_phys := by
  apply ContinuousLinearMap.ext; intro g
  have h1 : ψ_phys (dom0Incl ha₀ (Pi g)) = ψ_dom g := by
    rw [hfac g, map_smul, hψ_1, smul_eq_mul, mul_one]
  rw [← h1, hPi_eq]
  unfold Canon.rieszDom
  change ψ_phys (dom0Incl ha₀ ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∮ z in C(c, r), Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z) g)) = ψ_phys g
  rw [map_smul, map_smul, smul_eq_mul]
  let L_ev : (H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀) →L[ℂ] ℂ :=
    (ContinuousLinearMap.apply ℂ ℂ g).comp
      ((ContinuousLinearMap.compL ℂ (H2 _) (dom0Submodule ha₀) ℂ) (ψ_phys.comp (dom0Incl ha₀)))
  have hpull : ψ_phys (dom0Incl ha₀ ((∮ z in C(c, r), Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z) g)) =
      ∮ z in C(c, r), ψ_phys (dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z g)) := by
    exact (clm_circleIntegral L_ev hint).symm
  rw [hpull]
  have hcongr : (∮ z in C(c, r), ψ_phys (dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z g))) =
      ∮ z in C(c, r), (z - (lam : ℂ))⁻¹ * ψ_phys g := by
    refine circleIntegral.integral_congr hr.le fun z hz => ?_
    have hzr : z - (lam : ℂ) ≠ 0 := by
      intro h0
      have hze : z = (lam : ℂ) := sub_eq_zero.mp h0
      rw [hze, mem_sphere] at hz
      linarith
    have hright := (hres z hz).1 g
    have happ := congrArg ψ_phys hright
    rw [map_sub, map_smul, hψ_eig] at happ
    have hmul : (z - (lam : ℂ)) *
        ψ_phys (dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z g)) = ψ_phys g := by
      simpa [sub_mul, smul_eq_mul] using happ
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hzr, one_mul]
  rw [hcongr]
  have hconst : (∮ z in C(c, r), (z - (lam : ℂ))⁻¹ * ψ_phys g) =
      (∮ z in C(c, r), (z - (lam : ℂ))⁻¹) * ψ_phys g := by
    simpa [mul_comm] using
      (circleIntegral.integral_const_mul (ψ_phys g) (f := fun z : ℂ => (z - (lam : ℂ))⁻¹) c r)
  rw [hconst, circleIntegral.integral_sub_inv_of_mem_ball (mem_ball.mpr hin)]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [h2pi]

/-- Explicit formula for `Canon.sigmaDom` as the rank-two linear combination `c_s ψ_s + c_amp ℓ_amp`. -/
lemma sigmaDom_eq_sum {ω : ℝ → ℝ} {ν N₀ β₀ t : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hS_fac : ∀ g, dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t g) =
      Canon.psiSdom K K' ν β₀ hν1 hν2 ha₀ t g •
        dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀ t))
    (hA_fac : ∀ g, dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t g) =
      Canon.ellAdom K K' ν N₀ β₀ hν1 hν2 ha₀ t g •
        dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2 ha₀ t)) :
    Canon.sigmaDom K K' ω ν N₀ β₀ hν1 hν2 ha₀ t =
      Canon.cDom K K' ω ν N₀ β₀ hν1 hν2 ha₀ t 0 • Canon.psiSdom K K' ν β₀ hν1 hν2 ha₀ t +
      Canon.cDom K K' ω ν N₀ β₀ hν1 hν2 ha₀ t 1 • Canon.ellAdom K K' ν N₀ β₀ hν1 hν2 ha₀ t := by
  apply ContinuousLinearMap.ext; intro g
  change Canon.pinDom K K' ω ν β₀ t
      (dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2 ha₀ t g +
        Canon.PiA K K' ν N₀ β₀ hν1 hν2 ha₀ t g)) =
    Canon.cDom K K' ω ν N₀ β₀ hν1 hν2 ha₀ t 0 * Canon.psiSdom K K' ν β₀ hν1 hν2 ha₀ t g +
    Canon.cDom K K' ω ν N₀ β₀ hν1 hν2 ha₀ t 1 * Canon.ellAdom K K' ν N₀ β₀ hν1 hν2 ha₀ t g
  rw [map_add, hS_fac g, hA_fac g, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold Canon.cDom
  dsimp only
  ring

end Identification

end ThermoBlowup.Canon
