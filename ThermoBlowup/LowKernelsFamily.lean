/-
Copyright (c) 2026. All rights reserved.

**Lemma `lowv4:kernels` (global scalar kernels on a fixed low annulus) for the constructed family.**

* `annulus_kernels`: for a fuel operator with a simple zero mode (`CommonHyp`), on
  `Re z ≥ -a/16`, `ρa ≤ |z| ≤ Ba` the conjugated thermal kernel of `Γ_z` and fuel kernel of
  `Φ_z = P_f/z + R_f(z)` have rows and columns `≤ Ca^{-3/4}` and point values `≤ Ca^{-1/2}`,
  `C = annC ρ B ‖P_f‖ ‖I - P_f‖`, and the scalar bracket `𝒦_z = Γ_z(I - EΦ_z)` has
  `|K̂_z(x, y)| ≤ Ca^{-1/2} + ‖E‖_∞Ca^{-3/2}` (from the row of `Γ_z` and the column of `Φ_z`).
* `lowv4_kernels_family`: for the constructed family at the matching zero (`‖P_f‖ ≤ √(12 resN)`,
  `E = e^w ≤ 73P²`): the same with `|K̂_z(x, y)| ≤ C(a^{-1/2} + P²a^{-3/2})`, `C` depending only on
  `ρ, B`.
-/
import ThermoBlowup.ThermalWide
import ThermoBlowup.ThermalSplit
import ThermoBlowup.FuelResidue
import ThermoBlowup.HighCoeffFamily

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup

/-- From `x⁴ ≤ c/t¹²`: `x ≤ (1 + c)/t³`. -/
lemma le_of_pow4 {x c t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hc : 0 ≤ c) (h : x ^ 4 ≤ c / t ^ 12) :
    x ≤ (1 + c) / t ^ 3 := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : (x * t ^ 3) ^ 4 ≤ (1 + c) ^ 4 := by
    have e : (x * t ^ 3) ^ 4 = x ^ 4 * t ^ 12 := by ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ t ^ 12)
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    have h3 : c ≤ (1 + c) ^ 4 := by nlinarith [sq_nonneg c, sq_nonneg (c ^ 2), pow_two_nonneg (1 + c)]
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1

/-- From `x⁸ ≤ c/t¹⁶`: `x ≤ (1 + c)/t²`. -/
lemma le_of_pow8 {x c t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hc : 0 ≤ c) (h : x ^ 8 ≤ c / t ^ 16) :
    x ≤ (1 + c) / t ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : (x * t ^ 2) ^ 8 ≤ (1 + c) ^ 8 := by
    have e : (x * t ^ 2) ^ 8 = x ^ 8 * t ^ 16 := by ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ t ^ 16)
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    have h3 : c ≤ (1 + c) ^ 8 := by
      have h4 : 1 + c ≤ (1 + c) ^ 8 := by
        calc 1 + c = (1 + c) ^ 1 := (pow_one _).symm
          _ ≤ (1 + c) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1

/-- The multiplication operator does not depend on the chosen bound. -/
lemma mulOp_congr_bound {μ : Measure ℝ} (V : ℝ → ℝ) (hV : Measurable V) {K K' : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |V x| ≤ K) (hK0' : 0 ≤ K') (hK' : ∀ x, |V x| ≤ K') :
    (mulOp (μ := μ) V hV hK0 hK) = mulOp V hV hK0' hK' := rfl


section AnnulusKernels

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
  {hvec : Lp ℂ 2 (ouMeasure a)}

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- The constant of the annulus kernels (`ρa ≤ |z| ≤ Ba`, `‖P_f‖ ≤ C_p`, `‖I - P_f‖ ≤ C_i`). -/
noncomputable def annC (ρ B Cp Ci : ℝ) : ℝ :=
  (1 + (16 / ρ ^ 3 + 32 / ρ ^ 4)) + (129 + 2 * (8 + B) * (1 + (16 / ρ ^ 3 + 32 / ρ ^ 4))) +
    (2 + 5 * Cp ^ 4 / ρ ^ 4 + 116352 * Ci ^ 4) + (1 + 2 ^ 22) +
    10 * (8 + B) * (2 + 5 * Cp ^ 4 / ρ ^ 4 + 116352 * Ci ^ 4) +
    (1 + (16 / ρ ^ 3 + 32 / ρ ^ 4)) * (2 + 5 * Cp ^ 4 / ρ ^ 4 + 116352 * Ci ^ 4)

lemma quarter_pow_four {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 4 : ℝ)) ^ 4 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

set_option maxHeartbeats 8000000 in
/-- **Lemma `lowv4:kernels`, abstract form** (for a fuel operator with a simple zero eigenvalue,
`CommonHyp`): on `Re z ≥ -a/16`, `ρa ≤ |z| ≤ Ba`, with `t = a^{1/4}` and `C = annC ρ B C_p C_i`:
the conjugated thermal and fuel kernels have rows and columns `≤ C/t³ = Ca^{-3/4}` (columns in the
form domain) and point values `≤ C/t² = Ca^{-1/2}`; the scalar bracket `𝒦_z = Γ_z(I - EΦ_z)` has
columns in the form domain and `|K̂_z(x, y)| ≤ C/t² + K_E·C/t⁶ = C(a^{-1/2} + K_Ea^{-3/2})`. -/
theorem annulus_kernels (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) {ρ B Cp Ci : ℝ}
    (hρ : 0 < ρ) (hB : 0 < B) (hCp : ‖commonProj hvec (F : 𝓗)‖ ≤ Cp)
    (hCi : ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ ≤ Ci)
    {z : ℂ} (hz : -(a / 16) ≤ z.re) (hz1 : ρ * a ≤ ‖z‖) (hz2 : ‖z‖ ≤ B * a)
    (E : ℝ → ℝ) (hE : Measurable E) {KE : ℝ} (hKE0 : 0 ≤ KE) (hKE : ∀ x, |E x| ≤ KE) :
    ∃ (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0),
    (∀ x, 0 ≤ x → ∃ k : 𝓗, ‖k‖ ≤ annC ρ B Cp Ci / (a ^ (1 / 4 : ℝ)) ^ 3 ∧
      ∀ g, conjRep ha (freeResolvent ha hz8 hz0 g) x = inner ℂ k g) ∧
    (∀ y, 0 ≤ y → ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz8 hz0) g) y =
        inner ℂ j g) ∧ ‖j‖ ≤ annC ρ B Cp Ci / (a ^ (1 / 4 : ℝ)) ^ 3 ∧
      ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ≤ annC ρ B Cp Ci / (a ^ (1 / 4 : ℝ)) ^ 2) ∧
    (∀ x, 0 ≤ x → ∃ k : 𝓗, ‖k‖ ≤ annC ρ B Cp Ci / (a ^ (1 / 4 : ℝ)) ^ 3 ∧
      ∀ g, conjRep ha ((z⁻¹ • commonProj hvec (F : 𝓗) + H.regRes z hz) g) x = inner ℂ k g) ∧
    (∀ y, 0 ≤ y → ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint
        (z⁻¹ • commonProj hvec (F : 𝓗) + H.regRes z hz) g) y = inner ℂ j g) ∧
      ‖j‖ ≤ annC ρ B Cp Ci / (a ^ (1 / 4 : ℝ)) ^ 3 ∧
      ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ≤ annC ρ B Cp Ci / (a ^ (1 / 4 : ℝ)) ^ 2) ∧
    (∀ y, 0 ≤ y → ∃ J : 𝓗, J ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz8 hz0 -
        (freeResolvent ha hz8 hz0).comp ((mulOp E hE hKE0 hKE).comp
          (z⁻¹ • commonProj hvec (F : 𝓗) + H.regRes z hz))) g) y = inner ℂ J g) ∧
      ∀ x, 0 ≤ x → ‖conjRep ha J x‖ ≤ annC ρ B Cp Ci / (a ^ (1 / 4 : ℝ)) ^ 2 +
        KE * annC ρ B Cp Ci / (a ^ (1 / 4 : ℝ)) ^ 6) := by
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = a ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = annC ρ B Cp Ci := ⟨_, rfl⟩
  rw [← htdef, ← hCdef]
  have ht : 0 < t := by rw [htdef]; exact Real.rpow_pos_of_pos ha _
  have ht4 : t ^ 4 = a := by rw [htdef]; exact quarter_pow_four ha.le
  have hρa : 0 < ρ * a := mul_pos hρ ha
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hρa hz1
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hz8 : -(a / 8) ≤ z.re := by linarith
  obtain ⟨cT, hcT⟩ : ∃ c : ℝ, c = 16 / ρ ^ 3 + 32 / ρ ^ 4 := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ c : ℝ, c = 5 * Cp ^ 4 / ρ ^ 4 := ⟨_, rfl⟩
  obtain ⟨cR, hcR⟩ : ∃ c : ℝ, c = 116352 * Ci ^ 4 := ⟨_, rfl⟩
  have hcT0 : 0 ≤ cT := by rw [hcT]; positivity
  have hcF0 : 0 ≤ cF := by rw [hcF]; positivity
  have hcR0 : 0 ≤ cR := by rw [hcR]; positivity
  have hCp0 : 0 ≤ Cp := (norm_nonneg _).trans hCp
  have hCi0 : 0 ≤ Ci := (norm_nonneg _).trans hCi
  have hCe : C = (1 + cT) + (129 + 2 * (8 + B) * (1 + cT)) + (2 + cF + cR) + (1 + 2 ^ 22) +
      10 * (8 + B) * (2 + cF + cR) + (1 + cT) * (2 + cF + cR) := by
    rw [hCdef, hcT, hcF, hcR]; unfold annC; ring
  -- the scale identities
  have ha3 : a ^ 3 = t ^ 12 := by rw [← ht4]; ring
  have ha4 : a ^ 4 = t ^ 16 := by rw [← ht4]; ring
  -- the thermal row numerator
  have hT : 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ≤ cT / t ^ 12 := by
    have h1 : 16 / ‖z‖ ^ 3 ≤ 16 / (ρ * a) ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hρa.le hz1 3)
    have h2 : 32 * a / ‖z‖ ^ 4 ≤ 32 * a / (ρ * a) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hρa.le hz1 4)
    have e1 : 16 / (ρ * a) ^ 3 = 16 / ρ ^ 3 / t ^ 12 := by rw [mul_pow, ha3]; ring
    have e2 : 32 * a / (ρ * a) ^ 4 = 32 / ρ ^ 4 / t ^ 12 := by
      rw [mul_pow, ha4, ← ht4]; field_simp
    have e3 : cT / t ^ 12 = 16 / ρ ^ 3 / t ^ 12 + 32 / ρ ^ 4 / t ^ 12 := by rw [hcT]; ring
    rw [e3]; linarith
  have hF1 : 5 * a * ‖commonProj hvec (F : 𝓗)‖ ^ 4 / ‖z‖ ^ 4 ≤ cF / t ^ 12 := by
    have h1 : ‖commonProj hvec (F : 𝓗)‖ ^ 4 ≤ Cp ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hCp 4
    have h2 : 5 * a * ‖commonProj hvec (F : 𝓗)‖ ^ 4 / ‖z‖ ^ 4 ≤ 5 * a * Cp ^ 4 / (ρ * a) ^ 4 := by
      gcongr
    have e : 5 * a * Cp ^ 4 / (ρ * a) ^ 4 = cF / t ^ 12 := by
      rw [hcF, mul_pow, ha4, ← ht4]; field_simp
    linarith
  have hF2 : 116352 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ ^ 4 / (a + ‖z‖) ^ 3 ≤
      cR / t ^ 12 := by
    have h1 : ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ ^ 4 ≤ Ci ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hCi 4
    have h2 : 116352 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ ^ 4 / (a + ‖z‖) ^ 3 ≤
        116352 * Ci ^ 4 / a ^ 3 := by
      gcongr; linarith
    rw [hcR, ← ha3]; exact h2
  -- the thermal and fuel point estimates
  have hzB : 8 * a + ‖z‖ ≤ (8 + B) * t ^ 4 := by rw [ht4]; linarith
  have hthermPt : ∀ A Bq Cq : ℝ, 0 ≤ A → 0 ≤ Bq → 0 ≤ Cq → A ^ 8 ≤ 2 ^ 7 / a ^ 4 →
      Bq ^ 4 ≤ 1 / a ^ 3 → Cq ^ 4 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 →
      A + (8 * a + ‖z‖) * Bq * Cq ≤ (129 + 2 * (8 + B) * (1 + cT)) / t ^ 2 := by
    intro A Bq Cq hA hBq hCq hA8 hB4 hC4
    have h1 : A ≤ (1 + 2 ^ 7) / t ^ 2 := le_of_pow8 hA ht (by norm_num) (by rwa [← ha4])
    have h2 : Bq ≤ (1 + 1) / t ^ 3 := le_of_pow4 hBq ht (by norm_num) (by rwa [← ha3])
    have h3 : Cq ≤ (1 + cT) / t ^ 3 := le_of_pow4 hCq ht hcT0 (hC4.trans hT)
    have h4 : (8 * a + ‖z‖) * Bq * Cq ≤ (8 + B) * t ^ 4 * ((1 + 1) / t ^ 3) * ((1 + cT) / t ^ 3) := by
      gcongr
    have e : (8 + B) * t ^ 4 * ((1 + 1) / t ^ 3) * ((1 + cT) / t ^ 3) =
        2 * (8 + B) * (1 + cT) / t ^ 2 := by field_simp; ring
    have e2 : (129 + 2 * (8 + B) * (1 + cT)) / t ^ 2 = (1 + 2 ^ 7) / t ^ 2 +
        2 * (8 + B) * (1 + cT) / t ^ 2 := by ring
    rw [e2]; linarith
  have hfuelPt : ∀ A Bq C₁ C₂ : ℝ, 0 ≤ A → 0 ≤ Bq → 0 ≤ C₁ → 0 ≤ C₂ → A ^ 8 ≤ 2 ^ 22 / a ^ 4 →
      Bq ^ 4 ≤ 9 / a ^ 3 → C₁ ^ 4 ≤ 5 * a * ‖commonProj hvec (F : 𝓗)‖ ^ 4 / ‖z‖ ^ 4 →
      C₂ ^ 4 ≤ 116352 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ ^ 4 /
        (a + ‖z‖) ^ 3 →
      A + (8 * a + ‖z‖) * Bq * (C₁ + C₂) ≤
        ((1 + 2 ^ 22) + 10 * (8 + B) * (2 + cF + cR)) / t ^ 2 := by
    intro A Bq C₁ C₂ hA hBq hC₁ hC₂ hA8 hB4 hC14 hC24
    have h1 : A ≤ (1 + 2 ^ 22) / t ^ 2 := le_of_pow8 hA ht (by norm_num) (by rwa [← ha4])
    have h2 : Bq ≤ (1 + 9) / t ^ 3 := le_of_pow4 hBq ht (by norm_num) (by rwa [← ha3])
    have h3 : C₁ ≤ (1 + cF) / t ^ 3 := le_of_pow4 hC₁ ht hcF0 (hC14.trans hF1)
    have h4 : C₂ ≤ (1 + cR) / t ^ 3 := le_of_pow4 hC₂ ht hcR0 (hC24.trans hF2)
    have h5 : (8 * a + ‖z‖) * Bq * (C₁ + C₂) ≤
        (8 + B) * t ^ 4 * ((1 + 9) / t ^ 3) * ((1 + cF) / t ^ 3 + (1 + cR) / t ^ 3) := by
      gcongr
    have e : (8 + B) * t ^ 4 * ((1 + 9) / t ^ 3) * ((1 + cF) / t ^ 3 + (1 + cR) / t ^ 3) =
        10 * (8 + B) * (2 + cF + cR) / t ^ 2 := by field_simp; ring
    have e2 : ((1 + 2 ^ 22) + 10 * (8 + B) * (2 + cF + cR)) / t ^ 2 = (1 + 2 ^ 22) / t ^ 2 +
        10 * (8 + B) * (2 + cF + cR) / t ^ 2 := by ring
    rw [e2]; linarith
  -- the constant dominates every piece
  have hC0 : 0 ≤ C := by rw [hCe]; positivity
  have hP1 : 0 ≤ (1 + cT) * (2 + cF + cR) := by positivity
  have hP2 : 0 ≤ 2 * (8 + B) * (1 + cT) := by positivity
  have hP3 : 0 ≤ 10 * (8 + B) * (2 + cF + cR) := by positivity
  have hCT : 1 + cT ≤ C := by rw [hCe]; linarith
  have hCF : 2 + cF + cR ≤ C := by rw [hCe]; linarith
  have hCPT : 129 + 2 * (8 + B) * (1 + cT) ≤ C := by rw [hCe]; linarith
  have hCPF : (1 + 2 ^ 22) + 10 * (8 + B) * (2 + cF + cR) ≤ C := by rw [hCe]; linarith
  have hCTF : (1 + cT) * (2 + cF + cR) ≤ C := by rw [hCe]; linarith
  have ht3 : 0 < t ^ 3 := by positivity
  have ht2 : 0 < t ^ 2 := by positivity
  -- thermal rows and columns
  have hTrow : ∀ x, 0 ≤ x → ∃ k : 𝓗, ‖k‖ ≤ C / t ^ 3 ∧
      ∀ g, conjRep ha (freeResolvent ha hz8 hz0 g) x = inner ℂ k g := by
    intro x hx
    obtain ⟨k, hk, hkg⟩ := freeResolvent_kernel_row ha hz8 hz0 hx
    refine ⟨k, (le_of_pow4 (norm_nonneg _) ht hcT0 (hk.trans hT)).trans ?_, hkg⟩
    exact div_le_div_of_nonneg_right hCT ht3.le
  have hTcol : ∀ y, 0 ≤ y → ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz8 hz0) g) y =
        inner ℂ j g) ∧ ‖j‖ ≤ C / t ^ 3 ∧ ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ≤ C / t ^ 2 := by
    intro y hy
    obtain ⟨j, hjf, hjg, hjpt⟩ := thermal_point_kernel ha hz8 hz0 hy
    obtain ⟨k, hk, hkg⟩ := freeResolvent_kernel_col ha hz8 hz0 hy
    have hjk : j = k := rep_unique fun g => by rw [← hjg g, hkg g]
    refine ⟨j, hjf, hjg, ?_, fun x hx => ?_⟩
    · rw [hjk]
      exact (le_of_pow4 (norm_nonneg _) ht hcT0 (hk.trans hT)).trans
        (div_le_div_of_nonneg_right hCT ht3.le)
    · obtain ⟨A, Bq, Cq, hA, hBq, hCq, hA8, hB4, hC4, hval⟩ := hjpt x hx
      exact hval.trans ((hthermPt A Bq Cq hA hBq hCq hA8 hB4 hC4).trans
        (div_le_div_of_nonneg_right hCPT ht2.le))
  -- fuel rows and columns
  have hFrow : ∀ x, 0 ≤ x → ∃ k : 𝓗, ‖k‖ ≤ C / t ^ 3 ∧
      ∀ g, conjRep ha ((z⁻¹ • commonProj hvec (F : 𝓗) + H.regRes z hz) g) x = inner ℂ k g := by
    intro x hx
    obtain ⟨k₁, k₂, hk₁, hk₂, hkg⟩ := H.fuel_kernel_row hz0 hz hx
    refine ⟨k₁ + k₂, ?_, fun g => ?_⟩
    · have h1 := le_of_pow4 (norm_nonneg _) ht hcF0 (hk₁.trans hF1)
      have h2 := le_of_pow4 (norm_nonneg _) ht hcR0 (hk₂.trans hF2)
      have e : (1 + cF) / t ^ 3 + (1 + cR) / t ^ 3 = (2 + cF + cR) / t ^ 3 := by ring
      calc ‖k₁ + k₂‖ ≤ ‖k₁‖ + ‖k₂‖ := norm_add_le _ _
        _ ≤ (2 + cF + cR) / t ^ 3 := by linarith
        _ ≤ C / t ^ 3 := div_le_div_of_nonneg_right hCF ht3.le
    · rw [add_apply]; exact hkg g
  have hFcol : ∀ y, 0 ≤ y → ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint
        (z⁻¹ • commonProj hvec (F : 𝓗) + H.regRes z hz) g) y = inner ℂ j g) ∧
      ‖j‖ ≤ C / t ^ 3 ∧ ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ≤ C / t ^ 2 := by
    intro y hy
    obtain ⟨j, hjf, hjg, hjpt⟩ := H.fuel_point_kernel hz0 hz hy
    obtain ⟨k₁, k₂, hk₁, hk₂, hkg⟩ := H.fuel_kernel_col hz0 hz hy
    have hjk : j = k₁ + k₂ := rep_unique fun g => by rw [← hjg g, hkg g]
    refine ⟨j, hjf, hjg, ?_, fun x hx => ?_⟩
    · rw [hjk]
      have h1 := le_of_pow4 (norm_nonneg _) ht hcF0 (hk₁.trans hF1)
      have h2 := le_of_pow4 (norm_nonneg _) ht hcR0 (hk₂.trans hF2)
      calc ‖k₁ + k₂‖ ≤ ‖k₁‖ + ‖k₂‖ := norm_add_le _ _
        _ ≤ (2 + cF + cR) / t ^ 3 := by
            have e : (1 + cF) / t ^ 3 + (1 + cR) / t ^ 3 = (2 + cF + cR) / t ^ 3 := by ring
            linarith
        _ ≤ C / t ^ 3 := div_le_div_of_nonneg_right hCF ht3.le
    · obtain ⟨A, Bq, C₁, C₂, hA, hBq, hC₁, hC₂, hA8, hB4, hC14, hC24, hval⟩ := hjpt x hx
      exact hval.trans ((hfuelPt A Bq C₁ C₂ hA hBq hC₁ hC₂ hA8 hB4 hC14 hC24).trans
        (div_le_div_of_nonneg_right hCPF ht2.le))
  refine ⟨hz8, hz0, hTrow, hTcol, hFrow, hFcol, fun y hy => ?_⟩
  -- the bracket
  set Γ := freeResolvent ha hz8 hz0 with hΓdef
  set Φ := z⁻¹ • commonProj hvec (F : 𝓗) + H.regRes z hz with hΦdef
  set M := mulOp (μ := ouMeasure a) E hE hKE0 hKE with hMdef
  obtain ⟨jΓ, hjΓf, hjΓg, -, hjΓpt⟩ := hTcol y hy
  obtain ⟨jΦ, hjΦf, hjΦg, hjΦn, -⟩ := hFcol y hy
  have hΓadj : ∀ g, ContinuousLinearMap.adjoint Γ g ∈ ouDomain ha := by
    intro g; rw [hΓdef, adjoint_freeResolvent]; exact freeResolvent_mem_ouDomain ha _ _ g
  have hΓm : ∀ g, Γ g ∈ ouDomain ha := freeResolvent_mem_ouDomain ha hz8 hz0
  have hΦadj : ∀ g, ContinuousLinearMap.adjoint Φ g ∈ ouDomain ha := H.fullInv_adjoint_mem hz
  have hadj : ∀ g, ContinuousLinearMap.adjoint (Γ - Γ.comp (M.comp Φ)) g =
      ContinuousLinearMap.adjoint Γ g -
        ContinuousLinearMap.adjoint Φ (M (ContinuousLinearMap.adjoint Γ g)) := by
    intro g
    refine ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right Γ,
      ← ContinuousLinearMap.adjoint_inner_right Γ, hMdef, ← inner_mulOp]
  set J := jΓ - Γ (M jΦ) with hJdef
  have hJf : J ∈ formDomain ha := by
    rw [hJdef, sub_eq_add_neg, ← neg_one_smul ℂ (Γ (M jΦ))]
    exact add_mem_formDomain ha hjΓf
      (mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ (hΓm _)⟩)
  refine ⟨J, hJf, fun g => ?_, fun x hx => ?_⟩
  · have h1 := hΓadj g
    have h2 := hΦadj (M (ContinuousLinearMap.adjoint Γ g))
    rw [hadj, conjRep_sub_of_mem ha (mem_formDomain_of_ouDomain ha ⟨_, h1⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, h2⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).sub_mem h1 h2⟩) hy, hjΓg, hjΦg, hJdef,
      inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right Γ, hMdef, inner_mulOp]
  · obtain ⟨kΓ, hkΓ4, hkΓg⟩ := freeResolvent_kernel_row ha hz8 hz0 hx
    have hkΓn : ‖kΓ‖ ≤ (1 + cT) / t ^ 3 := le_of_pow4 (norm_nonneg _) ht hcT0 (hkΓ4.trans hT)
    obtain ⟨k₁, k₂, hk₁, hk₂, hkg⟩ := H.fuel_kernel_col hz0 hz hy
    have hjk : jΦ = k₁ + k₂ := rep_unique fun g => by rw [← hjΦg g, hkg g]
    have hjΦn' : ‖jΦ‖ ≤ (2 + cF + cR) / t ^ 3 := by
      rw [hjk]
      have h1 := le_of_pow4 (norm_nonneg _) ht hcF0 (hk₁.trans hF1)
      have h2 := le_of_pow4 (norm_nonneg _) ht hcR0 (hk₂.trans hF2)
      have e : (1 + cF) / t ^ 3 + (1 + cR) / t ^ 3 = (2 + cF + cR) / t ^ 3 := by ring
      calc ‖k₁ + k₂‖ ≤ ‖k₁‖ + ‖k₂‖ := norm_add_le _ _
        _ ≤ (2 + cF + cR) / t ^ 3 := by linarith
    have hΓf : Γ (M jΦ) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, hΓm _⟩
    rw [hJdef, conjRep_sub_of_mem ha hjΓf hΓf (by rw [← hJdef]; exact hJf) hx, hkΓg]
    have hM := norm_mulOp_apply_le hE hKE0 hKE jΦ
    have hcF2 : 0 ≤ 2 + cF + cR := by positivity
    calc ‖conjRep ha jΓ x - inner ℂ kΓ (M jΦ)‖ ≤ ‖conjRep ha jΓ x‖ + ‖kΓ‖ * ‖M jΦ‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_inner_le_norm _ _))
      _ ≤ C / t ^ 2 + ((1 + cT) / t ^ 3) * (KE * ((2 + cF + cR) / t ^ 3)) := by
          gcongr
          · exact hjΓpt x hx
          · exact hM.trans (mul_le_mul_of_nonneg_left hjΦn' hKE0)
      _ = C / t ^ 2 + KE * ((1 + cT) * (2 + cF + cR)) / t ^ 6 := by
          field_simp
      _ ≤ C / t ^ 2 + KE * C / t ^ 6 := by
          gcongr

end AnnulusKernels


lemma quarter_pow_div {a : ℝ} (ha : 0 < a) (C : ℝ) (k : ℕ) :
    C / (a ^ (1 / 4 : ℝ)) ^ k = C * a ^ (-((k : ℝ) / 4)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, Real.rpow_neg ha.le, div_eq_mul_inv]
  congr 2; ring

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **Lemma `lowv4:kernels` for the constructed family**: for `ρ, B > 0` there is `C` such that
for all large `β`, uniformly in `ν ∈ [1/2, 1]`, at the matching zero (`P = P_*(a)`), on the
annulus `Re z ≥ -a/16`, `ρa ≤ |z| ≤ Ba`: the thermal inverse `Γ_z` and the fuel inverse
`Φ_z = P_f/z + R_f(z)` (a right inverse of `z - T`) have conjugated kernels with rows and columns
`≤ Ca^{-3/4}` (columns in the form domain) and point values `≤ Ca^{-1/2}`; and the scalar bracket
`𝒦_z = Γ_z(I - EΦ_z)` (`E = e^w`) has columns in the form domain with
`|K̂_z(x, y)| ≤ C(a^{-1/2} + P²a^{-3/2})`. -/
theorem lowv4_kernels_family (hF : ColdFamily K K') {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (hEm : Measurable (profE K K' β ν (mZero K K' β ν)))
        (KE : ℝ) (hEK : ∀ x, profE K K' β ν (mZero K K' β ν) x ≤ KE)
        (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν)))
        (H : CommonHyp ha hν.1 hν.2
          (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
            profE K K' β ν (mZero K K' β ν) x)
          (measurable_const.sub hEm) (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
          (fuel_V_bound (profE_nonneg K K' β ν _) hEK)
          (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
          ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν.1 hν.2 hcn)),
        ∀ (z : ℂ) (hz : -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re),
          ρ * (mZero K K' β ν).2.2.2.1 ≤ ‖z‖ → ‖z‖ ≤ B * (mZero K K' β ν).2.2.2.1 →
          ∃ (hz8 : -((mZero K K' β ν).2.2.2.1 / 8) ≤ z.re) (hz0 : z ≠ 0),
          (∃ hm : ∀ g, (z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) + H.regRes z hz) g ∈
              ouDomain ha,
            ∀ g, z • (z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) + H.regRes z hz) g -
              commonOp ha hν.1 hν.2 (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
                  profE K K' β ν (mZero K K' β ν) x) (measurable_const.sub hEm)
                (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
                (fuel_V_bound (profE_nonneg K K' β ν _) hEK) ⟨_, hm g⟩ = g) ∧
          (∀ g (u : ouDomain ha), z • (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
              commonOp ha hν.1 hν.2 (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
                  profE K K' β ν (mZero K K' β ν) x) (measurable_const.sub hEm)
                (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
                (fuel_V_bound (profE_nonneg K K' β ν _) hEK) u = g →
            (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) =
              (z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) + H.regRes z hz) g) ∧
          (∀ x, 0 ≤ x → ∃ k : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
            ‖k‖ ≤ C * (mZero K K' β ν).2.2.2.1 ^ (-(3 / 4 : ℝ)) ∧
            ∀ g, conjRep ha (freeResolvent ha hz8 hz0 g) x = inner ℂ k g) ∧
          (∀ y, 0 ≤ y → ∃ j : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1), j ∈ formDomain ha ∧
            (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz8 hz0) g) y =
              inner ℂ j g) ∧ ‖j‖ ≤ C * (mZero K K' β ν).2.2.2.1 ^ (-(3 / 4 : ℝ)) ∧
            ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ≤ C * (mZero K K' β ν).2.2.2.1 ^ (-(1 / 2 : ℝ))) ∧
          (∀ x, 0 ≤ x → ∃ k : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
            ‖k‖ ≤ C * (mZero K K' β ν).2.2.2.1 ^ (-(3 / 4 : ℝ)) ∧
            ∀ g, conjRep ha ((z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) +
              H.regRes z hz) g) x = inner ℂ k g) ∧
          (∀ y, 0 ≤ y → ∃ j : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1), j ∈ formDomain ha ∧
            (∀ g, conjRep ha (ContinuousLinearMap.adjoint
              (z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) + H.regRes z hz) g) y =
                inner ℂ j g) ∧
            ‖j‖ ≤ C * (mZero K K' β ν).2.2.2.1 ^ (-(3 / 4 : ℝ)) ∧
            ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ≤ C * (mZero K K' β ν).2.2.2.1 ^ (-(1 / 2 : ℝ))) ∧
          ∀ (KB : ℝ) (hKB0 : 0 ≤ KB) (hKB : ∀ x, |profE K K' β ν (mZero K K' β ν) x| ≤ KB),
            ∀ y, 0 ≤ y → ∃ J : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1), J ∈ formDomain ha ∧
              (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz8 hz0 -
                (freeResolvent ha hz8 hz0).comp ((mulOp (profE K K' β ν (mZero K K' β ν)) hEm
                  hKB0 hKB).comp (z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) +
                    H.regRes z hz))) g) y = inner ℂ J g) ∧
              ∀ x, 0 ≤ x → ‖conjRep ha J x‖ ≤ C * ((mZero K K' β ν).2.2.2.1 ^ (-(1 / 2 : ℝ)) +
                Pstar (mZero K K' β ν).2.2.2.1 ^ 2 * (mZero K K' β ν).2.2.2.1 ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨β₀, hfam⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨βH, hH⟩ := high_coefficients_family hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βR, hR⟩ := rel_facts hF
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = annC ρ B √(12 * resN) (1 + √(12 * resN)) := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; unfold annC; positivity
  refine ⟨73 * C₀, by positivity, max (max β₀ βH) (max βZ βR), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₀, hβH⟩, hβZ, hβR⟩ := hβ
  obtain ⟨ha, hEm, KE, hEK, hcn, H, -, hP, -⟩ := hfam β hβ₀ ν hν
  obtain ⟨hco, -, -⟩ := hH β hβH ν hν
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨F, -⟩ := hR β hβR ν hν _ hy hy0
  refine ⟨ha, hEm, KE, hEK, hcn, H, fun z hz hz1 hz2 => ?_⟩
  have hCi : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha)‖ ≤ 1 + √(12 * resN) := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    linarith
  -- the profile coefficient `E ≤ 73P²`
  have hE73 : ∀ x, |profE K K' β ν (mZero K K' β ν) x| ≤
      73 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 := by
    intro x
    rw [abs_of_nonneg (profE_nonneg K K' β ν _ x)]
    have h := hco (max x 0) (le_max_right x 0)
    have h1 := mul_pos (Real.exp_pos (asmW K K' β ν (mZero K K' β ν) (max x 0)))
      (F.fpos (max x 0) (le_max_right x 0))
    have h2 := F.hμ.1
    show Real.exp (asmW K K' β ν (mZero K K' β ν) (max x 0)) ≤ _
    linarith
  have h730 : 0 ≤ 73 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 := by positivity
  obtain ⟨hz8, hz0, hTrow, hTcol, hFrow, hFcol, hBr⟩ := annulus_kernels H hρ hB hP hCi hz hz1 hz2
    (profE K K' β ν (mZero K K' β ν)) hEm h730 hE73
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  have e3 : annC ρ B √(12 * resN) (1 + √(12 * resN)) / (a ^ (1 / 4 : ℝ)) ^ 3 =
      C₀ * a ^ (-(3 / 4 : ℝ)) := by
    rw [quarter_pow_div ha, ← hC₀]; norm_num
  have e2 : annC ρ B √(12 * resN) (1 + √(12 * resN)) / (a ^ (1 / 4 : ℝ)) ^ 2 =
      C₀ * a ^ (-(1 / 2 : ℝ)) := by
    rw [quarter_pow_div ha, ← hC₀]; norm_num
  have e6 : annC ρ B √(12 * resN) (1 + √(12 * resN)) / (a ^ (1 / 4 : ℝ)) ^ 6 =
      C₀ * a ^ (-(3 / 2 : ℝ)) := by
    rw [quarter_pow_div ha, ← hC₀]; norm_num
  have hr3 : 0 ≤ a ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
  have hr2 : 0 ≤ a ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ha.le _
  have hr6 : 0 ≤ a ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ha.le _
  have hmono3 : C₀ * a ^ (-(3 / 4 : ℝ)) ≤ 73 * C₀ * a ^ (-(3 / 4 : ℝ)) := by nlinarith
  have hmono2 : C₀ * a ^ (-(1 / 2 : ℝ)) ≤ 73 * C₀ * a ^ (-(1 / 2 : ℝ)) := by nlinarith
  have huniq : ∀ g (u : ouDomain ha), z • (u : Lp ℂ 2 (ouMeasure a)) -
      commonOp ha hν.1 hν.2 (fun x => mMu K ν a (mZero K K' β ν).2.2.1 -
          profE K K' β ν (mZero K K' β ν) x) (measurable_const.sub hEm)
        (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
        (fuel_V_bound (profE_nonneg K K' β ν _) hEK) u = g →
      (u : Lp ℂ 2 (ouMeasure a)) =
        (z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) + H.regRes z hz) g := by
    intro g u hu
    obtain ⟨-, -, h3⟩ := H.pole_decomposition z hz0 hz g
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    exact h3 u hu
  refine ⟨hz8, hz0, H.fullInv_spec hz0 hz, huniq, fun x hx => ?_, fun y hy => ?_, fun x hx => ?_,
    fun y hy => ?_, fun KB hKB0 hKB y hy => ?_⟩
  · obtain ⟨k, hk, hkg⟩ := hTrow x hx
    exact ⟨k, (hk.trans (le_of_eq e3)).trans hmono3, hkg⟩
  · obtain ⟨j, hjf, hjg, hjn, hjpt⟩ := hTcol y hy
    exact ⟨j, hjf, hjg, (hjn.trans (le_of_eq e3)).trans hmono3,
      fun x hx => ((hjpt x hx).trans (le_of_eq e2)).trans hmono2⟩
  · obtain ⟨k, hk, hkg⟩ := hFrow x hx
    exact ⟨k, (hk.trans (le_of_eq e3)).trans hmono3, hkg⟩
  · obtain ⟨j, hjf, hjg, hjn, hjpt⟩ := hFcol y hy
    exact ⟨j, hjf, hjg, (hjn.trans (le_of_eq e3)).trans hmono3,
      fun x hx => ((hjpt x hx).trans (le_of_eq e2)).trans hmono2⟩
  · rw [mulOp_congr_bound (profE K K' β ν (mZero K K' β ν)) hEm hKB0 hKB h730 hE73]
    obtain ⟨J, hJf, hJg, hJb⟩ := hBr y hy
    refine ⟨J, hJf, hJg, fun x hx => (hJb x hx).trans ?_⟩
    rw [e2, mul_div_assoc, e6]
    have hP2 : 0 ≤ Pstar a ^ 2 := sq_nonneg _
    have : 0 ≤ Pstar a ^ 2 * a ^ (-(3 / 2 : ℝ)) := mul_nonneg hP2 hr6
    nlinarith

end ThermoBlowup
