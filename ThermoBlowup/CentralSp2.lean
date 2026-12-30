/-
Copyright (c) 2026. All rights reserved.

# Track C, part 2: Abstract local and physical-derivative bounds on the pocket annulus

Builds the pointwise local and form-domain estimates needed for Lemma `centralspacev4:local`:
* `kernel_pairing_L2_any`: weighted `L²` Cauchy–Schwarz pairing against any `u : 𝓗` (used for
  `u = P.SE.op Y₁` on the hot strip `[x(Z), 3/2]`).
* `cold_sup_of_cut_source`: for a cut-source fuel solution `Y₁ = Φ_z (s₁ h)` vanishing on
  `[0, x₁)` with `x_c < x₁`, the cold Kummer ratio + Gronwall continuation gives
  `‖ouRep ha Y₁ y‖ ≤ (2 + 16 √a) ‖ouRep ha Y₁ x_c‖` on `[0, x_c]`.
* `frameBreg_split_local_bound`: maximum modulus on `|w| = a/32` combined with the Kummer frame
  identity (`frameB_kummer_identity`) and four-region splitting `[0, x_c]`, `[x_c, x_2]`,
  `[x_2, 3/2]`, `(3/2, ∞)` bounds `‖ouRep ha (frameBreg z (Y₁ + Y₂)) x‖`.
* `formNormSq_freeResolvent_le_two_div_a` and `ouRep_freeResolvent_local_le`: thermal form and
  local bounds without pole loss in the derivative seminorm.
* `scalar_local_and_form_bounds`: unlocalized local and physical-derivative bounds for `Φ_z`,
  `Γ_z`, and `𝒦_z` on the pocket annulus using `F = (βνC₀)h₀ + G` and `formNormSq_add_smul_h0`.
* `elimSol_local_and_form_bounds`: coupled resolvent reconstruction (`elimSol`) local and
  physical-derivative bounds from the scalar, row, column, energy, and Schur-inverse bounds.
-/
import ThermoBlowup.CentralSp1
import ThermoBlowup.BurnLowLocalR
import ThermoBlowup.BurnLowREnergy2
import ThermoBlowup.CPPocketColumnHS

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.CentralSp

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### Section 1: General `L²` kernel pairing and Sobolev helper -/

/-- Weighted `L²` Cauchy–Schwarz pairing against any `u : 𝓗` (no `formDomain` required). -/
lemma kernel_pairing_L2_any (ha : 0 < a) {K : ℝ → ℂ} {S : Set ℝ} (hSm : MeasurableSet S)
    (hS0 : S ⊆ Ioi 0) (hKm : AEStronglyMeasurable K (volume.restrict S))
    (hK : IntegrableOn (fun y => ‖K y‖ ^ 2 / ouW a y) S) (u : 𝓗) :
    IntegrableOn (fun y => K y * (u : ℝ → ℂ) y) S ∧
    ‖∫ y in S, K y * (u : ℝ → ℂ) y‖ ≤
      Real.sqrt (∫ y in S, ‖K y‖ ^ 2 / ouW a y) * ‖u‖ := by
  have hinv_cont : Continuous (fun t : ℝ => ((ouW a t : ℂ))⁻¹) :=
    (Complex.continuous_ofReal.comp (continuous_ouW a)).inv₀ fun t =>
      Complex.ofReal_ne_zero.mpr (ouW_pos a t).ne'
  have hmemK : MemLp (fun y => S.indicator (fun t => conj (K t) / (ouW a t : ℂ)) y) 2 (ouMeasure a) := by
    have hm : AEStronglyMeasurable (fun y => S.indicator (fun t => conj (K t) / (ouW a t : ℂ)) y)
        (ouMeasure a) := by
      have h1 : AEStronglyMeasurable (fun t => conj (K t) / (ouW a t : ℂ)) (volume.restrict S) :=
        ((Complex.continuous_conj.comp_aestronglyMeasurable hKm).mul hinv_cont.aestronglyMeasurable).congr
          (Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)
      have h2 : AEStronglyMeasurable (S.indicator (fun t => conj (K t) / (ouW a t : ℂ)))
          (volume.restrict (Ioi 0)) :=
        (aestronglyMeasurable_indicator_iff hSm).mpr (by
          rw [Measure.restrict_restrict hSm, Set.inter_eq_left.mpr hS0]; exact h1)
      exact h2.mono_ac (ouMeasure_ac' a)
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    refine integrable_ouMeasure_of_ouW_mul (fun _ => sq_nonneg _) ?_
    have hi : IntegrableOn (fun y => S.indicator (fun t => ‖K t‖ ^ 2 / ouW a t) y) (Ioi 0) :=
      (integrableOn_indicator_iff hSm.nullMeasurableSet).mpr (hK.mono_set Set.inter_subset_left)
    refine IntegrableOn.congr_fun hi (fun y _ => ?_) measurableSet_Ioi
    by_cases hy : y ∈ S
    · simp only [Set.indicator_of_mem hy, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (ouW_pos a y), div_pow]
      field_simp [(ouW_pos a y).ne']
    · simp [Set.indicator_of_notMem hy]
  set g : 𝓗 := hmemK.toLp (fun y => S.indicator (fun t => conj (K t) / (ouW a t : ℂ)) y)
  have hi0 : IntegrableOn (fun y => (ouW a y : ℂ) * inner ℂ ((g : ℝ → ℂ) y) ((u : ℝ → ℂ) y)) (Ioi 0) :=
    integrableOn_ouW_mul_complex ha (L2.integrable_inner g u)
  have hgu_ae : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      (ouW a y : ℂ) * inner ℂ ((g : ℝ → ℂ) y) ((u : ℝ → ℂ) y) =
        S.indicator (fun t => K t * (u : ℝ → ℂ) t) y := by
    filter_upwards [(ouMeasure_ac a).ae_le hmemK.coeFn_toLp] with y hy
    rw [hy]
    by_cases hyS : y ∈ S
    · simp only [Set.indicator_of_mem hyS, RCLike.inner_apply, map_div₀, Complex.conj_conj,
        Complex.conj_ofReal]
      have hw : (ouW a y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a y).ne'
      field_simp
    · simp [Set.indicator_of_notMem hyS]
  have hiS : IntegrableOn (fun y => K y * (u : ℝ → ℂ) y) S := by
    have hi_inter := (integrableOn_indicator_iff hSm.nullMeasurableSet).mp (hi0.congr hgu_ae)
    rwa [Set.inter_eq_left.mpr hS0] at hi_inter
  refine ⟨hiS, ?_⟩
  have heq_inner : ∫ y in S, K y * (u : ℝ → ℂ) y = inner ℂ g u := by
    rw [L2.inner_def, integral_ouMeasure]
    have hsm : ∫ y in Ioi 0, ouW a y • inner ℂ ((g : ℝ → ℂ) y) ((u : ℝ → ℂ) y) =
        ∫ y in Ioi 0, S.indicator (fun t => K t * (u : ℝ → ℂ) t) y := by
      refine integral_congr_ae ?_
      filter_upwards [hgu_ae] with y hy
      rw [Complex.real_smul, hy]
    rw [hsm, setIntegral_indicator hSm, Set.inter_eq_right.mpr hS0]
  have hg_norm_sq : ‖g‖ ^ 2 = ∫ y in S, ‖K y‖ ^ 2 / ouW a y := by
    have hgg : (inner ℂ g g).re = ‖g‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hre_int : (inner ℂ g g).re =
        ∫ y, (inner ℂ ((g : ℝ → ℂ) y) ((g : ℝ → ℂ) y)).re ∂(ouMeasure a) := by
      rw [L2.inner_def]
      exact (Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)).symm
    rw [← hgg, hre_int, integral_ouMeasure]
    have hcongr : ∫ y in Ioi 0, ouW a y • (inner ℂ ((g : ℝ → ℂ) y) ((g : ℝ → ℂ) y)).re =
        ∫ y in Ioi 0, S.indicator (fun t => ‖K t‖ ^ 2 / ouW a t) y := by
      refine integral_congr_ae ?_
      filter_upwards [(ouMeasure_ac a).ae_le hmemK.coeFn_toLp] with y hy
      rw [hy]
      by_cases hyS : y ∈ S
      · simp only [Set.indicator_of_mem hyS, smul_eq_mul, RCLike.inner_apply, map_div₀,
          Complex.conj_conj, Complex.conj_ofReal]
        have h1 : (conj (K y) / (ouW a y : ℂ) * (K y / (ouW a y : ℂ))).re =
            ‖K y‖ ^ 2 / (ouW a y) ^ 2 := by
          have hmul : conj (K y) / (ouW a y : ℂ) * (K y / (ouW a y : ℂ)) =
              ((‖K y‖ ^ 2 / ouW a y ^ 2 : ℝ) : ℂ) := by
            have hkc : K y * conj (K y) = ((‖K y‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast
            calc conj (K y) / (ouW a y : ℂ) * (K y / (ouW a y : ℂ))
                = (K y * conj (K y)) / (ouW a y : ℂ) ^ 2 := by ring
              _ = ((‖K y‖ ^ 2 : ℝ) : ℂ) / (ouW a y : ℂ) ^ 2 := by rw [hkc]
              _ = _ := by push_cast; ring
          rw [hmul, Complex.ofReal_re]
        rw [h1]
        field_simp [(ouW_pos a y).ne']
      · simp [Set.indicator_of_notMem hyS]
    rw [hcongr, setIntegral_indicator hSm, Set.inter_eq_right.mpr hS0]
  rw [heq_inner]
  calc ‖inner ℂ g u‖ ≤ ‖g‖ * ‖u‖ := norm_inner_le_norm (𝕜 := ℂ) g u
    _ = Real.sqrt (∫ y in S, ‖K y‖ ^ 2 / ouW a y) * ‖u‖ := by
        rw [← hg_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Convenient linear-in-`(N, √D)` bound from `norm_ouRep_pow_four_le`:
if `‖u‖ ≤ N` and `formNormSq ha u ≤ D`, then
`‖ouRep ha u x‖ ≤ Real.exp (a * x ^ 2 / 4) * (2 * N * (a + 1) + 2 * Real.sqrt D)`. -/
lemma norm_ouRep_le_of_norm_form (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) {x N D : ℝ}
    (hx : 0 ≤ x) (hN : ‖u‖ ≤ N) (hD : formNormSq ha u ≤ D) :
    ‖ouRep ha u x‖ ≤ Real.exp (a * x ^ 2 / 4) * (2 * N * (a + 1) + 2 * Real.sqrt D) := by
  have hN0 : 0 ≤ N := (norm_nonneg u).trans hN
  have hD0 : 0 ≤ D := (formNormSq_nonneg' ha u).trans hD
  have h4 := norm_ouRep_pow_four_le ha hu hx
  have h4' : ‖ouRep ha u x‖ ^ 4 ≤
      (Real.exp (a * x ^ 2 / 4) * (2 * N * (a + 1) + 2 * Real.sqrt D)) ^ 4 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have heq : (4 : ℕ) * (a * x ^ 2 / 4) = a * x ^ 2 := by push_cast; ring
    rw [heq]
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have hu2 : ‖u‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hN 2
    have hbr : formNormSq ha u + a / 2 * ‖u‖ ^ 2 ≤ D + a / 2 * N ^ 2 := by nlinarith
    have hmul : 4 * ‖u‖ ^ 2 * (formNormSq ha u + a / 2 * ‖u‖ ^ 2) ≤
        4 * N ^ 2 * (D + a / 2 * N ^ 2) :=
      mul_le_mul (by linarith) hbr (by have := formNormSq_nonneg' ha u; positivity) (by positivity)
    refine hmul.trans ?_
    set sD := Real.sqrt D
    have hsD2 : sD ^ 2 = D := Real.sq_sqrt hD0
    have hsD0 : 0 ≤ sD := Real.sqrt_nonneg D
    rw [← hsD2]
    have hB : 2 * a * N ^ 4 ≤ (2 * N * (a + 1)) ^ 4 := by
      have ha8 : a ≤ 8 * (a + 1) ^ 4 := by
        have : (1 : ℝ) ≤ (a + 1) ^ 3 := one_le_pow₀ (by linarith)
        nlinarith
      have : (2 * N * (a + 1)) ^ 4 = 16 * (a + 1) ^ 4 * N ^ 4 := by ring
      nlinarith [pow_nonneg hN0 4]
    have hC : (2 * N * (a + 1)) ^ 4 + 4 * N ^ 2 * sD ^ 2 ≤
        (2 * N * (a + 1) + 2 * sD) ^ 4 := by
      have hlin : (2 * N * (a + 1) + 2 * sD) ^ 4 =
          (2 * N * (a + 1)) ^ 4 + 64 * N ^ 3 * (a + 1) ^ 3 * sD +
            96 * N ^ 2 * (a + 1) ^ 2 * sD ^ 2 + 64 * N * (a + 1) * sD ^ 3 + 16 * sD ^ 4 := by
        ring
      have ha2 : 1 ≤ (a + 1) ^ 2 := one_le_pow₀ (by linarith)
      have h3 : 4 * N ^ 2 * sD ^ 2 ≤ 96 * N ^ 2 * (a + 1) ^ 2 * sD ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg N) (sq_nonneg sD)]
      have h4'' : 0 ≤ 64 * N ^ 3 * (a + 1) ^ 3 * sD := by positivity
      have h5 : 0 ≤ 64 * N * (a + 1) * sD ^ 3 := by positivity
      have h6 : 0 ≤ 16 * sD ^ 4 := by positivity
      linarith
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4'

/-- `1 / hermC a 0 ≤ Real.sqrt a` for `a ≥ 1`. -/
lemma inv_hermC0_le_sqrt (ha1 : 1 ≤ a) : (hermC a 0)⁻¹ ≤ Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  have hC0 : 0 < hermC a 0 := hermC_pos ha0 0
  have h1 := one_le_a_hermC0_sq ha1
  rw [inv_le_iff_one_le_mul₀ hC0]
  have h2 : (1 : ℝ) ^ 2 ≤ (Real.sqrt a * hermC a 0) ^ 2 := by
    rw [one_pow, mul_pow, Real.sq_sqrt ha0.le]; exact h1
  exact (pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero).mp h2

/-- `ouRep ha (frameD ha ν μ u) x` is bounded by `‖frameD ha ν μ u‖ * √a` (constant mode `h₀`). -/
lemma norm_ouRep_frameD_le (ha : 0 < a) (ha1 : 1 ≤ a) (ν μ : ℝ) (u : 𝓗) {x : ℝ} (hx : 0 ≤ x) :
    frameD ha ν μ u ∈ formDomain ha ∧
    ‖ouRep ha (frameD ha ν μ u) x‖ ≤ Real.sqrt a * ‖frameD ha ν μ u‖ := by
  have hh0 : (hermiteBasis ha 0 : 𝓗) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩
  have hDmem : frameD ha ν μ u ∈ formDomain ha := by
    rw [frameD_apply]; exact smul_mem_formDomain ha _ hh0
  refine ⟨hDmem, ?_⟩
  rw [frameD_apply, ouRep_smul_of_mem ha _ hh0 (smul_mem_formDomain ha _ hh0) hx,
    ouRep_hermiteBasis ha 0 hx, hermFun_zero, norm_mul, norm_smul,
    (hermiteBasis ha).orthonormal.1 0, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (hermC_pos ha 0)), mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_hermC0_le_sqrt ha1) (norm_nonneg _)

/-- `formNormSq ha (c • u) = ‖c‖² * formNormSq ha u`. -/
lemma formNormSq_smul (ha : 0 < a) (c : ℂ) (u : 𝓗) :
    formNormSq ha (c • u) = ‖c‖ ^ 2 * formNormSq ha u := by
  unfold formNormSq
  rw [← tsum_mul_left]
  congr 1; funext n
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  ring

/-- `formNormSq ha (u + v) ≤ 2 * formNormSq ha u + 2 * formNormSq ha v`. -/
lemma formNormSq_add_le (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha) (hv : v ∈ formDomain ha) :
    formNormSq ha (u + v) ≤ 2 * formNormSq ha u + 2 * formNormSq ha v := by
  unfold formNormSq
  have huv := add_mem_formDomain ha hu hv
  have hle : ∀ n : ℕ,
      2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr (u + v) : ℕ → ℂ) n‖ ^ 2 ≤
        2 * (2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) +
        2 * (2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr v : ℕ → ℂ) n‖ ^ 2) := by
    intro n
    simp only [map_add, lp.coeFn_add, Pi.add_apply]
    have h1 := norm_add_le (((hermiteBasis ha).repr u : ℕ → ℂ) n) (((hermiteBasis ha).repr v : ℕ → ℂ) n)
    have h2 : ‖((hermiteBasis ha).repr u : ℕ → ℂ) n + ((hermiteBasis ha).repr v : ℕ → ℂ) n‖ ^ 2 ≤
        2 * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2 +
        2 * ‖((hermiteBasis ha).repr v : ℕ → ℂ) n‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ -
        ‖((hermiteBasis ha).repr v : ℕ → ℂ) n‖)]
    have hc : 0 ≤ 2 * a * (n : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hc]
  have hsum := huv.tsum_le_tsum hle ((hu.mul_left 2).add (hv.mul_left 2))
  rw [Summable.tsum_add (hu.mul_left 2) (hv.mul_left 2), tsum_mul_left, tsum_mul_left] at hsum
  exact hsum

/-- `formNormSq ha (u - v) ≤ 2 * formNormSq ha u + 2 * formNormSq ha v`. -/
lemma formNormSq_sub_le (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha) (hv : v ∈ formDomain ha) :
    formNormSq ha (u - v) ≤ 2 * formNormSq ha u + 2 * formNormSq ha v := by
  have hneg : -v = (-1 : ℂ) • v := (neg_one_smul ℂ v).symm
  rw [sub_eq_add_neg, hneg]
  have h1 := formNormSq_add_le ha hu (smul_mem_formDomain ha (-1 : ℂ) hv)
  rw [formNormSq_smul ha (-1 : ℂ) v] at h1
  simpa using h1

/-! ### Section 2: Cold continuation supremum for a cut-source fuel solution -/

set_option maxHeartbeats 800000 in
/-- **Cold supremum bound for a cut-source fuel solution**: if `u = Φ_z(G)` where `G = 0` a.e.
on `[0, X₁)` with `0 ≤ xc < X₁` and `xc ≤ 1`, `E ≤ ε` on `[0, xc]` with `ε ≤ e^{-42a}`,
and the pocket Kummer smallness holds at `xc`, then
`∀ y ∈ [0, xc], ‖ouRep ha u y‖ ≤ (2 + 16 √a) * ‖ouRep ha u xc‖`. -/
theorem cold_sup_of_cut_source (Pr : CoupledProfile) {ν : ℝ} (ha : 0 < a) (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hPEc : Continuous Pr.E)
    (u : ouDomain ha) {z : ℂ} {G : 𝓗}
    (hu : z • (u : 𝓗) - commonLin ha hν1 hν2 Pr.Vm u = G)
    {xc X₁ ε : ℝ} (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1) (hxX : xc < X₁)
    (hG0 : ∀ᵐ x ∂(ouMeasure a), x < X₁ → (G : ℝ → ℂ) x = 0)
    (hEε : ∀ x ∈ Icc 0 xc, Pr.E x ≤ ε)
    (hzL : ‖z - (Pr.μ : ℂ)‖ ≤ 1)
    (hb : ‖(z - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ ≤ 1 / 4)
    (hw : 16 * ‖(z - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ *
      kumW ((z - (Pr.μ : ℂ)) / (2 * (a : ℂ))) (a * xc ^ 2 / (2 * ν)) ≤ 1)
    (hB : 4 ≤ ‖(z - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ * kumG (a * xc ^ 2 / (2 * ν)))
    (hsX : 12 ≤ a * xc ^ 2 / (2 * ν))
    (hs3 : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ (a * xc ^ 2 / (2 * ν)) ^ 3)
    (hHlog : ‖freeH1 ν a (z - (Pr.μ : ℂ) - a) xc / freeH ν a (z - (Pr.μ : ℂ) - a) xc‖ ≤ 8 + 2 * a)
    (hε_exp : ε ≤ Real.exp (-(42 * a))) :
    ∀ y ∈ Icc 0 xc, ‖ouRep ha (u : 𝓗) y‖ ≤ (2 + 16 * Real.sqrt a) * ‖ouRep ha (u : 𝓗) xc‖ := by
  have hν : 0 < ν := by linarith
  have hε0 : 0 ≤ ε := (Pr.hE0 0).trans (hEε 0 ⟨le_rfl, hxc0⟩)
  set lam : ℂ := z - (Pr.μ : ℂ) with hlamd
  set b : ℂ := lam / (2 * (a : ℂ)) with hbd
  set sX : ℝ := a * xc ^ 2 / (2 * ν) with hsXd
  set B : ℝ := ‖b‖ * kumG sX with hBd
  have hHk : ∀ x, freeH ν a (lam - a) x = kumM b (a * x ^ 2 / (2 * ν)) := fun x =>
    freeH_eq_kumM hν ha.ne' lam x
  have hHX_lo : B / 2 ≤ ‖freeH ν a (lam - a) xc‖ := by
    rw [hHk]; exact kumM_lower hb (by positivity) hw hB
  have hHX_pos : 0 < ‖freeH ν a (lam - a) xc‖ := lt_of_lt_of_le (by linarith) hHX_lo
  have hHX_ne : freeH ν a (lam - a) xc ≠ 0 := norm_pos_iff.mp hHX_pos
  have hH_sup : ∀ x ∈ Icc 0 xc, ‖freeH ν a (lam - a) x‖ ≤ 1 + 2 * B := by
    intro x hx
    have hs0 : 0 ≤ a * x ^ 2 / (2 * ν) := by positivity
    have hss : a * x ^ 2 / (2 * ν) ≤ sX := by
      rw [hsXd]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx.1 hx.2 2) ha.le) (by positivity)
    have hw4 : 4 * ‖b‖ * kumW b (a * x ^ 2 / (2 * ν)) ≤ 1 := by
      have h1 := kumW_mono b hss
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg b)
      have h3 : 0 ≤ ‖b‖ * kumW b sX := mul_nonneg (norm_nonneg b) (kumW_nonneg b sX)
      linarith
    have hG := kumG_mono hs0 hss
    rw [hHk]
    calc ‖kumM b (a * x ^ 2 / (2 * ν))‖ ≤ 1 + 2 * ‖b‖ * kumG (a * x ^ 2 / (2 * ν)) :=
          kumM_upper hb hs0 hw4
      _ ≤ 1 + 2 * ‖b‖ * kumG sX := by linarith [mul_le_mul_of_nonneg_left hG (norm_nonneg b)]
      _ = 1 + 2 * B := by rw [hBd]; ring
  have hε1 : ε ≤ 1 := hε_exp.trans (Real.exp_le_one_iff.mpr (by linarith))
  set K : ℝ := 1 + 2 * (a + 1 + ε) with hKd
  have hK_le : K ≤ 7 * a := by rw [hKd]; linarith
  have hK_ge : 1 ≤ K := by rw [hKd]; linarith
  have hHrat : 1 + ‖freeH1 ν a (lam - a) xc / freeH ν a (lam - a) xc‖ ≤ 11 * a := by linarith
  have h11e : 11 * a ≤ Real.exp (5 * a) := by
    have h5 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 5 * a) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
      pow_one, Nat.cast_one, div_one, zero_add] at h5
    norm_num at h5; nlinarith
  have hA_val : ν⁻¹ * ε * xc * Real.exp (2 * K) *
      (1 + ‖freeH1 ν a (lam - a) xc / freeH ν a (lam - a) xc‖) *
      Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp (-(20 * a)) := by
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hν]; linarith
    have hsX_le : a * xc ^ 2 / (2 * ν) ≤ a := by
      have h1 : xc ^ 2 ≤ 1 := by nlinarith
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2e : (2 : ℝ) ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    calc ν⁻¹ * ε * xc * Real.exp (2 * K) *
          (1 + ‖freeH1 ν a (lam - a) xc / freeH ν a (lam - a) xc‖) *
          Real.exp (a * xc ^ 2 / (2 * ν))
        ≤ 2 * Real.exp (-(42 * a)) * 1 * Real.exp (14 * a) * (11 * a) * Real.exp a := by
          have he1 : Real.exp (2 * K) ≤ Real.exp (14 * a) := Real.exp_le_exp.mpr (by linarith)
          have he2 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := Real.exp_le_exp.mpr hsX_le
          have h0 : 0 ≤ ν⁻¹ * ε * xc := by positivity
          gcongr
      _ ≤ Real.exp a * Real.exp (-(42 * a)) * 1 * Real.exp (14 * a) * Real.exp (5 * a) *
            Real.exp a := by gcongr
      _ = Real.exp (a + -(42 * a) + 14 * a + 5 * a + a) := by
          rw [mul_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(20 * a)) := Real.exp_le_exp.mpr (by linarith)
  have hA_half : ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + 1 + ε))) *
      (1 + ‖freeH1 ν a (lam - a) xc / freeH ν a (lam - a) xc‖) *
      Real.exp (a * xc ^ 2 / (2 * ν)) ≤ 1 / 2 := by
    refine hA_val.trans ?_
    have h1 : Real.exp (-(20 * a)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  set g : ℝ → ℂ := (Ici X₁).indicator (G : ℝ → ℂ) with hgd
  have hGg : (G : ℝ → ℂ) =ᵐ[ouMeasure a] g := by
    filter_upwards [hG0] with x hx
    by_cases h1 : X₁ ≤ x
    · simp [hgd, Set.indicator_of_mem (mem_Ici.mpr h1)]
    · rw [hx (not_le.mp h1), hgd, Set.indicator_of_notMem (by simpa using not_le.mp h1)]
  have hg0 : ∀ x ∈ Ico 0 X₁, g x = 0 := fun x hx =>
    Set.indicator_of_notMem (by simp only [mem_Ici, not_le]; exact hx.2) _
  have hVc : Continuous Pr.Vm.f := continuous_const.sub hPEc
  have hrob := fuel_cold_robin_loc ha hν1 hν2 (E := Pr.E) (fun _ => rfl) hVc hPEc u hu hGg
    hxc0 hxc1 hxX hg0 (fun x _ => Pr.hE0 x) hEε hzL hHX_ne hA_half
  have hrob_le : ‖ouRepD ha u xc - ouRep ha (u : 𝓗) xc / freeH ν a (lam - a) xc *
      freeH1 ν a (lam - a) xc‖ ≤ Real.exp (-(10 * a)) * ‖ouRep ha (u : 𝓗) xc‖ := by
    have heq : ouRep ha (u : 𝓗) xc / freeH ν a (lam - a) xc * freeH1 ν a (lam - a) xc =
        freeH1 ν a (lam - a) xc / freeH ν a (lam - a) xc * ouRep ha (u : 𝓗) xc := by ring
    rw [heq]
    refine hrob.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h2e : (2 : ℝ) ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    calc 2 * (ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + 1 + ε))) *
            (1 + ‖freeH1 ν a (lam - a) xc / freeH ν a (lam - a) xc‖) *
            Real.exp (a * xc ^ 2 / (2 * ν))) *
            (1 + ‖freeH1 ν a (lam - a) xc / freeH ν a (lam - a) xc‖)
        ≤ 2 * Real.exp (-(20 * a)) * (11 * a) := by gcongr
      _ ≤ Real.exp a * Real.exp (-(20 * a)) * Real.exp (5 * a) := by gcongr
      _ = Real.exp (a + -(20 * a) + 5 * a) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(10 * a)) := Real.exp_le_exp.mpr (by linarith)
  have hdom := ouRep_domain ha u
  have hform := mem_formDomain_of_ouDomain ha u
  have hrep := ouRep_spec ha hform
  have hgc : ContinuousOn g (Ico 0 X₁) :=
    (continuousOn_const (c := (0 : ℂ))).congr fun t ht => hg0 t ht
  have hy1_deriv : ∀ x ∈ Ioc 0 xc,
      HasDerivAt (ouRepD ha u) ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha u x +
        (lam + Pr.E x) * ouRep ha (u : 𝓗) x)) x := by
    intro x hx
    have h := fuel_sol_classical_loc ha hν1 hν2 (E := Pr.E) (fun _ => rfl) hVc u hu hgc hGg
      hx.1 (lt_of_le_of_lt hx.2 hxX)
    rw [hg0 x ⟨hx.1.le, lt_of_le_of_lt hx.2 hxX⟩, sub_zero] at h
    refine h.congr_deriv ?_
    simp only [hlamd]
  have hdiff := cold_difference_bound hν1 hν2 ha.le hxc0 hxc1 hzL
    (fun x hx => hdom.2.2.1 x hx.1) hy1_deriv
    (hrep.1.mono Icc_subset_Ici_self) (hdom.1.mono Icc_subset_Ici_self)
    (fun x _ => Pr.hE0 x) hEε
    (fun x _ => freeH_hasDerivAt hν a _ x) (fun x _ => freeH_cold_form hν lam x)
    (continuous_freeH hν a _).continuousOn (continuous_freeH1 hν a _).continuousOn
    hH_sup hHX_ne
  intro y hy
  have hd := hdiff y hy
  have hS_div : 2 * ε * ‖ouRep ha (u : 𝓗) xc / freeH ν a (lam - a) xc‖ * (1 + 2 * B) / K ≤
      10 * ε * ‖ouRep ha (u : 𝓗) xc‖ := by
    have hB1 : (1 + 2 * B) / ‖freeH ν a (lam - a) xc‖ ≤ 5 := by
      rw [div_le_iff₀ hHX_pos]; linarith
    have heq : 2 * ε * ‖ouRep ha (u : 𝓗) xc / freeH ν a (lam - a) xc‖ * (1 + 2 * B) =
        2 * ε * ((1 + 2 * B) / ‖freeH ν a (lam - a) xc‖) * ‖ouRep ha (u : 𝓗) xc‖ := by
      rw [norm_div]; ring
    calc 2 * ε * ‖ouRep ha (u : 𝓗) xc / freeH ν a (lam - a) xc‖ * (1 + 2 * B) / K
        ≤ 2 * ε * ‖ouRep ha (u : 𝓗) xc / freeH ν a (lam - a) xc‖ * (1 + 2 * B) :=
          div_le_self (by positivity) hK_ge
      _ = 2 * ε * ((1 + 2 * B) / ‖freeH ν a (lam - a) xc‖) * ‖ouRep ha (u : 𝓗) xc‖ := heq
      _ ≤ 2 * ε * 5 * ‖ouRep ha (u : 𝓗) xc‖ := by gcongr
      _ = 10 * ε * ‖ouRep ha (u : 𝓗) xc‖ := by ring
  have hdiff_le : ‖ouRep ha (u : 𝓗) y - ouRep ha (u : 𝓗) xc / freeH ν a (lam - a) xc *
      freeH ν a (lam - a) y‖ ≤ ‖ouRep ha (u : 𝓗) xc‖ := by
    refine hd.trans ?_
    have he1 : Real.exp K ≤ Real.exp (7 * a) := Real.exp_le_exp.mpr hK_le
    have h10e : 10 * ε ≤ Real.exp (-(10 * a)) := by
      have h10 : (10 : ℝ) ≤ Real.exp (10 * a) := by linarith [Real.add_one_le_exp (10 * a)]
      calc 10 * ε ≤ Real.exp (10 * a) * Real.exp (-(42 * a)) :=
            mul_le_mul h10 hε_exp hε0 (Real.exp_pos _).le
        _ = Real.exp (10 * a + -(42 * a)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(10 * a)) := Real.exp_le_exp.mpr (by linarith)
    have hcoeff : (Real.exp (-(10 * a)) + Real.exp (-(10 * a))) * Real.exp (7 * a) ≤ 1 := by
      have h2 : (2 : ℝ) ≤ Real.exp (3 * a) := by linarith [Real.add_one_le_exp (3 * a)]
      calc (Real.exp (-(10 * a)) + Real.exp (-(10 * a))) * Real.exp (7 * a)
          = 2 * Real.exp (-(10 * a)) * Real.exp (7 * a) := by ring
        _ ≤ Real.exp (3 * a) * Real.exp (-(10 * a)) * Real.exp (7 * a) := by gcongr
        _ = Real.exp (3 * a + -(10 * a) + 7 * a) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = 1 := by ring_nf; exact Real.exp_zero
    calc (‖ouRepD ha u xc - ouRep ha (u : 𝓗) xc / freeH ν a (lam - a) xc *
              freeH1 ν a (lam - a) xc‖ +
            2 * ε * ‖ouRep ha (u : 𝓗) xc / freeH ν a (lam - a) xc‖ * (1 + 2 * B) / K) *
            Real.exp K
        ≤ (Real.exp (-(10 * a)) * ‖ouRep ha (u : 𝓗) xc‖ +
            10 * ε * ‖ouRep ha (u : 𝓗) xc‖) * Real.exp (7 * a) :=
          mul_le_mul (add_le_add hrob_le hS_div) he1 (Real.exp_pos _).le (by positivity)
      _ ≤ (Real.exp (-(10 * a)) * ‖ouRep ha (u : 𝓗) xc‖ +
            Real.exp (-(10 * a)) * ‖ouRep ha (u : 𝓗) xc‖) * Real.exp (7 * a) := by gcongr
      _ = ((Real.exp (-(10 * a)) + Real.exp (-(10 * a))) * Real.exp (7 * a)) *
            ‖ouRep ha (u : 𝓗) xc‖ := by ring
      _ ≤ 1 * ‖ouRep ha (u : 𝓗) xc‖ :=
          mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ = ‖ouRep ha (u : 𝓗) xc‖ := one_mul _
  have hrat := cold_ratio_bound ha hν hb hxc0 hw hB hsX hs3 hy.1 hy.2
  have hrat_le : ‖freeH ν a (lam - a) y‖ / ‖freeH ν a (lam - a) xc‖ ≤ 1 + 16 * Real.sqrt a := by
    rw [hHk, hHk]
    refine hrat.trans ?_
    have h1 : 2 / B ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2 : Real.exp (a * y ^ 2 / (2 * ν) - a * xc ^ 2 / (2 * ν)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hy2 : y ^ 2 ≤ xc ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy2 ha.le)
        (show (0 : ℝ) ≤ 2 * ν by positivity)
      linarith
    have h3 : Real.sqrt (a * xc ^ 2 / (2 * ν)) ≤ Real.sqrt a := by
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ (by positivity)]
      have hxc2 : xc ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hxc0 hxc1 2; simpa using this
      have ha_xc : a * xc ^ 2 ≤ a := by
        simpa using mul_le_mul_of_nonneg_left hxc2 ha.le
      have ha_2ν : a ≤ a * (2 * ν) := le_mul_of_one_le_right ha.le (by linarith)
      exact ha_xc.trans ha_2ν
    have h4 : 1 / Real.sqrt π ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr Real.pi_pos)]
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have h5 : 16 / Real.sqrt π * Real.sqrt (a * xc ^ 2 / (2 * ν)) *
        Real.exp (a * y ^ 2 / (2 * ν) - a * xc ^ 2 / (2 * ν)) ≤ 16 * Real.sqrt a := by
      calc 16 / Real.sqrt π * Real.sqrt (a * xc ^ 2 / (2 * ν)) *
              Real.exp (a * y ^ 2 / (2 * ν) - a * xc ^ 2 / (2 * ν))
          ≤ 16 * (1 / Real.sqrt π) * Real.sqrt a * 1 := by
            have : 16 / Real.sqrt π = 16 * (1 / Real.sqrt π) := by ring
            rw [this]; gcongr
        _ ≤ 16 * 1 * Real.sqrt a * 1 := by gcongr
        _ = 16 * Real.sqrt a := by ring
    linarith
  have hmain : ‖ouRep ha (u : 𝓗) xc / freeH ν a (lam - a) xc * freeH ν a (lam - a) y‖ ≤
      (1 + 16 * Real.sqrt a) * ‖ouRep ha (u : 𝓗) xc‖ := by
    rw [norm_mul, norm_div]
    have e : ‖ouRep ha (u : 𝓗) xc‖ / ‖freeH ν a (lam - a) xc‖ * ‖freeH ν a (lam - a) y‖ =
        (‖freeH ν a (lam - a) y‖ / ‖freeH ν a (lam - a) xc‖) * ‖ouRep ha (u : 𝓗) xc‖ := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hrat_le (norm_nonneg _)
  have htri := norm_add_le
    (ouRep ha (u : 𝓗) y - ouRep ha (u : 𝓗) xc / freeH ν a (lam - a) xc * freeH ν a (lam - a) y)
    (ouRep ha (u : 𝓗) xc / freeH ν a (lam - a) xc * freeH ν a (lam - a) y)
  rw [sub_add_cancel] at htri
  linarith

/-! ### Section 3: Local `frameBreg` bound via maximum modulus on `|w| = a / 32` -/

set_option maxHeartbeats 1600000 in
/-- **Local `frameBreg` bound for a split function `Y = Y₁ + Y₂`**:
using maximum modulus on `‖w‖ = a / 32`, `frameB_kummer_identity`, and the four-region split
`[0, xc]`, `[xc, x₂]`, `[x₂, 3/2]`, `(3/2, ∞)` for `Y₁` plus the global `L²` row for `Y₂`. -/
theorem frameBreg_split_local_bound (Pr : CoupledProfile) {ν C : ℝ} (ha : 0 < a) (ha800 : 800 ≤ a)
    (haB : 128 * (2 * (1 / 64 : ℝ) + 1) ≤ a)
    (haC : 2 * (528 + 4 * (2 * (1 / 64 : ℝ) + 1) ^ 2 + 40 * (2 * (1 / 64 : ℝ) + 1)) ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1) (hC0 : 0 ≤ C)
    (hW : ∀ w : ℂ, ‖w‖ = a / 32 → KummerFrame.wronskian a (w / (2 * (a : ℂ))) 1 ≠ 0)
    (hker : ∀ w : ℂ, ‖w‖ = a / 32 → ∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4), ∀ y : ℝ, 0 ≤ y →
      (y ≤ 1 / 2 → ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ≤ C * a ^ 4) ∧
      (1 / 2 ≤ y → y ≤ x → ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ≤ C) ∧
      (x ≤ y → ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ≤
        C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))))
    {z : ℂ} (hz : ‖z‖ ≤ a / 32)
    {x xc x₂ Ps : ℝ} (hPs : 0 < Ps) (hxc12 : 1 / 2 ≤ xc) (hxcx : xc ≤ x)
    (hxx2 : x ≤ x₂) (hx2 : x₂ ≤ 5 / 4) (hxlo : 3 / 4 ≤ x) (hxhi : x ≤ 1 + 1 / 100)
    (hexpx : Real.exp (a * x ^ 2 / 2) ≤ Real.exp 2 * Real.sqrt a * Ps)
    (hhotE : ∀ y ∈ Ioc x₂ (3 / 2), ν * Ps ^ 2 / 9 ≤ Pr.E y)
    {Y₁ Y₂ : 𝓗} (hY₁ : Y₁ ∈ formDomain ha) (hY₂ : Y₂ ∈ formDomain ha)
    {Mcold Mmid ME MY1 MY2 EY2 : ℝ}
    (hMcold : ∀ y ∈ Icc 0 xc, ‖ouRep ha Y₁ y‖ ≤ Mcold)
    (hMmid : ∀ y ∈ Icc xc x₂, ‖ouRep ha Y₁ y‖ ≤ Mmid)
    (hME : ‖(Pr.SE.op Y₁ : 𝓗)‖ ≤ ME)
    (hMY1 : ‖Y₁‖ ≤ MY1) (hMY2 : ‖Y₂‖ ≤ MY2) (hEY2 : formNormSq ha Y₂ ≤ EY2) :
    ‖ouRep ha (frameBreg ha ν Pr.μ z (Y₁ + Y₂)) x‖ ≤
      Mmid + Real.exp (a * x ^ 2 / 4) * (2 * MY2 * (a + 1) + 2 * Real.sqrt EY2) +
        64 * Real.sqrt a * (MY1 + MY2) +
        2 * C * a ^ 4 * Mcold + 12 * C * a * Mmid +
        (16 * C * a * Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps)) * ME +
        10 ^ 5 * C * a * MY1 +
        Real.sqrt ((2 * C ^ 2 + 10 ^ 10 * C ^ 2) * a ^ 8 * Real.exp (a * x ^ 2)) * MY2 := by
  have ha1 : 1 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith
  have hμa : Pr.μ ≤ a := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hxIcc : x ∈ Icc (3 / 4 : ℝ) (5 / 4) := ⟨hxlo, by linarith⟩
  have hY12 : Y₁ + Y₂ ∈ formDomain ha := add_mem_formDomain ha hY₁ hY₂
  have hMcold0 : 0 ≤ Mcold := (norm_nonneg _).trans (hMcold xc ⟨by linarith, le_rfl⟩)
  have hMmid0 : 0 ≤ Mmid := (norm_nonneg _).trans (hMmid x ⟨hxcx, hxx2⟩)
  have hME0 : 0 ≤ ME := (norm_nonneg _).trans hME
  have hMY10 : 0 ≤ MY1 := (norm_nonneg _).trans hMY1
  have hMY20 : 0 ≤ MY2 := (norm_nonneg _).trans hMY2
  have hEY20 : 0 ≤ EY2 := (formNormSq_nonneg' ha Y₂).trans hEY2
  refine norm_ouRep_frameBreg_le_sphere ha hν1 hν2 hμ0 hμa hY12 hx0 (fun w hw => ?_) hz
  have hw_eq : ‖w‖ = (1 / 32 : ℝ) * a := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; positivity)
  have hwre : -(a / 8) ≤ w.re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw.le)).1; linarith
  -- Split `frameBreg w (Y₁ + Y₂) = frameB w Y₁ + frameB w Y₂ - w⁻¹ • frameD (Y₁ + Y₂)`
  have hsplit : frameBreg ha ν Pr.μ w (Y₁ + Y₂) =
      frameB ha hwre hw0 ν Pr.μ Y₁ + frameB ha hwre hw0 ν Pr.μ Y₂ -
        w⁻¹ • frameD ha ν Pr.μ (Y₁ + Y₂) := by
    have hsp := frameB_split ha hwre hw0 (by linarith : ‖w‖ ≤ a / 2) ν Pr.μ
    have happ := congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T (Y₁ + Y₂)) hsp
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply] at happ
    rw [map_add (frameB ha hwre hw0 ν Pr.μ)] at happ
    exact eq_sub_of_add_eq happ.symm
  have hB1m := (frameB_form_bound ha hwre hw0 hν1 hν2 hμ0 hμa hY₁).1
  have hB2m := (frameB_form_bound ha hwre hw0 hν1 hν2 hμ0 hμa hY₂).1
  have hDm := (norm_ouRep_frameD_le ha ha1 ν Pr.μ (Y₁ + Y₂) hx0).1
  have hwDm := smul_mem_formDomain ha w⁻¹ hDm
  have hB12m := add_mem_formDomain ha hB1m hB2m
  have hrep_split : ouRep ha (frameBreg ha ν Pr.μ w (Y₁ + Y₂)) x =
      ouRep ha (frameB ha hwre hw0 ν Pr.μ Y₁) x +
        ouRep ha (frameB ha hwre hw0 ν Pr.μ Y₂) x -
        w⁻¹ * ouRep ha (frameD ha ν Pr.μ (Y₁ + Y₂)) x := by
    rw [hsplit, ouRep_sub_of_mem ha hB12m hwDm (sub_mem_formDomain ha hB12m hwDm) hx0,
      ouRep_add_of_mem ha hB1m hB2m hB12m hx0, ouRep_smul_of_mem ha w⁻¹ hDm hwDm hx0]
  -- 1. Residue piece `‖w⁻¹ * ouRep (frameD (Y₁ + Y₂)) x‖ ≤ 64 √a (MY1 + MY2)`
  have hRes : ‖w⁻¹ * ouRep ha (frameD ha ν Pr.μ (Y₁ + Y₂)) x‖ ≤
      64 * Real.sqrt a * (MY1 + MY2) := by
    rw [norm_mul, norm_inv, hw]
    have hD1 := (norm_ouRep_frameD_le ha ha1 ν Pr.μ (Y₁ + Y₂) hx0).2
    have hD2 := frameD_norm_le' ha hν2 hμ0 (Y₁ + Y₂)
    have hcoef : (1 - ν) * a * Real.sqrt 2 + Pr.μ ≤ 2 * a := by
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h1 : (1 - ν) * Real.sqrt 2 ≤ 1 := by nlinarith
      nlinarith
    have hY12n : ‖Y₁ + Y₂‖ ≤ MY1 + MY2 := (norm_add_le Y₁ Y₂).trans (add_le_add hMY1 hMY2)
    have hD_le : ‖frameD ha ν Pr.μ (Y₁ + Y₂)‖ ≤ 2 * a * (MY1 + MY2) :=
      hD2.trans (mul_le_mul hcoef hY12n (norm_nonneg _) (by positivity))
    have hD_le' : ‖ouRep ha (frameD ha ν Pr.μ (Y₁ + Y₂)) x‖ ≤
        Real.sqrt a * (2 * a * (MY1 + MY2)) :=
      hD1.trans (mul_le_mul_of_nonneg_left hD_le (Real.sqrt_nonneg a))
    calc (a / 32)⁻¹ * ‖ouRep ha (frameD ha ν Pr.μ (Y₁ + Y₂)) x‖
        ≤ (a / 32)⁻¹ * (Real.sqrt a * (2 * a * (MY1 + MY2))) :=
          mul_le_mul_of_nonneg_left hD_le' (by positivity)
      _ = 64 * Real.sqrt a * (MY1 + MY2) := by field_simp; ring
  -- 2. Kummer identity on `Y₁` and `Y₂`
  obtain ⟨hi1, hId1⟩ := frameB_kummer_identity ha ha800 haB haC hν1 hν2 hμ0 hμ1 hC0
    hw_eq hwre hw0 (hW w hw) hxIcc (hker w hw x hxIcc) hY₁
  obtain ⟨hi2, hId2⟩ := frameB_kummer_identity ha ha800 haB haC hν1 hν2 hμ0 hμ1 hC0
    hw_eq hwre hw0 (hW w hw) hxIcc (hker w hw x hxIcc) hY₂
  -- 3. `Y₂` piece: `|ν ouRep Y₂ x| + |∫_0^∞ 𝓕_w(x, y) ouRep Y₂ y|`
  have hY2_pt : ‖(ν : ℂ) * ouRep ha Y₂ x‖ ≤
      Real.exp (a * x ^ 2 / 4) * (2 * MY2 * (a + 1) + 2 * Real.sqrt EY2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
    have h1 := norm_ouRep_le_of_norm_form ha hY₂ hx0 hMY2 hEY2
    calc ν * ‖ouRep ha Y₂ x‖ ≤ 1 * ‖ouRep ha Y₂ x‖ := mul_le_mul_of_nonneg_right hν2 (norm_nonneg _)
      _ = ‖ouRep ha Y₂ x‖ := one_mul _
      _ ≤ _ := h1
  have hY2_int : ‖∫ y in Ioi 0, KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₂ y‖ ≤
      Real.sqrt ((2 * C ^ 2 + 10 ^ 10 * C ^ 2) * a ^ 8 * Real.exp (a * x ^ 2)) * MY2 := by
    obtain ⟨hKsq_i, hKsq_b⟩ := frameKernel_weighted_sq_integrable ha1 hC0 hxIcc (hker w hw x hxIcc)
    have hp := (kernel_pairing_L2 ha measurableSet_Ioi subset_rfl
      (aestronglyMeasurable_frameKernel a ν Pr.μ w x) hKsq_i hY₂).2
    exact hp.trans (mul_le_mul (Real.sqrt_le_sqrt hKsq_b) hMY2 (norm_nonneg _) (Real.sqrt_nonneg _))
  -- 4. `Y₁` diagonal term: `|ν ouRep Y₁ x| ≤ Mmid`
  have hY1_pt : ‖(ν : ℂ) * ouRep ha Y₁ x‖ ≤ Mmid := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
    calc ν * ‖ouRep ha Y₁ x‖ ≤ 1 * Mmid := mul_le_mul hν2 (hMmid x ⟨hxcx, hxx2⟩) (norm_nonneg _) zero_le_one
      _ = Mmid := one_mul _
  -- 5. `Y₁` integral split into four regions: `(0, xc]`, `(xc, x₂]`, `(x₂, 3/2]`, `(3/2, ∞)`
  have hI1 : ‖∫ y in Ioc 0 xc, KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y‖ ≤
      2 * C * a ^ 4 * Mcold := by
    have hpt : ∀ y ∈ Ioc 0 xc,
        ‖KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y‖ ≤ C * a ^ 4 * Mcold := by
      intro y hy
      rw [norm_mul]
      have hfk : ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ≤ C * a ^ 4 := by
        rcases le_or_gt y (1 / 2) with h1 | h1
        · exact (hker w hw x hxIcc y hy.1.le).1 h1
        · exact ((hker w hw x hxIcc y hy.1.le).2.1 h1.le (hy.2.trans hxcx)).trans
            (le_mul_of_one_le_right hC0 (one_le_pow₀ ha1))
      exact mul_le_mul hfk (hMcold y ⟨hy.1.le, hy.2⟩) (norm_nonneg _) (by positivity)
    have h1 := norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 xc))
      (f := fun y => KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y)
    have h2 := setIntegral_mono_on (hi1.mono_set Ioc_subset_Ioi_self).norm
      (integrableOn_const (C := C * a ^ 4 * Mcold) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith), sub_zero] at h2
    refine (h1.trans h2).trans ?_
    have hxc2 : xc ≤ 2 := by linarith
    calc xc * (C * a ^ 4 * Mcold) ≤ 2 * (C * a ^ 4 * Mcold) :=
          mul_le_mul_of_nonneg_right hxc2 (by positivity)
      _ = 2 * C * a ^ 4 * Mcold := by ring
  have hI2 : ‖∫ y in Ioc xc x₂, KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y‖ ≤
      12 * C * a * Mmid := by
    have hpt : ∀ y ∈ Ioc xc x₂,
        ‖KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y‖ ≤ 12 * C * a * Mmid := by
      intro y hy
      rw [norm_mul]
      have hfk : ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ≤ 12 * C * a := by
        rcases le_or_gt y x with h1 | h1
        · have := (hker w hw x hxIcc y (by linarith [hy.1])).2.1 (by linarith [hy.1]) h1
          nlinarith
        · have h3 := (hker w hw x hxIcc y (by linarith [hy.1])).2.2 h1.le
          have hexp1 : Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ≤ 1 := by
            apply Real.exp_le_one_iff.mpr
            have hyx2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx0 h1.le 2
            nlinarith
          have h1y3 : (1 + y) ^ 3 ≤ 12 := by
            have : 1 + y ≤ 9 / 4 := by linarith [hy.2]
            have := pow_le_pow_left₀ (by linarith [hy.1]) this 3
            norm_num at this; linarith
          calc ‖KummerFrame.frameKernel a ν Pr.μ w x y‖
              ≤ C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := h3
            _ ≤ C * a * 12 * 1 := by gcongr
            _ = 12 * C * a := by ring
      exact mul_le_mul hfk (hMmid y ⟨hy.1.le, hy.2⟩) (norm_nonneg _) (by positivity)
    have hsub : Ioc xc x₂ ⊆ Ioi 0 := fun y hy => show 0 < y by linarith [hy.1]
    have h1 := norm_integral_le_integral_norm (μ := volume.restrict (Ioc xc x₂))
      (f := fun y => KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y)
    have h2 := setIntegral_mono_on (hi1.mono_set hsub).norm
      (integrableOn_const (C := 12 * C * a * Mmid) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at h2
    refine (h1.trans h2).trans ?_
    have hlen : x₂ - xc ≤ 1 := by linarith
    calc (x₂ - xc) * (12 * C * a * Mmid) ≤ 1 * (12 * C * a * Mmid) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 12 * C * a * Mmid := one_mul _
  have hI3 : ‖∫ y in Ioc x₂ (3 / 2), KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y‖ ≤
      (16 * C * a * Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps)) * ME := by
    have hS0 : Ioc x₂ (3 / 2) ⊆ Ioi 0 := fun y hy => show 0 < y by linarith [hy.1]
    set K3 : ℝ → ℂ := fun y => KummerFrame.frameKernel a ν Pr.μ w x y / (Real.sqrt (Pr.E y) : ℂ)
    have hKm3 : AEStronglyMeasurable K3 (volume.restrict (Ioc x₂ (3 / 2))) := by
      have hmE : Measurable (fun y => ((Real.sqrt (Pr.E y) : ℝ) : ℂ)⁻¹) :=
        (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp Pr.hE)).inv
      have h1 : AEStronglyMeasurable (fun y => KummerFrame.frameKernel a ν Pr.μ w x y)
          (volume.restrict (Ioc x₂ (3 / 2))) :=
        (aestronglyMeasurable_frameKernel a ν Pr.μ w x).mono_set hS0
      have h2 : AEStronglyMeasurable (fun y => ((Real.sqrt (Pr.E y) : ℝ) : ℂ)⁻¹)
          (volume.restrict (Ioc x₂ (3 / 2))) :=
        hmE.aestronglyMeasurable
      exact (h1.mul h2).congr (Eventually.of_forall fun y =>
        (div_eq_mul_inv (KummerFrame.frameKernel a ν Pr.μ w x y) ((Real.sqrt (Pr.E y) : ℝ) : ℂ)).symm)
    have hK3_pt : ∀ y ∈ Ioc x₂ (3 / 2),
        ‖K3 y‖ ^ 2 / ouW a y ≤ (16 * C * a) ^ 2 * (18 * Real.exp 2 * Real.sqrt a / Ps) := by
      intro y hy
      have hEpos : 0 < Pr.E y := lt_of_lt_of_le (by positivity) (hhotE y hy)
      have hsqE : 0 < Real.sqrt (Pr.E y) := Real.sqrt_pos.mpr hEpos
      have hxy : x ≤ y := hxx2.trans hy.1.le
      have hfk := (hker w hw x hxIcc y (by linarith)).2.2 hxy
      have h1y3 : (1 + y) ^ 3 ≤ 16 := by
        have : 1 + y ≤ 5 / 2 := by linarith [hy.2]
        have := pow_le_pow_left₀ (by linarith) this 3
        norm_num at this; linarith
      have hfk' : ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ≤
          16 * C * a * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by
        calc ‖KummerFrame.frameKernel a ν Pr.μ w x y‖
            ≤ C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := hfk
          _ ≤ C * a * 16 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by gcongr
          _ = 16 * C * a * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by ring
      have hfk2 : ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ^ 2 / ouW a y ≤
          (16 * C * a) ^ 2 * Real.exp (a * x ^ 2 / 2) := by
        have h2 : ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ^ 2 ≤
            (16 * C * a) ^ 2 * Real.exp (-(a * (y ^ 2 - x ^ 2))) := by
          have := pow_le_pow_left₀ (norm_nonneg _) hfk' 2
          refine this.trans (le_of_eq ?_)
          rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
        rw [div_eq_mul_inv, ouW, ← Real.exp_neg, neg_neg]
        have hexp1 : Real.exp (-(a * (y ^ 2 - x ^ 2))) * Real.exp (a * y ^ 2 / 2) =
            Real.exp (a * x ^ 2 / 2) * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hexp2 : Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx0 hxy 2
          nlinarith
        calc ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ^ 2 * Real.exp (a * y ^ 2 / 2)
            ≤ (16 * C * a) ^ 2 * Real.exp (-(a * (y ^ 2 - x ^ 2))) * Real.exp (a * y ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (16 * C * a) ^ 2 * (Real.exp (a * x ^ 2 / 2) *
                Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) := by rw [mul_assoc, hexp1]
          _ ≤ (16 * C * a) ^ 2 * (Real.exp (a * x ^ 2 / 2) * 1) := by gcongr
          _ = (16 * C * a) ^ 2 * Real.exp (a * x ^ 2 / 2) := by ring
      have hK3_eq : ‖K3 y‖ ^ 2 / ouW a y =
          (‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ^ 2 / ouW a y) / Pr.E y := by
        simp only [K3, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqE,
          div_pow, Real.sq_sqrt hEpos.le]
        ring
      have hE_lo : Ps ^ 2 / 18 ≤ Pr.E y := by
        have := hhotE y hy; nlinarith
      rw [hK3_eq]
      calc (‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ^ 2 / ouW a y) / Pr.E y
          ≤ ((16 * C * a) ^ 2 * Real.exp (a * x ^ 2 / 2)) / (Ps ^ 2 / 18) :=
            div_le_div₀ (by positivity) hfk2 (by positivity) hE_lo
        _ ≤ ((16 * C * a) ^ 2 * (Real.exp 2 * Real.sqrt a * Ps)) / (Ps ^ 2 / 18) := by gcongr
        _ = (16 * C * a) ^ 2 * (18 * Real.exp 2 * Real.sqrt a / Ps) := by field_simp
    have hK3_int : IntegrableOn (fun y => ‖K3 y‖ ^ 2 / ouW a y) (Ioc x₂ (3 / 2)) := by
      have hinv : Continuous (fun y => (ouW a y)⁻¹) :=
        (continuous_ouW a).inv₀ fun y => (ouW_pos a y).ne'
      have hm : AEStronglyMeasurable (fun y => ‖K3 y‖ ^ 2 / ouW a y) (volume.restrict (Ioc x₂ (3 / 2))) :=
        ((hKm3.norm.pow 2).mul hinv.aestronglyMeasurable).congr
          (Eventually.of_forall fun y => (div_eq_mul_inv (‖K3 y‖ ^ 2) (ouW a y)).symm)
      refine (integrableOn_const (C := (16 * C * a) ^ 2 * (18 * Real.exp 2 * Real.sqrt a / Ps))
        (hs := measure_Ioc_lt_top.ne)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (ouW_pos a y).le)]
      exact hK3_pt y hy
    have hK3_bd : ∫ y in Ioc x₂ (3 / 2), ‖K3 y‖ ^ 2 / ouW a y ≤
        (16 * C * a) ^ 2 * (27 * Real.exp 2 * Real.sqrt a / Ps) := by
      have h1 := setIntegral_mono_on hK3_int
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hK3_pt
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at h1
      refine h1.trans ?_
      have hlen : 3 / 2 - x₂ ≤ 3 / 2 := by linarith
      calc (3 / 2 - x₂) * ((16 * C * a) ^ 2 * (18 * Real.exp 2 * Real.sqrt a / Ps))
          ≤ (3 / 2) * ((16 * C * a) ^ 2 * (18 * Real.exp 2 * Real.sqrt a / Ps)) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = (16 * C * a) ^ 2 * (27 * Real.exp 2 * Real.sqrt a / Ps) := by ring
    have hpair3 := (kernel_pairing_L2_any ha measurableSet_Ioc hS0 hKm3 hK3_int (Pr.SE.op Y₁)).2
    have hcongr3 : ∫ y in Ioc x₂ (3 / 2), KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y =
        ∫ y in Ioc x₂ (3 / 2), K3 y * ((Pr.SE.op Y₁ : 𝓗) : ℝ → ℂ) y := by
      refine MeasureTheory.integral_congr_ae ?_
      have h1ae := ae_restrict_of_ae_restrict_of_subset hS0 ((ouMeasure_ac a).ae_le (Pr.SE.op_ae Y₁))
      have h2ae := ae_restrict_of_ae_restrict_of_subset hS0 ((ouMeasure_ac a).ae_le (ouRep_spec ha hY₁).2.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, h1ae, h2ae] with y hy h1 h2
      have hEpos : 0 < Pr.E y := lt_of_lt_of_le (by positivity) (hhotE y hy)
      have hsqne : (Real.sqrt (Pr.E y) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hEpos).ne'
      simp only [K3, h1, h2]
      show KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y =
        KummerFrame.frameKernel a ν Pr.μ w x y / (Real.sqrt (Pr.E y) : ℂ) *
          ((Real.sqrt (Pr.E y) : ℂ) * ouRep ha Y₁ y)
      field_simp
    rw [hcongr3]
    refine hpair3.trans ?_
    have hsq3 : Real.sqrt (∫ y in Ioc x₂ (3 / 2), ‖K3 y‖ ^ 2 / ouW a y) ≤
        16 * C * a * Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps) := by
      calc Real.sqrt (∫ y in Ioc x₂ (3 / 2), ‖K3 y‖ ^ 2 / ouW a y)
          ≤ Real.sqrt ((16 * C * a) ^ 2 * (27 * Real.exp 2 * Real.sqrt a / Ps)) :=
            Real.sqrt_le_sqrt hK3_bd
        _ = Real.sqrt ((16 * C * a) ^ 2) * Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = 16 * C * a * Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps) := by
            rw [Real.sqrt_sq (by positivity)]
    exact mul_le_mul hsq3 hME (norm_nonneg _) (by positivity)
  have hI4 : ‖∫ y in Ioi (3 / 2), KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y‖ ≤
      10 ^ 5 * C * a * MY1 := by
    obtain ⟨hTi, hTb⟩ := frameKernel_tail_sq_bound ha1 hC0 hxlo hxhi (fun y hy =>
      (hker w hw x hxIcc y (by linarith)).2.2 hy)
    have hpair4 := (kernel_pairing_L2 ha measurableSet_Ioi (Ioi_subset_Ioi (by norm_num))
      ((aestronglyMeasurable_frameKernel a ν Pr.μ w x).mono_set (Ioi_subset_Ioi (by norm_num)))
      hTi hY₁).2
    refine hpair4.trans ?_
    have hsq4 : Real.sqrt (∫ y in Ioi (3 / 2),
        ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ^ 2 / ouW a y) ≤ 10 ^ 5 * C * a := by
      calc Real.sqrt (∫ y in Ioi (3 / 2), ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ^ 2 / ouW a y)
          ≤ Real.sqrt ((10 ^ 5 * C * a) ^ 2) :=
            Real.sqrt_le_sqrt (hTb.trans (le_of_eq (by ring)))
        _ = 10 ^ 5 * C * a := Real.sqrt_sq (by positivity)
    exact mul_le_mul hsq4 hMY1 (norm_nonneg _) (by positivity)
  -- Split `∫_0^∞ = ∫_{(0, xc]} + ∫_{(xc, x₂]} + ∫_{(x₂, 3/2]} + ∫_{(3/2, ∞)}`
  have hY1_int_split :
      ∫ y in Ioi 0, KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y =
        (∫ y in Ioc 0 xc, KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y) +
        (∫ y in Ioc xc x₂, KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y) +
        (∫ y in Ioc x₂ (3 / 2), KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y) +
        (∫ y in Ioi (3 / 2), KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y) := by
    have hU1 : Ioi (0 : ℝ) = Ioc 0 xc ∪ Ioi xc := (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hU2 : Ioi xc = Ioc xc x₂ ∪ Ioi x₂ := (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hU3 : Ioi x₂ = Ioc x₂ (3 / 2) ∪ Ioi (3 / 2) := (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hU1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi1.mono_set Ioc_subset_Ioi_self) (hi1.mono_set (Ioi_subset_Ioi (by linarith))),
      hU2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi1.mono_set (fun y hy => show 0 < y by linarith [hy.1])) (hi1.mono_set (Ioi_subset_Ioi (by linarith))),
      hU3, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi1.mono_set (fun y hy => show 0 < y by linarith [hy.1])) (hi1.mono_set (Ioi_subset_Ioi (by linarith)))]
    ring
  rw [hrep_split, hId1, hId2, hY1_int_split]
  set tY1 : ℂ := (ν : ℂ) * ouRep ha Y₁ x
  set tY2 : ℂ := (ν : ℂ) * ouRep ha Y₂ x
  set tI1 : ℂ := ∫ y in Ioc 0 xc, KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y
  set tI2 : ℂ := ∫ y in Ioc xc x₂, KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y
  set tI3 : ℂ := ∫ y in Ioc x₂ (3 / 2), KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y
  set tI4 : ℂ := ∫ y in Ioi (3 / 2), KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₁ y
  set tY2i : ℂ := ∫ y in Ioi 0, KummerFrame.frameKernel a ν Pr.μ w x y * ouRep ha Y₂ y
  set tRes : ℂ := w⁻¹ * ouRep ha (frameD ha ν Pr.μ (Y₁ + Y₂)) x
  have h1 := norm_sub_le ((tY1 + (tI1 + tI2 + tI3 + tI4)) + (tY2 + tY2i)) tRes
  have h2 := norm_add_le (tY1 + (tI1 + tI2 + tI3 + tI4)) (tY2 + tY2i)
  have h3 := norm_add_le tY1 (tI1 + tI2 + tI3 + tI4)
  have h4 := norm_add_le tY2 tY2i
  have h5 := norm_add_le (tI1 + tI2 + tI3) tI4
  have h6 := norm_add_le (tI1 + tI2) tI3
  have h7 := norm_add_le tI1 tI2
  have hsum : ‖(tY1 + (tI1 + tI2 + tI3 + tI4)) + (tY2 + tY2i) - tRes‖ ≤
      ‖tY1‖ + ‖tY2‖ + ‖tRes‖ + ‖tI1‖ + ‖tI2‖ + ‖tI3‖ + ‖tI4‖ + ‖tY2i‖ := by linarith
  exact hsum.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add hY1_pt hY2_pt) hRes) hI1) hI2) hI3) hI4) hY2_int)

/-! ### Section 4: Unlocalized thermal, fuel, and bracket local & derivative bounds -/

/-- **Thermal derivative seminorm without pole loss**: for `‖z‖ ≤ a / 2` and `z ≠ 0`,
`formNormSq ha (freeResolvent ha hz8 hz0 g) ≤ (2 / a) * ‖g‖ ^ 2`.
Because the `n = 0` mode has weight `2 * a * 0 = 0`, the pole `1 / z` drops out completely! -/
theorem formNormSq_freeResolvent_le_two_div_a (ha : 0 < a) {z : ℂ} (hz8 : -(a / 8) ≤ z.re)
    (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2) (g : 𝓗) :
    freeResolvent ha hz8 hz0 g ∈ formDomain ha ∧
    formNormSq ha (freeResolvent ha hz8 hz0 g) ≤ 2 / a * ‖g‖ ^ 2 := by
  have hmem : freeResolvent ha hz8 hz0 g ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha hz8 hz0 g⟩
  refine ⟨hmem, ?_⟩
  rw [norm_sq_eq_tsum_repr ha g, ← tsum_mul_left]
  unfold formNormSq
  refine hmem.tsum_le_tsum (fun n => ?_) ((summable_repr_sq ha g).mul_left _)
  rw [repr_freeResolvent, norm_mul, mul_pow]
  rcases n with _ | m
  · simp only [Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hr := resCoeff_le_small ha hzs hm1
    have hcoeff : 2 * a * ((m + 1 : ℕ) : ℝ) * ‖resCoeff a z (m + 1)‖ ^ 2 ≤ 2 / a := by
      have hm1' : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm1
      have h1 : ‖resCoeff a z (m + 1)‖ ^ 2 ≤ ((a * ((m + 1 : ℕ) : ℝ))⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hr 2
      calc 2 * a * ((m + 1 : ℕ) : ℝ) * ‖resCoeff a z (m + 1)‖ ^ 2
          ≤ 2 * a * ((m + 1 : ℕ) : ℝ) * ((a * ((m + 1 : ℕ) : ℝ))⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 / (a * ((m + 1 : ℕ) : ℝ)) := by field_simp
        _ ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) ha (by nlinarith)
    calc 2 * a * ((m + 1 : ℕ) : ℝ) * (‖resCoeff a z (m + 1)‖ ^ 2 *
            ‖((hermiteBasis ha).repr g : ℕ → ℂ) (m + 1)‖ ^ 2)
        = (2 * a * ((m + 1 : ℕ) : ℝ) * ‖resCoeff a z (m + 1)‖ ^ 2) *
            ‖((hermiteBasis ha).repr g : ℕ → ℂ) (m + 1)‖ ^ 2 := by ring
      _ ≤ 2 / a * ‖((hermiteBasis ha).repr g : ℕ → ℂ) (m + 1)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

/-- **Thermal local bound on `‖z‖ ≤ a / 2`**: splitting off the `n = 0` pole `z⁻¹ ⟨h₀, g⟩ h₀`,
the remainder `Γ_reg z g` has `‖Γ_reg z g‖ ≤ 1 / a * ‖g‖` and `formNormSq ≤ 2 / a * ‖g‖²`. -/
theorem ouRep_freeResolvent_local_le (ha : 0 < a) (ha1 : 1 ≤ a) {z : ℂ} (hz8 : -(a / 8) ≤ z.re)
    (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗) :
    ‖ouRep ha (freeResolvent ha hz8 hz0 g) x‖ ≤
      (Real.sqrt a / ‖z‖ + 8 * Real.exp (a * x ^ 2 / 4)) * ‖g‖ := by
  set c0 : ℂ := z⁻¹ * ((hermiteBasis ha).repr g : ℕ → ℂ) 0
  set u : 𝓗 := freeResolvent ha hz8 hz0 g - c0 • (hermiteBasis ha 0 : 𝓗)
  have hΓm : freeResolvent ha hz8 hz0 g ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha hz8 hz0 g⟩
  have hh0 : (hermiteBasis ha 0 : 𝓗) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩
  have hc0m : c0 • (hermiteBasis ha 0 : 𝓗) ∈ formDomain ha := smul_mem_formDomain ha c0 hh0
  have hum : u ∈ formDomain ha := sub_mem_formDomain ha hΓm hc0m
  have hform_u : formNormSq ha u ≤ 2 / a * ‖g‖ ^ 2 := by
    have heq : u = freeResolvent ha hz8 hz0 g + (-c0) • (hermiteBasis ha 0 : 𝓗) := by
      simp [u, sub_eq_add_neg]
    rw [heq, formNormSq_add_smul_h0 ha]
    exact (formNormSq_freeResolvent_le_two_div_a ha hz8 hz0 hzs g).2
  have hnorm_u : ‖u‖ ≤ (1 / a) * ‖g‖ := by
    have hsq : ‖u‖ ^ 2 ≤ ((1 / a) * ‖g‖) ^ 2 := by
      rw [norm_sq_eq_tsum_repr ha u, mul_pow, norm_sq_eq_tsum_repr ha g, ← tsum_mul_left]
      refine (summable_repr_sq ha u).tsum_le_tsum (fun n => ?_) ((summable_repr_sq ha g).mul_left _)
      rcases n with _ | m
      · have h0 : ((hermiteBasis ha).repr u : ℕ → ℂ) 0 = 0 := by
          simp only [u, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, repr_freeResolvent, HilbertBasis.repr_self,
            lp.single_apply, Pi.single_eq_same, mul_one, c0, resCoeff]
          simp
        rw [h0, norm_zero, zero_pow two_ne_zero]; positivity
      · have hm : ((hermiteBasis ha).repr u : ℕ → ℂ) (m + 1) =
            resCoeff a z (m + 1) * ((hermiteBasis ha).repr g : ℕ → ℂ) (m + 1) := by
          simp only [u, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, repr_freeResolvent, HilbertBasis.repr_self,
            lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero m), mul_zero, sub_zero]
        rw [hm, norm_mul, mul_pow]
        have hr := resCoeff_le_small ha hzs (Nat.succ_pos m)
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have h1 : ‖resCoeff a z (m + 1)‖ ^ 2 ≤ (1 / a) ^ 2 := by
          have : ‖resCoeff a z (m + 1)‖ ≤ 1 / a :=
            hr.trans (by rw [one_div]; exact inv_anti₀ ha (by nlinarith))
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  have hrep_u : ‖ouRep ha u x‖ ≤ 8 * Real.exp (a * x ^ 2 / 4) * ‖g‖ := by
    have h1 := norm_ouRep_le_of_norm_form ha hum hx hnorm_u hform_u
    refine h1.trans ?_
    have h2 : 2 * (1 / a * ‖g‖) * (a + 1) ≤ 4 * ‖g‖ := by
      have : (a + 1) / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
      calc 2 * (1 / a * ‖g‖) * (a + 1) = 2 * ((a + 1) / a) * ‖g‖ := by ring
        _ ≤ 2 * 2 * ‖g‖ := by gcongr
        _ = 4 * ‖g‖ := by ring
    have h3 : 2 * Real.sqrt (2 / a * ‖g‖ ^ 2) ≤ 4 * ‖g‖ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg g)]
      have : Real.sqrt (2 / a) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; rw [div_le_iff₀ ha]; linarith
      nlinarith [norm_nonneg g]
    have h4 : 2 * (1 / a * ‖g‖) * (a + 1) + 2 * Real.sqrt (2 / a * ‖g‖ ^ 2) ≤ 8 * ‖g‖ := by linarith
    calc Real.exp (a * x ^ 2 / 4) *
            (2 * (1 / a * ‖g‖) * (a + 1) + 2 * Real.sqrt (2 / a * ‖g‖ ^ 2))
        ≤ Real.exp (a * x ^ 2 / 4) * (8 * ‖g‖) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = 8 * Real.exp (a * x ^ 2 / 4) * ‖g‖ := by ring
  have hrep_p : ‖ouRep ha (c0 • (hermiteBasis ha 0 : 𝓗)) x‖ ≤ Real.sqrt a / ‖z‖ * ‖g‖ := by
    rw [ouRep_smul_of_mem ha c0 hh0 hc0m hx, ouRep_hermiteBasis ha 0 hx, hermFun_zero,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hermC_pos ha 0))]
    have hc0_le : ‖c0‖ ≤ ‖g‖ / ‖z‖ := by
      simp only [c0, norm_mul, norm_inv, HilbertBasis.repr_apply_apply]
      have hin := norm_inner_le_norm (𝕜 := ℂ) (hermiteBasis ha 0 : 𝓗) g
      rw [(hermiteBasis ha).orthonormal.1 0, one_mul] at hin
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hin (inv_nonneg.mpr (norm_nonneg z))
    calc ‖c0‖ * (hermC a 0)⁻¹ ≤ (‖g‖ / ‖z‖) * Real.sqrt a :=
          mul_le_mul hc0_le (inv_hermC0_le_sqrt ha1)
            (inv_nonneg.mpr (hermC_pos ha 0).le) (div_nonneg (norm_nonneg g) (norm_nonneg z))
      _ = Real.sqrt a / ‖z‖ * ‖g‖ := by ring
  have heq : freeResolvent ha hz8 hz0 g = u + c0 • (hermiteBasis ha 0 : 𝓗) := by simp [u]
  rw [heq, ouRep_add_of_mem ha hum hc0m (add_mem_formDomain ha hum hc0m) hx]
  have htri := norm_add_le (ouRep ha u x) (ouRep ha (c0 • (hermiteBasis ha 0 : 𝓗)) x)
  linarith

set_option maxHeartbeats 800000 in
/-- **Unlocalized local and form-domain bounds for `Φ_z` and `𝒦_z`** on the pocket annulus:
uses the exact pole split `Φ_z = z⁻¹ P_f + R_f`, `F = (β ν C₀) h₀ + G`, and
`𝒦_z = B_z^{reg} Φ_z + z⁻¹ D_0 Φ_z` (where `D_0` has range `ℂ h₀`, so `formNormSq = 0`). -/
theorem scalar_local_and_form_bounds (Pr : CoupledProfile) {ν : ℝ} (ha : 0 < a) (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ Pr.μ) (hμa : Pr.μ ≤ a)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {V : ℝ → ℝ} {hV : Measurable V} {KV : ℝ} {hK0 : 0 ≤ KV} {hK : ∀ x, |V x| ≤ KV}
    {Fd : ouDomain ha} {hvec : 𝓗}
    (H : CommonHyp ha hν1 hν2 V hV hK0 hK Pr.μ Fd hvec) (hVm : Pr.Vm.f = V)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hz0 : z ≠ 0) (hzre : -(a / 16) ≤ z.re) (hzs : ‖z‖ ≤ a / 16)
    {C₁ β η δP : ℝ} (hC₁ : ‖commonProj hvec (Fd : 𝓗)‖ ≤ C₁)
    (hβ0 : 0 < β) (hη0 : 0 ≤ η) (hη : η ≤ hermC a 0 / 2)
    (hn₀ : ‖(Fd : 𝓗) - ((β * ν * hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗)‖ ≤ β * ν * η)
    (hd₀ : formNormSq ha (Fd : 𝓗) ≤ (β * ν * η) ^ 2)
    (_hδP0 : 0 ≤ δP)
    (hDP : ∀ g, ‖frameD ha ν Pr.μ (commonProj hvec (Fd : 𝓗) g)‖ ≤ δP * ‖z‖ * ‖g‖)
    {x : ℝ} (hx : 0 ≤ x) (g : 𝓗) :
    let E_exp := Real.exp (a * x ^ 2 / 4)
    let C_F := 2 * C₁ * Real.sqrt a * (1 + E_exp * (2 * (a + 1) + 2) * η)
    let C_B := 2 * C₁ * Real.sqrt a * (1 + 4 * E_exp * (2 * (a + 1) + 2) * η)
    let C_R := E_exp * (24 * (1 + C₁) * (a + 1) / a + 24 * (1 + C₁) / Real.sqrt a)
    Φ z g ∈ formDomain ha ∧
    formNormSq ha (Φ z g) ≤
      (8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 + 260 * (1 + C₁) ^ 2 / a) * ‖g‖ ^ 2 ∧
    Γ z (g - Pr.ME.op (Φ z g)) ∈ formDomain ha ∧
    formNormSq ha (Γ z (g - Pr.ME.op (Φ z g))) ≤
      16 * (8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 + 260 * (1 + C₁) ^ 2 / a) * ‖g‖ ^ 2 ∧
    ‖ouRep ha (Φ z g) x‖ ≤ (C_F / ‖z‖ + C_R) * ‖g‖ ∧
    ‖ouRep ha (Γ z (g - Pr.ME.op (Φ z g))) x‖ ≤
      (4 * C_R + (C_B + Real.sqrt a * (36 * (1 + C₁) + δP)) / ‖z‖) * ‖g‖ := by
  intro E_exp C_F C_B C_R
  have hν0 : 0 < ν := by linarith
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hC₁
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz8 : -(a / 8) ≤ z.re := by linarith
  have hzs2 : ‖z‖ ≤ a / 2 := by linarith
  have hk0 : 0 < β * ν := by positivity
  have hC₀ := hermC_pos ha 0
  have hsplit := fuel_resolvent_eq H Pr.Vm hVm HΦ hzΦ hz0 hzre
  set Pf := commonProj hvec (Fd : 𝓗)
  set Rf := H.regRes z hzre
  have hΦeq : Φ z g = z⁻¹ • Pf g + Rf g := by rw [hsplit]; rfl
  -- Regular part `Rf g`
  have hRfm : Rf g ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, (H.regRes_spec z hzre g).1⟩
  have hRf_norm : ‖Rf g‖ ≤ 12 * (1 + C₁) / a * ‖g‖ := by
    have hid : ‖ContinuousLinearMap.id ℂ 𝓗 - Pf‖ ≤ 1 + C₁ :=
      (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hC₁)
    have h1 := H.norm_regRes_le z hzre
    have h2 : ‖Rf‖ ≤ 12 * (1 + C₁) / a := by
      refine h1.trans ?_
      calc 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - Pf‖ / (a + ‖z‖)
          ≤ 12 * (1 + C₁) / (a + ‖z‖) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 12 * (1 + C₁) / a := div_le_div_of_nonneg_left (by positivity) ha (by linarith)
    exact (Rf.le_opNorm g).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg g))
  have hRf_form : formNormSq ha (Rf g) ≤ 130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2 := by
    refine (H.regRes_energy z hzre g).trans ?_
    have hPg : ‖Pf g‖ ≤ C₁ * ‖g‖ :=
      (Pf.le_opNorm g).trans (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg g))
    have h1 : ‖g - Pf g‖ ≤ (1 + C₁) * ‖g‖ := by linarith [norm_sub_le g (Pf g)]
    have h2 : ‖g - Pf g‖ ^ 2 ≤ ((1 + C₁) * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc 130 * ‖g - Pf g‖ ^ 2 / (a + ‖z‖) ≤ 130 * ((1 + C₁) * ‖g‖) ^ 2 / a :=
          div_le_div₀ (by positivity) (by linarith) ha (by linarith)
      _ = 130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2 := by ring
  -- Residue part `Pf g = c • Fd`
  set c : ℂ := inner ℂ hvec g / inner ℂ hvec (Fd : 𝓗)
  have hPfg : Pf g = c • (Fd : 𝓗) := commonProj_apply hvec (Fd : 𝓗) g
  have hnF : β * ν * hermC a 0 / 2 ≤ ‖(Fd : 𝓗)‖ := norm_F_lower ha _ hk0.le hn₀ hη
  have hnF0 : 0 < ‖(Fd : 𝓗)‖ := lt_of_lt_of_le (by positivity) hnF
  have hc_le : ‖c‖ ≤ 2 * C₁ / (β * ν * hermC a 0) * ‖g‖ := by
    have h1 := commonProj_coeff_le H g
    have h2 : ‖Pf‖ / ‖(Fd : 𝓗)‖ ≤ 2 * C₁ / (β * ν * hermC a 0) := by
      calc ‖Pf‖ / ‖(Fd : 𝓗)‖ ≤ C₁ / ‖(Fd : 𝓗)‖ := div_le_div_of_nonneg_right hC₁ hnF0.le
        _ ≤ C₁ / (β * ν * hermC a 0 / 2) := div_le_div_of_nonneg_left hC₁0 (by positivity) hnF
        _ = 2 * C₁ / (β * ν * hermC a 0) := by field_simp
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg g))
  have hFdm : (Fd : 𝓗) ∈ formDomain ha := mem_formDomain_of_ouDomain ha Fd
  have hPfm : Pf g ∈ formDomain ha := by rw [hPfg]; exact smul_mem_formDomain ha c hFdm
  have hPf_form : formNormSq ha (Pf g) ≤ 4 * C₁ ^ 2 * a * η ^ 2 * ‖g‖ ^ 2 := by
    rw [hPfg, formNormSq_smul]
    have hinv2 : (hermC a 0)⁻¹ ^ 2 ≤ a := by
      have := pow_le_pow_left₀ (by positivity) (inv_hermC0_le_sqrt ha1) 2
      rwa [Real.sq_sqrt ha.le] at this
    calc ‖c‖ ^ 2 * formNormSq ha (Fd : 𝓗)
        ≤ (2 * C₁ / (β * ν * hermC a 0) * ‖g‖) ^ 2 * (β * ν * η) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc_le 2) hd₀
            (formNormSq_nonneg' ha _) (by positivity)
      _ = 4 * C₁ ^ 2 * (hermC a 0)⁻¹ ^ 2 * η ^ 2 * ‖g‖ ^ 2 := by field_simp; ring
      _ ≤ 4 * C₁ ^ 2 * a * η ^ 2 * ‖g‖ ^ 2 := by gcongr
  -- 1. `Φ z g` form bound
  have hΦm : Φ z g ∈ formDomain ha := by
    rw [hΦeq]; exact add_mem_formDomain ha (smul_mem_formDomain ha z⁻¹ hPfm) hRfm
  have hΦ_form : formNormSq ha (Φ z g) ≤
      (8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 + 260 * (1 + C₁) ^ 2 / a) * ‖g‖ ^ 2 := by
    rw [hΦeq]
    have h1 := formNormSq_add_le ha (smul_mem_formDomain ha z⁻¹ hPfm) hRfm
    rw [formNormSq_smul, norm_inv] at h1
    have h2 : 2 * (‖z‖⁻¹ ^ 2 * formNormSq ha (Pf g)) ≤ 8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 * ‖g‖ ^ 2 := by
      calc 2 * (‖z‖⁻¹ ^ 2 * formNormSq ha (Pf g))
          ≤ 2 * (‖z‖⁻¹ ^ 2 * (4 * C₁ ^ 2 * a * η ^ 2 * ‖g‖ ^ 2)) := by gcongr
        _ = 8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 * ‖g‖ ^ 2 := by field_simp; ring
    have hsum : (8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 + 260 * (1 + C₁) ^ 2 / a) * ‖g‖ ^ 2 =
        8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 * ‖g‖ ^ 2 + 2 * (130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2) := by
      ring
    linarith
  -- 2. `𝒦 z g = B_z^{reg} Φ_z g + z⁻¹ D_0 Φ_z g` form bound
  have hKeq : Γ z (g - Pr.ME.op (Φ z g)) =
      frameBreg ha ν Pr.μ z (Φ z g) + z⁻¹ • frameD ha ν Pr.μ (Φ z g) :=
    bracket_eq Pr ha hν1 hν2 HΓ HΦ hzΓ hzΦ hz8 hz0 hzs2 g
  have hBΦ := frameBreg_form_bound ha hν1 hν2 hμ0 hμa z hΦm
  have hKm : Γ z (g - Pr.ME.op (Φ z g)) ∈ formDomain ha := by
    rw [hKeq, frameD_apply, smul_smul]
    exact mem_formDomain_add_smul_h0 ha hBΦ.1 _
  have hK_form : formNormSq ha (Γ z (g - Pr.ME.op (Φ z g))) ≤
      16 * (8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 + 260 * (1 + C₁) ^ 2 / a) * ‖g‖ ^ 2 := by
    rw [hKeq, frameD_apply, smul_smul, formNormSq_add_smul_h0]
    calc formNormSq ha (frameBreg ha ν Pr.μ z (Φ z g))
        ≤ 16 * formNormSq ha (Φ z g) := hBΦ.2
      _ ≤ 16 * ((8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 + 260 * (1 + C₁) ^ 2 / a) * ‖g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hΦ_form (by norm_num)
      _ = 16 * (8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 + 260 * (1 + C₁) ^ 2 / a) * ‖g‖ ^ 2 := by ring
  -- 3. Local bounds on `ouRep (Rf g) x`, `ouRep (frameBreg z (Rf g)) x`
  have hRf_loc : ‖ouRep ha (Rf g) x‖ ≤ C_R * ‖g‖ := by
    have h1 := norm_ouRep_le_of_norm_form ha hRfm hx hRf_norm hRf_form
    refine h1.trans ?_
    have hsq130 : 2 * Real.sqrt (130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2) ≤
        24 * (1 + C₁) / Real.sqrt a * ‖g‖ := by
      have h130 : Real.sqrt 130 ≤ 12 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have he : 130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2 = 130 * ((1 + C₁) * ‖g‖) ^ 2 / a := by ring
      rw [he, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by positivity)]
      calc 2 * (Real.sqrt 130 * ((1 + C₁) * ‖g‖) / Real.sqrt a)
          ≤ 2 * (12 * ((1 + C₁) * ‖g‖) / Real.sqrt a) := by gcongr
        _ = 24 * (1 + C₁) / Real.sqrt a * ‖g‖ := by ring
    dsimp only [C_R, E_exp]
    have hlin : 2 * (12 * (1 + C₁) / a * ‖g‖) * (a + 1) +
        2 * Real.sqrt (130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2) ≤
        (24 * (1 + C₁) * (a + 1) / a + 24 * (1 + C₁) / Real.sqrt a) * ‖g‖ := by
      have he : (24 * (1 + C₁) * (a + 1) / a + 24 * (1 + C₁) / Real.sqrt a) * ‖g‖ =
          2 * (12 * (1 + C₁) / a * ‖g‖) * (a + 1) + 24 * (1 + C₁) / Real.sqrt a * ‖g‖ := by ring
      linarith
    calc Real.exp (a * x ^ 2 / 4) * (2 * (12 * (1 + C₁) / a * ‖g‖) * (a + 1) +
            2 * Real.sqrt (130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2))
        ≤ Real.exp (a * x ^ 2 / 4) *
            ((24 * (1 + C₁) * (a + 1) / a + 24 * (1 + C₁) / Real.sqrt a) * ‖g‖) :=
          mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
      _ = _ := by ring
  have hBRf_loc : ‖ouRep ha (frameBreg ha ν Pr.μ z (Rf g)) x‖ ≤ 4 * C_R * ‖g‖ := by
    have hBRfm := frameBreg_form_bound ha hν1 hν2 hμ0 hμa z hRfm
    have hBRf_n : ‖frameBreg ha ν Pr.μ z (Rf g)‖ ≤ 4 * (12 * (1 + C₁) / a * ‖g‖) :=
      ((frameBreg ha ν Pr.μ z).le_opNorm _).trans
        (mul_le_mul (norm_frameBreg_le_four ha hν1 hν2 hμ0 hμa z) hRf_norm (norm_nonneg _) (by norm_num))
    have hBRf_f : formNormSq ha (frameBreg ha ν Pr.μ z (Rf g)) ≤
        16 * (130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2) :=
      hBRfm.2.trans (mul_le_mul_of_nonneg_left hRf_form (by norm_num))
    have h1 := norm_ouRep_le_of_norm_form ha hBRfm.1 hx hBRf_n hBRf_f
    refine h1.trans ?_
    have hsq16 : Real.sqrt (16 * (130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2)) =
        4 * Real.sqrt (130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2) := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq16]
    have hsq130 : 2 * Real.sqrt (130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2) ≤
        24 * (1 + C₁) / Real.sqrt a * ‖g‖ := by
      have h130 : Real.sqrt 130 ≤ 12 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have he : 130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2 = 130 * ((1 + C₁) * ‖g‖) ^ 2 / a := by ring
      rw [he, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by positivity)]
      calc 2 * (Real.sqrt 130 * ((1 + C₁) * ‖g‖) / Real.sqrt a)
          ≤ 2 * (12 * ((1 + C₁) * ‖g‖) / Real.sqrt a) := by gcongr
        _ = 24 * (1 + C₁) / Real.sqrt a * ‖g‖ := by ring
    dsimp only [C_R, E_exp]
    have hlin : 2 * (4 * (12 * (1 + C₁) / a * ‖g‖)) * (a + 1) +
        2 * (4 * Real.sqrt (130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2)) ≤
        4 * (24 * (1 + C₁) * (a + 1) / a + 24 * (1 + C₁) / Real.sqrt a) * ‖g‖ := by
      have he : 4 * (24 * (1 + C₁) * (a + 1) / a + 24 * (1 + C₁) / Real.sqrt a) * ‖g‖ =
          2 * (4 * (12 * (1 + C₁) / a * ‖g‖)) * (a + 1) + 4 * (24 * (1 + C₁) / Real.sqrt a * ‖g‖) := by ring
      linarith
    calc Real.exp (a * x ^ 2 / 4) *
            (2 * (4 * (12 * (1 + C₁) / a * ‖g‖)) * (a + 1) +
              2 * (4 * Real.sqrt (130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2)))
        ≤ Real.exp (a * x ^ 2 / 4) *
            (4 * (24 * (1 + C₁) * (a + 1) / a + 24 * (1 + C₁) / Real.sqrt a) * ‖g‖) :=
          mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
      _ = _ := by ring
  -- 4. Local bounds on `ouRep (Pf g) x` and `ouRep (frameBreg z (Pf g)) x` via `Fd = (β ν C₀) h₀ + G`
  set kH : 𝓗 := ((β * ν * hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗)
  set G : 𝓗 := (Fd : 𝓗) - kH
  have hh0 : (hermiteBasis ha 0 : 𝓗) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩
  have hkHm : kH ∈ formDomain ha := smul_mem_formDomain ha _ hh0
  have hGm : G ∈ formDomain ha := sub_mem_formDomain ha hFdm hkHm
  have hGform : formNormSq ha G ≤ (β * ν * η) ^ 2 := by
    have heq : G = (Fd : 𝓗) + (-((β * ν * hermC a 0 : ℝ) : ℂ)) • (hermiteBasis ha 0 : 𝓗) := by
      rw [neg_smul, ← sub_eq_add_neg]
    rw [heq, formNormSq_add_smul_h0]; exact hd₀
  have hG_loc : ‖ouRep ha G x‖ ≤ E_exp * (2 * (a + 1) + 2) * (β * ν * η) := by
    have h1 := norm_ouRep_le_of_norm_form ha hGm hx hn₀ hGform
    rw [Real.sqrt_sq (by positivity)] at h1
    refine h1.trans (le_of_eq ?_); dsimp only [E_exp]; ring
  have hkH_rep : ouRep ha kH x = ((β * ν : ℝ) : ℂ) := by
    rw [ouRep_smul_of_mem ha _ hh0 hkHm hx, ouRep_hermiteBasis ha 0 hx, hermFun_zero]
    have hCne : ((hermC a 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC₀.ne'
    push_cast; field_simp
  have hFd_loc : ‖ouRep ha (Fd : 𝓗) x‖ ≤ (β * ν) * (1 + E_exp * (2 * (a + 1) + 2) * η) := by
    have h1 : (Fd : 𝓗) = kH + G := by simp [G]
    rw [h1, ouRep_add_of_mem ha hkHm hGm (add_mem_formDomain ha hkHm hGm) hx, hkH_rep]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]
    linarith [hG_loc]
  have hPf_loc : ‖ouRep ha (Pf g) x‖ ≤ C_F * ‖g‖ := by
    rw [hPfg, ouRep_smul_of_mem ha c hFdm (smul_mem_formDomain ha c hFdm) hx, norm_mul]
    calc ‖c‖ * ‖ouRep ha (Fd : 𝓗) x‖
        ≤ (2 * C₁ / (β * ν * hermC a 0) * ‖g‖) *
            ((β * ν) * (1 + E_exp * (2 * (a + 1) + 2) * η)) :=
          mul_le_mul hc_le hFd_loc (norm_nonneg _) (by positivity)
      _ = 2 * C₁ * (hermC a 0)⁻¹ * (1 + E_exp * (2 * (a + 1) + 2) * η) * ‖g‖ := by
          field_simp
      _ ≤ 2 * C₁ * Real.sqrt a * (1 + E_exp * (2 * (a + 1) + 2) * η) * ‖g‖ := by
          have := inv_hermC0_le_sqrt ha1; gcongr
  have hBGm := frameBreg_form_bound ha hν1 hν2 hμ0 hμa z hGm
  have hBG_loc : ‖ouRep ha (frameBreg ha ν Pr.μ z G) x‖ ≤
      4 * E_exp * (2 * (a + 1) + 2) * (β * ν * η) := by
    have hBG_n : ‖frameBreg ha ν Pr.μ z G‖ ≤ 4 * (β * ν * η) :=
      ((frameBreg ha ν Pr.μ z).le_opNorm G).trans
        (mul_le_mul (norm_frameBreg_le_four ha hν1 hν2 hμ0 hμa z) hn₀ (norm_nonneg _) (by norm_num))
    have hBG_f : formNormSq ha (frameBreg ha ν Pr.μ z G) ≤ (4 * (β * ν * η)) ^ 2 := by
      calc formNormSq ha (frameBreg ha ν Pr.μ z G) ≤ 16 * formNormSq ha G := hBGm.2
        _ ≤ 16 * (β * ν * η) ^ 2 := by gcongr
        _ = (4 * (β * ν * η)) ^ 2 := by ring
    have h1 := norm_ouRep_le_of_norm_form ha hBGm.1 hx hBG_n hBG_f
    rw [Real.sqrt_sq (by positivity)] at h1
    refine h1.trans (le_of_eq ?_); dsimp only [E_exp]; ring
  have hBPf_loc : ‖ouRep ha (frameBreg ha ν Pr.μ z (Pf g)) x‖ ≤ C_B * ‖g‖ := by
    have hBkH : frameBreg ha ν Pr.μ z kH = kH := by
      simp only [kH, map_smul, frameBreg_hermite_zero]
    have hBFd : frameBreg ha ν Pr.μ z (Fd : 𝓗) = kH + frameBreg ha ν Pr.μ z G := by
      have h1 : (Fd : 𝓗) = kH + G := by simp [G]
      rw [h1, map_add, hBkH]
    have hBFd_m : frameBreg ha ν Pr.μ z (Fd : 𝓗) ∈ formDomain ha :=
      (frameBreg_form_bound ha hν1 hν2 hμ0 hμa z hFdm).1
    have hBFd_loc : ‖ouRep ha (frameBreg ha ν Pr.μ z (Fd : 𝓗)) x‖ ≤
        (β * ν) * (1 + 4 * E_exp * (2 * (a + 1) + 2) * η) := by
      rw [hBFd, ouRep_add_of_mem ha hkHm hBGm.1 (add_mem_formDomain ha hkHm hBGm.1) hx, hkH_rep]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]
      linarith [hBG_loc]
    rw [hPfg, map_smul, ouRep_smul_of_mem ha c hBFd_m (smul_mem_formDomain ha c hBFd_m) hx, norm_mul]
    calc ‖c‖ * ‖ouRep ha (frameBreg ha ν Pr.μ z (Fd : 𝓗)) x‖
        ≤ (2 * C₁ / (β * ν * hermC a 0) * ‖g‖) *
            ((β * ν) * (1 + 4 * E_exp * (2 * (a + 1) + 2) * η)) :=
          mul_le_mul hc_le hBFd_loc (norm_nonneg _) (by positivity)
      _ = 2 * C₁ * (hermC a 0)⁻¹ * (1 + 4 * E_exp * (2 * (a + 1) + 2) * η) * ‖g‖ := by
          field_simp
      _ ≤ 2 * C₁ * Real.sqrt a * (1 + 4 * E_exp * (2 * (a + 1) + 2) * η) * ‖g‖ := by
          have := inv_hermC0_le_sqrt ha1; gcongr
  -- 5. Combine `ouRep (Φ z g) x` and `ouRep (𝒦 z g) x`
  have hΦ_loc : ‖ouRep ha (Φ z g) x‖ ≤ (C_F / ‖z‖ + C_R) * ‖g‖ := by
    have hzPfm := smul_mem_formDomain ha z⁻¹ hPfm
    rw [hΦeq, ouRep_add_of_mem ha hzPfm hRfm (add_mem_formDomain ha hzPfm hRfm) hx,
      ouRep_smul_of_mem ha z⁻¹ hPfm hzPfm hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_inv]
    have h1 : ‖z‖⁻¹ * ‖ouRep ha (Pf g) x‖ ≤ C_F / ‖z‖ * ‖g‖ := by
      calc ‖z‖⁻¹ * ‖ouRep ha (Pf g) x‖ ≤ ‖z‖⁻¹ * (C_F * ‖g‖) :=
            mul_le_mul_of_nonneg_left hPf_loc (by positivity)
        _ = C_F / ‖z‖ * ‖g‖ := by ring
    linarith [hRf_loc]
  have hK_loc : ‖ouRep ha (Γ z (g - Pr.ME.op (Φ z g))) x‖ ≤
      (4 * C_R + (C_B + Real.sqrt a * (36 * (1 + C₁) + δP)) / ‖z‖) * ‖g‖ := by
    have hDm := (norm_ouRep_frameD_le ha ha1 ν Pr.μ (Φ z g) hx).1
    have hzDm := smul_mem_formDomain ha z⁻¹ hDm
    rw [hKeq, ouRep_add_of_mem ha hBΦ.1 hzDm (add_mem_formDomain ha hBΦ.1 hzDm) hx,
      ouRep_smul_of_mem ha z⁻¹ hDm hzDm hx]
    have hBΦ_eq : frameBreg ha ν Pr.μ z (Φ z g) =
        z⁻¹ • frameBreg ha ν Pr.μ z (Pf g) + frameBreg ha ν Pr.μ z (Rf g) := by
      rw [hΦeq, map_add, map_smul]
    have hBPfm := (frameBreg_form_bound ha hν1 hν2 hμ0 hμa z hPfm).1
    have hBRfm := (frameBreg_form_bound ha hν1 hν2 hμ0 hμa z hRfm).1
    have hBΦ_loc : ‖ouRep ha (frameBreg ha ν Pr.μ z (Φ z g)) x‖ ≤ (4 * C_R + C_B / ‖z‖) * ‖g‖ := by
      have hzBPfm := smul_mem_formDomain ha z⁻¹ hBPfm
      rw [hBΦ_eq, ouRep_add_of_mem ha hzBPfm hBRfm (add_mem_formDomain ha hzBPfm hBRfm) hx,
        ouRep_smul_of_mem ha z⁻¹ hBPfm hzBPfm hx]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_inv]
      have h1 : ‖z‖⁻¹ * ‖ouRep ha (frameBreg ha ν Pr.μ z (Pf g)) x‖ ≤ C_B / ‖z‖ * ‖g‖ := by
        calc ‖z‖⁻¹ * ‖ouRep ha (frameBreg ha ν Pr.μ z (Pf g)) x‖ ≤ ‖z‖⁻¹ * (C_B * ‖g‖) :=
              mul_le_mul_of_nonneg_left hBPf_loc (by positivity)
          _ = C_B / ‖z‖ * ‖g‖ := by ring
      linarith [hBRf_loc]
    have hDΦ_norm : ‖frameD ha ν Pr.μ (Φ z g)‖ ≤ (36 * (1 + C₁) + δP) * ‖g‖ := by
      rw [hΦeq, map_add, map_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_inv]
      have h1 : ‖z‖⁻¹ * ‖frameD ha ν Pr.μ (Pf g)‖ ≤ δP * ‖g‖ := by
        calc ‖z‖⁻¹ * ‖frameD ha ν Pr.μ (Pf g)‖ ≤ ‖z‖⁻¹ * (δP * ‖z‖ * ‖g‖) :=
              mul_le_mul_of_nonneg_left (hDP g) (by positivity)
          _ = δP * ‖g‖ := by field_simp
      have h2 : ‖frameD ha ν Pr.μ (Rf g)‖ ≤ 36 * (1 + C₁) * ‖g‖ := by
        have hcoef : (1 - ν) * a * Real.sqrt 2 + Pr.μ ≤ 3 * a := by
          have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have h1ν : (1 - ν) * Real.sqrt 2 ≤ 1 := by nlinarith
          nlinarith
        calc ‖frameD ha ν Pr.μ (Rf g)‖ ≤ ((1 - ν) * a * Real.sqrt 2 + Pr.μ) * ‖Rf g‖ :=
              frameD_norm_le' ha hν2 hμ0 (Rf g)
          _ ≤ (3 * a) * (12 * (1 + C₁) / a * ‖g‖) :=
              mul_le_mul hcoef hRf_norm (norm_nonneg _) (by positivity)
          _ = 36 * (1 + C₁) * ‖g‖ := by field_simp; ring
      linarith
    have hDΦ_loc : ‖z⁻¹ * ouRep ha (frameD ha ν Pr.μ (Φ z g)) x‖ ≤
        Real.sqrt a * (36 * (1 + C₁) + δP) / ‖z‖ * ‖g‖ := by
      rw [norm_mul, norm_inv]
      have h1 := (norm_ouRep_frameD_le ha ha1 ν Pr.μ (Φ z g) hx).2
      have h2 : ‖ouRep ha (frameD ha ν Pr.μ (Φ z g)) x‖ ≤
          Real.sqrt a * ((36 * (1 + C₁) + δP) * ‖g‖) :=
        h1.trans (mul_le_mul_of_nonneg_left hDΦ_norm (Real.sqrt_nonneg a))
      calc ‖z‖⁻¹ * ‖ouRep ha (frameD ha ν Pr.μ (Φ z g)) x‖
          ≤ ‖z‖⁻¹ * (Real.sqrt a * ((36 * (1 + C₁) + δP) * ‖g‖)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.sqrt a * (36 * (1 + C₁) + δP) / ‖z‖ * ‖g‖ := by ring
    refine (norm_add_le _ _).trans ?_
    have := add_le_add hBΦ_loc hDΦ_loc
    linarith [show (4 * C_R + C_B / ‖z‖) * ‖g‖ + Real.sqrt a * (36 * (1 + C₁) + δP) / ‖z‖ * ‖g‖ =
      (4 * C_R + (C_B + Real.sqrt a * (36 * (1 + C₁) + δP)) / ‖z‖) * ‖g‖ by ring]
  exact ⟨hΦm, hΦ_form, hKm, hK_form, hΦ_loc, hK_loc⟩

/-! ### Section 5: Coupled resolvent reconstruction (`elimSol`) local and form bounds -/

/-- **Coupled resolvent local and physical-derivative bounds from the elimination reconstruction**:
combines unlocalized scalar bounds, localized column bounds, and the Schur-inverse source bound
`‖elimH g‖ ≤ H_bd * ‖g‖` into pointwise bounds on `ouRep (R z g)` and `formNormSq (R z g)`. -/
theorem elimSol_local_and_form_bounds (Pr : CoupledProfile) {ν : ℝ} (ha : 0 < a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν) (hμ0 : 0 ≤ Pr.μ) (hμa : Pr.μ ≤ a)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν) (Pr.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν) (Pr.Rm hν))) R)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν) (Pr.Rm hν)))
    (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2)
    (hu : IsUnit (1 - schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)))
    {Hbd LΦ LΓ LK LΦc LKc DΦ DΓ DK DΦc : ℝ}
    (_hHbd0 : 0 ≤ Hbd) (hLΦ0 : 0 ≤ LΦ) (hLΓ0 : 0 ≤ LΓ) (hLK0 : 0 ≤ LK)
    (hLΦc0 : 0 ≤ LΦc) (hLKc0 : 0 ≤ LKc)
    (hDΦ0 : 0 ≤ DΦ) (hDΓ0 : 0 ≤ DΓ) (hDK0 : 0 ≤ DK) (hDΦc0 : 0 ≤ DΦc)
    (hH : ∀ g : 𝓗 × 𝓗, ‖elimH ν (Pr.Sr hν) Pr.ME (Γ z) (Φ z)
      (Ring.inverse (1 - schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z))) g‖ ≤ Hbd * ‖g‖)
    {x : ℝ} (hx : 0 ≤ x)
    (hΦm : ∀ u, Φ z u ∈ formDomain ha ∧ formNormSq ha (Φ z u) ≤ DΦ * ‖u‖ ^ 2 ∧
      ‖ouRep ha (Φ z u) x‖ ≤ LΦ * ‖u‖)
    (hΓm : ∀ u, Γ z u ∈ formDomain ha ∧ formNormSq ha (Γ z u) ≤ DΓ * ‖u‖ ^ 2 ∧
      ‖ouRep ha (Γ z u) x‖ ≤ LΓ * ‖u‖)
    (hKm : ∀ u, Γ z (u - Pr.ME.op (Φ z u)) ∈ formDomain ha ∧
      formNormSq ha (Γ z (u - Pr.ME.op (Φ z u))) ≤ DK * ‖u‖ ^ 2 ∧
      ‖ouRep ha (Γ z (u - Pr.ME.op (Φ z u))) x‖ ≤ LK * ‖u‖)
    (hΦcm : ∀ h, Φ z ((Pr.Sr hν).op h) ∈ formDomain ha ∧
      formNormSq ha (Φ z ((Pr.Sr hν).op h)) ≤ DΦc * ‖h‖ ^ 2 ∧
      ‖ouRep ha (Φ z ((Pr.Sr hν).op h)) x‖ ≤ LΦc * ‖h‖)
    (hKcm : ∀ h, ‖ouRep ha (Γ z ((Pr.Sr hν).op h - Pr.ME.op (Φ z ((Pr.Sr hν).op h)))) x‖ ≤
      LKc * ‖h‖)
    (g : 𝓗 × 𝓗) :
    (R z g).1 ∈ formDomain ha ∧ (R z g).2 ∈ formDomain ha ∧
    ‖ouRep ha (R z g).1 x‖ ≤ (LΦ + LΦc * Hbd) * ‖g‖ ∧
    ‖ouRep ha (R z g).2 x‖ ≤ (3 * LΓ + 2 * LK + LKc * Hbd) * ‖g‖ ∧
    formNormSq ha (R z g).1 ≤ (2 * DΦ + 2 * DΦc * Hbd ^ 2) * ‖g‖ ^ 2 ∧
    formNormSq ha (R z g).2 ≤ (36 * DΓ + 32 * DK + 32 * DΦc * Hbd ^ 2) * ‖g‖ ^ 2 := by
  have hEq := congrArg (fun T : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => T g)
    (coupled_eq_elimSol Pr ha hν1 hν2 hν HΓ HΦ HR hzΓ hzΦ hzR hu)
  set W := Ring.inverse (1 - schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z))
  set h := elimH ν (Pr.Sr hν) Pr.ME (Γ z) (Φ z) W g
  have hh_norm : ‖h‖ ≤ Hbd * ‖g‖ := hH g
  have hg1 : ‖g.1‖ ≤ ‖g‖ := norm_fst_le g
  have hg2 : ‖g.2‖ ≤ ‖g‖ := norm_snd_le g
  have hν_norm : ‖(ν : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]; exact hν2
  have hνi_norm : ‖(ν : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν,
      inv_le_comm₀ hν (by norm_num)]
    linarith
  -- Component 1: `(R z g).1 = Φ z g.1 - ν • Φ z (Sr h)`
  have hu_eq : (R z g).1 = Φ z g.1 - (ν : ℂ) • Φ z ((Pr.Sr hν).op h) := by
    rw [hEq]
    show Φ z (g.1 - (ν : ℂ) • (Pr.Sr hν).op h) = _
    rw [map_sub, map_smul]
  have hu1m := (hΦm g.1).1
  have hu2m := smul_mem_formDomain ha (ν : ℂ) (hΦcm h).1
  have hum : (R z g).1 ∈ formDomain ha := by rw [hu_eq]; exact sub_mem_formDomain ha hu1m hu2m
  have hu_loc : ‖ouRep ha (R z g).1 x‖ ≤ (LΦ + LΦc * Hbd) * ‖g‖ := by
    rw [hu_eq, ouRep_sub_of_mem ha hu1m hu2m (by rwa [← hu_eq]) hx,
      ouRep_smul_of_mem ha (ν : ℂ) (hΦcm h).1 hu2m hx]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have t1 : ‖ouRep ha (Φ z g.1) x‖ ≤ LΦ * ‖g‖ :=
      (hΦm g.1).2.2.trans (mul_le_mul_of_nonneg_left hg1 hLΦ0)
    have t2 : ‖(ν : ℂ)‖ * ‖ouRep ha (Φ z ((Pr.Sr hν).op h)) x‖ ≤ LΦc * Hbd * ‖g‖ := by
      calc ‖(ν : ℂ)‖ * ‖ouRep ha (Φ z ((Pr.Sr hν).op h)) x‖
          ≤ 1 * (LΦc * (Hbd * ‖g‖)) :=
            mul_le_mul hν_norm ((hΦcm h).2.2.trans (mul_le_mul_of_nonneg_left hh_norm hLΦc0))
              (norm_nonneg _) zero_le_one
        _ = LΦc * Hbd * ‖g‖ := by ring
    linarith
  have hu_form : formNormSq ha (R z g).1 ≤ (2 * DΦ + 2 * DΦc * Hbd ^ 2) * ‖g‖ ^ 2 := by
    rw [hu_eq]
    have h1 := formNormSq_sub_le ha hu1m hu2m
    rw [formNormSq_smul] at h1
    have t1 : formNormSq ha (Φ z g.1) ≤ DΦ * ‖g‖ ^ 2 :=
      (hΦm g.1).2.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg1 2) hDΦ0)
    have t2 : ‖(ν : ℂ)‖ ^ 2 * formNormSq ha (Φ z ((Pr.Sr hν).op h)) ≤ DΦc * Hbd ^ 2 * ‖g‖ ^ 2 := by
      have hν2' : ‖(ν : ℂ)‖ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hν_norm 2; linarith
      have hh2 : ‖h‖ ^ 2 ≤ Hbd ^ 2 * ‖g‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hh_norm 2; linarith [show (Hbd * ‖g‖) ^ 2 = Hbd ^ 2 * ‖g‖ ^ 2 by ring]
      calc ‖(ν : ℂ)‖ ^ 2 * formNormSq ha (Φ z ((Pr.Sr hν).op h))
          ≤ 1 * (DΦc * (Hbd ^ 2 * ‖g‖ ^ 2)) :=
            mul_le_mul hν2' ((hΦcm h).2.1.trans (mul_le_mul_of_nonneg_left hh2 hDΦc0))
              (formNormSq_nonneg' ha _) zero_le_one
        _ = DΦc * Hbd ^ 2 * ‖g‖ ^ 2 := by ring
    linarith
  -- Component 2: `(R z g).2 = (Γ z g.2 + ν⁻¹ • (Γ z g.1 - 𝒦 z g.1)) + 𝒦 z (Sr h)`
  set Kg1 := Γ z (g.1 - Pr.ME.op (Φ z g.1))
  set Kh := Γ z ((Pr.Sr hν).op h - Pr.ME.op (Φ z ((Pr.Sr hν).op h)))
  have hv_eq : (R z g).2 = (Γ z g.2 + (ν : ℂ)⁻¹ • (Γ z g.1 - Kg1)) + Kh := by
    rw [hEq]
    show Γ z (elimX0 ν Pr.ME (Φ z) g + ((Pr.Sr hν).op h - Pr.ME.op (Φ z ((Pr.Sr hν).op h)))) = _
    have hGE : Γ z (Pr.ME.op (Φ z g.1)) = Γ z g.1 - Kg1 := by
      simp only [Kg1, map_sub]; abel
    have hX0 : Γ z (elimX0 ν Pr.ME (Φ z) g) = Γ z g.2 + (ν : ℂ)⁻¹ • (Γ z g.1 - Kg1) := by
      show Γ z (g.2 + (ν : ℂ)⁻¹ • Pr.ME.op (Φ z g.1)) = _
      rw [map_add, map_smul, hGE]
    rw [map_add, hX0]
  have hKhm : Kh ∈ formDomain ha ∧ formNormSq ha Kh ≤ 16 * DΦc * Hbd ^ 2 * ‖g‖ ^ 2 := by
    have hKeq := bracket_eq Pr ha hν1 hν2 HΓ HΦ hzΓ hzΦ hz8 hz0 hzs ((Pr.Sr hν).op h)
    have hB := frameBreg_form_bound ha hν1 hν2 hμ0 hμa z (hΦcm h).1
    refine ⟨?_, ?_⟩
    · show Kh ∈ formDomain ha
      rw [show Kh = _ from hKeq, frameD_apply, smul_smul]
      exact mem_formDomain_add_smul_h0 ha hB.1 _
    · show formNormSq ha Kh ≤ _
      rw [show Kh = _ from hKeq, frameD_apply, smul_smul, formNormSq_add_smul_h0]
      have hh2 : ‖h‖ ^ 2 ≤ Hbd ^ 2 * ‖g‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hh_norm 2
        linarith [show (Hbd * ‖g‖) ^ 2 = Hbd ^ 2 * ‖g‖ ^ 2 by ring]
      calc formNormSq ha (frameBreg ha ν Pr.μ z (Φ z ((Pr.Sr hν).op h)))
          ≤ 16 * formNormSq ha (Φ z ((Pr.Sr hν).op h)) := hB.2
        _ ≤ 16 * (DΦc * (Hbd ^ 2 * ‖g‖ ^ 2)) := by
            gcongr; exact (hΦcm h).2.1.trans (mul_le_mul_of_nonneg_left hh2 hDΦc0)
        _ = 16 * DΦc * Hbd ^ 2 * ‖g‖ ^ 2 := by ring
  have hv_subm := sub_mem_formDomain ha (hΓm g.1).1 (hKm g.1).1
  have hv_smm := smul_mem_formDomain ha (ν : ℂ)⁻¹ hv_subm
  have hv_0m := add_mem_formDomain ha (hΓm g.2).1 hv_smm
  have hvm : (R z g).2 ∈ formDomain ha := by rw [hv_eq]; exact add_mem_formDomain ha hv_0m hKhm.1
  have hv_loc : ‖ouRep ha (R z g).2 x‖ ≤ (3 * LΓ + 2 * LK + LKc * Hbd) * ‖g‖ := by
    rw [hv_eq, ouRep_add_of_mem ha hv_0m hKhm.1 (by rwa [← hv_eq]) hx,
      ouRep_add_of_mem ha (hΓm g.2).1 hv_smm hv_0m hx,
      ouRep_smul_of_mem ha (ν : ℂ)⁻¹ hv_subm hv_smm hx,
      ouRep_sub_of_mem ha (hΓm g.1).1 (hKm g.1).1 hv_subm hx]
    have t1 : ‖ouRep ha (Γ z g.2) x‖ ≤ LΓ * ‖g‖ :=
      (hΓm g.2).2.2.trans (mul_le_mul_of_nonneg_left hg2 hLΓ0)
    have t2 : ‖ouRep ha (Γ z g.1) x‖ ≤ LΓ * ‖g‖ :=
      (hΓm g.1).2.2.trans (mul_le_mul_of_nonneg_left hg1 hLΓ0)
    have t3 : ‖ouRep ha Kg1 x‖ ≤ LK * ‖g‖ :=
      (hKm g.1).2.2.trans (mul_le_mul_of_nonneg_left hg1 hLK0)
    have t4 : ‖ouRep ha Kh x‖ ≤ LKc * Hbd * ‖g‖ :=
      (hKcm h).trans (by
        calc LKc * ‖h‖ ≤ LKc * (Hbd * ‖g‖) := mul_le_mul_of_nonneg_left hh_norm hLKc0
          _ = LKc * Hbd * ‖g‖ := by ring)
    have htri1 := norm_add_le
      (ouRep ha (Γ z g.2) x + (ν : ℂ)⁻¹ * (ouRep ha (Γ z g.1) x - ouRep ha Kg1 x))
      (ouRep ha Kh x)
    have htri2 := norm_add_le (ouRep ha (Γ z g.2) x)
      ((ν : ℂ)⁻¹ * (ouRep ha (Γ z g.1) x - ouRep ha Kg1 x))
    have htri3 : ‖(ν : ℂ)⁻¹ * (ouRep ha (Γ z g.1) x - ouRep ha Kg1 x)‖ ≤ 2 * (LΓ * ‖g‖ + LK * ‖g‖) := by
      rw [norm_mul]
      exact mul_le_mul hνi_norm ((norm_sub_le _ _).trans (add_le_add t2 t3)) (norm_nonneg _) (by norm_num)
    linarith
  have hv_form : formNormSq ha (R z g).2 ≤ (36 * DΓ + 32 * DK + 32 * DΦc * Hbd ^ 2) * ‖g‖ ^ 2 := by
    rw [hv_eq]
    have h1 := formNormSq_add_le ha hv_0m hKhm.1
    have h2 := formNormSq_add_le ha (hΓm g.2).1 hv_smm
    have h3 := formNormSq_sub_le ha (hΓm g.1).1 (hKm g.1).1
    rw [formNormSq_smul] at h2
    have hνi2 : ‖(ν : ℂ)⁻¹‖ ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) hνi_norm 2).trans (by norm_num)
    have hg1sq : ‖g.1‖ ^ 2 ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg1 2
    have hg2sq : ‖g.2‖ ^ 2 ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg2 2
    have t1 : formNormSq ha (Γ z g.2) ≤ DΓ * ‖g‖ ^ 2 :=
      (hΓm g.2).2.1.trans (mul_le_mul_of_nonneg_left hg2sq hDΓ0)
    have t2 : formNormSq ha (Γ z g.1) ≤ DΓ * ‖g‖ ^ 2 :=
      (hΓm g.1).2.1.trans (mul_le_mul_of_nonneg_left hg1sq hDΓ0)
    have t3 : formNormSq ha Kg1 ≤ DK * ‖g‖ ^ 2 :=
      (hKm g.1).2.1.trans (mul_le_mul_of_nonneg_left hg1sq hDK0)
    have hsm : ‖(ν : ℂ)⁻¹‖ ^ 2 * formNormSq ha (Γ z g.1 - Kg1) ≤
        4 * (2 * DΓ * ‖g‖ ^ 2 + 2 * DK * ‖g‖ ^ 2) :=
      mul_le_mul hνi2 (by linarith) (formNormSq_nonneg' ha _) (by norm_num)
    have hexp : (36 * DΓ + 32 * DK + 32 * DΦc * Hbd ^ 2) * ‖g‖ ^ 2 =
        4 * (DΓ * ‖g‖ ^ 2) + 4 * (4 * (2 * DΓ * ‖g‖ ^ 2 + 2 * DK * ‖g‖ ^ 2)) +
          2 * (16 * DΦc * Hbd ^ 2 * ‖g‖ ^ 2) := by ring
    linarith [hKhm.2]
  exact ⟨hum, hvm, hu_loc, hv_loc, hu_form, hv_form⟩

end ThermoBlowup.CentralSp
