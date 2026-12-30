/-
Copyright (c) 2026. All rights reserved.

# Theorem `sectorcoupledv4:reduction`, part 1: sector block estimate and operator-norm reduction

Assembles the operator-norm reduction of Theorem `sectorcoupledv4:reduction` (paper lines 12836–12961)
for an actual `CoupledProfile` on the complex sector
`Re z ≥ -σ|z|` (`0 ≤ σ ≤ 1/192`), `497664 a² ≤ (1 - ν)|z|`:

* `norm_rootVm_add_ax_sqrt`: global `O(√|λ|)` bound `|rootVm a lam x + a x| ≤ 4 √|lam|` for `x ≥ 0`;
* `sector_recessive_package`: recessive thermal solution `gm` on `[1/2, ∞)` matching `recU1`, with
  `|gm'/gm + a x| ≤ 8 √|z|`;
* `main_term_bound_sharp`: sharp version of `main_term_bound` using `wA ≤ 2 uVec` (`integral_uVec_norm_le`),
  eliminating the `√(2Z)` factor so `κ Z²` yields `O(a⁻⁴)` directly;
* `gaugeSrc_L1_le`: exact `L¹` bound `∫_{x_c}^{x_Z} √m |gaugeSrc f| ≤ 2 √P ‖f‖` (eliminating `√(2Z)` in
  `rows_hot_term_le` so the hot thermal term is `O(κ Z² + √a Z² / √P)`);
* `sector_dEta_robin_eq`: exact cold Robin identity `u'(x_c) = (g_c'(x_c)/g_c(x_c) + a x_c / ν) u(x_c)`
  from `dEta_robin`, giving zero cold Robin defect (`κ_t = 0`);
* `sector_block_fuel`, `sector_block_core`: the five-term zone-identity decomposition on `[-Y, Y] ⊆ [-Z, Z]`
  combining `sector_fuel_solution_abs`, `main_term_bound_sharp`, `rank_algebra` (zero defect),
  `sector_rank_inputs` + `native_cold_difference`, `block_cold`, and `rows_hot_term_le`;
* `sector_opnorm`: operator-norm reduction `‖Š_z - S₀ - c_out(z)(v ⊗ u)‖ ≤ sectorBlockErr + 2 * sectorTailErr`
  using `opNorm_le_of_Cc` with `Z₁` and `Y = Z₁ + 1 ≤ Z`, and `AgmonScalar7` tail constants
  `K_s = C_f = 64`, `K_n = K_f = 16 / |z|`, `C_c = 1536`.
-/
import ThermoBlowup.SectorRed4
import ThermoBlowup.SectorRed5
import ThermoBlowup.SectorRed6
import ThermoBlowup.TransRed3

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.SpecChain

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar SectorFrame GreenIdent
  SectorRed TransRed

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Global `O(√|λ|)` bound for the recessive root and sector recessive package -/

section RecessiveSector

/-- **Global `O(√|λ|)` bound for `rootVm + ax`**: for `a > 0`, `Re λ ≥ -(1/48)|λ|`, `x ≥ 0`,
`|v₋(x) + ax| ≤ 4√|λ|`. -/
lemma norm_rootVm_add_ax_sqrt {a : ℝ} {lam : ℂ} (ha : 0 < a)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖rootVm a lam x + ((a * x : ℝ) : ℂ)‖ ≤ 4 * √‖lam‖ := by
  by_cases hlam0 : lam = 0
  · subst hlam0
    rw [norm_zero, Real.sqrt_zero, mul_zero]
    obtain ⟨hsq, -, hQre⟩ := rootQ_facts (a := a) one_pos (by norm_num) (by norm_num) hsec x
    unfold rootVm
    have hq2 : rootQ a 1 0 x ^ 2 = ((a * x : ℝ) : ℂ) ^ 2 := by
      unfold rootW at hsq; simpa using hsq
    have hq_eq : rootQ a 1 0 x = ((a * x : ℝ) : ℂ) := by
      have hfac : (rootQ a 1 0 x - ((a * x : ℝ) : ℂ)) * (rootQ a 1 0 x + ((a * x : ℝ) : ℂ)) = 0 := by
        linear_combination hq2
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact sub_eq_zero.mp h1
      · have hre := congrArg Complex.re h2
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
        have hax0 : 0 ≤ a * x := mul_nonneg ha.le hx
        have hQ0 : 0 ≤ (rootQ a 1 0 x).re := by linarith [norm_nonneg (rootQ a 1 0 x)]
        have hre0 : (rootQ a 1 0 x).re = 0 ∧ a * x = 0 := ⟨by linarith, by linarith⟩
        have h0 : rootQ a 1 0 x ^ 2 = 0 := by rw [hq2, hre0.2]; simp
        have hq0 : rootQ a 1 0 x = 0 := pow_eq_zero_iff (by norm_num) |>.mp h0
        rw [hq0, hre0.2]; simp
    rw [hq_eq]
    have : (-((a * x : ℝ) : ℂ) - ((a * x : ℝ) : ℂ)) / 2 + ((a * x : ℝ) : ℂ) = 0 := by ring
    rw [this, norm_zero]
  have hlampos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  obtain ⟨hsq, -, hQre⟩ := rootQ_facts (a := a) one_pos (by norm_num) (by norm_num) hsec x
  set q := rootQ a 1 lam x with hqd
  have hax0 : 0 ≤ a * x := mul_nonneg ha.le hx
  have hqsq : q ^ 2 = ((a * x : ℝ) : ℂ) ^ 2 + 4 * lam := by
    unfold rootW at hsq; push_cast at hsq ⊢; linear_combination hsq
  have hq_norm_sq : ‖lam‖ ≤ ‖q‖ ^ 2 := by
    rw [← norm_pow, hqsq]
    by_cases hre : ‖lam‖ / 4 ≤ lam.re
    · have h1 := Complex.re_le_norm (((a * x : ℝ) : ℂ) ^ 2 + 4 * lam)
      have h2 : (((a * x : ℝ) : ℂ) ^ 2 + 4 * lam).re = (a * x) ^ 2 + 4 * lam.re := by
        simp [sq]
      rw [h2] at h1
      nlinarith [sq_nonneg (a * x)]
    · push Not at hre
      have habsre : |lam.re| ≤ ‖lam‖ / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hre2 : lam.re ^ 2 ≤ ‖lam‖ ^ 2 / 16 := by
        have := pow_le_pow_left₀ (abs_nonneg _) habsre 2
        rw [sq_abs] at this
        linarith
      have hnsq : lam.re ^ 2 + lam.im ^ 2 = ‖lam‖ ^ 2 := by
        have := Complex.sq_norm lam
        rw [Complex.normSq_apply] at this
        linarith
      have him2 : (‖lam‖ / 2) ^ 2 ≤ lam.im ^ 2 := by nlinarith
      have him : ‖lam‖ / 2 ≤ |lam.im| := by
        have := Real.sqrt_le_sqrt him2
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs] at this
      have h1 := Complex.abs_im_le_norm (((a * x : ℝ) : ℂ) ^ 2 + 4 * lam)
      have h2 : (((a * x : ℝ) : ℂ) ^ 2 + 4 * lam).im = 4 * lam.im := by
        simp [sq]
      rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
      linarith
  have hqre_lo : √‖lam‖ / 2 ≤ q.re := by
    have h1 : (q ^ 2).re = q.re ^ 2 - q.im ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    have h2 : (q ^ 2).re = (a * x) ^ 2 + 4 * lam.re := by
      rw [hqsq]; simp [sq]
    have h3 : q.re ^ 2 + q.im ^ 2 = ‖q‖ ^ 2 := by
      have := Complex.sq_norm q
      rw [Complex.normSq_apply] at this
      linarith
    have h4 : ‖q‖ ^ 2 / 4 ≤ q.re ^ 2 := by
      have hre_q2 : -(‖q‖ ^ 2 / 12) ≤ q.re ^ 2 - q.im ^ 2 := by
        rw [← h1, h2]
        nlinarith [sq_nonneg (a * x)]
      linarith
    have h5 : ‖q‖ / 2 ≤ q.re := by
      have h6 : (‖q‖ / 2) ^ 2 ≤ q.re ^ 2 := by linarith
      have := Real.sqrt_le_sqrt h6
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by linarith [norm_nonneg q])] at this
    have h6 : √‖lam‖ ≤ ‖q‖ := by
      have := Real.sqrt_le_sqrt hq_norm_sq
      rwa [Real.sqrt_sq (norm_nonneg q)] at this
    linarith
  have hden : √‖lam‖ / 2 ≤ ‖((a * x : ℝ) : ℂ) + q‖ := by
    have h1 := Complex.re_le_norm (((a * x : ℝ) : ℂ) + q)
    rw [Complex.add_re, Complex.ofReal_re] at h1
    linarith
  have hprod : (rootVm a lam x + ((a * x : ℝ) : ℂ)) * (((a * x : ℝ) : ℂ) + q) = -2 * lam := by
    unfold rootVm
    linear_combination -hqsq / 2
  have hn : ‖rootVm a lam x + ((a * x : ℝ) : ℂ)‖ * ‖((a * x : ℝ) : ℂ) + q‖ = 2 * ‖lam‖ := by
    rw [← norm_mul, hprod, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hspos : 0 < √‖lam‖ := Real.sqrt_pos.mpr hlampos
  have hsq : √‖lam‖ * √‖lam‖ = ‖lam‖ := Real.mul_self_sqrt hlampos.le
  have hkey : ‖rootVm a lam x + ((a * x : ℝ) : ℂ)‖ * (√‖lam‖ / 2) ≤ (4 * √‖lam‖) * (√‖lam‖ / 2) := by
    calc ‖rootVm a lam x + ((a * x : ℝ) : ℂ)‖ * (√‖lam‖ / 2)
        ≤ ‖rootVm a lam x + ((a * x : ℝ) : ℂ)‖ * ‖((a * x : ℝ) : ℂ) + q‖ :=
          mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ = 2 * ‖lam‖ := hn
      _ = (4 * √‖lam‖) * (√‖lam‖ / 2) := by nlinarith [hsq]
  exact le_of_mul_le_mul_right hkey (by positivity)

/-- **Sector recessive package**: on `Re z ≥ -σ|z|` (`σ ≤ 1/192`), `(1 - ν)|z| ≥ 497664 a²`,
`a ≥ 800`, there exists a global recessive solution `gm` on `[1/2, ∞)` agreeing with `recU1` at
`x = 1` and obeying `|gm'/gm + ax| ≤ 8√|z|` on `[1/2, ∞)`. -/
theorem sector_recessive_package {a ν σ : ℝ} {z : ℂ} (ha : 800 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re)
    (hR : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖) :
    ∃ gm gm1 gm2 : ℝ → ℂ,
      (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
      Continuous gm ∧ Continuous gm1 ∧
      (∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x) ∧
      (∀ x, gm x ≠ 0) ∧
      Tendsto (fun x => gm1 x / gm x - rootVm a (z - a) x) atTop (𝓝 0) ∧
      recU1 a (z - a) = gm1 1 / gm 1 ∧
      (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ 8 * √‖z‖) := by
  have ha0 : 0 < a := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hR_le : 497664 * a ^ 2 ≤ ‖z‖ := by
    have : (1 - ν) * ‖z‖ ≤ ‖z‖ := by have := norm_nonneg z; nlinarith
    linarith
  have hzpos : 0 < ‖z‖ := by nlinarith
  have hza_lo : ‖z‖ / 2 ≤ ‖z - (a : ℂ)‖ := by
    have h1 := norm_sub_norm_le z (a : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0] at h1
    nlinarith
  have hza_hi : ‖z - (a : ℂ)‖ ≤ 2 * ‖z‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    nlinarith
  have hlam0 : z - (a : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsec48 : -(1 / 48 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re := by
    rw [Complex.sub_re, Complex.ofReal_re]
    have hσz : -(1 / 192 * ‖z‖) ≤ z.re := by nlinarith
    have ha_le : a ≤ 1 / 192 * ‖z‖ := by nlinarith
    linarith
  obtain ⟨gm, gm1, gm2, hm, hm1, hmc, hm1c, hodem, hmnz, hmlim, hmb⟩ :=
    recessive_exists (a := a) (lam := z - a) (X₁ := 1 / 2) ha0 (by norm_num) (by linarith)
      hsec48 hlam0
  have hrec : recU1 a (z - a) = gm1 1 / gm 1 :=
    recU1_eq (by linarith) hsec48 hm hm1 (fun x hx => hodem x (by linarith))
      (fun x _ => hmnz x) (fun x hx => hmb x (by linarith))
  refine ⟨gm, gm1, gm2, hm, hm1, hmc, hm1c, hodem, hmnz, hmlim, hrec, fun x hx => ?_⟩
  have h1 := hmb x hx
  have h2 := norm_rootVm_add_ax_sqrt ha0 hsec48 (by linarith : 0 ≤ x)
  have h12 : 12 / x ≤ 24 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hsz : 24 ≤ √‖z‖ := by
    have : (24 : ℝ) ^ 2 ≤ ‖z‖ := by nlinarith
    calc (24 : ℝ) = √(24 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √‖z‖ := Real.sqrt_le_sqrt this
  have hsz2 : √‖z - (a : ℂ)‖ ≤ 7 / 4 * √‖z‖ := by
    have h1' : √‖z - (a : ℂ)‖ ≤ √(2 * ‖z‖) := Real.sqrt_le_sqrt hza_hi
    rw [Real.sqrt_mul (by norm_num)] at h1'
    have h2' : √(2 : ℝ) ≤ 7 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg ‖z‖]
  have e : gm1 x / gm x + ((a * x : ℝ) : ℂ) =
      (gm1 x / gm x - rootVm a (z - a) x) + (rootVm a (z - a) x + ((a * x : ℝ) : ℂ)) := by ring
  rw [e]
  have := (norm_add_le _ _).trans (add_le_add (h1.trans h12) h2)
  linarith

end RecessiveSector

/-! ### Sharp main-term bound, exact `L¹` source bound, `idealSol` helpers, and exact Robin identity -/

section SharpHelpers

/-- **Sharp main-term bound**: replacing `A ≤ 2` by `A ≤ 2 uVec` eliminates the `√(2Z)` factor
in `main_term_bound`. -/
theorem main_term_bound_sharp {Z D s : ℝ} {f h w W₀ : ℝ → ℂ} {A B : ℝ → ℝ} (hZ : 0 ≤ Z)
    (hf : Continuous f) (hh : Continuous h) (hw : Continuous w) (hW₀ : Continuous W₀)
    (hA : Continuous A) (hB : Continuous B) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hAw : ∀ t ∈ Icc (-Z) Z, |A t - uVec t| ≤ s * uVec t)
    (hBw : ∀ t ∈ Icc (-Z) Z, |B t - uVec t| ≤ s * uVec t)
    (hA2 : ∀ t ∈ Icc (-Z) Z, 0 ≤ A t ∧ A t ≤ 2 * uVec t)
    (hD : ∀ t ∈ Icc (-Z) Z, ‖w t - W₀ t‖ ≤ D)
    (hW₀rep : ∀ η ∈ Icc (-Z) Z, W₀ η = ∫ t in (-Z)..Z, (R0 η t : ℂ) * ((B t : ℂ) * h t)) :
    ‖(∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * w η)) -
        ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t‖ ≤
      2 * D * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) +
        9 * s * Crho * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) *
          Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
  have hZZ : -Z ≤ Z := by linarith
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD 0 ⟨by linarith, hZ⟩)
  have hA2' : ∀ t ∈ Icc (-Z) Z, 0 ≤ A t ∧ A t ≤ 2 := fun t ht =>
    ⟨(hA2 t ht).1, (hA2 t ht).2.trans (by linarith [uVec_le_one t])⟩
  have hbase := main_term_bound (Z := Z) (D := 0) (s := s) (f := f) (h := h) (w := W₀) (W₀ := W₀)
    (A := A) (B := B) hZ hf hh hW₀ hW₀ hA hB hs0 hs1 hAw hBw hA2'
    (fun t _ => by rw [sub_self, norm_zero]) hW₀rep
  simp only [mul_zero, zero_mul, zero_add] at hbase
  have hc1 : Continuous fun η => (A η : ℂ) * (conj (f η) * w η) :=
    (Complex.continuous_ofReal.comp hA).mul ((Complex.continuous_conj.comp hf).mul hw)
  have hc2 : Continuous fun η => (A η : ℂ) * (conj (f η) * W₀ η) :=
    (Complex.continuous_ofReal.comp hA).mul ((Complex.continuous_conj.comp hf).mul hW₀)
  have hdiff : (∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * w η)) -
      ∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * W₀ η) =
      ∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * (w η - W₀ η)) := by
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun η _ => ?_
    ring
  have hfirst : ‖∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * (w η - W₀ η))‖ ≤
      2 * D * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) := by
    have hpt : ∀ η ∈ Icc (-Z) Z,
        ‖(A η : ℂ) * (conj (f η) * (w η - W₀ η))‖ ≤ (2 * D) * (uVec η * ‖f η‖) := by
      intro η hη
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hA2 η hη).1]
      calc A η * (‖f η‖ * ‖w η - W₀ η‖)
          ≤ (2 * uVec η) * (‖f η‖ * D) :=
            mul_le_mul (hA2 η hη).2 (mul_le_mul_of_nonneg_left (hD η hη) (norm_nonneg _))
              (by positivity) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        _ = (2 * D) * (uVec η * ‖f η‖) := by ring
    calc ‖∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * (w η - W₀ η))‖
        ≤ ∫ η in (-Z)..Z, (2 * D) * (uVec η * ‖f η‖) := by
          refine (intervalIntegral.norm_integral_le_integral_norm hZZ).trans ?_
          refine intervalIntegral.integral_mono_on hZZ ?_ ?_ hpt
          · exact (continuous_norm.comp ((Complex.continuous_ofReal.comp hA).mul
              ((Complex.continuous_conj.comp hf).mul (hw.sub hW₀)))).intervalIntegrable _ _
          · exact (continuous_const.mul (continuous_uVec.mul (continuous_norm.comp hf))).intervalIntegrable _ _
      _ = (2 * D) * ∫ η in (-Z)..Z, uVec η * ‖f η‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ (2 * D) * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_uVec_norm_le hZ hf) (by positivity)
  have hsplit : (∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * w η)) -
      ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t =
      (∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * (w η - W₀ η))) +
      ((∫ η in (-Z)..Z, (A η : ℂ) * (conj (f η) * W₀ η)) -
        ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t) := by
    rw [← hdiff]; ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hfirst hbase)

/-- **Exact `L¹` bound for a gauge source on the window `[x_c, x_Z]`**:
`∫_{[x_c, x_Z]} e^{-ax²/4} ‖gaugeSrc f x‖ ≤ 2 √P ‖f‖_{L²(-Z, Z)}`, with no `√Z` factor. -/
lemma gaugeSrc_L1_le {a ν P c₀ Z : ℝ} {F : ℝ → ℝ} (hP : 0 < P) (hZ : 0 ≤ Z)
    (hxc : 0 < xof P c₀ (-Z)) (hFc : Continuous F)
    (hr : ∀ η ∈ Icc (-Z) Z, rG ν P c₀ F η ≤ 2 * uVec η)
    {f : ℝ → ℂ} (hf : Continuous f) (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0) :
    ∫ x in Icc (xof P c₀ (-Z)) (xof P c₀ Z),
        Real.exp (-(a * x ^ 2) / 4) * ‖gaugeSrc a ν P c₀ F f x‖ ≤
      2 * Real.sqrt P * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) := by
  have hZZ : -Z ≤ Z := by linarith
  have hxcZ : xof P c₀ (-Z) ≤ xof P c₀ Z := by
    unfold xof
    have := div_le_div_of_nonneg_right (show -Z - c₀ ≤ Z - c₀ by linarith) hP.le
    linarith
  have hvan : ∀ x, x ∉ Icc (xof P c₀ (-Z)) (xof P c₀ Z) →
      Real.exp (-(a * x ^ 2) / 4) * ‖gaugeSrc a ν P c₀ F f x‖ = 0 := fun x hx => by
    rw [gaugeSrc_vanish hP hfs hx, norm_zero, mul_zero]
  have hsub : Icc (xof P c₀ (-Z)) (xof P c₀ Z) ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hxc hx.1
  have hdiff : ∀ x ∈ Ioi 0 \ Icc (xof P c₀ (-Z)) (xof P c₀ Z),
      Real.exp (-(a * x ^ 2) / 4) * ‖gaugeSrc a ν P c₀ F f x‖ = 0 := fun x hx => hvan x hx.2
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hdiff,
    setIntegral_Ioi_xof_real hP hZ hxc hvan]
  have hpt : ∀ η ∈ Icc (-Z) Z,
      Real.exp (-(a * xof P c₀ η ^ 2) / 4) * ‖gaugeSrc a ν P c₀ F f (xof P c₀ η)‖ =
        P * Real.sqrt P * (rG ν P c₀ F η * ‖f η‖) := by
    intro η _
    rw [gaugeSrc_xof hP, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt P * Real.exp (a * xof P c₀ η ^ 2 / 4))]
    have hE : Real.exp (-(a * xof P c₀ η ^ 2) / 4) * Real.exp (a * xof P c₀ η ^ 2 / 4) = 1 := by
      rw [← Real.exp_add, show -(a * xof P c₀ η ^ 2) / 4 + a * xof P c₀ η ^ 2 / 4 = 0 by ring,
        Real.exp_zero]
    unfold rG
    calc Real.exp (-(a * xof P c₀ η ^ 2) / 4) *
          (Real.sqrt (ν⁻¹ * F (xof P c₀ η)) *
            (Real.sqrt P * Real.exp (a * xof P c₀ η ^ 2 / 4) * ‖f η‖))
        = (Real.exp (-(a * xof P c₀ η ^ 2) / 4) * Real.exp (a * xof P c₀ η ^ 2 / 4)) *
            (Real.sqrt (ν⁻¹ * F (xof P c₀ η)) * Real.sqrt P * ‖f η‖) := by ring
      _ = Real.sqrt (ν⁻¹ * F (xof P c₀ η)) * Real.sqrt P * ‖f η‖ := by rw [hE, one_mul]
      _ = P * Real.sqrt P * (Real.sqrt (ν⁻¹ * F (xof P c₀ η)) / P * ‖f η‖) := by
            field_simp
  have hcongr : ∫ η in (-Z)..Z,
        Real.exp (-(a * xof P c₀ η ^ 2) / 4) * ‖gaugeSrc a ν P c₀ F f (xof P c₀ η)‖ =
      P * Real.sqrt P * ∫ η in (-Z)..Z, rG ν P c₀ F η * ‖f η‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun η hη => ?_
    rw [uIcc_of_le hZZ] at hη
    exact hpt η hη
  rw [hcongr]
  have hmono : ∫ η in (-Z)..Z, rG ν P c₀ F η * ‖f η‖ ≤
      2 * ∫ η in (-Z)..Z, uVec η * ‖f η‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hZZ
      (((continuous_rG hFc).mul (continuous_norm.comp hf)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_uVec.mul (continuous_norm.comp hf))).intervalIntegrable _ _)
      fun η hη => ?_
    calc rG ν P c₀ F η * ‖f η‖ ≤ (2 * uVec η) * ‖f η‖ :=
          mul_le_mul_of_nonneg_right (hr η hη) (norm_nonneg _)
      _ = 2 * (uVec η * ‖f η‖) := by ring
  have hle : 1 / P * (P * Real.sqrt P * ∫ η in (-Z)..Z, rG ν P c₀ F η * ‖f η‖) =
      Real.sqrt P * ∫ η in (-Z)..Z, rG ν P c₀ F η * ‖f η‖ := by field_simp
  rw [hle]
  calc Real.sqrt P * ∫ η in (-Z)..Z, rG ν P c₀ F η * ‖f η‖
      ≤ Real.sqrt P * (2 * ∫ η in (-Z)..Z, uVec η * ‖f η‖) :=
        mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt P * (2 * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (integral_uVec_norm_le hZ hf) (by norm_num))
          (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt P * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) := by ring

/-- Scaling of `idealSol`: `idealSol (c • s) L R η = c * idealSol s L R η`. -/
lemma idealSol_const_mul (c : ℂ) (s : ℝ → ℂ) (L R η : ℝ) :
    idealSol (fun t => c * s t) L R η = c * idealSol s L R η := by
  unfold idealSol zeroGreenL zeroGreenR
  have h1 : (∫ t in L..η, (uMinus t : ℂ) * (c * s t)) =
      c * ∫ t in L..η, (uMinus t : ℂ) * s t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have h2 : (∫ t in η..R, (innerTheta t : ℂ) * (c * s t)) =
      c * ∫ t in η..R, (innerTheta t : ℂ) * s t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [h1, h2]; ring

/-- Extending the right support endpoint of `idealSol` does not change its value when `s` vanishes
beyond `Y`. -/
lemma idealSol_supp_extend {L Y Z : ℝ} (hLY : L ≤ Y) (hYZ : Y ≤ Z) {s : ℝ → ℂ} (hs : Continuous s)
    (hsupp : ∀ t, t ∉ Icc L Y → s t = 0) (η : ℝ) :
    idealSol s L Y η = idealSol s L Z η := by
  have hsuppZ : ∀ t, t ∉ Icc L Z → s t = 0 := fun t ht =>
    hsupp t (fun h => ht ⟨h.1, h.2.trans hYZ⟩)
  rw [idealSol_eq_integral hsupp hLY hs η, idealSol_eq_integral hsuppZ (hLY.trans hYZ) hs η]

/-- `L²`-integrable bound for `(1 + |t|) * uVec t` on `[-Z, Z]` (no `Z` growth). -/
lemma integral_abs_uVec_norm_le {Z : ℝ} (hZ : 0 ≤ Z) {h : ℝ → ℂ} (hh : Continuous h) :
    ∫ t in (-Z)..Z, (1 + |t|) * uVec t * ‖h t‖ ≤
      Real.sqrt (Crho + 40 * Cplus) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
  have hZZ : -Z ≤ Z := by linarith
  have hCS := integral_mul_le_sqrt (k := fun t => (1 + |t|) * uVec t) (F := fun t => ‖h t‖) hZZ
    ((continuous_const.add continuous_abs).mul continuous_uVec).continuousOn
    (continuous_norm.comp hh).continuousOn
    (fun t _ => mul_nonneg (by linarith [abs_nonneg t]) (Real.sqrt_nonneg _))
    (fun _ _ => norm_nonneg _)
  refine hCS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  -- Split `[-Z, Z]` into `[-Z, 0]` (bounded by `Crho`) and `[0, Z]` (bounded by `40 Cplus`).
  have hc : Continuous fun t => ((1 + |t|) * uVec t) ^ 2 :=
    (((continuous_const.add continuous_abs).mul continuous_uVec).pow 2)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-Z) 0) (hc.intervalIntegrable 0 Z)]
  apply add_le_add
  · have hle : ∫ t in (-Z)..0, ((1 + |t|) * uVec t) ^ 2 ≤ ∫ t in (-Z)..0, gW t ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
        ((continuous_gW.pow 2).intervalIntegrable _ _) fun t ht => ?_
      have hneg : |t| = -t := abs_of_nonpos ht.2
      have hmax : max (-t) 0 = -t := max_eq_left (by linarith [ht.2])
      unfold gW; rw [hneg, hmax]; ring_nf; exact le_rfl
    have hsub : ∫ t in (-Z)..0, gW t ^ 2 ≤ ∫ t in (-Z)..Z, gW t ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hZZ]
      exact setIntegral_mono_set ((continuous_gW.pow 2).integrableOn_Ioc)
        (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc_right hZ))
    exact (hle.trans hsub).trans (integral_gW_sq_le hZ)
  · have hpt : ∀ t ∈ Icc (0 : ℝ) Z, ((1 + |t|) * uVec t) ^ 2 ≤ 8 * Cplus * Real.exp (-(t / 5)) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      rw [abs_of_nonneg ht0, mul_pow]
      have hu2 : uVec t ^ 2 = innerQ t * innerTheta t :=
        Real.sq_sqrt (mul_nonneg (innerQ_pos' t).le (innerTheta_pos t).le)
      rw [hu2]
      have h1t : (1 + t) ^ 2 ≤ 16 * Real.exp (t / 2) := by
        have h1 : 1 + t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
        have h2 : 1 + t ≤ 4 * Real.exp (t / 4) := by linarith
        have h3 := pow_le_pow_left₀ (by linarith) h2 2
        have h4 : (4 * Real.exp (t / 4)) ^ 2 = 16 * Real.exp (t / 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 1; norm_num; congr 1; push_cast; ring
        linarith
      have hth := innerTheta_le_exp ht0
      have hq := innerQ_le_half t
      have hC0 : 0 ≤ Cplus := Cplus_pos.le
      have hqt : innerQ t * innerTheta t ≤ (1 / 2) * (Cplus * Real.exp (-(t / √2))) :=
        mul_le_mul hq hth (innerTheta_pos t).le (by norm_num)
      have hexp : Real.exp (t / 2) * Real.exp (-(t / √2)) ≤ Real.exp (-(t / 5)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq2 : √2 ≤ 10 / 7 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hinv : 7 / 10 ≤ 1 / √2 := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        have ht7 : 7 / 10 * t ≤ t / √2 := by
          rw [show t / √2 = (1 / √2) * t by ring]
          exact mul_le_mul_of_nonneg_right hinv ht0
        linarith
      calc (1 + t) ^ 2 * (innerQ t * innerTheta t)
          ≤ (16 * Real.exp (t / 2)) * ((1 / 2) * (Cplus * Real.exp (-(t / √2)))) :=
            mul_le_mul h1t hqt (mul_nonneg (innerQ_pos' t).le (innerTheta_pos t).le) (by positivity)
        _ = 8 * Cplus * (Real.exp (t / 2) * Real.exp (-(t / √2))) := by ring
        _ ≤ 8 * Cplus * Real.exp (-(t / 5)) := mul_le_mul_of_nonneg_left hexp (by positivity)
    have hint_exp : ∫ t in (0 : ℝ)..Z, Real.exp (-(t / 5)) = 5 * (1 - Real.exp (-(Z / 5))) := by
      have hF : ∀ t ∈ uIcc (0 : ℝ) Z,
          HasDerivAt (fun s => -5 * Real.exp (-(s / 5))) (Real.exp (-(t / 5))) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => -(s / 5)) (-(1 / 5)) t := by
          have h := ((hasDerivAt_id t).div_const 5).neg
          convert h using 1
          ext s; simp
        have h2 := (h1.exp).const_mul (-5 : ℝ)
        convert h2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((Real.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _)]
      simp; ring
    have hle : ∫ t in (0 : ℝ)..Z, ((1 + |t|) * uVec t) ^ 2 ≤
        ∫ t in (0 : ℝ)..Z, 8 * Cplus * Real.exp (-(t / 5)) :=
      intervalIntegral.integral_mono_on hZ (hc.intervalIntegrable _ _)
        ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _) hpt
    calc ∫ t in (0 : ℝ)..Z, ((1 + |t|) * uVec t) ^ 2
        ≤ 8 * Cplus * ∫ t in (0 : ℝ)..Z, Real.exp (-(t / 5)) := by
          rwa [intervalIntegral.integral_const_mul] at hle
      _ = 8 * Cplus * (5 * (1 - Real.exp (-(Z / 5)))) := by rw [hint_exp]
      _ ≤ 8 * Cplus * 5 := by
          have := Real.exp_pos (-(Z / 5)); have := Cplus_pos.le; nlinarith
      _ = 40 * Cplus := by ring

/-- Exact cold Robin identity for `ouRepD` from `dEta_robin`: zero cold Robin defect. -/
lemma sector_dEta_robin_eq {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (N : Native) (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)
    {Z : ℝ} (hb : 0 ≤ N.xx (-Z)) (u : ouDomain ha)
    {g : Lp ℂ 2 (ouMeasure a)} {G₀ : ℝ → ℂ}
    (heq : N.z • (u : Lp ℂ 2 (ouMeasure a)) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) (hsupp : ∀ t, t ≤ N.xx (-Z) → G₀ t = 0)
    {gc gc1 gc2 : ℝ → ℂ} (hgc : ∀ x, HasDerivAt gc (gc1 x) x)
    (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((N.μ - V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgb : gc (N.xx (-Z)) ≠ 0)
    (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
      ((a * N.xx (-Z) / (2 * ν) : ℝ) : ℂ)) / N.P) :
    ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) (N.xx (-Z)) =
      (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) + ((a * N.xx (-Z) / ν : ℝ) : ℂ)) *
        ouRep ha (u : Lp ℂ 2 (ouMeasure a)) (N.xx (-Z)) := by
  have hr := dEta_robin N ha hν1 hν2 V hV hK0 hK hb u heq hG hsupp hgc hgc1 hode hneu hgb hθ
  simp only [dEta, wEta, flatD, flatW, hθ] at hr
  have hgβ : 2 * gβ a ν * N.xx (-Z) = a * N.xx (-Z) / (2 * ν) := by unfold gβ; ring
  rw [hgβ] at hr
  have hP0 : (N.P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr N.hP.ne'
  have hE0 : (Real.exp (-(gβ a ν * N.xx (-Z) ^ 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have h1 : (Real.exp (-(gβ a ν * N.xx (-Z) ^ 2)) : ℂ) *
      (ouRepD ha u (N.xx (-Z)) - ((a * N.xx (-Z) / (2 * ν) : ℝ) : ℂ) * ouRep ha (u : _) (N.xx (-Z))) =
      (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) + ((a * N.xx (-Z) / (2 * ν) : ℝ) : ℂ)) *
        ((Real.exp (-(gβ a ν * N.xx (-Z) ^ 2)) : ℂ) * ouRep ha (u : _) (N.xx (-Z))) := by
    have hmul := congrArg (fun w => w * (N.P : ℂ)) hr
    have hdivL : ∀ x : ℂ, x / (N.P : ℂ) * (N.P : ℂ) = x := fun x => div_mul_cancel₀ x hP0
    have hdivR : ∀ x y : ℂ, x / (N.P : ℂ) * y * (N.P : ℂ) = x * y := fun x y => by
      rw [mul_right_comm, div_mul_cancel₀ x hP0]
    rw [hdivL, hdivR] at hmul
    exact hmul
  have h2 : ouRepD ha u (N.xx (-Z)) -
      ((a * N.xx (-Z) / (2 * ν) : ℝ) : ℂ) * ouRep ha (u : _) (N.xx (-Z)) =
      (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) + ((a * N.xx (-Z) / (2 * ν) : ℝ) : ℂ)) *
        ouRep ha (u : _) (N.xx (-Z)) := by
    apply mul_left_cancel₀ hE0
    linear_combination h1
  have hhalf : ((a * N.xx (-Z) / (2 * ν) : ℝ) : ℂ) + ((a * N.xx (-Z) / (2 * ν) : ℝ) : ℂ) =
      ((a * N.xx (-Z) / ν : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  linear_combination h2 + ouRep ha (u : Lp ℂ 2 (ouMeasure a)) (N.xx (-Z)) * hhalf

end SharpHelpers

/-! ### Sector block hypotheses, error constants, block estimate, and operator-norm reduction -/

section SectorOpNorm

/-- **The hypotheses of the coupled sector block estimate** at cut `Z` and source support `Y`
(`0 ≤ Y ≤ Z`) for a `CoupledProfile` with `CutRows` data `C`. -/
structure SectorBlockHyp (a ν μ P c₀ Z Y δ εE : ℝ) (z : ℂ) (E F : ℝ → ℝ) (C : CutRows a) : Prop where
  ha : 800 ≤ a
  hν1 : 1 / 2 ≤ ν
  hν2 : ν < 1
  hμ0 : 0 ≤ μ
  hμ1 : μ ≤ 1
  hP : 1 ≤ P
  hZ : 21 ≤ Z
  hY0 : 0 ≤ Y
  hYZ : Y ≤ Z
  hc₀ : |c₀| + 1 ≤ Z
  hZP : 4 * Z ≤ P
  hτP : 18 * a * Z ≤ P
  hLPz : 8 * (8 * √‖z‖ + a) * Z ≤ P
  hδ0 : 0 ≤ δ
  hδ : δ ≤ 1 / 4
  hEc : Continuous E
  hE0 : ∀ x, 0 ≤ E x
  hEb : ∀ x, E x ≤ ν * P ^ 2 * (1 / 2)
  hFc : Continuous F
  hF0 : ∀ x, 0 ≤ F x
  hq : ∀ η ∈ Icc (-Z) Z, |E (xof P c₀ η) / (ν * P ^ 2) - innerQ η| ≤ δ * innerQ η
  hw : ∀ η ∈ Icc (-Z) Z, |Real.sqrt (ν⁻¹ * F (xof P c₀ η)) / P - uVec η| ≤ δ * uVec η
  hεE0 : 0 ≤ εE
  hεE1 : εE ≤ 1
  hcold : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), E x ≤ εE
  -- identification with `CutRows`
  hCN_P : C.N.P = P
  hCN_c₀ : C.N.c₀ = c₀
  hCN_a : C.N.a = a
  hCN_ν : C.N.ν = ν
  hCN_μ : C.N.μ = μ
  hCN_z : C.N.z = z
  hCN_ch : C.N.ch = 1 / 400
  hCZ : C.Z = Z
  hCε : C.εE = εE
  hCN_q : ∀ t, C.N.q t = E (max (1 + (t - c₀) / P) 0) / (ν * P ^ 2)
  hCD_V : ∀ x, C.D.V x = μ - E x
  hCD_ν : C.D.ν = ν
  hCN_σ : C.N.σ ≤ 1 / 192
  hR_sec : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖
  hhaP : 4 * C.N.a ≤ C.N.γ * C.N.P
  hθn : ‖C.N.θc‖ ≤ 37 * (√‖z‖ / P)
  hgc_c : Continuous C.gc
  hgc1_c : Continuous C.gc1
  hgc_ode : ∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * C.gc2 x + ((a * x : ℝ) : ℂ) * C.gc1 x -
    (coldE E (xof P c₀ (-Z)) x : ℂ) * C.gc x = (z - ((a + μ : ℝ) : ℂ)) * C.gc x

namespace SectorBlockHyp

variable {a ν μ P c₀ Z Y δ εE : ℝ} {z : ℂ} {E F : ℝ → ℝ} {C : CutRows a}
  (B : SectorBlockHyp a ν μ P c₀ Z Y δ εE z E F C)
include B

lemma ha0 : 0 < a := by linarith [B.ha]
lemma hP0 : 0 < P := lt_of_lt_of_le one_pos B.hP
lemma hν0 : 0 < ν := by linarith [B.hν1]
lemma hZ0 : 0 ≤ Z := by linarith [B.hZ]
lemma hZZ : -Z ≤ Z := by linarith [B.hZ]

lemma xc_ge : 1 / 2 ≤ xof P c₀ (-Z) := by
  unfold xof
  have : -(1 / 2 : ℝ) ≤ (-Z - c₀) / P := by
    rw [le_div_iff₀ B.hP0]; linarith [B.hZP, B.hc₀, le_abs_self c₀]
  linarith

lemma xc_ge34 : 3 / 4 ≤ xof P c₀ (-Z) := by
  unfold xof
  have : -(1 / 4 : ℝ) ≤ (-Z - c₀) / P := by
    rw [le_div_iff₀ B.hP0]
    have := le_abs_self c₀
    nlinarith [B.hτP, B.ha, B.hc₀, B.hZ]
  linarith

lemma xc_pos : 0 < xof P c₀ (-Z) := by linarith [B.xc_ge]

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
    rw [div_le_iff₀ B.hP0]; linarith [B.hZP, B.hc₀, neg_abs_le c₀]
  linarith

lemma one_sub_xc : 1 - xof P c₀ (-Z) ≤ (Z + |c₀|) / P := by
  unfold xof
  have : 1 - (1 + (-Z - c₀) / P) = (Z + c₀) / P := by field_simp; ring
  rw [this]
  exact div_le_div_of_nonneg_right (by linarith [le_abs_self c₀]) B.hP0.le

lemma xof_mono {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) : xof P c₀ η₁ ≤ xof P c₀ η₂ := by
  unfold xof
  have := div_le_div_of_nonneg_right (sub_le_sub_right h c₀) B.hP0.le
  linarith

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

lemma bExp_nonneg : 0 ≤ bExp a ν := by
  unfold bExp; have := B.hν0; have := B.ha0
  exact div_nonneg (mul_nonneg B.ha0.le (by linarith [B.hν2])) (by linarith)

lemma bExp_le : bExp a ν ≤ a / 4 := by
  unfold bExp; rw [div_le_iff₀ (by linarith [B.hν0])]
  have := mul_nonneg B.ha0.le (by linarith [B.hν1] : (0 : ℝ) ≤ 2 * ν - 1); nlinarith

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
  have hmain : bExp a ν * (x ^ 2 - xc ^ 2) ≤ 3 * a * Z / (2 * P) :=
    calc bExp a ν * (x ^ 2 - xc ^ 2) ≤ (a / 4) * (6 * Z / P) :=
          mul_le_mul B.bExp_le hd1 hd0 (by linarith [B.ha0])
      _ = 3 * a * Z / (2 * P) := by ring
  refine ⟨mul_nonneg B.bExp_nonneg hd0, hmain, hmain.trans ?_⟩
  rw [div_le_iff₀ (by linarith [B.hP0])]; linarith [B.hτP]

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
      0 ≤ wA a ν P c₀ Z F η ∧ wA a ν P c₀ Z F η ≤ 2 * uVec η := by
  obtain ⟨ht0, htT, ht1⟩ := B.tExp_bounds hη
  obtain ⟨hr0, hru, hr54, -⟩ := B.rG_bounds hη
  unfold wA
  set t := tExp a ν P c₀ Z η; set r := rG ν P c₀ F η; set u := uVec η
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hE2 : Real.exp t ≤ 1 + 2 * t := by linarith [exp_sub_one_le_two_mul ht0 (by linarith)]
  have hδ := B.hδ
  have key : |Real.exp t * r - u| ≤ Real.exp t * |r - u| + (Real.exp t - 1) * u := by
    have e : Real.exp t * r - u = Real.exp t * (r - u) + (Real.exp t - 1) * u := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos t),
      abs_of_nonneg (mul_nonneg (by linarith [Real.one_le_exp ht0]) hu0)]
  refine ⟨key.trans ?_, mul_nonneg (Real.exp_pos t).le hr0, ?_⟩
  · have h1 : Real.exp t * |r - u| ≤ (1 + 2 * t) * (δ * u) :=
      mul_le_mul hE2 hru (abs_nonneg _) (by linarith)
    have h2 : (Real.exp t - 1) * u ≤ 2 * t * u := mul_le_mul_of_nonneg_right (by linarith) hu0
    have h3 : t * δ * u ≤ t * (1 / 4) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ ht0) hu0
    have h4 : t * u ≤ 3 * a * Z / (2 * P) * u := mul_le_mul_of_nonneg_right htT hu0
    have h5 : 0 ≤ a * Z / P * u := by have := B.ha0; have := B.hZ0; have := B.hP0; positivity
    have e : (9 * a * Z / (2 * P) + δ) * u - (δ * u + 5 / 2 * (3 * a * Z / (2 * P) * u)) =
        3 / 4 * (a * Z / P * u) := by ring
    have e2 : (1 + 2 * t) * (δ * u) + 2 * t * u = δ * u + 2 * (t * δ * u) + 2 * (t * u) := by ring
    nlinarith
  · calc Real.exp t * r ≤ (1 + 2 * (1 / 12)) * (5 / 4 * u) :=
          mul_le_mul (by linarith) hr54 hr0 (by norm_num)
      _ ≤ 2 * u := by nlinarith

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

lemma fW_left (u : ℝ → ℂ) :
    fW a ν P c₀ (Kn a ν P c₀ Z) u (-Z) =
      ((ν * Real.sqrt P * Real.exp (-(a * xof P c₀ (-Z) ^ 2) / 4) : ℝ) : ℂ) * u (xof P c₀ (-Z)) := by
  have ht : tExp a ν P c₀ Z (-Z) = 0 := by unfold tExp; ring
  unfold fW
  rw [Kn_natW B.hν0, ht, neg_zero, Real.exp_zero, mul_one]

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
  have hG0 : ∀ x, x ≤ xof P c₀ (-Z) → G x = 0 := by
    intro x hx
    have hs : gaugeSrc a ν P c₀ F f x = 0 := by
      unfold gaugeSrc
      rw [hfv _ ?_, mul_zero, mul_zero]
      intro hm
      have : c₀ + P * (x - 1) ≤ -Z := by
        unfold xof at hx
        have : x - 1 ≤ (-Z - c₀) / P := by linarith
        rw [le_div_iff₀ hP] at this; linarith
      linarith [hm.1]
    simp only [hG, hs, map_zero, mul_zero]
  have hvan : ∀ x, x ∉ Icc (xof P c₀ (-Z)) (xof P c₀ Z) → G x = 0 := by
    intro x hx; simp only [hG]; rw [gaugeSrc_vanish hP hfs hx]; simp
  have h1 : ∫ x in Ioi (xof P c₀ (-Z)), G x = ∫ x, G x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hG0 x (not_lt.mp hx)
  have h2 : ∫ x in Ioi 0, G x = ∫ x, G x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hG0 x (by linarith [not_lt.mp (show ¬ (0 < x) from hx), B.xc_pos])
  rw [h1, ← h2, setIntegral_Ioi_xof hP B.hZ0 B.xc_pos hvan, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun η _ => ?_
  simp only [hG]; rw [gaugeSrc_xof hP]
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
    (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ 8 * √‖z‖)
    {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    ‖gY a gm (xof P c₀ η) / gY a gm (xof P c₀ (-Z)) - 1‖ ≤ 4 * (8 * √‖z‖ + a) * Z / P := by
  have hxc := B.xc_ge; have hxZ := B.xZ_le
  have hML : 0 ≤ 8 * √‖z‖ + a := by have := B.ha0; positivity
  obtain ⟨h1, h2, h3⟩ := B.xof_window hη
  have hr := ratio_near_one (g := gY a gm) (g1 := fun t => ((Real.exp (a * t ^ 2 / 4) : ℝ) : ℂ) *
      (gm1 t + ((a * t / 2 : ℝ) : ℂ) * gm t)) (x₀ := xof P c₀ (-Z)) (x₁ := xof P c₀ Z)
    (L := 8 * √‖z‖ + a) hML (fun t _ => hasDerivAt_gY hm t) (fun t _ => gY_ne hgnz t) ?_ ?_ ⟨h1, h2⟩
  · calc _ ≤ 2 * (8 * √‖z‖ + a) * (xof P c₀ η - xof P c₀ (-Z)) := hr
      _ ≤ 2 * (8 * √‖z‖ + a) * (2 * Z / P) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = 4 * (8 * √‖z‖ + a) * Z / P := by ring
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
    linarith
  · rw [B.xZ_sub_xc]
    rw [show (8 * √‖z‖ + a) * (2 * Z / P) = 2 * (8 * √‖z‖ + a) * Z / P by ring, div_le_iff₀ B.hP0]
    nlinarith [B.hLPz, B.hP]

lemma Af_bounds {gm gm1 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hgnz : ∀ x, gm x ≠ 0)
    (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ 8 * √‖z‖) {f : ℝ → ℂ}
    (hf : Continuous f) :
    ‖(∫ η in (-Z)..Z, (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))) /
        gY a gm (xof P c₀ (-Z))‖ ≤ 3 * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) ∧
      ‖(∫ η in (-Z)..Z, (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))) /
          gY a gm (xof P c₀ (-Z)) - ∫ t in (-Z)..Z, conj (f t) * (uVec t : ℂ)‖ ≤
        (6 * (8 * √‖z‖ + a) * Z / P + δ) * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) := by
  have hZ0 := B.hZ0; have hZZ := B.hZZ
  set gc := gY a gm (xof P c₀ (-Z))
  set k : ℝ → ℂ := fun η => (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) / gc) with hk
  have hkc : Continuous k := (Complex.continuous_ofReal.comp (continuous_rG B.hFc)).mul
    (((continuous_gY hm).comp continuous_xof).div_const _)
  have hAf : (∫ η in (-Z)..Z, (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))) / gc =
      ∫ η in (-Z)..Z, k η * conj (f η) := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun η _ => ?_
    simp only [hk]; ring
  have hML : 4 * (8 * √‖z‖ + a) * Z / P ≤ 1 / 2 := by
    rw [div_le_iff₀ B.hP0]; linarith [B.hLPz]
  have hpt : ∀ η ∈ Icc (-Z) Z, ‖k η‖ ≤ 2 * uVec η ∧
      ‖k η - (uVec η : ℂ)‖ ≤ (6 * (8 * √‖z‖ + a) * Z / P + δ) * uVec η := by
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
      have h1 : rG ν P c₀ F η * ‖ρ - 1‖ ≤ (5 / 4 * uVec η) * (4 * (8 * √‖z‖ + a) * Z / P) :=
        mul_le_mul hr54 hρ (norm_nonneg _) (by positivity)
      have h1' : (5 / 4 * uVec η) * (4 * (8 * √‖z‖ + a) * Z / P) =
          5 * (8 * √‖z‖ + a) * Z / P * uVec η := by ring
      have h2 : 0 ≤ (8 * √‖z‖ + a) * Z / P * uVec η := by
        have := B.ha0; have := B.hZ0; have := B.hP0; positivity
      have h3 : (6 * (8 * √‖z‖ + a) * Z / P + δ) * uVec η =
          6 * ((8 * √‖z‖ + a) * Z / P * uVec η) + δ * uVec η := by ring
      have h4 : 5 * (8 * √‖z‖ + a) * Z / P * uVec η =
          5 * ((8 * √‖z‖ + a) * Z / P * uVec η) := by ring
      linarith
  have hcf : Continuous fun t => conj (f t) := Complex.continuous_conj.comp hf
  constructor
  · rw [hAf]
    calc ‖∫ η in (-Z)..Z, k η * conj (f η)‖
        ≤ ∫ η in (-Z)..Z, 2 * (uVec η * ‖f η‖) := by
          refine (intervalIntegral.norm_integral_le_integral_norm hZZ).trans ?_
          refine intervalIntegral.integral_mono_on hZZ
            ((continuous_norm.comp (hkc.mul hcf)).intervalIntegrable _ _)
            ((continuous_const.mul (continuous_uVec.mul (continuous_norm.comp hf))).intervalIntegrable _ _)
            fun η hη => ?_
          rw [norm_mul, Complex.norm_conj]
          calc ‖k η‖ * ‖f η‖ ≤ (2 * uVec η) * ‖f η‖ :=
                mul_le_mul_of_nonneg_right (hpt η hη).1 (norm_nonneg _)
            _ = 2 * (uVec η * ‖f η‖) := by ring
      _ = 2 * ∫ η in (-Z)..Z, uVec η * ‖f η‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_uVec_norm_le hZ0 hf) (by norm_num)
      _ ≤ 3 * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) := by
          have := Real.sqrt_nonneg (∫ t in (-Z)..Z, ‖f t‖ ^ 2); linarith
  · rw [hAf]
    have hsub : (∫ η in (-Z)..Z, k η * conj (f η)) - ∫ t in (-Z)..Z, conj (f t) * (uVec t : ℂ) =
        ∫ η in (-Z)..Z, (k η - (uVec η : ℂ)) * conj (f η) := by
      have hi1 : IntervalIntegrable (fun η => k η * conj (f η)) volume (-Z) Z :=
        (hkc.mul hcf).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => conj (f t) * (uVec t : ℂ)) volume (-Z) Z :=
        (hcf.mul (Complex.continuous_ofReal.comp continuous_uVec)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun η _ => ?_; ring
    rw [hsub]
    set Mf := 6 * (8 * √‖z‖ + a) * Z / P + δ
    have hMf0 : 0 ≤ Mf := by have := B.ha0; have := B.hZ0; have := B.hP0; have := B.hδ0; positivity
    calc ‖∫ η in (-Z)..Z, (k η - (uVec η : ℂ)) * conj (f η)‖
        ≤ ∫ η in (-Z)..Z, Mf * (uVec η * ‖f η‖) := by
          refine (intervalIntegral.norm_integral_le_integral_norm hZZ).trans ?_
          refine intervalIntegral.integral_mono_on hZZ
            ((continuous_norm.comp ((hkc.sub (Complex.continuous_ofReal.comp continuous_uVec)).mul hcf)).intervalIntegrable _ _)
            ((continuous_const.mul (continuous_uVec.mul (continuous_norm.comp hf))).intervalIntegrable _ _)
            fun η hη => ?_
          rw [norm_mul, Complex.norm_conj]
          calc ‖k η - (uVec η : ℂ)‖ * ‖f η‖ ≤ (Mf * uVec η) * ‖f η‖ :=
                mul_le_mul_of_nonneg_right (hpt η hη).2 (norm_nonneg _)
            _ = Mf * (uVec η * ‖f η‖) := by ring
      _ = Mf * ∫ η in (-Z)..Z, uVec η * ‖f η‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ Mf * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_uVec_norm_le hZ0 hf) hMf0

end SectorBlockHyp

/-! ### Sector error constants -/

/-- Upper bound for `Esc N` in terms of `(a, P, z)`: `5 ‖z‖ / P²`. -/
noncomputable def escBound (P : ℝ) (z : ℂ) : ℝ := 5 * ‖z‖ / P ^ 2

/-- Fuel comparison constant `D_sec` for the sector block (using `sector_fuel_solution_abs`). -/
noncomputable def sectorFuelD (P Z Y δ : ℝ) (z : ℂ) : ℝ :=
  (37 * (√‖z‖ / P) + Real.exp (-(Z / 2))) *
      (3 * (1 + Z) * (2 * Real.sqrt (Crho + 40 * Cplus))) * (12 * 1606 * Z) +
    Real.exp 1 * CL1act * Z ^ 2 * (3 * (2 * Real.sqrt (Crho + 40 * Cplus)) *
      ((δ + escBound P z) * (1 + Z) + (1 + escBound P z) * Real.exp (-((Z - Y) / 3))))

lemma sectorFuelD_nonneg {P Z Y δ : ℝ} {z : ℂ} (hP : 0 < P) (hZ : 0 ≤ Z) (hδ : 0 ≤ δ) :
    0 ≤ sectorFuelD P Z Y δ z := by
  have := Crho_nonneg; have := Cplus_pos.le
  unfold sectorFuelD escBound CL1act
  positivity

/-- The sector block error constant (with zero `√Z` loss in main term and hot term). -/
noncomputable def sectorBlockErr (a ν P c₀ Z Y δ εE : ℝ) (z : ℂ) : ℝ :=
  let D := sectorFuelD P Z Y δ z
  let s := 9 * a * Z / (2 * P) + δ
  let T2 := D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv
  let L1 := 2 ^ 22 * √‖z‖ * ((Z + |c₀|) / P) + 64 * Real.exp (625 / 4) * εE / ‖z‖
  (2 * D + 9 * s * Crho) +
    (L1 * (Real.sqrt Cvv + T2) * 3 +
      1536 * (T2 * 3 + Real.sqrt Cvv * (6 * (8 * √‖z‖ + a) * Z / P + δ))) +
    400 * εE * P ^ 2 / ‖z‖ ^ 2 +
    (128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ * (2 * Real.sqrt P) +
      Real.sqrt (2 * 16 ^ 2 + 2) * Real.sqrt a * (5 / 4 * P)) *
      (CL1act * Z ^ 2 / (ν * P ^ 2) * (2 * Real.sqrt P))

lemma sectorBlockErr_nonneg {a ν P c₀ Z Y δ εE : ℝ} {z : ℂ} (ha : 0 < a) (hν : 0 < ν)
    (hP : 0 < P) (hZ : 0 ≤ Z) (hδ : 0 ≤ δ) (hε : 0 ≤ εE) :
    0 ≤ sectorBlockErr a ν P c₀ Z Y δ εE z := by
  have hD := sectorFuelD_nonneg (z := z) (Y := Y) hP hZ hδ
  have := Crho_nonneg
  unfold sectorBlockErr CL1act
  positivity

/-- Sector tail error constant (`K_s = C_f = 64`, `K_n = K_f = 16 / |z|`, `C_c = 1536`). -/
noncomputable def sectorTailErr (a ρi KE T Z₁ : ℝ) (z : ℂ) : ℝ :=
  tailErrG a 64 (16 / ‖z‖) ρi KE (16 / ‖z‖) 64 T Z₁ 1536

/-! ### Sector fuel comparison, block core, and operator-norm reduction -/

set_option maxHeartbeats 2000000 in
/-- **The sector fuel comparison on `[-Z, Z]`** for a source `h` supported in `[-Y, Y]`:
`‖W(η) - idealSol (wB · h) (-Z) Z η‖ ≤ sectorFuelD · ‖h‖`. -/
theorem sector_block_fuel {a ν P c₀ Z Y δ εE : ℝ} {z : ℂ} {C : CutRows a}
    (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (B : SectorBlockHyp a ν Pr.μ P c₀ Z Y δ εE z Pr.E Pr.F C)
    (u : ouDomain ha) {h : ℝ → ℂ} (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Y) Y → h t = 0)
    {Gv : Lp ℂ 2 (ouMeasure a)}
    (huG : z • (u : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2.le Pr.Vm u = Gv)
    (hGG : (Gv : ℝ → ℂ) =ᵐ[ouMeasure a] gaugeSrc a ν P c₀ Pr.F h) :
    ∀ η ∈ Icc (-Z) Z,
      ‖fW a ν P c₀ (Kn a ν P c₀ Z) (ouRep ha (u : Lp ℂ 2 (ouMeasure a))) η -
          idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ ≤
        sectorFuelD P Z Y δ z * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
  intro η hη
  have hP0 := B.hP0; have hν0 := B.hν0; have hZ0 := B.hZ0; have hZZ := B.hZZ
  have hKpos : 0 < Kn a ν P c₀ Z := Kn_pos hν0 hP0
  set Gr := gaugeSrc a ν P c₀ Pr.F h with hGrd
  have hGrc : Continuous Gr := continuous_gaugeSrc B.hFc hh
  have hNxx : ∀ t, C.N.xx t = xof P c₀ t := fun t => by
    show 1 + (t - C.N.c₀) / C.N.P = 1 + (t - c₀) / P
    rw [B.hCN_c₀, B.hCN_P]
  have hGrs : ∀ x, x ∉ Icc (C.N.xx (-Z)) (C.N.xx Y) → Gr x = 0 := by
    intro x hx
    rw [hGrd]; unfold gaugeSrc
    rw [hhs (c₀ + P * (x - 1)) ?_, mul_zero, mul_zero]
    intro hm; apply hx; rw [hNxx, hNxx]
    constructor
    · unfold xof
      have : (-Z - c₀) / P ≤ x - 1 := by rw [div_le_iff₀ hP0]; linarith [hm.1, B.hYZ]
      linarith
    · unfold xof
      have : x - 1 ≤ (Y - c₀) / P := by rw [le_div_iff₀ hP0]; linarith [hm.2]
      linarith
  have hhq : ∀ t, -Z ≤ t → C.N.q t = (C.N.μ - Pr.Vm.f (C.N.xx t)) / (ν * C.N.P ^ 2) := by
    intro t ht
    rw [B.hCN_q t, B.hCN_μ, B.hCN_P, hNxx]
    have hx0 : 0 ≤ xof P c₀ t := le_trans B.xc_pos.le (B.xof_mono ht)
    show Pr.E (max (xof P c₀ t) 0) / (ν * P ^ 2) = (Pr.μ - (Pr.μ - Pr.E (xof P c₀ t))) / (ν * P ^ 2)
    rw [max_eq_left hx0]; ring
  have hqb : ∀ t, C.N.q t ≤ 1 / 2 := fun t => by
    rw [B.hCN_q t]
    rw [div_le_iff₀ (by positivity)]
    have := B.hEb (max (1 + (t - c₀) / P) 0)
    linarith
  have hδabs : ∀ t ∈ Icc (-Z) Z, |C.N.q t - innerQ t| ≤ δ := by
    intro t ht
    rw [B.hCN_q t]
    have hx0 : 0 ≤ xof P c₀ t := le_trans B.xc_pos.le (B.xof_mono ht.1)
    have h1 : |Pr.E (max (1 + (t - c₀) / P) 0) / (ν * P ^ 2) - innerQ t| ≤ δ * innerQ t := by
      have := B.hq t ht
      rwa [show 1 + (t - c₀) / P = xof P c₀ t from rfl, max_eq_left hx0]
    exact h1.trans (by nlinarith [innerQ_le_half t, innerQ_pos' t, B.hδ0])
  have hode_c : ∀ x ∈ Icc 0 (C.N.xx (-Z)), (ν : ℂ) * C.gc2 x + ((a * x : ℝ) : ℂ) * C.gc1 x -
      ((C.N.μ - Pr.Vm.f x : ℝ) : ℂ) * C.gc x = (C.N.z - ((a + C.N.μ : ℝ) : ℂ)) * C.gc x := by
    intro x hx
    have hx' : x ∈ Icc 0 (C.N.xx (-C.Z)) := by rwa [B.hCZ]
    have h1 := C.hode x hx'
    rw [B.hCD_V x, B.hCD_ν] at h1
    exact h1
  have hcutZ : C.N.Cut Z := by rw [← B.hCZ]; exact C.hc
  have haZ' : 2 * C.N.a * Z ≤ C.N.P := by rw [← B.hCZ]; exact C.haZ
  have hgb' : C.gc (C.N.xx (-Z)) ≠ 0 := by rw [← B.hCZ]; exact C.hgb
  have hθ' : C.N.θc = (C.gc1 (C.N.xx (-Z)) / C.gc (C.N.xx (-Z)) +
      ((a * C.N.xx (-Z) / (2 * ν) : ℝ) : ℂ)) / C.N.P := by
    have h := C.hθ
    rw [B.hCZ, B.hCD_ν] at h
    exact h
  have hsol := sector_fuel_solution_abs C.N ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound
    B.hCN_a B.hCN_ν hhq hcutZ B.hhaP haZ' hqb hδabs B.hY0 B.hYZ u
    (by rw [B.hCN_z]; exact huG) hGG hGrc hGrs C.hgc C.hgc1 hode_c C.hneu hgb' hθ' hη
  rw [Ctr_of_ch B.hCN_ch, CL1_of_ch B.hCN_ch] at hsol
  -- scale by `K = Kn a ν P c₀ Z`
  set K := Kn a ν P c₀ Z with hKd
  have hKw : ((K : ℝ) : ℂ) * wEta ha ν C.N (u : Lp ℂ 2 (ouMeasure a)) η =
      fW a ν P c₀ K (ouRep ha (u : Lp ℂ 2 (ouMeasure a))) η := by
    unfold wEta flatW fW natW gβ
    rw [hNxx]
    push_cast; ring_nf
  have hKf : (fun t => ((K : ℝ) : ℂ) * fEta a ν C.N Gr t) =
      fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t := by
    funext t
    have h1 : ((K : ℝ) : ℂ) * fEta a ν C.N Gr t = fσ a ν P c₀ K Gr t := by
      unfold fEta fσ natW gβ
      rw [hNxx, B.hCN_P]
      have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
      have hPC : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0.ne'
      push_cast; field_simp
    rw [h1, hGrd, hKd, fσ_gauge hν0 hP0 t]
  have hσc : Continuous fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t :=
    (Complex.continuous_ofReal.comp (continuous_wB B.hFc)).mul hh
  have hσsY : ∀ t, t ∉ Icc (-Z) Y → (wB a ν P c₀ Z Pr.F t : ℂ) * h t = 0 := fun t ht => by
    by_cases hY : t ∈ Icc (-Y) Y
    · exfalso; exact ht ⟨by linarith [hY.1, B.hYZ], hY.2⟩
    · rw [hhs t hY, mul_zero]
  have hKideal : idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η =
      ((K : ℝ) : ℂ) * idealSol (fEta a ν C.N Gr) (-Z) Y η := by
    rw [← idealSol_supp_extend (by linarith [B.hZ0, B.hY0]) B.hYZ hσc hσsY η,
      ← idealSol_const_mul, hKf]
  have hnorm_eq : ‖fW a ν P c₀ K (ouRep ha (u : Lp ℂ 2 (ouMeasure a))) η -
      idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ =
      K * ‖idealSol (fEta a ν C.N Gr) (-Z) Y η - wEta ha ν C.N (u : Lp ℂ 2 (ouMeasure a)) η‖ := by
    rw [← hKw, hKideal, norm_sub_rev, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hKpos]
  rw [hnorm_eq]
  -- bound `K * S₁` by `2 √(Crho + 40 Cplus) Hn`
  have hZY : -Z ≤ Y := by linarith [B.hZ0, B.hY0]
  have hKS1 : K * ∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν C.N Gr t‖ ≤
      2 * Real.sqrt (Crho + 40 * Cplus) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
    have he1 : K * ∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν C.N Gr t‖ =
        ∫ t in (-Z)..Y, (1 + |t|) * ‖(wB a ν P c₀ Z Pr.F t : ℂ) * h t‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hkt := congrFun hKf t
      rw [← hkt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKpos]
      ring
    rw [he1]
    have hle1 : ∫ t in (-Z)..Y, (1 + |t|) * ‖(wB a ν P c₀ Z Pr.F t : ℂ) * h t‖ ≤
        ∫ t in (-Z)..Z, 2 * ((1 + |t|) * uVec t * ‖h t‖) := by
      have hmonoY : ∫ t in (-Z)..Y, (1 + |t|) * ‖(wB a ν P c₀ Z Pr.F t : ℂ) * h t‖ ≤
          ∫ t in (-Z)..Z, (1 + |t|) * ‖(wB a ν P c₀ Z Pr.F t : ℂ) * h t‖ := by
        rw [intervalIntegral.integral_of_le hZY, intervalIntegral.integral_of_le hZZ]
        exact setIntegral_mono_set
          (((continuous_const.add continuous_abs).mul (continuous_norm.comp hσc)).integrableOn_Ioc)
          (ae_of_all _ fun t => by positivity)
          (Eventually.of_forall (Ioc_subset_Ioc_right B.hYZ))
      refine hmonoY.trans ?_
      refine intervalIntegral.integral_mono_on hZZ
        (((continuous_const.add continuous_abs).mul (continuous_norm.comp hσc)).intervalIntegrable _ _)
        ((continuous_const.mul (((continuous_const.add continuous_abs).mul continuous_uVec).mul
          (continuous_norm.comp hh))).intervalIntegrable _ _)
        fun t ht => ?_
      obtain ⟨-, h0, h2⟩ := B.wB_bounds ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      have : (1 + |t|) * (wB a ν P c₀ Z Pr.F t * ‖h t‖) ≤ (1 + |t|) * (2 * uVec t * ‖h t‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity)
      linarith
    calc ∫ t in (-Z)..Y, (1 + |t|) * ‖(wB a ν P c₀ Z Pr.F t : ℂ) * h t‖
        ≤ ∫ t in (-Z)..Z, 2 * ((1 + |t|) * uVec t * ‖h t‖) := hle1
      _ = 2 * ∫ t in (-Z)..Z, (1 + |t|) * uVec t * ‖h t‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * (Real.sqrt (Crho + 40 * Cplus) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (integral_abs_uVec_norm_le hZ0 hh) (by norm_num)
      _ = 2 * Real.sqrt (Crho + 40 * Cplus) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by ring
  -- bound `θ_c - θ_0` and `Esc C.N`
  have hθb : ‖C.N.θc - (theta0 Z : ℂ)‖ ≤ 37 * (√‖z‖ / P) + Real.exp (-(Z / 2)) := by
    refine (norm_sub_le _ _).trans (add_le_add B.hθn ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (theta0_le hZ0).1]
    exact (theta0_le hZ0).2
  have hEscb : Esc C.N ≤ escBound P z := by
    unfold Esc escBound
    have hR : C.N.R = ‖z‖ := by unfold Native.R; rw [B.hCN_z]
    rw [hR, B.hCN_a, B.hCN_ν, B.hCN_P]
    have ha2z : a ^ 2 ≤ ‖z‖ := by
      have h1 : (1 - ν) * ‖z‖ ≤ ‖z‖ := by have := norm_nonneg z; nlinarith [B.hν1]
      nlinarith [B.hR_sec, B.ha]
    have h1a : 1 + a / 2 ≤ ‖z‖ := by nlinarith [B.ha]
    have h1 : (‖z‖ + 1 + a / 2) / (ν * P ^ 2) ≤ 4 * ‖z‖ / P ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1' : (‖z‖ + 1 + a / 2) ≤ 2 * ‖z‖ := by linarith
      have h2' : 2 * ‖z‖ ≤ 4 * ν * ‖z‖ := by nlinarith [B.hν1, norm_nonneg z]
      have h3' := mul_le_mul_of_nonneg_right (h1'.trans h2') (sq_nonneg P)
      linarith
    have h2 : a ^ 2 / (4 * ν ^ 2 * P ^ 2) ≤ ‖z‖ / P ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hνsq : 1 ≤ 4 * ν ^ 2 := by nlinarith [B.hν1]
      have h1' : a ^ 2 ≤ 4 * ν ^ 2 * ‖z‖ := by nlinarith [ha2z, hνsq, norm_nonneg z]
      have h2' := mul_le_mul_of_nonneg_right h1' (sq_nonneg P)
      linarith
    calc (‖z‖ + 1 + a / 2) / (ν * P ^ 2) + a ^ 2 / (4 * ν ^ 2 * P ^ 2)
        ≤ 4 * ‖z‖ / P ^ 2 + ‖z‖ / P ^ 2 := add_le_add h1 h2
      _ = 5 * ‖z‖ / P ^ 2 := by ring
  have hS1_0 : 0 ≤ ∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν C.N Gr t‖ :=
    intervalIntegral.integral_nonneg hZY fun t _ => by positivity
  have hEsc0 : 0 ≤ Esc C.N := Esc_nonneg C.N
  have hmul := mul_le_mul_of_nonneg_left hsol hKpos.le
  refine hmul.trans ?_
  unfold sectorFuelD
  have h1 : K * (‖C.N.θc - (theta0 Z : ℂ)‖ *
      (3 * (1 + Z) * ∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν C.N Gr t‖) * (12 * 1606 * Z)) ≤
      (37 * (√‖z‖ / P) + Real.exp (-(Z / 2))) * (3 * (1 + Z) * (2 * Real.sqrt (Crho + 40 * Cplus))) *
        (12 * 1606 * Z) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
    have e1 : K * (‖C.N.θc - (theta0 Z : ℂ)‖ *
        (3 * (1 + Z) * ∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν C.N Gr t‖) * (12 * 1606 * Z)) =
        ‖C.N.θc - (theta0 Z : ℂ)‖ * (3 * (1 + Z) * (K * ∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν C.N Gr t‖)) *
          (12 * 1606 * Z) := by ring
    rw [e1]
    have hA : 3 * (1 + Z) * (K * ∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν C.N Gr t‖) ≤
        3 * (1 + Z) * (2 * Real.sqrt (Crho + 40 * Cplus) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hKS1 (by positivity)
    have hB := mul_le_mul hθb hA (by positivity) (by positivity)
    have hC := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ 12 * 1606 * Z)
    linarith
  have h2 : K * (Real.exp 1 * CL1act * Z ^ 2 *
      (3 * (∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν C.N Gr t‖) *
        ((δ + Esc C.N) * (1 + Z) + (1 / 2 + 1 / 2 + Esc C.N) * Real.exp (-((Z - Y) / 3))))) ≤
      Real.exp 1 * CL1act * Z ^ 2 * (3 * (2 * Real.sqrt (Crho + 40 * Cplus)) *
        ((δ + escBound P z) * (1 + Z) + (1 + escBound P z) * Real.exp (-((Z - Y) / 3)))) *
        Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
    have e2 : K * (Real.exp 1 * CL1act * Z ^ 2 *
        (3 * (∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν C.N Gr t‖) *
          ((δ + Esc C.N) * (1 + Z) + (1 / 2 + 1 / 2 + Esc C.N) * Real.exp (-((Z - Y) / 3))))) =
        Real.exp 1 * CL1act * Z ^ 2 *
          (3 * (K * ∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν C.N Gr t‖) *
            ((δ + Esc C.N) * (1 + Z) + (1 + Esc C.N) * Real.exp (-((Z - Y) / 3)))) := by ring
    rw [e2]
    have hbr : (δ + Esc C.N) * (1 + Z) + (1 + Esc C.N) * Real.exp (-((Z - Y) / 3)) ≤
        (δ + escBound P z) * (1 + Z) + (1 + escBound P z) * Real.exp (-((Z - Y) / 3)) := by
      gcongr
    have hCL1 : 0 ≤ CL1act := by unfold CL1act; positivity
    have hbr0 : 0 ≤ (δ + Esc C.N) * (1 + Z) + (1 + Esc C.N) * Real.exp (-((Z - Y) / 3)) := by
      have := B.hδ0; positivity
    have hA : 3 * (K * ∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν C.N Gr t‖) *
        ((δ + Esc C.N) * (1 + Z) + (1 + Esc C.N) * Real.exp (-((Z - Y) / 3))) ≤
        3 * (2 * Real.sqrt (Crho + 40 * Cplus) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) *
        ((δ + escBound P z) * (1 + Z) + (1 + escBound P z) * Real.exp (-((Z - Y) / 3))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hKS1 (by norm_num)) hbr hbr0 (by positivity)
    have hB := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ Real.exp 1 * CL1act * Z ^ 2)
    linarith
  linarith

/-- Congruence of `commonOp` under equality of `ν` and `V`. -/
private lemma commonOp_congr_Vν {a ν₁ ν₂ K₁ K₂ : ℝ} (ha : 0 < a)
    (hν1a : 1 / 2 ≤ ν₁) (hν2a : ν₁ ≤ 1) (hν1b : 1 / 2 ≤ ν₂) (hν2b : ν₂ ≤ 1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : Measurable V₁) (hV₂ : Measurable V₂)
    (hK10 : 0 ≤ K₁) (hK1 : ∀ x, |V₁ x| ≤ K₁) (hK20 : 0 ≤ K₂) (hK2 : ∀ x, |V₂ x| ≤ K₂)
    (hν : ν₁ = ν₂) (hV : V₁ = V₂) (u : ouDomain ha) :
    commonOp ha hν1a hν2a V₁ hV₁ hK10 hK1 u = commonOp ha hν1b hν2b V₂ hV₂ hK20 hK2 u := by
  subst hν; subst hV
  unfold commonOp
  congr 1

/-- Identification `Φ z = C.D.inv C.N.z` from `IsResolventOn`. -/
lemma sector_inv_eq_phi {a ν P c₀ Z Y δ εE : ℝ} {z : ℂ} {C : CutRows a}
    (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : SectorBlockHyp a ν Pr.μ P c₀ Z Y δ εE z Pr.E Pr.F C) :
    Φ z = C.D.inv C.N.z := by
  apply ContinuousLinearMap.ext
  intro g
  have h1 := HΦ.right z hzΦ g
  let u1 : ouDomain ha := ⟨Φ z g, HΦ.mem z hzΦ g⟩
  let u2 : ouDomain ha := ⟨C.D.inv C.N.z g, ScalarData.inv_mem C.good g⟩
  have h2 : z • (u2 : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2.le Pr.Vm u2 = g := by
    have h3 := ScalarData.inv_eq C.good g
    have hz : C.N.z • C.D.inv C.N.z g = z • C.D.inv C.N.z g := by rw [B.hCN_z]
    rw [hz] at h3
    have hT := commonOp_congr_Vν ha C.D.hν1 C.D.hν2 hν1 hν2.le C.D.hV Pr.Vm.meas
      C.D.hK0 C.D.hK Pr.Vm.K0 Pr.Vm.bound B.hCD_ν (funext B.hCD_V) u2
    change z • (u2 : Lp ℂ 2 (ouMeasure a)) -
      commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u2 = g
    rw [← hT]; exact h3
  have hsub : z • ((u1 - u2 : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) -
      commonLin ha hν1 hν2.le Pr.Vm (u1 - u2) = 0 := by
    rw [Submodule.coe_sub, map_sub, smul_sub, sub_sub_sub_comm]
    change (z • (u1 : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2.le Pr.Vm u1) -
      (z • (u2 : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2.le Pr.Vm u2) = 0
    rw [h1, h2, sub_self]
  have h0 := HΦ.left z hzΦ (u1 - u2)
  rw [hsub, map_zero] at h0
  exact sub_eq_zero.mp (by simpa [u1, u2] using h0.symm)

/-- Identification `Γ w = (thermalData ha).inv w` from `IsResolventOn`. -/
lemma sector_inv_eq_gamma {a : ℝ} (ha : 0 < a) {w : ℂ}
    (hgood : (thermalData ha).Good w)
    {Γ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (hzw : w ∈ nonEig (ouGenLin ha)) :
    Γ w = (thermalData ha).inv w := by
  apply ContinuousLinearMap.ext
  intro g
  have h1 := HΓ.right w hzw g
  have h2 : w • ((thermalData ha).inv w g) -
      ouGenLin ha ⟨(thermalData ha).inv w g, ScalarData.inv_mem hgood g⟩ = g := by
    have h3 := ScalarData.inv_eq hgood g
    rw [thermal_op ha] at h3; exact h3
  set u1 : ouDomain ha := ⟨Γ w g, HΓ.mem w hzw g⟩
  set u2 : ouDomain ha := ⟨(thermalData ha).inv w g, ScalarData.inv_mem hgood g⟩
  have hsub : w • ((u1 - u2 : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) -
      ouGenLin ha (u1 - u2) = 0 := by
    rw [Submodule.coe_sub, map_sub, smul_sub, sub_sub_sub_comm, h1, h2, sub_self]
  have h0 := HΓ.left w hzw (u1 - u2)
  rw [hsub, map_zero] at h0
  exact sub_eq_zero.mp (by simpa [u1, u2] using h0.symm)

/-- Cold-endpoint rank-one bound `‖W(-Z) - Vh‖ ≤ T2 · Hn`, separated to keep `sector_block_core` small. -/
lemma sector_Wl_sub_Vh {a ν μ P c₀ Z Y δ εE D : ℝ} {z : ℂ} {E F : ℝ → ℝ} {C : CutRows a}
    (B : SectorBlockHyp a ν μ P c₀ Z Y δ εE z E F C) {ur h : ℝ → ℂ} (hh : Continuous h)
    (hfZ : ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur (-Z) -
        idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z (-Z)‖ ≤
      D * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) :
    ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t‖ ≤
      (D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv +
        (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
  have hZ0 := B.hZ0; have hZZ := B.hZZ
  set Hn := Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)
  set s := 9 * a * Z / (2 * P) + δ
  have hs0 : 0 ≤ s := by have := B.ha0; have := B.hP0; have := B.hδ0; positivity
  set σs : ℝ → ℂ := fun t => (wB a ν P c₀ Z F t : ℂ) * h t
  have hσc : Continuous σs := (Complex.continuous_ofReal.comp (continuous_wB B.hFc)).mul hh
  have hid : idealSol σs (-Z) Z (-Z) = (uMinus (-Z) : ℂ) * ∫ t in (-Z)..Z, (innerTheta t : ℂ) * σs t := by
    unfold idealSol zeroGreenL zeroGreenR
    rw [intervalIntegral.integral_same, mul_zero, zero_add]
  have hum := uMinus_cold (Z := Z) (by linarith [B.hZ])
  have hu1 := (uMinus_bounds (-Z)).1
  have hdiff : idealSol σs (-Z) Z (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t =
      ((uMinus (-Z) - 1 : ℝ) : ℂ) * (∫ t in (-Z)..Z, (innerTheta t : ℂ) * σs t) +
        ∫ t in (-Z)..Z, ((innerTheta t * (wB a ν P c₀ Z F t - uVec t) : ℝ) : ℂ) * h t := by
    rw [hid]
    have hI1 : IntervalIntegrable (fun t => (innerTheta t : ℂ) * σs t) volume (-Z) Z :=
      ((Complex.continuous_ofReal.comp continuous_innerTheta).mul hσc).intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun t => (vVec t : ℂ) * h t) volume (-Z) Z :=
      ((Complex.continuous_ofReal.comp continuous_vVec).mul hh).intervalIntegrable _ _
    have e3 : (∫ t in (-Z)..Z, (innerTheta t : ℂ) * σs t) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t =
        ∫ t in (-Z)..Z, ((innerTheta t * (wB a ν P c₀ Z F t - uVec t) : ℝ) : ℂ) * h t := by
      rw [← intervalIntegral.integral_sub hI1 hI2]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [σs, vVec]; push_cast; unfold uVec; ring
    calc (uMinus (-Z) : ℂ) * (∫ t in (-Z)..Z, (innerTheta t : ℂ) * σs t) -
          ∫ t in (-Z)..Z, (vVec t : ℂ) * h t
        = ((uMinus (-Z) - 1 : ℝ) : ℂ) * (∫ t in (-Z)..Z, (innerTheta t : ℂ) * σs t) +
            ((∫ t in (-Z)..Z, (innerTheta t : ℂ) * σs t) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t) := by
          push_cast; ring
      _ = _ := by rw [e3]
  have hb1 : ‖∫ t in (-Z)..Z, (innerTheta t : ℂ) * σs t‖ ≤ 2 * Real.sqrt Cvv * Hn := by
    calc ‖∫ t in (-Z)..Z, (innerTheta t : ℂ) * σs t‖
        ≤ ∫ t in (-Z)..Z, 2 * (vVec t * ‖h t‖) := by
          refine (intervalIntegral.norm_integral_le_integral_norm hZZ).trans ?_
          refine intervalIntegral.integral_mono_on hZZ
            ((continuous_norm.comp ((Complex.continuous_ofReal.comp continuous_innerTheta).mul hσc)).intervalIntegrable _ _)
            ((continuous_const.mul (continuous_vVec.mul (continuous_norm.comp hh))).intervalIntegrable _ _)
            fun t ht => ?_
          obtain ⟨-, h0, h2⟩ := B.wB_bounds ht
          simp only [σs]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos (innerTheta_pos t), abs_of_nonneg h0]
          unfold vVec
          calc innerTheta t * (wB a ν P c₀ Z F t * ‖h t‖)
              ≤ innerTheta t * (2 * uVec t * ‖h t‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
                  (innerTheta_pos t).le
            _ = 2 * (innerTheta t * uVec t * ‖h t‖) := by ring
      _ = 2 * ∫ t in (-Z)..Z, vVec t * ‖h t‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * (Real.sqrt Cvv * Hn) := mul_le_mul_of_nonneg_left (integral_vVec_norm_le hZ0 hh) (by norm_num)
      _ = 2 * Real.sqrt Cvv * Hn := by ring
  have hb2 : ‖∫ t in (-Z)..Z, ((innerTheta t * (wB a ν P c₀ Z F t - uVec t) : ℝ) : ℂ) * h t‖ ≤
      s * Real.sqrt Cvv * Hn := by
    calc ‖∫ t in (-Z)..Z, ((innerTheta t * (wB a ν P c₀ Z F t - uVec t) : ℝ) : ℂ) * h t‖
        ≤ ∫ t in (-Z)..Z, s * (vVec t * ‖h t‖) := by
          refine (intervalIntegral.norm_integral_le_integral_norm hZZ).trans ?_
          refine intervalIntegral.integral_mono_on hZZ
            ((continuous_norm.comp ((Complex.continuous_ofReal.comp
              (continuous_innerTheta.mul ((continuous_wB B.hFc).sub continuous_uVec))).mul hh)).intervalIntegrable _ _)
            ((continuous_const.mul (continuous_vVec.mul (continuous_norm.comp hh))).intervalIntegrable _ _)
            fun t ht => ?_
          have hw := (B.wB_bounds ht).1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (innerTheta_pos t)]
          unfold vVec
          calc innerTheta t * |wB a ν P c₀ Z F t - uVec t| * ‖h t‖
              ≤ innerTheta t * (s * uVec t) * ‖h t‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hw (innerTheta_pos t).le) (norm_nonneg _)
            _ = s * (innerTheta t * uVec t * ‖h t‖) := by ring
      _ = s * ∫ t in (-Z)..Z, vVec t * ‖h t‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ s * (Real.sqrt Cvv * Hn) := mul_le_mul_of_nonneg_left (integral_vVec_norm_le hZ0 hh) hs0
      _ = s * Real.sqrt Cvv * Hn := by ring
  have hu_diff : ‖((uMinus (-Z) - 1 : ℝ) : ℂ)‖ ≤ (2 + Z) * Real.exp (-(Z / 2)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have hmid : ‖idealSol σs (-Z) Z (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t‖ ≤
      (2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * Hn := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖((uMinus (-Z) - 1 : ℝ) : ℂ) * ∫ t in (-Z)..Z, (innerTheta t : ℂ) * σs t‖ ≤
        (2 + Z) * Real.exp (-(Z / 2)) * (2 * Real.sqrt Cvv * Hn) := by
      rw [norm_mul]; exact mul_le_mul hu_diff hb1 (norm_nonneg _) (by positivity)
    linarith
  have e : fW a ν P c₀ (Kn a ν P c₀ Z) ur (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t =
      (fW a ν P c₀ (Kn a ν P c₀ Z) ur (-Z) - idealSol σs (-Z) Z (-Z)) +
        (idealSol σs (-Z) Z (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t) := by ring
  rw [e]
  calc ‖(fW a ν P c₀ (Kn a ν P c₀ Z) ur (-Z) - idealSol σs (-Z) Z (-Z)) +
        (idealSol σs (-Z) Z (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t)‖
      ≤ ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur (-Z) - idealSol σs (-Z) Z (-Z)‖ +
          ‖idealSol σs (-Z) Z (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t‖ := norm_add_le _ _
    _ ≤ D * Hn + (2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * Hn :=
        add_le_add hfZ hmid
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- **The sector block estimate** (`sectorcoupledv4:reduction`, block part): for continuous `f, h`
supported in `[-Y, Y]` (`0 ≤ Y ≤ Z`),
`|⟨f, Š_z h⟩ - ⟨f, S₀ h⟩ - c_out(z)⟨v, h⟩⟨f, u⟩| ≤ sectorBlockErr · ‖f‖ · ‖h‖`. -/
theorem sector_block_core {a ν P c₀ Z Y δ εE : ℝ} {z : ℂ} {C : CutRows a}
    (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : SectorBlockHyp a ν Pr.μ P c₀ Z Y δ εE z Pr.E Pr.F C)
    {f h : ℝ → ℂ} (hf : Continuous f) (hfs : ∀ t, t ∉ Icc (-Y) Y → f t = 0)
    (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Y) Y → h t = 0) :
    ‖⟪toL2 hf hfs,
        conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm
          (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) (toL2 hh hhs)⟫_ℂ -
      ⟪toL2 hf hfs, thresholdOp (toL2 hh hhs)⟫_ℂ -
      cOut a ν Pr.μ z * (⟪vL, toL2 hh hhs⟫_ℂ * ⟪toL2 hf hfs, uL⟫_ℂ)‖ ≤
      sectorBlockErr a ν P c₀ Z Y δ εE z * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ := by
  have hfsZ : ∀ t, t ∉ Icc (-Z) Z → f t = 0 := fun t ht =>
    hfs t (fun hm => ht ⟨by linarith [hm.1, B.hYZ], hm.2.trans B.hYZ⟩)
  have hhsZ : ∀ t, t ∉ Icc (-Z) Z → h t = 0 := fun t ht =>
    hhs t (fun hm => ht ⟨by linarith [hm.1, B.hYZ], hm.2.trans B.hYZ⟩)
  have hfLeq : toL2 hf hfs = toL2 hf hfsZ := rfl
  have hhLeq : toL2 hh hhs = toL2 hh hhsZ := rfl
  rw [hfLeq, hhLeq]
  have hν := B.hν0; have hP0 := B.hP0; have hZ0 := B.hZ0; have hZZ := B.hZZ
  have hxc0 := B.xc_pos; have hxc1 := B.xc_le; have hxc12 := B.xc_ge; have hxc34 := B.xc_ge34
  set μ := Pr.μ
  set Sr := Pr.Sr hν
  set U := gaugeU (a := a) (c₀ := c₀) hP0
  set xc := xof P c₀ (-Z) with hxcd
  set xZ := xof P c₀ Z with hxZd
  set fL := toL2 hf hfsZ with hfLd
  set hL := toL2 hh hhsZ with hhLd
  set Fv := Sr.op (U.symm fL) with hFvd
  set Gv := Sr.op (U.symm hL) with hGvd
  set Fr := gaugeSrc a ν P c₀ Pr.F f with hFrd
  set Gr := gaugeSrc a ν P c₀ Pr.F h with hGrd
  have hFrc : Continuous Fr := continuous_gaugeSrc B.hFc hf
  have hGrc : Continuous Gr := continuous_gaugeSrc B.hFc hh
  have hZP' : c₀ - P / 2 < -Z := by linarith [B.hZP, B.hc₀, le_abs_self c₀]
  have hFF : (Fv : ℝ → ℂ) =ᵐ[ouMeasure a] Fr := sr_gauge_ae (a := a) hP0 Sr hf hfsZ hZP'
  have hGG : (Gv : ℝ → ℂ) =ᵐ[ouMeasure a] Gr := sr_gauge_ae (a := a) hP0 Sr hh hhsZ hZP'
  have hfv : ∀ t, t ∉ Ioo (-Z) Z → f t = 0 := fun t ht => vanish_closed hf hfsZ ht
  have hhv : ∀ t, t ∉ Ioo (-Z) Z → h t = 0 := fun t ht => vanish_closed hh hhsZ ht
  have hFr_out : ∀ x, x ≤ xc ∨ xZ ≤ x → Fr x = 0 := fun x hx => by
    rw [hFrd]; unfold gaugeSrc
    rw [hfv _ ?_, mul_zero, mul_zero]
    intro hm
    rcases hx with hx | hx
    · rw [hxcd] at hx; unfold xof at hx; have : x - 1 ≤ (-Z - c₀) / P := by linarith
      rw [le_div_iff₀ hP0] at this; linarith [hm.1]
    · rw [hxZd] at hx; unfold xof at hx; have : (Z - c₀) / P ≤ x - 1 := by linarith
      rw [div_le_iff₀ hP0] at this; linarith [hm.2]
  have hGr_out : ∀ x, x ≤ xc ∨ xZ ≤ x → Gr x = 0 := fun x hx => by
    rw [hGrd]; unfold gaugeSrc
    rw [hhv _ ?_, mul_zero, mul_zero]
    intro hm
    rcases hx with hx | hx
    · rw [hxcd] at hx; unfold xof at hx; have : x - 1 ≤ (-Z - c₀) / P := by linarith
      rw [le_div_iff₀ hP0] at this; linarith [hm.1]
    · rw [hxZd] at hx; unfold xof at hx; have : (Z - c₀) / P ≤ x - 1 := by linarith
      rw [div_le_iff₀ hP0] at this; linarith [hm.2]
  have hFr0 : ∀ x ∈ Icc 0 xc, Fr x = 0 := fun x hx => hFr_out x (Or.inl hx.2)
  have hGr0 : ∀ x ∈ Icc 0 xc, Gr x = 0 := fun x hx => hGr_out x (Or.inl hx.2)
  have hFrZ : ∀ x, xZ ≤ x → Fr x = 0 := fun x hx => hFr_out x (Or.inr hx)
  -- identify `C.D.inv z = Φ z` and `(thermalData ha).inv (conj z) = Γ (conj z)`
  have hgood' : (thermalData C.D.ha).Good (conj z) := by
    have : (thermalData C.D.ha).Good C.N.z := C.good
    rw [B.hCN_z] at this; exact this.conj
  have hΦeq : Φ z = C.D.inv C.N.z := sector_inv_eq_phi Pr ha hν1 hν2 HΦ hzΦ B
  have hΓeq' : Γ (conj z) = (thermalData C.D.ha).inv (conj z) :=
    sector_inv_eq_gamma C.D.ha hgood' HΓ hzΓ'
  -- zone identity
  have htr : ⟪fL, conjU U.symm (schurOp Sr Pr.ME (Γ z) (Φ z)) hL⟫_ℂ =
      ⟪Fv, Γ z (Gv - Pr.ME.op (Φ z Gv))⟫_ℂ :=
    inner_conjU_schur U Sr Pr.ME (Γ z) (Φ z) fL hL
  have hVm' : ∀ x, Pr.Vm.f x = μ - Pr.ME.f x := fun _ => rfl
  have hVc : Continuous Pr.Vm.f := continuous_const.sub B.hEc
  have hzone := zone_identity ha hν1 hν2.le hVm' hVc B.hEc HΓ HΦ hzΓ hzΓ' hzΦ
    hGrc.continuousOn hGG hFrc.continuousOn hFF hxc0 hGr0 hFr0
  let u : ouDomain ha := ⟨Φ z Gv, HΦ.mem z hzΦ Gv⟩
  let φ : ouDomain ha := ⟨Γ (conj z) Fv, HΓ.mem _ hzΓ' Fv⟩
  have huG : z • (u : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2.le Pr.Vm u = Gv :=
    HΦ.right z hzΦ Gv
  have hφF : conj z • (φ : Lp ℂ 2 (ouMeasure a)) - ouGenLin ha φ = Fv := HΓ.right _ hzΓ' Fv
  set ur : ℝ → ℂ := ouRep ha (Φ z Gv)
  set ud : ℝ → ℂ := ouRepD ha (Φ z Gv)
  set φr : ℝ → ℂ := ouRep ha (Γ (conj z) Fv)
  set φd : ℝ → ℂ := ouRepD ha (Γ (conj z) Fv)
  have hrepu := ouRep_spec ha (mem_formDomain_of_ouDomain ha u)
  have hurc : ContinuousOn ur (Ici 0) := hrepu.1
  have hurae : ((Φ z Gv : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a] ur := hrepu.2.1
  -- exact cold Robin condition (`du = 0`, `κt = 0`)
  have hCxc : C.N.xx (-Z) = xc := by
    show 1 + (-Z - C.N.c₀) / C.N.P = 1 + (-Z - c₀) / P; rw [B.hCN_c₀, B.hCN_P]
  have hode_c : ∀ x ∈ Icc 0 (C.N.xx (-Z)), (ν : ℂ) * C.gc2 x + ((a * x : ℝ) : ℂ) * C.gc1 x -
      ((C.N.μ - Pr.Vm.f x : ℝ) : ℂ) * C.gc x = (C.N.z - ((a + C.N.μ : ℝ) : ℂ)) * C.gc x := by
    intro x hx
    have hx' : x ∈ Icc 0 (C.N.xx (-C.Z)) := by rwa [B.hCZ]
    have h1 := C.hode x hx'
    rw [B.hCD_V x, B.hCD_ν] at h1; exact h1
  have hgb' : C.gc (C.N.xx (-Z)) ≠ 0 := by rw [← B.hCZ]; exact C.hgb
  have hθ' : C.N.θc = (C.gc1 (C.N.xx (-Z)) / C.gc (C.N.xx (-Z)) +
      ((a * C.N.xx (-Z) / (2 * ν) : ℝ) : ℂ)) / C.N.P := by
    have h := C.hθ
    rw [B.hCZ, B.hCD_ν] at h
    exact h
  have hrob_eq : ud xc = (C.gc1 xc / C.gc xc + ((a * xc / ν : ℝ) : ℂ)) * ur xc := by
    have h := sector_dEta_robin_eq ha hν1 hν2.le C.N Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound
      (by rw [hCxc]; exact hxc0.le) u (by rw [B.hCN_z]; exact huG) hGG
      (fun t ht => hGr_out t (Or.inl (by rwa [← hCxc]))) C.hgc C.hgc1 hode_c C.hneu hgb' hθ'
    rwa [hCxc] at h
  -- recessive package & rank-one inputs
  have hre_z : -(C.N.σ * ‖z‖) ≤ z.re := by rw [← B.hCN_z]; exact C.N.hre
  obtain ⟨gm, gm1, gm2, hm, hm1, hmc, hm1c, hgode, hgnz, hmlim, hrec, hgU⟩ :=
    sector_recessive_package B.ha hν1 hν2 B.hCN_σ hre_z B.hR_sec
  obtain ⟨hser1, hsep, hchat_free, -, hc1⟩ :=
    sector_rank_inputs (by linarith [B.ha]) hν1 hν2 B.hμ0 B.hμ1 B.hCN_σ hre_z B.hR_sec
      hm hm1 hmc hm1c (fun x hx => hgode x (by linarith)) (fun x _ => hgnz x) hmlim hrec
      (xc := xc) ⟨hxc34, hxc1⟩
  have hR196 : 196 * a ^ 2 ≤ ‖z‖ := by
    have h1 : (1 - ν) * ‖z‖ ≤ ‖z‖ := by have := norm_nonneg z; nlinarith
    nlinarith [B.hR_sec]
  -- actual cold solution vs free even solution
  have hEvenC : EvenSol z a μ ν (coldE Pr.E xc) C.gc C.gc1 C.gc2 := {
    hg := C.hgc
    hg1 := C.hgc1
    hgc := B.hgc_c
    hg1c := B.hgc1_c
    hEc := coldE_continuous B.hEc.continuousOn xc
    hE0 := fun x => B.hE0 _
    hode := B.hgc_ode
    hneu := C.hneu
    hg0 := C.hg0 }
  have hcold_diff : ‖C.gc1 xc / C.gc xc - evenV ν a (z - a - μ) xc‖ ≤
      32 * Real.exp (625 / 4) * εE / √‖z‖ :=
    native_cold_difference (by linarith [B.ha]) (by linarith [B.hCN_σ]) B.hμ0 B.hμ1 hν1 hν2.le
      B.hεE1 hre_z hR196 hEvenC (fun x => B.hcold _ (coldE_mem hxc0.le x))
      (SectorRed.serSol_evenSol hν) xc ⟨hxc0.le, hxc1⟩
  -- exact cold coefficient vs `c_out(z)`
  set Ve : ℂ := C.gc1 xc / C.gc xc
  set Vf : ℂ := evenV ν a (z - a - μ) xc
  set V₁ : ℂ := evenV 1 a (z - a) xc
  set U : ℂ := gm1 xc / gm xc
  set ĉ : ℂ := (Ve - V₁) / (V₁ - U)
  have hρpos : 0 < √‖z‖ := Real.sqrt_pos.mpr (by nlinarith [B.ha])
  have hVU : V₁ - U ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hsep)
  have hĉ_close : ‖ĉ - cOut a ν μ z‖ ≤
      2 ^ 22 * √‖z‖ * ((Z + |c₀|) / P) + 64 * Real.exp (625 / 4) * εE / ‖z‖ := by
    have hchat : chatC a ν μ z gm gm1 xc = (Vf - V₁) / (V₁ - U) := rfl
    have e : ĉ - cOut a ν μ z = (chatC a ν μ z gm gm1 xc - cOut a ν μ z) + (Ve - Vf) / (V₁ - U) := by
      rw [hchat]; unfold ĉ; field_simp [hVU]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact hchat_free.trans (mul_le_mul_of_nonneg_left B.one_sub_xc (by positivity))
    · rw [norm_div]
      have hρsq : √‖z‖ ^ 2 = ‖z‖ := Real.sq_sqrt (norm_nonneg _)
      have hnum : 0 ≤ 32 * Real.exp (625 / 4) * εE / √‖z‖ := by
        have := B.hεE0; positivity
      calc ‖Ve - Vf‖ / ‖V₁ - U‖ ≤ (32 * Real.exp (625 / 4) * εE / √‖z‖) / (√‖z‖ / 2) :=
            div_le_div₀ hnum hcold_diff (by positivity) hsep
        _ = 64 * Real.exp (625 / 4) * εE / ‖z‖ := by
            have hzpos : 0 < ‖z‖ := by nlinarith [B.ha]
            field_simp [hρpos.ne', hzpos.ne']
            rw [hρsq]; ring
  have hc1_1536 : ‖cOut a ν μ z‖ ≤ 1536 := hc1.trans (by nlinarith [hν1, hν2])
  -- fuel comparison
  have hfuel := sector_block_fuel Pr ha hν1 hν2 B u hh hhs huG hGG
  set Fn := Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) with hFnd
  set Hn := Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) with hHnd
  have hFn0 : 0 ≤ Fn := Real.sqrt_nonneg _; have hHn0 : 0 ≤ Hn := Real.sqrt_nonneg _
  set D := sectorFuelD P Z Y δ z with hDd
  have hD0 : 0 ≤ D := sectorFuelD_nonneg hP0 hZ0 B.hδ0
  set s := 9 * a * Z / (2 * P) + δ with hsd
  have hs0 : 0 ≤ s := by have := B.ha0; have := B.hδ0; positivity
  -- main term (sharp, zero `√(2Z)` factor!)
  have hinner : ⟪Fv, Φ z Gv⟫_ℂ = ∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x) :=
    inner_eq_setIntegral Fv (Φ z Gv) hFF hurae
  have hmainb : ‖(ν : ℂ) * (∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x)) -
      ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t‖ ≤
      (2 * D + 9 * s * Crho) * Fn * Hn := by
    rw [main_cov hν hP0 hZ0 hxc0 hfsZ ur]
    set cl : ℝ → ℝ := fun η => max (-Z) (min η Z) with hcl
    have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
    have hclm : ∀ η, cl η ∈ Icc (-Z) Z := fun η => ⟨le_max_left _ _, max_le hZZ (min_le_right _ _)⟩
    have hcle : ∀ η ∈ Icc (-Z) Z, cl η = η := fun η hη => by
      simp only [hcl]; rw [min_eq_left hη.2, max_eq_right hη.1]
    set w : ℝ → ℂ := fun η => fW a ν P c₀ (Kn a ν P c₀ Z) ur (cl η) with hwd
    have hwc : Continuous w := by
      have h1 : Continuous fun η => xof P c₀ (cl η) := continuous_xof.comp hclc
      have h2 : Continuous fun η => ur (xof P c₀ (cl η)) :=
        hurc.comp_continuous h1 fun η => mem_Ici.mpr (by linarith [(B.xof_window (hclm η)).1, hxc0])
      exact (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_natW'.comp h1))).mul h2
    have hI : ∫ η in (-Z)..Z, (wA a ν P c₀ Z Pr.F η : ℂ) *
        (conj (f η) * fW a ν P c₀ (Kn a ν P c₀ Z) ur η) =
        ∫ η in (-Z)..Z, (wA a ν P c₀ Z Pr.F η : ℂ) * (conj (f η) * w η) := by
      refine intervalIntegral.integral_congr fun η hη => ?_
      rw [uIcc_of_le hZZ] at hη; simp only [hwd, hcle η hη]
    rw [hI]
    have hσc : Continuous fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t :=
      (Complex.continuous_ofReal.comp (continuous_wB B.hFc)).mul hh
    have hσs : ∀ t, t ∉ Icc (-Z) Z → (wB a ν P c₀ Z Pr.F t : ℂ) * h t = 0 := fun t ht => by
      rw [hhsZ t ht, mul_zero]
    have hW₀rep : ∀ η ∈ Icc (-Z) Z, idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η =
        ∫ t in (-Z)..Z, (R0 η t : ℂ) * ((wB a ν P c₀ Z Pr.F t : ℂ) * h t) := fun η _ => by
      rw [idealSol_eq_integral hσs hZZ hσc η]
      exact integral_eq_interval_of_supp hZZ fun t ht => by rw [hσs t ht, mul_zero]
    have hD_cl : ∀ t ∈ Icc (-Z) Z,
        ‖w t - idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z t‖ ≤ D * Hn :=
      fun t ht => by simp only [hwd, hcle t ht]; exact hfuel t ht
    have hsh := main_term_bound_sharp (Z := Z) (D := D * Hn) (s := s) (f := f) (h := h)
      (w := w) (W₀ := idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z)
      (A := wA a ν P c₀ Z Pr.F) (B := wB a ν P c₀ Z Pr.F) hZ0 hf hh hwc (continuous_idealSol hσc)
      (continuous_wA B.hFc) (continuous_wB B.hFc) hs0 (by linarith [B.s_le])
      (fun t ht => (B.wA_bounds ht).1) (fun t ht => (B.wB_bounds ht).1)
      (fun t ht => ⟨(B.wA_bounds ht).2.1, (B.wA_bounds ht).2.2⟩) hD_cl hW₀rep
    refine hsh.trans (le_of_eq ?_); ring
  have hthr := inner_toL2_threshold hZZ hf hfsZ hh hhsZ
  have hvh := inner_vL_toL2 hZZ hh hhsZ
  have huf := inner_toL2_uL hZZ hf hfsZ
  have hFnL : ‖fL‖ = Fn := norm_toL2 hZZ hf hfsZ
  have hHnL : ‖hL‖ = Hn := norm_toL2 hZZ hh hhsZ
  have hsrc : Continuous fun x => Real.sqrt (ν⁻¹ * Pr.F x) := (continuous_const.mul B.hFc).sqrt
  have hsrc_out : ∀ {g : ℝ → ℂ}, (∀ t, t ∉ Icc (-Z) Z → g t = 0) →
      ∀ x, x ∉ Icc xc xZ → g (c₀ + P * (x - 1)) = 0 := by
    intro g hgs x hx
    apply hgs; intro hm; apply hx; constructor
    · rw [hxcd]; unfold xof; have : (-Z - c₀) / P ≤ x - 1 := by rw [div_le_iff₀ hP0]; linarith [hm.1]
      linarith
    · rw [hxZd]; unfold xof; have : x - 1 ≤ (Z - c₀) / P := by rw [le_div_iff₀ hP0]; linarith [hm.2]
      linarith
  have hNF : ‖Fv‖ ≤ 5 / 4 * P * Fn :=
    gauge_src_norm hP0 hZ0 hxc0 (sr := fun x => Real.sqrt (ν⁻¹ * Pr.F x)) (f := f) hFF
      (hsrc_out hfsZ) hf hsrc (fun η hη => B.sr_le hη)
  have hNG : ‖Gv‖ ≤ 5 / 4 * P * Hn :=
    gauge_src_norm hP0 hZ0 hxc0 (sr := fun x => Real.sqrt (ν⁻¹ * Pr.F x)) (f := h) hGG
      (hsrc_out hhsZ) hh hsrc (fun η hη => B.sr_le hη)
  -- rank-one algebra with `du = 0`!
  obtain ⟨hY, hY₁, hYnz, hYY, -, hY2, hY12⟩ := recY_facts (z := z) ha (M := 8 * √‖z‖)
    (by positivity) hm hm1 hgode hgnz hgU hxc12
  have htrd := thermal_rank_data ha φ hφF hFrc.continuousOn hFF hxc0 hFr0 (X₀ := xZ)
    (fun x hx => hFrZ x hx.le) hxc1 hser1
    (Y := fun x => (Real.exp (a * x ^ 2 / 2) : ℂ) * gm x)
    (Y₁ := fun x => (Real.exp (a * x ^ 2 / 2) : ℂ) * (gm1 x + ((a * x : ℝ) : ℂ) * gm x))
    (fun x _ => hY x) (fun x hx => hY₁ x (le_trans hxc12 hx)) hY2 hY12
  obtain ⟨-, hφdc, hIYe⟩ := htrd
  set Yc : ℂ := (Real.exp (a * xc ^ 2 / 2) : ℂ) * gm xc
  set Y₁c : ℂ := (Real.exp (a * xc ^ 2 / 2) : ℂ) * (gm1 xc + ((a * xc : ℝ) : ℂ) * gm xc)
  set IY : ℂ := ∫ x in Ioi xc, (ouW a x : ℂ) * ((Real.exp (a * x ^ 2 / 2) : ℂ) * gm x * conj (Fr x))
  set AfI : ℂ := ∫ η in (-Z)..Z, (rG ν P c₀ Pr.F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))
  have hIYcov : IY = (Real.sqrt P : ℂ) * AfI := B.IY_cov hf hfsZ gm
  have hρ : freeH1 1 a (z - a) xc / freeH 1 a (z - a) xc = V₁ + ((a * xc : ℝ) : ℂ) := by
    rw [freeH1_div_freeH one_pos hser1, div_one]; rfl
  set He : ℂ := Ve + ((a * xc / ν : ℝ) : ℂ)
  have hH : (ν : ℂ) * He = (ν : ℂ) * Ve + ((a * xc : ℝ) : ℂ) := by
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    simp only [He]; push_cast; field_simp
  have hrank := rank_algebra (ν' := (ν : ℂ)) (m := (ouW a xc : ℂ)) (φc := conj (φr xc))
    (φdc := conj (φd xc)) (uc := ur xc) (udc := ud xc) (Hν := He)
    (Vν := Ve) (V₁ := V₁) (U := U) (Yc := Yc) (Y₁c := Y₁c) (IY := IY) (du := 0)
    (axc := ((a * xc : ℝ) : ℂ)) hφdc (by rw [add_zero]; exact hrob_eq) hρ hH (hYY xc) hIYe
    (hYnz xc) hVU
  have hRW := rank_W (ν := ν) (P := P) (a := a) (xc := xc) (uc := ur xc) (hgnz xc) hIYcov
  have hWl := B.fW_left ur
  set Wl := fW a ν P c₀ (Kn a ν P c₀ Z) ur (-Z)
  set Af := AfI / gY a gm xc
  have hT : (ν : ℂ) * ((ouW a xc : ℂ) * (conj (φr xc) * ud xc - ur xc * conj (φd xc))) -
      (1 - (ν : ℂ)) * ((a * xc : ℝ) : ℂ) * (ouW a xc : ℂ) * conj (φr xc) * ur xc =
      ĉ * Wl * Af := by
    rw [hrank, mul_zero, mul_zero, add_zero]
    have e1 : (ν : ℂ) * ur xc * ((Ve - V₁) / (V₁ - U)) * (IY / Yc) =
        ĉ * ((ν : ℂ) * ur xc * (IY / Yc)) := by simp only [ĉ]; ring
    rw [e1, hRW, hWl, ← hxcd]
    simp only [Af, gY]; ring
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
      cOut a ν μ z * (Vh * Uf) = Mn + Rk - Cd + Ht := by
    linear_combination hT - ((ouW a xc : ℂ) * conj (φr xc) * ur xc) * hcast
  rw [hdecomp]
  have hnorm4 : ‖Mn + Rk - Cd + Ht‖ ≤ ‖Mn‖ + ‖Rk‖ + ‖Cd‖ + ‖Ht‖ := by
    linarith [norm_add_le (Mn + Rk - Cd) Ht, norm_sub_le (Mn + Rk) Cd, norm_add_le Mn Rk]
  refine hnorm4.trans ?_
  -- 1. Rank-one bound (`Wl` via `Vh + (Wl - Vh)`, no `Z` growth in `‖Wl‖`!)
  set T2 := D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv
  have hWV : ‖Wl - Vh‖ ≤ T2 * Hn :=
    sector_Wl_sub_Vh B hh (hfuel (-Z) ⟨le_rfl, hZZ⟩)
  have hVh : ‖Vh‖ ≤ Real.sqrt Cvv * Hn := norm_vh_le hZ0 hh
  have hWl_le : ‖Wl‖ ≤ (Real.sqrt Cvv + T2) * Hn := by
    calc ‖Wl‖ = ‖Vh + (Wl - Vh)‖ := by ring_nf
      _ ≤ ‖Vh‖ + ‖Wl - Vh‖ := norm_add_le _ _
      _ ≤ Real.sqrt Cvv * Hn + T2 * Hn := add_le_add hVh hWV
      _ = (Real.sqrt Cvv + T2) * Hn := by ring
  obtain ⟨hA, hAU⟩ := B.Af_bounds hm hgnz hgU hf
  have hrkb := rank_bound_G hĉ_close hc1_1536 (by norm_num) hWl_le hWV hVh hA hAU
    hFn0 hHn0 (Real.sqrt_nonneg _)
  -- 2. Cold integral (`Cd`)
  have hφn : ‖(φ : Lp ℂ 2 (ouMeasure a))‖ ≤ 16 / ‖z‖ * ‖Fv‖ := by
    have h1 : ‖Γ (conj z)‖ ≤ 16 / ‖z‖ := by
      rw [hΓeq']; simpa [Complex.norm_conj] using ScalarData.inv_norm hgood'
    exact ((Γ (conj z)).le_opNorm Fv).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hun : ‖(u : Lp ℂ 2 (ouMeasure a))‖ ≤ 16 / ‖z‖ * ‖Gv‖ := by
    have h1 : ‖Φ z‖ ≤ 16 / ‖z‖ := by
      rw [hΦeq]; simpa [B.hCN_z] using ScalarData.inv_norm C.good
    exact ((Φ z).le_opNorm Gv).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hcoldb : ‖Cd‖ ≤ (400 * εE * P ^ 2 / ‖z‖ ^ 2) * Fn * Hn := by
    have h1 := block_cold ha hxc0 B.hEc B.hE0 B.hcold φ u
    have hφb : ‖(φ : Lp ℂ 2 (ouMeasure a))‖ ≤ 20 * P / ‖z‖ * Fn := by
      calc ‖(φ : Lp ℂ 2 (ouMeasure a))‖ ≤ 16 / ‖z‖ * (5 / 4 * P * Fn) :=
            hφn.trans (mul_le_mul_of_nonneg_left hNF (by positivity))
        _ = 20 * P / ‖z‖ * Fn := by ring
    have hub : ‖(u : Lp ℂ 2 (ouMeasure a))‖ ≤ 20 * P / ‖z‖ * Hn := by
      calc ‖(u : Lp ℂ 2 (ouMeasure a))‖ ≤ 16 / ‖z‖ * (5 / 4 * P * Hn) :=
            hun.trans (mul_le_mul_of_nonneg_left hNG (by positivity))
        _ = 20 * P / ‖z‖ * Hn := by ring
    calc ‖Cd‖ ≤ εE * ‖(φ : Lp ℂ 2 (ouMeasure a))‖ * ‖(u : Lp ℂ 2 (ouMeasure a))‖ := h1
      _ ≤ εE * (20 * P / ‖z‖ * Fn) * (20 * P / ‖z‖ * Hn) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hφb B.hεE0) hub (norm_nonneg _)
            (by have := B.hεE0; positivity)
      _ = (400 * εE * P ^ 2 / ‖z‖ ^ 2) * Fn * Hn := by ring
  -- 3. Hot thermal term (`Ht`) via `rows_hot_term_le` + `gaugeSrc_L1_le`
  have hCxc' : C.xc = xc := by show C.N.xx (-C.Z) = xc; rw [B.hCZ]; exact hCxc
  have hCB' : C.B = xZ := by
    show 1 + (C.Z - C.N.c₀) / C.N.P = 1 + (Z - c₀) / P; rw [B.hCZ, B.hCN_c₀, B.hCN_P]
  have hHt_eq : Ht = ∫ x in Ioi C.xc, (ouW a x : ℂ) *
      (ouRep C.D.ha (C.D.inv C.N.z Gv) x * thBracket C.D.ha C.N.z ν μ Fv x) := by
    rw [hCxc']
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [thBracket, ur, φr, φd]
    rw [← hΦeq, B.hCN_z, ← hΓeq']
  have hL1F : ∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Fr y‖ ≤ 2 * Real.sqrt P * Fn := by
    rw [hCxc', hCB']
    exact gaugeSrc_L1_le hP0 hZ0 hxc0 B.hFc
      (fun η hη => (B.rG_bounds hη).2.2.1.trans (by
        have hu0 : 0 ≤ uVec η := Real.sqrt_nonneg _; linarith))
      hf hfsZ
  have hL1G : ∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Gr y‖ ≤ 2 * Real.sqrt P * Hn := by
    rw [hCxc', hCB']
    exact gaugeSrc_L1_le hP0 hZ0 hxc0 B.hFc
      (fun η hη => (B.rG_bounds hη).2.2.1.trans (by
        have hu0 : 0 ≤ uVec η := Real.sqrt_nonneg _; linarith))
      hh hhsZ
  have hhot_raw := rows_hot_term_le C B.hhaP (ν := ν) (μ := μ) (by linarith [hν2])
    (by linarith [hν1]) B.hμ0 B.hμ1 hGG
    (fun y hy => gaugeSrc_vanish hP0 hhsZ (by rw [← hxcd, ← hxZd, ← hCxc', ← hCB']; exact hy))
    hGrc.continuousOn hFF
    (fun y hy => gaugeSrc_vanish hP0 hfsZ (by rw [← hxcd, ← hxZd, ← hCxc', ← hCB']; exact hy))
    hFrc
  rw [← hHt_eq, CL1_of_ch B.hCN_ch, B.hCN_z, B.hCZ, B.hCD_ν, B.hCN_P] at hhot_raw
  have hhotb : ‖Ht‖ ≤
      ((128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ * (2 * Real.sqrt P) +
        Real.sqrt (2 * 16 ^ 2 + 2) * Real.sqrt a * (5 / 4 * P)) *
        (CL1act * Z ^ 2 / (ν * P ^ 2) * (2 * Real.sqrt P))) * Fn * Hn := by
    have hKφ1 : 128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ *
          (∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Fr y‖) +
          Real.sqrt (2 * 16 ^ 2 + 2) * Real.sqrt a * ‖Fv‖ ≤
        (128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ * (2 * Real.sqrt P) +
          Real.sqrt (2 * 16 ^ 2 + 2) * Real.sqrt a * (5 / 4 * P)) * Fn := by
      have h1 : 128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ *
            (∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Fr y‖) ≤
          128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ * (2 * Real.sqrt P * Fn) :=
        mul_le_mul_of_nonneg_left hL1F (by positivity)
      have h2 : Real.sqrt (2 * 16 ^ 2 + 2) * Real.sqrt a * ‖Fv‖ ≤
          Real.sqrt (2 * 16 ^ 2 + 2) * Real.sqrt a * (5 / 4 * P * Fn) :=
        mul_le_mul_of_nonneg_left hNF (by positivity)
      linarith
    have hCol : CL1act * Z ^ 2 / (ν * P ^ 2) *
          (∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Gr y‖) ≤
        (CL1act * Z ^ 2 / (ν * P ^ 2) * (2 * Real.sqrt P)) * Hn := by
      have hCL1 : 0 ≤ CL1act := by unfold CL1act; positivity
      calc CL1act * Z ^ 2 / (ν * P ^ 2) *
            (∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Gr y‖)
          ≤ CL1act * Z ^ 2 / (ν * P ^ 2) * (2 * Real.sqrt P * Hn) :=
            mul_le_mul_of_nonneg_left hL1G (by positivity)
        _ = (CL1act * Z ^ 2 / (ν * P ^ 2) * (2 * Real.sqrt P)) * Hn := by ring
    have hCol0 : 0 ≤ CL1act * Z ^ 2 / (ν * P ^ 2) *
        (∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Gr y‖) := by
      have hCL1 : 0 ≤ CL1act := by unfold CL1act; positivity
      have hI0 : 0 ≤ ∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Gr y‖ :=
        setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity
      positivity
    have hCL1 : 0 ≤ CL1act := by unfold CL1act; positivity
    refine hhot_raw.trans ?_
    calc _ ≤ ((128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ * (2 * Real.sqrt P) +
            Real.sqrt (2 * 16 ^ 2 + 2) * Real.sqrt a * (5 / 4 * P)) * Fn) *
            ((CL1act * Z ^ 2 / (ν * P ^ 2) * (2 * Real.sqrt P)) * Hn) :=
          mul_le_mul hKφ1 hCol hCol0 (by positivity)
      _ = _ := by ring
  refine (add_le_add (add_le_add (add_le_add hmainb hrkb) hcoldb) hhotb).trans (le_of_eq ?_)
  simp only [sectorBlockErr, D, s, T2]
  ring

/-- Global point bound `‖conjRep (D.inv w g) x‖ ≤ 64 ‖g‖` for `D.Good w` and `1 ≤ ‖w‖`. -/
lemma scalarData_row_sup {a : ℝ} (D : ScalarData a) {w : ℂ} (hw : D.Good w) (hw1 : 1 ≤ ‖w‖)
    (g : Lp ℂ 2 (ouMeasure a)) {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep D.ha (D.inv w g) x‖ ≤ 64 * ‖g‖ := by
  obtain ⟨h4, hrep, -⟩ := ScalarData.row_spec hw hx
  rw [hrep g]
  have h1 : ‖D.row w x‖ ^ 4 ≤ 64 ^ 4 := by
    have h3 : (1 : ℝ) ≤ ‖w‖ ^ 3 := one_le_pow₀ hw1
    calc ‖D.row w x‖ ^ 4 ≤ 2 ^ 24 / ‖w‖ ^ 3 := h4
      _ ≤ 2 ^ 24 / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos h3
      _ = 64 ^ 4 := by norm_num
  have h2 : ‖D.row w x‖ ≤ 64 :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num : 4 ≠ 0)).mp h1
  exact (norm_inner_le_norm (D.row w x) g).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg g))

/-- Global adjoint point bound `‖conjRep (adjoint (D.inv w) g) y‖ ≤ 64 ‖g‖` for `D.Good w` and `1 ≤ ‖w‖`. -/
lemma scalarData_col_sup {a : ℝ} (D : ScalarData a) {w : ℂ} (hw : D.Good w) (hw1 : 1 ≤ ‖w‖)
    (g : Lp ℂ 2 (ouMeasure a)) {y : ℝ} (hy : 0 ≤ y) :
    ‖conjRep D.ha (ContinuousLinearMap.adjoint (D.inv w) g) y‖ ≤ 64 * ‖g‖ := by
  obtain ⟨h4, hrep, -⟩ := ScalarData.col_spec hw hy
  rw [hrep g]
  have h1 : ‖D.col w y‖ ^ 4 ≤ 64 ^ 4 := by
    have h3 : (1 : ℝ) ≤ ‖w‖ ^ 3 := one_le_pow₀ hw1
    calc ‖D.col w y‖ ^ 4 ≤ 2 ^ 24 / ‖w‖ ^ 3 := h4
      _ ≤ 2 ^ 24 / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos h3
      _ = 64 ^ 4 := by norm_num
  have h2 : ‖D.col w y‖ ≤ 64 :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num : 4 ≠ 0)).mp h1
  exact (norm_inner_le_norm (D.col w y) g).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg g))

set_option maxHeartbeats 2000000 in
/-- **Operator-norm sector reduction** (`sectorcoupledv4:reduction`, operator-norm assembly):
combines `sector_block_core` (with source support `Y = Z₁ + 1 ≤ Z`) with `schur_left_tail_core` and
`schur_right_tail_core` via `opNorm_le_of_Cc`. -/
theorem sector_opnorm {a ν P c₀ Z Z₁ δ εE ρi T : ℝ} {z : ℂ} {C : CutRows a}
    (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    (B : SectorBlockHyp a ν Pr.μ P c₀ Z (Z₁ + 1) δ εE z Pr.E Pr.F C)
    (hZ₁ : 0 ≤ Z₁)
    (hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ ρi)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T) :
    z ∈ nonEig (ouGenLin ha) ∧
    z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
    ‖conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm
        (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) -
      thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      sectorBlockErr a ν P c₀ Z (Z₁ + 1) δ εE z +
        2 * sectorTailErr a ρi (ν * P ^ 2 * (1 / 2)) T Z₁ z := by
  have hν := B.hν0; have hP0 := B.hP0; have hZ0 := B.hZ0
  have hZ₁Z : Z₁ + 1 ≤ Z := B.hYZ
  have hgood := C.good
  have hgoodT : (thermalData C.D.ha).Good z := by
    have : (thermalData C.D.ha).Good C.N.z := C.good
    rwa [B.hCN_z] at this
  have hgoodT' : (thermalData C.D.ha).Good (conj z) := hgoodT.conj
  have hz1 : 1 ≤ ‖z‖ := by
    have h1 : (1 - ν) * ‖z‖ ≤ ‖z‖ := by have := norm_nonneg z; nlinarith [hν1]
    nlinarith [B.hR_sec, B.ha]
  have hz1' : 1 ≤ ‖conj z‖ := by rwa [Complex.norm_conj]
  -- non-eigenvalue memberships via `ScalarData.inj`
  have hzΓ : z ∈ nonEig (ouGenLin ha) := by
    intro u hu
    apply ScalarData.inj hgoodT u
    have h1 : commonOp C.D.ha (thermalData C.D.ha).hν1 (thermalData C.D.ha).hν2
        (thermalData C.D.ha).V (thermalData C.D.ha).hV (thermalData C.D.ha).hK0
        (thermalData C.D.ha).hK u = ouGen ha u := thermal_op C.D.ha u
    rw [h1]; change z • (u : Lp ℂ 2 (ouMeasure a)) - ouGenLin ha u = 0
    rw [hu, sub_self]
  have hzΓ' : conj z ∈ nonEig (ouGenLin ha) := by
    intro u hu
    apply ScalarData.inj hgoodT' u
    have h1 : commonOp C.D.ha (thermalData C.D.ha).hν1 (thermalData C.D.ha).hν2
        (thermalData C.D.ha).V (thermalData C.D.ha).hV (thermalData C.D.ha).hK0
        (thermalData C.D.ha).hK u = ouGen ha u := thermal_op C.D.ha u
    rw [h1]; change conj z • (u : Lp ℂ 2 (ouMeasure a)) - ouGenLin ha u = 0
    rw [hu, sub_self]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := by
    intro u hu
    apply ScalarData.inj (z := z) (by rwa [← B.hCN_z]) u
    have hVeq : C.D.V = Pr.Vm.f := funext B.hCD_V
    have hνeq : C.D.ν = ν := B.hCD_ν
    have hT : commonOp C.D.ha C.D.hν1 C.D.hν2 C.D.V C.D.hV C.D.hK0 C.D.hK u =
        commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u := by
      unfold commonOp; congr 1
      · simp [hνeq]
      · exact Lp.ext ((mulOp_ae _ _ _ _ _).trans (by simpa [hVeq] using (mulOp_ae _ _ _ _ _).symm))
    rw [hT]; change z • (u : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2.le Pr.Vm u = 0
    rw [hu, sub_self]
  refine ⟨hzΓ, hzΦ, ?_⟩
  -- identify `Γ z`, `Γ (conj z)`, `Φ z` with `ScalarData.inv`
  have hΓeq : Γ z = (thermalData C.D.ha).inv z := sector_inv_eq_gamma C.D.ha hgoodT HΓ hzΓ
  have hΓeq' : Γ (conj z) = (thermalData C.D.ha).inv (conj z) :=
    sector_inv_eq_gamma C.D.ha hgoodT' HΓ hzΓ'
  have hΦeq : Φ z = C.D.inv C.N.z := sector_inv_eq_phi Pr ha hν1 hν2 HΦ hzΦ B
  -- global bounds for tails
  have hΦn : ‖Φ z‖ ≤ 16 / ‖z‖ := by
    rw [hΦeq]; simpa [B.hCN_z] using ScalarData.inv_norm C.good
  have hnc : ∀ A : Lp ℂ 2 (ouMeasure a), ‖Γ (conj z) A‖ ≤ 16 / ‖z‖ * ‖A‖ := fun A => by
    have h1 : ‖Γ (conj z)‖ ≤ 16 / ‖z‖ := by
      rw [hΓeq']; simpa [Complex.norm_conj] using ScalarData.inv_norm hgoodT'
    exact ((Γ (conj z)).le_opNorm A).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hsup : ∀ (Y : Lp ℂ 2 (ouMeasure a)) (x : ℝ), 0 ≤ x → ‖conjRep ha (Γ z Y) x‖ ≤ 64 * ‖Y‖ :=
    fun Y x hx => by rw [hΓeq]; exact scalarData_row_sup (thermalData C.D.ha) hgoodT hz1 Y hx
  have hsupc : ∀ (A : Lp ℂ 2 (ouMeasure a)) (x : ℝ), 0 ≤ x →
      ‖conjRep ha (Γ (conj z) A) x‖ ≤ 64 * ‖A‖ := fun A x hx => by
    rw [hΓeq']; exact scalarData_row_sup (thermalData C.D.ha) hgoodT' hz1' A hx
  have hΦadj : ∀ g : Lp ℂ 2 (ouMeasure a), ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ 64 * ‖g‖ := fun g => by
    rw [hΦeq]
    exact ⟨ScalarData.adj_mem_form C.good g, fun y hy =>
      scalarData_col_sup C.D C.good (by rwa [B.hCN_z]) g hy⟩
  -- `|c_out(z)| ≤ 1536`
  have hre_z : -(C.N.σ * ‖z‖) ≤ z.re := by rw [← B.hCN_z]; exact C.N.hre
  obtain ⟨gm, gm1, gm2, hm, hm1, hmc, hm1c, hgode, hgnz, hmlim, hrec, -⟩ :=
    sector_recessive_package B.ha hν1 hν2 B.hCN_σ hre_z B.hR_sec
  obtain ⟨-, -, -, -, hc1_raw⟩ :=
    sector_rank_inputs (by linarith [B.ha]) hν1 hν2 B.hμ0 B.hμ1 B.hCN_σ hre_z B.hR_sec
      hm hm1 hmc hm1c (fun x hx => hgode x (by linarith)) (fun x _ => hgnz x) hmlim hrec
      (xc := xof P c₀ (-Z)) ⟨B.xc_ge34, B.xc_le⟩
  have hc1 : ‖cOut a ν Pr.μ z‖ ≤ 1536 := hc1_raw.trans (by nlinarith [hν1, hν2])
  -- tail bookkeeping
  have hρ0 : 0 ≤ ρi := (Real.sqrt_nonneg _).trans (hρ 1 one_pos)
  have hE0 : 0 ≤ sectorBlockErr a ν P c₀ Z (Z₁ + 1) δ εE z :=
    sectorBlockErr_nonneg ha hν hP0 hZ0 B.hδ0 B.hεE0
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 42 * Real.exp (-(Z₁ / 48)) := ⟨_, rfl⟩
  obtain ⟨KE, hKEd⟩ : ∃ KE : ℝ, KE = ν * P ^ 2 * (1 / 2) := ⟨_, rfl⟩
  have hKE0 : 0 ≤ KE := by rw [hKEd]; positivity
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = 64 * (1 + KE * (16 / ‖z‖)) + 64 * KE * (16 / ‖z‖) := ⟨_, rfl⟩
  have hEK : ∀ x, 0 < x → |Pr.ME.f x| ≤ KE := fun x _ => by
    show |Pr.E x| ≤ _
    rw [abs_of_nonneg (B.hE0 x), hKEd]; exact B.hEb x
  have htail : sectorTailErr a ρi KE T Z₁ z =
      Kt * ρi * Real.sqrt T + (3 * Real.sqrt Crho + 1536 * (Real.sqrt Cvv + 1)) * τ := by
    rw [hτ, hKt]; rfl
  have hsT := Real.sqrt_nonneg T
  have hT0 : 0 ≤ sectorTailErr a ρi KE T Z₁ z := by
    rw [htail]; have := Crho_nonneg; rw [hτ, hKt]; positivity
  rw [← hKEd]
  have hxZ12 : 1 / 2 ≤ xof P c₀ (-Z₁) := le_trans B.xc_ge (B.xof_mono (by linarith))
  have hSrρ : ∀ x, 0 < x → |(Pr.Sr hν).f x| ≤ ρi := fun x hx => by
    show |Real.sqrt (ν⁻¹ * Pr.F x)| ≤ ρi
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hρ x hx
  have hSr0 : ∀ x, 0 ≤ (Pr.Sr hν).f x := fun _ => Real.sqrt_nonneg _
  have hSq : ∀ x, (Pr.Sr hν).f x ^ 2 = ν⁻¹ * Pr.F x := fun x => by
    show Real.sqrt (ν⁻¹ * Pr.F x) ^ 2 = _
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν.le) (Pr.hF0 x))]
  have hTi' : IntegrableOn (fun x => (Pr.Sr hν).f x ^ 2) (Ioi 0 ∩ tailSet P c₀ Z₁) := by
    simp only [hSq]; exact hTi
  have hT' : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, (Pr.Sr hν).f x ^ 2 ≤ T := by
    simp only [hSq]; exact hT
  -- cutoff split via `opNorm_le_of_Cc`
  refine opNorm_le_of_Cc (R₀ := Z) (by positivity) fun R hR f h hf hfs hh hhs => ?_
  have hR0 : 0 ≤ R := le_trans hZ0 hR
  have hRR : -R ≤ R := by linarith
  have hZ₁R : Z₁ ≤ R := by linarith
  have hχc : Continuous (cutχ Z₁) := continuous_cutχ Z₁
  have hχ1 : ∀ t, ‖((cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutχ_nonneg _ _)]
    exact cutχ_le_one _ _
  have hχ2 : ∀ t, ‖((1 - cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [cutχ_le_one Z₁ t])]
    linarith [cutχ_nonneg Z₁ t]
  have houtY : ∀ t, t ∉ Icc (-(Z₁ + 1)) (Z₁ + 1) → Z₁ + 1 ≤ |t| := fun t ht => by
    by_contra hlt; push Not at hlt; apply ht
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  set f₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * f t with hf₁d
  set f₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * f t with hf₂d
  set h₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * h t with hh₁d
  set h₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * h t with hh₂d
  have hf₁c : Continuous f₁ := (Complex.continuous_ofReal.comp hχc).mul hf
  have hf₂c : Continuous f₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hf
  have hh₁c : Continuous h₁ := (Complex.continuous_ofReal.comp hχc).mul hh
  have hh₂c : Continuous h₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hh
  have hf₁s : ∀ t, t ∉ Icc (-R) R → f₁ t = 0 := fun t ht => by simp only [hf₁d]; rw [hfs t ht, mul_zero]
  have hf₂s : ∀ t, t ∉ Icc (-R) R → f₂ t = 0 := fun t ht => by simp only [hf₂d]; rw [hfs t ht, mul_zero]
  have hh₁s : ∀ t, t ∉ Icc (-R) R → h₁ t = 0 := fun t ht => by simp only [hh₁d]; rw [hhs t ht, mul_zero]
  have hh₂s : ∀ t, t ∉ Icc (-R) R → h₂ t = 0 := fun t ht => by simp only [hh₂d]; rw [hhs t ht, mul_zero]
  have hf₁Y : ∀ t, t ∉ Icc (-(Z₁ + 1)) (Z₁ + 1) → f₁ t = 0 := fun t ht => by
    simp only [hf₁d]; rw [cutχ_eq_zero (houtY t ht), Complex.ofReal_zero, zero_mul]
  have hh₁Y : ∀ t, t ∉ Icc (-(Z₁ + 1)) (Z₁ + 1) → h₁ t = 0 := fun t ht => by
    simp only [hh₁d]; rw [cutχ_eq_zero (houtY t ht), Complex.ofReal_zero, zero_mul]
  have hf₂0 : ∀ t ∈ Icc (-Z₁) Z₁, f₂ t = 0 := fun t ht => by
    simp only [hf₂d]
    rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
  have hh₂0 : ∀ t ∈ Icc (-Z₁) Z₁, h₂ t = 0 := fun t ht => by
    simp only [hh₂d]
    rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
  have hF : toL2 hf hfs = toL2 hf₁c hf₁s + toL2 hf₂c hf₂s :=
    toL2_split hf hfs hf₁c hf₁s hf₂c hf₂s fun t => by simp only [hf₁d, hf₂d]; push_cast; ring
  have hH : toL2 hh hhs = toL2 hh₁c hh₁s + toL2 hh₂c hh₂s :=
    toL2_split hh hhs hh₁c hh₁s hh₂c hh₂s fun t => by simp only [hh₁d, hh₂d]; push_cast; ring
  have hnF₁ : ‖toL2 hf₁c hf₁s‖ ≤ ‖toL2 hf hfs‖ := norm_toL2_le_of hRR hf₁c hf₁s hf hfs fun t => by
    simp only [hf₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
  have hnF₂ : ‖toL2 hf₂c hf₂s‖ ≤ ‖toL2 hf hfs‖ := norm_toL2_le_of hRR hf₂c hf₂s hf hfs fun t => by
    simp only [hf₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
  have hnH₁ : ‖toL2 hh₁c hh₁s‖ ≤ ‖toL2 hh hhs‖ := norm_toL2_le_of hRR hh₁c hh₁s hh hhs fun t => by
    simp only [hh₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
  have hnH₂ : ‖toL2 hh₂c hh₂s‖ ≤ ‖toL2 hh hhs‖ := norm_toL2_le_of hRR hh₂c hh₂s hh hhs fun t => by
    simp only [hh₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
  -- the block
  have hB1 : ‖⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₁c hh₁s)⟫_ℂ‖ ≤
      sectorBlockErr a ν P c₀ Z (Z₁ + 1) δ εE z * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₁c hh₁s‖ := by
    rw [inner_T_expand]
    have h1 := sector_block_core Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ B hf₁c hf₁Y hh₁c hh₁Y
    have hf₁eq : toL2 hf₁c hf₁s = toL2 hf₁c hf₁Y := rfl
    have hh₁eq : toL2 hh₁c hh₁s = toL2 hh₁c hh₁Y := rfl
    simpa only [hf₁eq, hh₁eq] using h1
  -- the left tail
  have hB2 : ‖⟪toL2 hf₂c hf₂s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh hhs)⟫_ℂ‖ ≤
      sectorTailErr a ρi KE T Z₁ z * ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ := by
    rw [inner_T_expand]
    have hA : ‖⟪toL2 hf₂c hf₂s, conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) (toL2 hh hhs)⟫_ℂ‖ ≤
        64 * (1 + KE * (16 / ‖z‖)) * (ρi * ‖toL2 hh hhs‖) * Real.sqrt T * ‖toL2 hf₂c hf₂s‖ := by
      rw [inner_conjU_schur]
      refine (schur_left_tail_core ha (by norm_num) hsup
        (fun Y => mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ Y⟩) hΦn hKE0 hEK hP0
        (Pr.Sr hν) hSr0 hxZ12 hTi' hT' hf₂c hf₂s hf₂0 _).trans ?_
      have h2 := gauge_norm_le (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hρ0 hSrρ (toL2 hh hhs)
      have hc : 0 ≤ 64 * (1 + KE * (16 / ‖z‖)) := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc) hsT) (norm_nonneg _)
    have hS : ‖⟪toL2 hf₂c hf₂s, thresholdOp (toL2 hh hhs)⟫_ℂ‖ ≤
        3 * (τ * ‖toL2 hf₂c hf₂s‖) * (Real.sqrt Crho * ‖toL2 hh hhs‖) := by
      refine (S0_pair_le hR0 hf₂c hf₂s hh hhs).trans ?_
      have h1 := pair_tail_le hZ₁ hZ₁R continuous_gW gW_nonneg (fun _ => le_rfl) hf₂c hf₂0
      have h2 := integral_gW_norm_le' hR0 hh
      rw [← norm_toL2 hRR hf₂c hf₂s, ← hτ] at h1
      rw [← norm_toL2 hRR hh hhs] at h2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (intervalIntegral.integral_nonneg hRR fun _ _ => mul_nonneg (gW_nonneg _) (norm_nonneg _))
        (by rw [hτ]; positivity)
    have hRk : ‖cOut a ν Pr.μ z * (⟪vL, toL2 hh hhs⟫_ℂ * ⟪toL2 hf₂c hf₂s, uL⟫_ℂ)‖ ≤
        1536 * ((Real.sqrt Cvv * ‖toL2 hh hhs‖) * (τ * ‖toL2 hf₂c hf₂s‖)) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul hc1 (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        (by positivity) (by norm_num)
      · rw [inner_vL_toL2 hRR hh hhs]
        refine (norm_int_real_mul_le hRR continuous_vVec vVec_nonneg hh).trans ?_
        have := integral_vVec_norm_le hR0 hh; rwa [← norm_toL2 hRR hh hhs] at this
      · rw [inner_toL2_uL hRR hf₂c hf₂s]
        refine (norm_int_conj_mul_le hRR continuous_uVec (fun _ => Real.sqrt_nonneg _) hf₂c).trans ?_
        have := pair_tail_le hZ₁ hZ₁R continuous_uVec (fun _ => Real.sqrt_nonneg _) uVec_le_gW
          hf₂c hf₂0
        rwa [← norm_toL2 hRR hf₂c hf₂s, ← hτ] at this
    refine (norm_sub_sub_le_of hA hS hRk).trans ?_
    rw [htail, hKt]
    have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
    have hdiff : ((64 * (1 + KE * (16 / ‖z‖)) + 64 * KE * (16 / ‖z‖)) * ρi * Real.sqrt T +
        (3 * Real.sqrt Crho + 1536 * (Real.sqrt Cvv + 1)) * τ) *
        ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ -
        (64 * (1 + KE * (16 / ‖z‖)) * (ρi * ‖toL2 hh hhs‖) * Real.sqrt T * ‖toL2 hf₂c hf₂s‖ +
          3 * (τ * ‖toL2 hf₂c hf₂s‖) * (Real.sqrt Crho * ‖toL2 hh hhs‖) +
          1536 * ((Real.sqrt Cvv * ‖toL2 hh hhs‖) * (τ * ‖toL2 hf₂c hf₂s‖))) =
        (64 * KE * (16 / ‖z‖) * ρi * Real.sqrt T + 1536 * τ) *
          ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ := by ring
    have hpos : 0 ≤ (64 * KE * (16 / ‖z‖) * ρi * Real.sqrt T + 1536 * τ) *
        ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ := by positivity
    linarith only [hdiff, hpos]
  -- the right tail
  have hB3 : ‖⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
      sectorTailErr a ρi KE T Z₁ z * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ := by
    rw [inner_T_expand]
    have hA : ‖⟪toL2 hf₁c hf₁s, conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
        (64 + 64 * KE * (16 / ‖z‖)) * (ρi * ‖toL2 hf₁c hf₁s‖) * Real.sqrt T *
          ‖toL2 hh₂c hh₂s‖ := by
      rw [inner_conjU_schur]
      refine (schur_right_tail_core ha HΓ hzΓ hzΓ' (by norm_num) (by positivity) hsupc hnc hKE0 hEK
        (by norm_num) hΦadj hP0 (Pr.Sr hν) hSr0 hxZ12 hTi' hT' _ hh₂c hh₂s hh₂0).trans ?_
      have h1 := gauge_norm_le (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hρ0 hSrρ (toL2 hf₁c hf₁s)
      have hc : 0 ≤ 64 + 64 * KE * (16 / ‖z‖) := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc) hsT) (norm_nonneg _)
    have hS : ‖⟪toL2 hf₁c hf₁s, thresholdOp (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
        3 * (Real.sqrt Crho * ‖toL2 hf₁c hf₁s‖) * (τ * ‖toL2 hh₂c hh₂s‖) := by
      refine (S0_pair_le hR0 hf₁c hf₁s hh₂c hh₂s).trans ?_
      have h1 := integral_gW_norm_le' hR0 hf₁c
      have h2 := pair_tail_le hZ₁ hZ₁R continuous_gW gW_nonneg (fun _ => le_rfl) hh₂c hh₂0
      rw [← norm_toL2 hRR hf₁c hf₁s] at h1
      rw [← norm_toL2 hRR hh₂c hh₂s, ← hτ] at h2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (intervalIntegral.integral_nonneg hRR fun _ _ => mul_nonneg (gW_nonneg _) (norm_nonneg _))
        (by have := Crho_nonneg; positivity)
    have hRk : ‖cOut a ν Pr.μ z * (⟪vL, toL2 hh₂c hh₂s⟫_ℂ * ⟪toL2 hf₁c hf₁s, uL⟫_ℂ)‖ ≤
        1536 * ((τ * ‖toL2 hh₂c hh₂s‖) * (1 * ‖toL2 hf₁c hf₁s‖)) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul hc1 (mul_le_mul ?_ ?_ (norm_nonneg _) (by rw [hτ]; positivity))
        (by positivity) (by norm_num)
      · rw [inner_vL_toL2 hRR hh₂c hh₂s]
        refine (norm_int_real_mul_le hRR continuous_vVec vVec_nonneg hh₂c).trans ?_
        have := pair_tail_le hZ₁ hZ₁R continuous_vVec vVec_nonneg vVec_le_gW hh₂c hh₂0
        rwa [← norm_toL2 hRR hh₂c hh₂s, ← hτ] at this
      · rw [inner_toL2_uL hRR hf₁c hf₁s]
        refine (norm_int_conj_mul_le hRR continuous_uVec (fun _ => Real.sqrt_nonneg _) hf₁c).trans ?_
        have := integral_uVec_norm_le hR0 hf₁c
        rw [← norm_toL2 hRR hf₁c hf₁s] at this; linarith
    refine (norm_sub_sub_le_of hA hS hRk).trans ?_
    rw [htail, hKt]
    have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
    have hdiff : ((64 * (1 + KE * (16 / ‖z‖)) + 64 * KE * (16 / ‖z‖)) * ρi * Real.sqrt T +
        (3 * Real.sqrt Crho + 1536 * (Real.sqrt Cvv + 1)) * τ) *
        ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ -
        ((64 + 64 * KE * (16 / ‖z‖)) * (ρi * ‖toL2 hf₁c hf₁s‖) * Real.sqrt T * ‖toL2 hh₂c hh₂s‖ +
          3 * (Real.sqrt Crho * ‖toL2 hf₁c hf₁s‖) * (τ * ‖toL2 hh₂c hh₂s‖) +
          1536 * ((τ * ‖toL2 hh₂c hh₂s‖) * (1 * ‖toL2 hf₁c hf₁s‖))) =
        (64 * KE * (16 / ‖z‖) * ρi * Real.sqrt T + 1536 * Real.sqrt Cvv * τ) *
          ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ := by ring
    have hpos : 0 ≤ (64 * KE * (16 / ‖z‖) * ρi * Real.sqrt T + 1536 * Real.sqrt Cvv * τ) *
        ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ := by positivity
    linarith only [hdiff, hpos]
  -- final assembly
  conv_lhs => rw [hF, inner_add_left]
  have hsplit2 : ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh hhs)⟫_ℂ =
      ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
          cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₁c hh₁s)⟫_ℂ +
      ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
          cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₂c hh₂s)⟫_ℂ := by
    rw [hH, map_add, inner_add_right]
  rw [hsplit2]
  have h1 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hB1 hB3)) hB2)
  have h2 : sectorBlockErr a ν P c₀ Z (Z₁ + 1) δ εE z * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₁c hh₁s‖ ≤
      sectorBlockErr a ν P c₀ Z (Z₁ + 1) δ εE z * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnF₁ hE0) hnH₁ (norm_nonneg _) (by positivity)
  have h3 : sectorTailErr a ρi KE T Z₁ z * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ ≤
      sectorTailErr a ρi KE T Z₁ z * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnF₁ hT0) hnH₂ (norm_nonneg _) (by positivity)
  have h4 : sectorTailErr a ρi KE T Z₁ z * ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ ≤
      sectorTailErr a ρi KE T Z₁ z * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnF₂ hT0) (norm_nonneg _)
  linarith

end SectorOpNorm

end ThermoBlowup.SpecChain
