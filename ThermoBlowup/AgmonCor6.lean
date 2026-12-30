/-
# Task E, part 6: Corollary `agmonv4:coupled`, the prepared point rows (milestone M3)

The prepared sources satisfy the first two conditions of `prelowv4:inputs`:
`‖g‖_{X²} ≤ N(a)P^{-1/2}` and `sup_{[0,3]}|g| ≤ N(a)`; here they are stated componentwise as
`‖g_k‖ ≤ N/√P` with `P ≥ 1` and `|g_k| ≤ N` a.e. on `(0, 3]`.

* `prepared_point_abs`: the M1 argument for an abstract operator `S` with a kernel representation,
  a kernel point bound `B e^{-c√R|x-y|}` and weighted rows `A`: the source is split at physical
  `x = 3` (`tailOp`, the multiplier `1_{y>3}`); the compact part costs `520BN/√R`, the separated
  part `2Ae^{a}e^{-c√R}N` (weighted Cauchy–Schwarz, `inner_le_weighted_tail`);
* `prepared_point` (`agmonv4:prepared-point`, `j = 0, 1, 2`): for `R = |z| ≥ 38025a²` in the
  coupled region, `x ∈ [0, 2]` (which contains the observation window `I_M` when `P` is large) and
  both components: `|(R(z)g)^(x)| ≤ 2¹⁸N/R`, `|(R(z)²g)^(x)| ≤ 2²⁵N/R²`, `|(R(z)³g)^(x)| ≤ 2³¹N/R³`
  (`∂_z^jR = (-1)^jj!R^{j+1}`);
* `prepared_pin` (`agmonv4:prepared-pin`): for a pin `ℓ` with `|ℓU| ≤ (C_ℓ/P)sup_{[0,2]}|U|`
  (the compact norm `≤ CP⁻¹`), `|ℓR^{j+1}g| ≤ C_ℓC_jN/(PR^{j+1})`;
* `prepared_mixed` (`agmonv4:prepared-mixed`): with the fuel weight `√E` bounded by `K_E`
  (`√E ≤ CP`), `a^{-1/4}‖√E(R^{j+1}g)_u‖ ≤ a^{-1/4}K_E(32/R)^{j+1}N/√P`, which together with the
  point bound gives the `Y₀` bound `N(a)√P/R^{j+1}`.
-/
import ThermoBlowup.AgmonCor5

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

section Tail

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The separated part of a source: multiplication by `1_{y>3}`. -/
noncomputable def tailOp : 𝓗 →L[ℂ] 𝓗 :=
  mulOp (Set.indicator (Ioi 3) (fun _ => (1 : ℝ))) (measurable_const.indicator measurableSet_Ioi)
    zero_le_one (fun x => by by_cases hx : x ∈ Ioi (3 : ℝ) <;> simp [Set.indicator, hx])

lemma tailOp_ae (u : 𝓗) :
    ∀ᵐ t ∂(ouMeasure a), (tailOp u : 𝓗) t = ((Set.indicator (Ioi 3) (fun _ => (1 : ℝ)) t : ℝ) : ℂ) *
      u t :=
  mulOp_ae _ _ _ _ u

lemma norm_tailOp_le (u : 𝓗) : ‖tailOp u‖ ≤ ‖u‖ :=
  (norm_mulOp_apply_le _ _ _ _ u).trans (by rw [one_mul])

/-- **The weighted Cauchy–Schwarz inequality against a decaying weight**:
`|⟨K, h⟩| ≤ (∫e^{2c|t-x|}|K|²m)^{1/2}(∫e^{-2c|t-x|}|h|²m)^{1/2}`. -/
lemma inner_le_weighted_tail {x c : ℝ} (hc : 0 ≤ c) {K h : 𝓗} (hK : WInt x c K) :
    ‖inner ℂ K h‖ ≤ √(wI x c K) *
      √(∫ t, Real.exp (-(2 * c * |t - x|)) * ‖h t‖ ^ 2 ∂(ouMeasure a)) := by
  have hK2 := integrable_sq_of_memLp (Lp.memLp K)
  have hh2 := integrable_sq_of_memLp (Lp.memLp h)
  have hum : AEStronglyMeasurable (fun t => Real.exp (c * |t - x|) * ‖K t‖) (ouMeasure a) :=
    (by fun_prop : Continuous fun t => Real.exp (c * |t - x|)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable K).norm
  have hvm : AEStronglyMeasurable (fun t => Real.exp (-(c * |t - x|)) * ‖h t‖) (ouMeasure a) :=
    (by fun_prop : Continuous fun t => Real.exp (-(c * |t - x|))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable h).norm
  have eu : ∀ t, (Real.exp (c * |t - x|) * ‖K t‖) ^ 2 = Real.exp (2 * c * |t - x|) * ‖K t‖ ^ 2 := by
    intro t; rw [mul_pow, exp_sq]; ring_nf
  have ev : ∀ t, (Real.exp (-(c * |t - x|)) * ‖h t‖) ^ 2 =
      Real.exp (-(2 * c * |t - x|)) * ‖h t‖ ^ 2 := by
    intro t; rw [mul_pow, exp_sq]; ring_nf
  have hu2 : Integrable (fun t => (Real.exp (c * |t - x|) * ‖K t‖) ^ 2) (ouMeasure a) := by
    simp only [eu]; exact hK
  have hv2 : Integrable (fun t => (Real.exp (-(c * |t - x|)) * ‖h t‖) ^ 2) (ouMeasure a) := by
    simp only [ev]
    refine hh2.mono' ((by fun_prop : Continuous fun t =>
      Real.exp (-(2 * c * |t - x|))).aestronglyMeasurable.mul hh2.aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : Real.exp (-(2 * c * |t - x|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := abs_nonneg (t - x); nlinarith)
    nlinarith [sq_nonneg ‖h t‖]
  have hcs := integral_mul_le_sqrt (fun t => by positivity) (fun t => by positivity) hum hvm hu2 hv2
  rw [MeasureTheory.L2.inner_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  have e : ∀ t, ‖inner ℂ (K t) (h t)‖ = (Real.exp (c * |t - x|) * ‖K t‖) *
      (Real.exp (-(c * |t - x|)) * ‖h t‖) := by
    intro t
    rw [RCLike.inner_apply', norm_mul, Complex.norm_conj]
    have : Real.exp (c * |t - x|) * Real.exp (-(c * |t - x|)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ‖K t‖ * ‖h t‖ = (Real.exp (c * |t - x|) * Real.exp (-(c * |t - x|))) * (‖K t‖ * ‖h t‖) := by
          rw [this, one_mul]
      _ = _ := by ring
  simp only [e]
  refine hcs.trans (le_of_eq ?_)
  simp only [eu, ev]
  rfl

end Tail

namespace CoupledData

variable {a : ℝ} {C : CoupledData a}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The separated part of a pair. -/
noncomputable def tail2 : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 := (tailOp (a := a)).prodMap tailOp

lemma cpr_tail2 (k : Fin 2) (g : 𝓗 × 𝓗) : cpr k (tail2 g) = tailOp (cpr k g) := by
  fin_cases k <;> simp [cpr, tail2]

/-- The tail term: `|⟨⟨Row, 1_{y>3}g⟩⟩| ≤ 2Ae^{-c(3-x)}N` for weighted rows `A`. -/
lemma tail_bound {z : ℂ} {x : ℝ} (hx2 : x ≤ 2) {Row : 𝓗 × 𝓗} {A : ℝ}
    (hRow : ∀ l, WInt x (√‖z‖ / 65) (cpr l Row) ∧ wI x (√‖z‖ / 65) (cpr l Row) ≤ A ^ 2)
    (hA0 : 0 ≤ A) {N : ℝ} (g : 𝓗 × 𝓗) (hg : ∀ k, ‖cpr k g‖ ≤ N) :
    ‖pinner Row (tail2 g)‖ ≤ 2 * A * Real.exp (-(√‖z‖ / 65)) * N := by
  have hc : 0 ≤ √‖z‖ / 65 := by positivity
  have b : ∀ l, ‖inner ℂ (cpr l Row) (cpr l (tail2 g))‖ ≤ A * Real.exp (-(√‖z‖ / 65)) * N := by
    intro l
    obtain ⟨h1, h2⟩ := hRow l
    refine (inner_le_weighted_tail hc h1).trans ?_
    have hA : √(wI x (√‖z‖ / 65) (cpr l Row)) ≤ A := by
      calc _ ≤ √(A ^ 2) := Real.sqrt_le_sqrt h2
        _ = A := Real.sqrt_sq hA0
    rw [cpr_tail2]
    have hT : ∫ t, Real.exp (-(2 * (√‖z‖ / 65) * |t - x|)) * ‖(tailOp (cpr l g) : 𝓗) t‖ ^ 2
        ∂(ouMeasure a) ≤ (Real.exp (-(√‖z‖ / 65)) * N) ^ 2 := by
      have hint := integrable_sq_of_memLp (Lp.memLp (tailOp (cpr l g)))
      have hle : ∀ᵐ t ∂(ouMeasure a), Real.exp (-(2 * (√‖z‖ / 65) * |t - x|)) *
          ‖(tailOp (cpr l g) : 𝓗) t‖ ^ 2 ≤ Real.exp (-(2 * (√‖z‖ / 65))) *
            ‖(tailOp (cpr l g) : 𝓗) t‖ ^ 2 := by
        filter_upwards [tailOp_ae (cpr l g)] with t ht
        by_cases h3 : t ∈ Ioi (3 : ℝ)
        · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          apply Real.exp_le_exp.mpr
          have : 1 ≤ |t - x| := by
            rw [abs_of_nonneg (by linarith [show (3 : ℝ) < t from h3])]
            linarith [show (3 : ℝ) < t from h3]
          nlinarith
        · rw [ht, Set.indicator_of_notMem h3]; simp
      have h4 : ∫ t, Real.exp (-(2 * (√‖z‖ / 65))) * ‖(tailOp (cpr l g) : 𝓗) t‖ ^ 2 ∂(ouMeasure a)
          = Real.exp (-(2 * (√‖z‖ / 65))) * ‖tailOp (cpr l g)‖ ^ 2 := by
        rw [integral_const_mul, norm_sq_eq_integral]
      have h5 : ‖tailOp (cpr l g)‖ ^ 2 ≤ N ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_tailOp_le _).trans (hg l)) 2
      calc _ ≤ ∫ t, Real.exp (-(2 * (√‖z‖ / 65))) * ‖(tailOp (cpr l g) : 𝓗) t‖ ^ 2
            ∂(ouMeasure a) := integral_mono_ae (hint.const_mul _ |>.mono' (by
              exact ((by fun_prop : Continuous fun t => Real.exp (-(2 * (√‖z‖ / 65) * |t - x|))
                ).aestronglyMeasurable.mul hint.aestronglyMeasurable)) (by
              filter_upwards [hle] with t ht
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact ht))
            (hint.const_mul _) hle
        _ = _ := h4
        _ ≤ Real.exp (-(2 * (√‖z‖ / 65))) * N ^ 2 :=
            mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
        _ = (Real.exp (-(√‖z‖ / 65)) * N) ^ 2 := by rw [mul_pow, exp_sq]; ring_nf
    have hN : 0 ≤ N := (norm_nonneg _).trans (hg l)
    calc _ ≤ A * √(∫ t, Real.exp (-(2 * (√‖z‖ / 65) * |t - x|)) *
          ‖(tailOp (cpr l g) : 𝓗) t‖ ^ 2 ∂(ouMeasure a)) := by gcongr
      _ ≤ A * (Real.exp (-(√‖z‖ / 65)) * N) := by
          gcongr
          calc _ ≤ √((Real.exp (-(√‖z‖ / 65)) * N) ^ 2) := Real.sqrt_le_sqrt hT
            _ = _ := Real.sqrt_sq (by positivity)
      _ = A * Real.exp (-(√‖z‖ / 65)) * N := by ring
  rw [pinner_eq_sum, Fin.sum_univ_two]
  have := norm_add_le (inner ℂ (cpr 0 Row) (cpr 0 (tail2 g)))
    (inner ℂ (cpr 1 Row) (cpr 1 (tail2 g)))
  linarith [b 0, b 1]

/-- The compact integrand: on `[0, 3]` the Gaussian factor is absorbed by half of the decay. -/
lemma compact_pt {B N c x y : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hN : 0 ≤ N) (hx : 0 ≤ x)
    (hx3 : x ≤ 3) (hy : 0 ≤ y) (hy3 : y ≤ 3) (hc : a * 3 ≤ c) {K w : ℂ}
    (hK : ‖K‖ ≤ B * Real.exp (-(c * |x - y|))) (hw : ‖w‖ ≤ N) :
    ‖K * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * w)‖ ≤
      Real.exp (-(a * x ^ 2) / 4) * (B * N * Real.exp (-(c / 2 * |x - y|))) := by
  have hg := gauss_absorb ha hx hx3 hy hy3 hc
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc ‖K‖ * (Real.exp (-(a * y ^ 2) / 4) * ‖w‖) ≤
        (B * Real.exp (-(c * |x - y|))) * (Real.exp (-(a * y ^ 2) / 4) * N) := by gcongr
    _ = B * N * Real.exp (-(c * |x - y|) + -(a * y ^ 2) / 4) := by rw [Real.exp_add]; ring
    _ ≤ B * N * Real.exp (-(a * x ^ 2) / 4 + -(c / 2 * |x - y|)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hN)
        exact Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add]; ring

/-- **The prepared point bound for an abstract operator** (the argument of `agmonv4:physical`):
let `S` map into the form domain in the component `i`, with a kernel representation
`√m(x)(Sg)_i^(x) = Σ_k∫_0^∞ K_k(y)√m(y)g_k(y)dy`, the point bound `|K_k(y)| ≤ Be^{-c√R|x-y|}`
and a row `Row` with weighted norms `≤ A` (`c = 1/65`). For `R ≥ 38025a²`, `0 ≤ x ≤ 2` and a
source with `|g_k| ≤ N` a.e. on `(0, 3]`, `‖g_k‖ ≤ N/√P`, `P ≥ 1`:
`|(Sg)_i^(x)| ≤ 520BN/√R + 2Ae^{a}e^{-c√R}N`. -/
theorem prepared_point_abs (ha : 0 < a) {z : ℂ} (hR : 38025 * a ^ 2 ≤ ‖z‖)
    (S : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 2)
    (hSmem : ∀ g, cpr i (S g) ∈ formDomain ha) (Kr : Fin 2 → ℝ → ℂ)
    (hrep : ∀ g, conjRep ha (cpr i (S g)) x = ∑ k : Fin 2, ∫ y in Ioi 0,
      Kr k y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (cpr k g : 𝓗) y))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hKr : ∀ k y, 0 ≤ y → ‖Kr k y‖ ≤ B * Real.exp (-(√‖z‖ / 65 * |x - y|)))
    (Row : 𝓗 × 𝓗) (hrow : ∀ g, conjRep ha (cpr i (S g)) x = pinner Row g)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hRow : ∀ l, WInt x (√‖z‖ / 65) (cpr l Row) ∧ wI x (√‖z‖ / 65) (cpr l Row) ≤ A ^ 2)
    {N P : ℝ} (hN : 0 ≤ N) (hP : 1 ≤ P) (g : 𝓗 × 𝓗)
    (hg3 : ∀ k, ∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖(cpr k g : 𝓗) y‖ ≤ N)
    (hgP : ∀ k, ‖cpr k g‖ ≤ N / √P) :
    ‖ouRep ha (cpr i (S g)) x‖ ≤
      520 * B / √‖z‖ * N + 2 * A * Real.exp a * Real.exp (-(√‖z‖ / 65)) * N := by
  have hz : 0 < ‖z‖ := by nlinarith
  have hs : 0 < √‖z‖ := Real.sqrt_pos.mpr hz
  have hc : 0 < √‖z‖ / 65 := by positivity
  have h3a : a * 3 ≤ √‖z‖ / 65 := by
    have := Real.sqrt_le_sqrt hR
    rw [show (38025 : ℝ) * a ^ 2 = (195 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
    linarith
  have hgN : ∀ k, ‖cpr k g‖ ≤ N := fun k => (hgP k).trans (div_le_self hN (by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hP))
  -- the split of the source at `x = 3`
  have hsplit : g = (g - tail2 g) + tail2 g := by abel
  have hm1 := hSmem (g - tail2 g)
  have hm2 := hSmem (tail2 g)
  have hsum : conjRep ha (cpr i (S g)) x = conjRep ha (cpr i (S (g - tail2 g))) x +
      conjRep ha (cpr i (S (tail2 g))) x := by
    have h3 : cpr i (S (g - tail2 g)) + cpr i (S (tail2 g)) ∈ formDomain ha := by
      rw [← map_add, ← map_add, ← hsplit]; exact hSmem g
    rw [← conjRep_add_of_mem ha hm1 hm2 h3 hx, ← map_add, ← map_add, ← hsplit]
  have hou : ouRep ha (cpr i (S g)) x =
      (Real.exp (a * x ^ 2 / 4) : ℂ) * conjRep ha (cpr i (S g)) x := by
    unfold conjRep
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show a * x ^ 2 / 4 + -(a * x ^ 2) / 4 = 0 by ring, Real.exp_zero, Complex.ofReal_one,
      one_mul]
  -- the compact part
  have hk : ∀ k, ‖∫ y in Ioi 0, Kr k y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) *
      (cpr k (g - tail2 g) : 𝓗) y)‖ ≤ Real.exp (-(a * x ^ 2) / 4) * (260 * B / √‖z‖ * N) := by
    intro k
    have hFc : Continuous fun y => Real.exp (-(a * x ^ 2) / 4) *
        (B * N * Real.exp (-(√‖z‖ / 65 / 2 * |x - y|))) := by fun_prop
    have hFi : IntegrableOn (Set.indicator (Ioc 0 3) fun y => Real.exp (-(a * x ^ 2) / 4) *
        (B * N * Real.exp (-(√‖z‖ / 65 / 2 * |x - y|)))) (Ioi 0) :=
      ((hFc.integrableOn_Ioc (a := 0) (b := 3)).integrable_indicator measurableSet_Ioc).integrableOn
    have hae : ∀ᵐ y ∂(ouMeasure a), (cpr k (g - tail2 g) : 𝓗) y =
        (cpr k g : 𝓗) y - ((Set.indicator (Ioi 3) (fun _ => (1 : ℝ)) y : ℝ) : ℂ) *
          (cpr k g : 𝓗) y := by
      rw [map_sub, cpr_tail2]
      filter_upwards [Lp.coeFn_sub (cpr k g) (tailOp (cpr k g)), tailOp_ae (cpr k g)] with y h1 h2
      rw [h1, Pi.sub_apply, h2]
    have hpt : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖Kr k y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) *
        (cpr k (g - tail2 g) : 𝓗) y)‖ ≤ Set.indicator (Ioc 0 3) (fun y =>
          Real.exp (-(a * x ^ 2) / 4) * (B * N * Real.exp (-(√‖z‖ / 65 / 2 * |x - y|)))) y := by
      filter_upwards [(ouMeasure_ac a).ae_le hae, (ouMeasure_ac a).ae_le (hg3 k),
        ae_restrict_mem measurableSet_Ioi] with y h1 h2 hy
      rw [h1]
      by_cases hy3 : y ≤ 3
      · have hmem : y ∈ Ioc (0 : ℝ) 3 := ⟨hy, hy3⟩
        have hnot : y ∉ Ioi (3 : ℝ) := fun h => absurd h (not_lt.mpr hy3)
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]
        simp only [Complex.ofReal_zero, zero_mul, sub_zero]
        exact compact_pt ha.le hB0 hN hx (by linarith) hy.le hy3 h3a (hKr k y hy.le) (h2 hy3)
      · have hmem : y ∈ Ioi (3 : ℝ) := lt_of_not_ge hy3
        have hnot : y ∉ Ioc (0 : ℝ) 3 := fun h => hy3 h.2
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]
        simp
    calc _ ≤ ∫ y in Ioi 0, Set.indicator (Ioc 0 3) (fun y => Real.exp (-(a * x ^ 2) / 4) *
          (B * N * Real.exp (-(√‖z‖ / 65 / 2 * |x - y|)))) y :=
          norm_integral_le_of_norm_le hFi hpt
      _ = ∫ y in Ioc 0 3, Real.exp (-(a * x ^ 2) / 4) *
          (B * N * Real.exp (-(√‖z‖ / 65 / 2 * |x - y|))) := by
          rw [setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr Ioc_subset_Ioi_self]
      _ = Real.exp (-(a * x ^ 2) / 4) * (B * N *
          ∫ y in (0)..3, Real.exp (-(√‖z‖ / 65 / 2 * |x - y|))) := by
          rw [integral_const_mul, integral_const_mul, intervalIntegral.integral_of_le (by norm_num)]
      _ ≤ Real.exp (-(a * x ^ 2) / 4) * (B * N * (2 / (√‖z‖ / 65 / 2))) := by
          gcongr
          exact integral_exp_abs_le (by positivity) hx (by linarith)
      _ = Real.exp (-(a * x ^ 2) / 4) * (260 * B / √‖z‖ * N) := by
          field_simp; ring
  have hcomp : ‖conjRep ha (cpr i (S (g - tail2 g))) x‖ ≤
      Real.exp (-(a * x ^ 2) / 4) * (520 * B / √‖z‖ * N) := by
    rw [hrep, Fin.sum_univ_two]
    refine (norm_add_le _ _).trans ?_
    have := add_le_add (hk 0) (hk 1)
    calc _ ≤ _ := this
      _ = _ := by ring
  -- the separated part
  have htail : ‖conjRep ha (cpr i (S (tail2 g))) x‖ ≤
      2 * A * Real.exp (-(√‖z‖ / 65)) * N := by
    rw [hrow]; exact tail_bound hx2 hRow hA0 g hgN
  have hXA : Real.exp (a * x ^ 2 / 4) ≤ Real.exp a := by
    apply Real.exp_le_exp.mpr
    have : x ^ 2 ≤ 4 := by nlinarith
    nlinarith
  rw [hou, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hsum]
  have e1 : Real.exp (a * x ^ 2 / 4) * Real.exp (-(a * x ^ 2) / 4) = 1 := by
    rw [← Real.exp_add, show a * x ^ 2 / 4 + -(a * x ^ 2) / 4 = 0 by ring, Real.exp_zero]
  calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha (cpr i (S (g - tail2 g))) x +
        conjRep ha (cpr i (S (tail2 g))) x‖ ≤ Real.exp (a * x ^ 2 / 4) *
        (Real.exp (-(a * x ^ 2) / 4) * (520 * B / √‖z‖ * N) +
          2 * A * Real.exp (-(√‖z‖ / 65)) * N) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add hcomp htail)
    _ = 520 * B / √‖z‖ * N + Real.exp (a * x ^ 2 / 4) * (2 * A * Real.exp (-(√‖z‖ / 65)) * N) := by
        rw [mul_add, ← mul_assoc, e1, one_mul]
    _ ≤ 520 * B / √‖z‖ * N + Real.exp a * (2 * A * Real.exp (-(√‖z‖ / 65)) * N) := by
        gcongr
    _ = _ := by ring

/-- The quarter-power absorption: `R^{-3/4}e^{a}e^{-√R/65}N ≤ 3136N/R` (`rq R = 2⁶R^{-3/4}`) for
`√R ≥ 195a`. -/
lemma prep_arith {R N : ℝ} (hR : 0 < R) (h195 : 195 * a ≤ √R) (hN : 0 ≤ N) :
    rq R * Real.exp a * Real.exp (-(√R / 65)) * N ≤ 3136 * N / R := by
  have hs : 0 < √R := Real.sqrt_pos.mpr hR
  have ht : 0 < √(√R) := Real.sqrt_pos.mpr hs
  have hst : √R = √(√R) * √(√R) := (Real.mul_self_sqrt hs.le).symm
  have h := prepared_arith ht hst h195 hN le_rfl
  have e1 : rq R = 2 ^ 6 / (√R * √(√R)) := by unfold rq; rw [Real.sqrt_mul hR.le]
  rw [e1]
  rwa [Real.mul_self_sqrt hR.le] at h

/-- **Corollary `agmonv4:coupled`, prepared point rows** (`agmonv4:prepared-point`, M3): for `z` in
the coupled region with `R = |z| ≥ 38025a²` (`C₀ = 38025`), `0 ≤ x ≤ 2` (the window `I_M` around
`x = 1`), both components `i`, and a prepared source (`|g_k| ≤ N` a.e. on `(0, 3]`,
`‖g_k‖ ≤ N/√P`, `P ≥ 1`): `|(R(z)g)_i^(x)| ≤ 2¹⁸N/R`, `|(R(z)²g)_i^(x)| ≤ 2²⁵N/R²`,
`|(R(z)³g)_i^(x)| ≤ 2³¹N/R³` (so `|∂_z^jR(z)g| ≤ j!2^{18+7j-[j=2]}N/R^{j+1}`). -/
theorem prepared_point {z : ℂ} (h : C.Good z) (hR : 38025 * a ^ 2 ≤ ‖z‖) (i : Fin 2) {x : ℝ}
    (hx : 0 ≤ x) (hx2 : x ≤ 2) {N P : ℝ} (hN : 0 ≤ N) (hP : 1 ≤ P) (g : 𝓗 × 𝓗)
    (hg3 : ∀ k, ∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖(cpr k g : 𝓗) y‖ ≤ N)
    (hgP : ∀ k, ‖cpr k g‖ ≤ N / √P) :
    ‖ouRep C.ha (cpr i (C.inv z g)) x‖ ≤ 2 ^ 18 * N / ‖z‖ ∧
    ‖ouRep C.ha (cpr i (C.inv z (C.inv z g))) x‖ ≤ 2 ^ 25 * N / ‖z‖ ^ 2 ∧
    ‖ouRep C.ha (cpr i (C.inv z (C.inv z (C.inv z g)))) x‖ ≤ 2 ^ 31 * N / ‖z‖ ^ 3 := by
  have ha := C.ha
  have hz := h.pos
  have hs : 0 < √‖z‖ := Real.sqrt_pos.mpr hz
  have hss : √‖z‖ * √‖z‖ = ‖z‖ := Real.mul_self_sqrt hz.le
  have h195 : 195 * a ≤ √‖z‖ := by
    have := Real.sqrt_le_sqrt hR
    rwa [show 38025 * a ^ 2 = (195 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
  have hX := prep_arith hz h195 hN
  set X := rq ‖z‖ * Real.exp a * Real.exp (-(√‖z‖ / 65)) * N with hXdef
  have hrq := rq_nonneg ‖z‖
  refine ⟨?_, ?_, ?_⟩
  · have hb := prepared_point_abs C.ha hR (C.inv z) i hx hx2 (fun g => inv_mem_form h g i)
      (fun k y => C.ckernel z i k x y) (ckernel_repr h i hx) (B := 384 / √‖z‖) (by positivity)
      (fun k y hy => ckernel_bound h i k hx hy) (C.crow z i x) (crow_spec h i hx)
      (A := 2 * rq ‖z‖) (by positivity) (fun l => (crow_weighted h i l hx).1) hN hP g hg3 hgP
    have e1 : 520 * (384 / √‖z‖) / √‖z‖ * N = 199680 * N / ‖z‖ := by
      rw [mul_div_assoc', div_div, hss]; ring
    calc _ ≤ _ := hb
      _ = 199680 * N / ‖z‖ + 4 * X := by rw [e1, hXdef]; ring
      _ ≤ 199680 * N / ‖z‖ + 4 * (3136 * N / ‖z‖) := by gcongr
      _ = 212224 * N / ‖z‖ := by ring
      _ ≤ 2 ^ 18 * N / ‖z‖ := by gcongr; norm_num
  · have hb := prepared_point_abs C.ha hR (C.inv z * C.inv z) i hx hx2
      (fun g => inv_mem_form h _ i) (fun k y => C.ckernel1 z i k x y) (ckernel1_repr h i hx)
      (B := 2 ^ 15 / (‖z‖ * √‖z‖)) (by positivity) (fun k y hy => ckernel1_bound h i k hx hy)
      (C.adj z (C.crow z i x)) (crow1_spec h i hx) (A := 64 / ‖z‖ * (2 * rq ‖z‖)) (by positivity)
      (fun l => (crow_weighted h i l hx).2.1) hN hP g hg3 hgP
    have e1 : 520 * (2 ^ 15 / (‖z‖ * √‖z‖)) / √‖z‖ * N = 17039360 * N / ‖z‖ ^ 2 := by
      rw [mul_div_assoc', div_div, mul_assoc, hss]; ring
    calc _ ≤ _ := hb
      _ = 17039360 * N / ‖z‖ ^ 2 + 256 / ‖z‖ * X := by rw [e1, hXdef]; ring
      _ ≤ 17039360 * N / ‖z‖ ^ 2 + 256 / ‖z‖ * (3136 * N / ‖z‖) := by gcongr
      _ = 17842176 * N / ‖z‖ ^ 2 := by field_simp; ring
      _ ≤ 2 ^ 25 * N / ‖z‖ ^ 2 := by gcongr; norm_num
  · have hb := prepared_point_abs C.ha hR (C.inv z * C.inv z * C.inv z) i hx hx2
      (fun g => inv_mem_form h _ i) (fun k y => C.ckernel2 z i k x y) (ckernel2_repr h i hx)
      (B := 2 ^ 21 / (‖z‖ ^ 2 * √‖z‖)) (by positivity) (fun k y hy => ckernel2_bound h i k hx hy)
      (C.adj z (C.adj z (C.crow z i x))) (crow2_spec h i hx)
      (A := 64 / ‖z‖ * (64 / ‖z‖ * (2 * rq ‖z‖))) (by positivity)
      (fun l => (crow_weighted h i l hx).2.2) hN hP g hg3 hgP
    have e1 : 520 * (2 ^ 21 / (‖z‖ ^ 2 * √‖z‖)) / √‖z‖ * N = 1090519040 * N / ‖z‖ ^ 3 := by
      rw [mul_div_assoc', div_div, mul_assoc, hss]; ring
    calc _ ≤ _ := hb
      _ = 1090519040 * N / ‖z‖ ^ 3 + 16384 / ‖z‖ ^ 2 * X := by rw [e1, hXdef]; field_simp; ring
      _ ≤ 1090519040 * N / ‖z‖ ^ 3 + 16384 / ‖z‖ ^ 2 * (3136 * N / ‖z‖) := by gcongr
      _ = 1141899264 * N / ‖z‖ ^ 3 := by field_simp; ring
      _ ≤ 2 ^ 31 * N / ‖z‖ ^ 3 := by gcongr; norm_num

/-- **Corollary `agmonv4:coupled`, the pin** (`agmonv4:prepared-pin`, M3): a pin `ℓ` of compact
norm `≤ C_ℓ/P`, i.e. `|ℓU| ≤ (C_ℓ/P)sup_{i, x ∈ [0, 2]}|U_i^(x)|`, satisfies
`|ℓR(z)^{j+1}g| ≤ C_ℓ2^{18+7j}N/(PR^{j+1})` (`j = 0, 1`; `C_ℓ2³¹N/(PR³)` for `j = 2`) on prepared
sources. -/
theorem prepared_pin {z : ℂ} (h : C.Good z) (hR : 38025 * a ^ 2 ≤ ‖z‖) {N P : ℝ} (hN : 0 ≤ N)
    (hP : 1 ≤ P) (ℓ : 𝓗 × 𝓗 → ℂ) {Cℓ : ℝ}
    (hℓ : ∀ (U : 𝓗 × 𝓗) (M : ℝ), (∀ i x, 0 ≤ x → x ≤ 2 → ‖ouRep C.ha (cpr i U) x‖ ≤ M) →
      ‖ℓ U‖ ≤ Cℓ / P * M)
    (g : 𝓗 × 𝓗) (hg3 : ∀ k, ∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖(cpr k g : 𝓗) y‖ ≤ N)
    (hgP : ∀ k, ‖cpr k g‖ ≤ N / √P) :
    ‖ℓ (C.inv z g)‖ ≤ Cℓ / P * (2 ^ 18 * N / ‖z‖) ∧
    ‖ℓ (C.inv z (C.inv z g))‖ ≤ Cℓ / P * (2 ^ 25 * N / ‖z‖ ^ 2) ∧
    ‖ℓ (C.inv z (C.inv z (C.inv z g)))‖ ≤ Cℓ / P * (2 ^ 31 * N / ‖z‖ ^ 3) :=
  ⟨hℓ _ _ fun i _ hx hx2 => (prepared_point h hR i hx hx2 hN hP g hg3 hgP).1,
    hℓ _ _ fun i _ hx hx2 => (prepared_point h hR i hx hx2 hN hP g hg3 hgP).2.1,
    hℓ _ _ fun i _ hx hx2 => (prepared_point h hR i hx hx2 hN hP g hg3 hgP).2.2⟩

/-- `‖g‖ ≤ N/√P` for the pair from the components. -/
lemma norm_pair_le {N P : ℝ} {g : 𝓗 × 𝓗} (hgP : ∀ k, ‖cpr k g‖ ≤ N / √P) : ‖g‖ ≤ N / √P :=
  norm_le_of_cpr hgP

/-- **Corollary `agmonv4:coupled`, the fuel part of the observation norm**
(`agmonv4:prepared-mixed`, M3): for the fuel weight `√E` (a bounded multiplier, `|√E| ≤ K_E`),
`‖√E(R(z)^{j+1}g)_u‖ ≤ K_E(32/R)^{j+1}N/√P`; with `K_E ≤ C_EP` and the prepared point bound this
gives `‖R^{j+1}g‖_{Y₀} = sup_{I_M}|·| + a^{-1/4}‖√E(·)_u‖ ≤ (2^{18+7j} + 32^{j+1}C_Ea^{-1/4})√PN/R^{j+1}`
(`prepared_Y0`). -/
theorem prepared_fuel {z : ℂ} (h : C.Good z) (sqrtE : Mult) {N P : ℝ} (g : 𝓗 × 𝓗)
    (hgP : ∀ k, ‖cpr k g‖ ≤ N / √P) :
    ‖(sqrtE.op : 𝓗 →L[ℂ] 𝓗) (cpr 0 (C.inv z g))‖ ≤ sqrtE.K * (32 / ‖z‖) * (N / √P) ∧
    ‖(sqrtE.op : 𝓗 →L[ℂ] 𝓗) (cpr 0 (C.inv z (C.inv z g)))‖ ≤
      sqrtE.K * (32 / ‖z‖) ^ 2 * (N / √P) ∧
    ‖(sqrtE.op : 𝓗 →L[ℂ] 𝓗) (cpr 0 (C.inv z (C.inv z (C.inv z g))))‖ ≤
      sqrtE.K * (32 / ‖z‖) ^ 3 * (N / √P) := by
  have hz := h.pos
  have hn := inv_norm h
  have hg := norm_pair_le hgP
  have hE : ∀ U : 𝓗 × 𝓗, ‖(sqrtE.op : 𝓗 →L[ℂ] 𝓗) (cpr 0 U)‖ ≤ sqrtE.K * ‖U‖ := fun U =>
    ((sqrtE.op : 𝓗 →L[ℂ] 𝓗).le_opNorm _).trans (mul_le_mul (sqrtE.norm_op_le (μ := ouMeasure a))
      (norm_cpr_le 0 U) (norm_nonneg _) sqrtE.K0)
  have hR1 : ∀ U : 𝓗 × 𝓗, ‖C.inv z U‖ ≤ 32 / ‖z‖ * ‖U‖ := fun U =>
    ((C.inv z).le_opNorm U).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hK := sqrtE.K0
  have h32 : 0 ≤ 32 / ‖z‖ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ sqrtE.K * ‖C.inv z g‖ := hE _
      _ ≤ sqrtE.K * (32 / ‖z‖ * (N / √P)) :=
          mul_le_mul_of_nonneg_left ((hR1 g).trans (mul_le_mul_of_nonneg_left hg h32)) hK
      _ = _ := by ring
  · calc _ ≤ sqrtE.K * ‖C.inv z (C.inv z g)‖ := hE _
      _ ≤ sqrtE.K * (32 / ‖z‖ * (32 / ‖z‖ * (N / √P))) :=
          mul_le_mul_of_nonneg_left ((hR1 _).trans (mul_le_mul_of_nonneg_left
            ((hR1 g).trans (mul_le_mul_of_nonneg_left hg h32)) h32)) hK
      _ = _ := by ring
  · calc _ ≤ sqrtE.K * ‖C.inv z (C.inv z (C.inv z g))‖ := hE _
      _ ≤ sqrtE.K * (32 / ‖z‖ * (32 / ‖z‖ * (32 / ‖z‖ * (N / √P)))) :=
          mul_le_mul_of_nonneg_left ((hR1 _).trans (mul_le_mul_of_nonneg_left
            ((hR1 _).trans (mul_le_mul_of_nonneg_left
              ((hR1 g).trans (mul_le_mul_of_nonneg_left hg h32)) h32)) h32)) hK
      _ = _ := by ring

/-- The arithmetic of the `Y₀` bound: a point value `≤ C_jN/R^m` and a fuel part
`≤ K_E(32/R)^mN/√P` with `K_E ≤ C_EP`, `P ≥ 1` give `≤ (C_j + 32^mC_Ea₄)√PN/R^m`. -/
lemma y0_combine {R N P KE CE Cj a4 T F : ℝ} (m : ℕ) (hR : 0 < R) (hN : 0 ≤ N) (hP : 1 ≤ P)
    (ha4 : 0 ≤ a4) (hKE : KE ≤ CE * P) (hT : T ≤ Cj * N / R ^ m) (hCj : 0 ≤ Cj)
    (hF : F ≤ KE * (32 / R) ^ m * (N / √P)) :
    T + a4 * F ≤ (Cj + 32 ^ m * CE * a4) * √P * N / R ^ m := by
  have hsP : 1 ≤ √P := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hP
  have hPpos : 0 < P := by linarith
  have hsPpos : 0 < √P := by linarith
  have hPP : P / √P = √P := by rw [div_eq_iff hsPpos.ne', Real.mul_self_sqrt hPpos.le]
  have hF' : F ≤ 32 ^ m * CE * √P * N / R ^ m := by
    calc F ≤ KE * (32 / R) ^ m * (N / √P) := hF
      _ ≤ CE * P * (32 / R) ^ m * (N / √P) := by gcongr
      _ = 32 ^ m * CE * (P / √P) * N / R ^ m := by rw [div_pow]; ring
      _ = 32 ^ m * CE * √P * N / R ^ m := by rw [hPP]
  have hT' : Cj * N / R ^ m ≤ Cj * √P * N / R ^ m := by
    gcongr
    nlinarith
  calc T + a4 * F ≤ Cj * √P * N / R ^ m + a4 * (32 ^ m * CE * √P * N / R ^ m) := by
        gcongr
        exact hT.trans hT'
    _ = _ := by ring

/-- **The `Y₀` bound of `agmonv4:prepared-mixed`** (`j = 0, 1, 2`): with `√E ≤ C_EP`, for
`x ∈ [0, 2]` and both components: `|(R^{j+1}g)_i^(x)| + a^{-1/4}‖√E(R^{j+1}g)_u‖ ≤
(C_j + 32^{j+1}C_Ea^{-1/4})√PN/R^{j+1}` with `C_0 = 2¹⁸`, `C_1 = 2²⁵`, `C_2 = 2³¹`. -/
theorem prepared_Y0 {z : ℂ} (h : C.Good z) (hR : 38025 * a ^ 2 ≤ ‖z‖) (sqrtE : Mult) {CE : ℝ}
    {N P : ℝ} (hN : 0 ≤ N) (hP : 1 ≤ P) (hKE : sqrtE.K ≤ CE * P) (g : 𝓗 × 𝓗)
    (hg3 : ∀ k, ∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖(cpr k g : 𝓗) y‖ ≤ N)
    (hgP : ∀ k, ‖cpr k g‖ ≤ N / √P) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    ‖ouRep C.ha (cpr i (C.inv z g)) x‖ +
        a ^ (-(1 / 4 : ℝ)) * ‖(sqrtE.op : 𝓗 →L[ℂ] 𝓗) (cpr 0 (C.inv z g))‖ ≤
      (2 ^ 18 + 32 ^ 1 * CE * a ^ (-(1 / 4 : ℝ))) * √P * N / ‖z‖ ^ 1 ∧
    ‖ouRep C.ha (cpr i (C.inv z (C.inv z g))) x‖ +
        a ^ (-(1 / 4 : ℝ)) * ‖(sqrtE.op : 𝓗 →L[ℂ] 𝓗) (cpr 0 (C.inv z (C.inv z g)))‖ ≤
      (2 ^ 25 + 32 ^ 2 * CE * a ^ (-(1 / 4 : ℝ))) * √P * N / ‖z‖ ^ 2 ∧
    ‖ouRep C.ha (cpr i (C.inv z (C.inv z (C.inv z g)))) x‖ +
        a ^ (-(1 / 4 : ℝ)) * ‖(sqrtE.op : 𝓗 →L[ℂ] 𝓗) (cpr 0 (C.inv z (C.inv z (C.inv z g))))‖ ≤
      (2 ^ 31 + 32 ^ 3 * CE * a ^ (-(1 / 4 : ℝ))) * √P * N / ‖z‖ ^ 3 := by
  have hz := h.pos
  have ha4 : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg C.ha.le _
  obtain ⟨p0, p1, p2⟩ := prepared_point h hR i hx hx2 hN hP g hg3 hgP
  obtain ⟨f0, f1, f2⟩ := prepared_fuel h sqrtE g hgP
  refine ⟨y0_combine 1 hz hN hP ha4 hKE (by rw [pow_one]; exact p0) (by norm_num)
      (by rw [pow_one]; exact f0),
    y0_combine 2 hz hN hP ha4 hKE p1 (by norm_num) f1,
    y0_combine 3 hz hN hP ha4 hKE p2 (by norm_num) f2⟩

/-- **The paper's sector lies in the coupled region**: `|arg z| ≤ π/2 + δ₀` (`0 ≤ δ₀ < π/8`),
`|z| > 10a` and `|z| > 64K` give `z ∈ U`. -/
theorem mem_U_of_arg {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) (hδ1 : δ₀ < π / 8) {z : ℂ}
    (harg : |Complex.arg z| ≤ π / 2 + δ₀) (h10 : 10 * a < ‖z‖) (hK : 64 * C.K < ‖z‖) :
    z ∈ C.U := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hK
    linarith [C.K_nonneg]
  have h1 := ScalarData.sector_of_arg_strict hδ0 hδ1 hz0 harg
  refine ⟨?_, h10, hK⟩
  have := norm_nonneg z
  linarith

end CoupledData

end ThermoBlowup.AgmonScalar
