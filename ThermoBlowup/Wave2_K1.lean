/-
Copyright (c) 2026. All rights reserved.

# Track K, File 1: Exact Paired-Input Measure (`pairmeasurev4:lemma`) and Dilation Kernel
(`driftkernelv4:multiplier`, `driftkernelv4:theorem`, `driftkernelv4:commutator`)

This file formalizes:

1. **Lemma `pairmeasurev4:lemma`** (*Exact paired-input measure*, paper lines 19490–19555):
   * `causalFilter`, `causalFilter_hasDerivAt`: the causal filter
     `k(t) = ∫_{-∞}^t e^{-ϖ(t-s)} j(s) ds` solves `k' = j - ϖk` for every bounded continuous
     `j : ℝ → ℂ` and is Bochner integrable for every bounded measurable `j`.
   * `pairKernelCont`, `pairKernelAtom`, `pairTVMeasure`: the operator-valued finite measure
     `d𝖪_pair(t) = 1_{t ≥ 0} e^{-ϖ t} (-F_a, 1, -ϖ) dt + (0, 0, 1) δ₀(dt)` and its exact
     total-variation measure on `ℝ` with respect to either `Y₀` or `Y₀ + X²`.
   * `pairmeasurev4_abstract`: full abstract statement (exact augmented ODE solution with `R = 0`,
     convolution representation against `d𝖪_pair`, and exponentially weighted `q`-th total-variation
     moment `≤ C_q / a^q` for every `q ∈ ℕ` and `0 < c ≤ 1`).
   * `refCol_nice_family`, `pairmeasurev4_family`: **unconditional constructed-family theorem**
     (`hF : ColdFamily K K'`), proving `refCol ∈ pairFormDomain`, `pinX (refCol) = 1`,
     `y0Norm (refCol) ≤ C P`, `‖refCol‖_{X²} ≤ C P`, and every displayed conclusion of Lemma
     `pairmeasurev4:lemma` for both `Y₀` and `Y₀ + X²` observations.

2. **Lemma `driftkernelv4:multiplier`** (*The bounded reduced dilation multiplier*, paper lines
   18890–18983):
   * `bounded_extension_of_adjoint_graph`: Hilbert-space adjoint duality giving the bounded
     extension of `R_Q(z) D` from the adjoint graph bound on `D^* R_Q(z)^*`.
   * `iteratedDeriv_multiplier_eq`: exact identity
     `∂_z^j F_D(z) = (-1)^j j! R_Q(z)^j F_D(z)` for every `j : ℕ` on the strip neighborhood.
   * `driftkernelv4_multiplier`: full low/high bounds (`driftkernelv4:low`, `driftkernelv4:high`,
     `driftkernelv4:lowderiv`, `driftkernelv4:highderiv`) for every `j : ℕ`.

3. **Theorem `driftkernelv4:theorem`** (*Positive time moments of the dilation kernel*, paper lines
   18985–19023):
   * `driftkernelv4_theorem`: via `Dyadic.derivative_band_inversion`, constructs a Bochner
     integrable `H_D : ℝ → E` representing `t K_D` (`∫ e^{-iωt} H_D(t) dt = -F_D'(iω)`) with
     `∫ |t|^{q-1} e^{ca|t|} ‖H_D(t)‖ dt ≤ N_q(a) P / a^q` for every integer `q ≥ 1` and fixed
     `0 < c < b`, and the equivalent positive time moment bound for `K_D(t) = H_D(t)/t` off zero.

4. **Corollary `driftkernelv4:commutator`** (*A scalar coefficient difference supplies the time
   factor*, paper lines 19026–19051):
   * `driftkernelv4_commutator`, `driftkernelv4_commutator_weighted`: absolute integrability on
     `{t}ᶜ` (and on `ℝ`), unweighted `L^∞` (`eLpNorm · ⊤`) bound, and exponentially weighted bound
     for `(\mathcal C_{b₀} h)(t) = ∫_{s ≠ t} (b₀(t) - b₀(s)) K_D(t - s) h(s) ds`.
   * `driftkernelv4_commutator_of_multiplier`: end-to-end corollary chaining
     `driftkernelv4_multiplier` → `driftkernelv4_theorem` → `driftkernelv4_commutator`.
-/
import ThermoBlowup.R10Defs
import ThermoBlowup.DyadicInversion
import ThermoBlowup.ThermalSplit
import ThermoBlowup.AgmonScalar5

open Real Complex MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.Wave2

open ThermoBlowup.R10 ThermoBlowup.AgmonScalar ThermoBlowup.Dyadic

/-! ### Part 1: Lemma `pairmeasurev4:lemma` (Exact paired-input measure) -/

section PairMeasureAbstract

/-- The causal filter response `k(t) = ∫_{-∞}^t e^{-ϖ(t - s)} j(s) ds` for `j : ℝ → ℂ`. -/
noncomputable def causalFilter (ϖ : ℝ) (j : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in Iic t, ((Real.exp (-(ϖ * (t - s))) : ℝ) : ℂ) * j s

/-- The exponential `s ↦ e^{ϖ s}` is integrable on `Iic t` when `ϖ > 0`. -/
lemma integrableOn_exp_Iic {ϖ : ℝ} (hϖ : 0 < ϖ) (t : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (ϖ * s)) (Iic t) := by
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-ϖ * u)) (Ici (-t)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (exp_neg_integrableOn_Ioi (-t) hϖ)
  have h2 : Integrable ((Ici (-t)).indicator (fun u : ℝ => Real.exp (-ϖ * u))) :=
    (integrable_indicator_iff measurableSet_Ici).mpr h1
  have h3 : Integrable (fun s : ℝ => (Ici (-t)).indicator (fun u : ℝ => Real.exp (-ϖ * u)) (-s)) :=
    h2.comp_neg
  have h4 : (fun s : ℝ => (Ici (-t)).indicator (fun u : ℝ => Real.exp (-ϖ * u)) (-s)) =
      (Iic t).indicator (fun s : ℝ => Real.exp (ϖ * s)) := by
    funext s
    by_cases hst : s ≤ t
    · have h1' : -s ∈ Ici (-t) := by simp [hst]
      have h2' : s ∈ Iic t := hst
      rw [indicator_of_mem h1', indicator_of_mem h2']
      congr 1; ring
    · have h1' : -s ∉ Ici (-t) := by simp [hst]
      have h2' : s ∉ Iic t := hst
      rw [indicator_of_notMem h1', indicator_of_notMem h2']
  rw [h4, integrable_indicator_iff measurableSet_Iic] at h3
  exact h3

/-- The causal filter integrand is integrable on `Iic t` for any bounded measurable `j`. -/
lemma causalFilter_integrableOn {ϖ J : ℝ} (hϖ : 0 < ϖ) {j : ℝ → ℂ}
    (hj_meas : AEStronglyMeasurable j volume) (hj_bd : ∀ s, ‖j s‖ ≤ J) (t : ℝ) :
    IntegrableOn (fun s : ℝ => ((Real.exp (-(ϖ * (t - s))) : ℝ) : ℂ) * j s) (Iic t) := by
  have hJ : 0 ≤ J := (norm_nonneg _).trans (hj_bd 0)
  have hdom : IntegrableOn (fun s : ℝ => Real.exp (-(ϖ * t)) * J * Real.exp (ϖ * s)) (Iic t) :=
    (integrableOn_exp_Iic hϖ t).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul hj_meas).restrict
  · rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards with s _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have e : Real.exp (-(ϖ * (t - s))) = Real.exp (-(ϖ * t)) * Real.exp (ϖ * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (hj_bd s)
      (mul_nonneg (Real.exp_pos (-(ϖ * t))).le (Real.exp_pos (ϖ * s)).le)
    calc Real.exp (-(ϖ * t)) * Real.exp (ϖ * s) * ‖j s‖
        ≤ Real.exp (-(ϖ * t)) * Real.exp (ϖ * s) * J := h1
      _ = Real.exp (-(ϖ * t)) * J * Real.exp (ϖ * s) := by ring

/-- Factorization `k(t) = e^{-ϖ t} ∫_{-∞}^t e^{ϖ s} j(s) ds`. -/
lemma causalFilter_eq_mul (ϖ : ℝ) (j : ℝ → ℂ) (t : ℝ) :
    causalFilter ϖ j t =
      ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) * ∫ s in Iic t, ((Real.exp (ϖ * s) : ℝ) : ℂ) * j s := by
  unfold causalFilter
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun s _ => ?_
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  have he : -(ϖ * (t - s)) = -(ϖ * t) + ϖ * s := by ring
  rw [he]

/-- Splitting `∫_{Iic t} g = ∫_{Iic 0} g + ∫_0^t g` for functions integrable on `Iic (max 0 t)`. -/
lemma setIntegral_Iic_eq_add_intervalIntegral {g : ℝ → ℂ} {t : ℝ}
    (hg : IntegrableOn g (Iic (max 0 t))) :
    ∫ s in Iic t, g s = (∫ s in Iic (0 : ℝ), g s) + ∫ s in (0 : ℝ)..t, g s := by
  rcases le_total 0 t with h0t | ht0
  · have hmax : max 0 t = t := max_eq_right h0t
    rw [hmax] at hg
    rw [intervalIntegral.integral_of_le h0t]
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 t) := Set.Iic_disjoint_Ioc le_rfl
    have hunion : Iic (0 : ℝ) ∪ Ioc 0 t = Iic t := Set.Iic_union_Ioc_eq_Iic h0t
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
      (hg.mono_set (Iic_subset_Iic.mpr h0t)) (hg.mono_set Ioc_subset_Iic_self)]
  · have hmax : max 0 t = 0 := max_eq_left ht0
    rw [hmax] at hg
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht0]
    have hdisj : Disjoint (Iic t) (Ioc t 0) := Set.Iic_disjoint_Ioc le_rfl
    have hunion : Iic t ∪ Ioc t 0 = Iic (0 : ℝ) := Set.Iic_union_Ioc_eq_Iic ht0
    have hadd := setIntegral_union hdisj measurableSet_Ioc
      (hg.mono_set (Iic_subset_Iic.mpr ht0)) (hg.mono_set Ioc_subset_Iic_self)
    rw [hunion] at hadd
    rw [hadd]
    abel

/-- **Lemma `pairmeasurev4:lemma`, the causal ODE `k' = j - ϖk`**: for continuous bounded
`j : ℝ → ℂ` and `ϖ > 0`, `k(t) = ∫_{-∞}^t e^{-ϖ(t - s)} j(s) ds` is differentiable everywhere with
`k'(t) = j(t) - ϖ k(t)`. -/
theorem causalFilter_hasDerivAt {ϖ J : ℝ} (hϖ : 0 < ϖ) {j : ℝ → ℂ}
    (hj_cont : Continuous j) (hj_bd : ∀ s, ‖j s‖ ≤ J) (t : ℝ) :
    HasDerivAt (causalFilter ϖ j) (j t - (ϖ : ℂ) * causalFilter ϖ j t) t := by
  have hJ : 0 ≤ J := (norm_nonneg _).trans (hj_bd 0)
  set g : ℝ → ℂ := fun s => ((Real.exp (ϖ * s) : ℝ) : ℂ) * j s with hgdef
  have hgc : Continuous g := (Complex.continuous_ofReal.comp (by fun_prop)).mul hj_cont
  have hgint : ∀ u : ℝ, IntegrableOn g (Iic u) := fun u => by
    refine ((integrableOn_exp_Iic hϖ u).const_mul J).mono' hgc.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards with s _
    rw [hgdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have := mul_le_mul_of_nonneg_left (hj_bd s) (Real.exp_pos (ϖ * s)).le
    linarith
  have hsplit : ∀ u : ℝ, ∫ s in Iic u, g s = (∫ s in Iic (0 : ℝ), g s) + ∫ s in (0 : ℝ)..u, g s :=
    fun u => setIntegral_Iic_eq_add_intervalIntegral (hgint (max 0 u))
  have hrep : causalFilter ϖ j = fun u =>
      ((Real.exp (-(ϖ * u)) : ℝ) : ℂ) * ((∫ s in Iic (0 : ℝ), g s) + ∫ s in (0 : ℝ)..u, g s) := by
    funext u; rw [causalFilter_eq_mul, hsplit u]
  rw [hrep]
  have h1 : HasDerivAt (fun u : ℝ => ((Real.exp (-(ϖ * u)) : ℝ) : ℂ))
      (((Real.exp (-(ϖ * t)) * -(ϖ * 1) : ℝ) : ℂ)) t :=
    (((hasDerivAt_id' t).const_mul ϖ).neg.exp).ofReal_comp
  have h2 : HasDerivAt (fun u : ℝ => (∫ s in Iic (0 : ℝ), g s) + ∫ s in (0 : ℝ)..u, g s)
      (g t) t := by
    have := (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (∫ s in Iic (0 : ℝ), g s)
    simpa using this
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  dsimp only
  rw [← hsplit t, hgdef]
  have hexp : ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) * ((Real.exp (ϖ * t) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have hfac : ((Real.exp (-(ϖ * t)) * -(ϖ * 1) : ℝ) : ℂ) * ∫ s in Iic t, ((Real.exp (ϖ * s) : ℝ) : ℂ) * j s =
      -((ϖ : ℂ) * (((Real.exp (-(ϖ * t)) : ℝ) : ℂ) * ∫ s in Iic t, ((Real.exp (ϖ * s) : ℝ) : ℂ) * j s)) := by
    push_cast; ring
  rw [hfac]
  dsimp only
  have hcancel : ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) * (((Real.exp (ϖ * t) : ℝ) : ℂ) * j t) = j t := by
    rw [← mul_assoc, hexp, one_mul]
  rw [hcancel]
  ring

/-- The continuous density of the paired-input kernel `1_{t ≥ 0} e^{-ϖ t} (-F_a, 1, -ϖ)`. -/
noncomputable def pairKernelCont {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Fa : E) (ϖ t : ℝ) : E × ℂ × ℂ :=
  if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) • (-Fa, (1 : ℂ), -(ϖ : ℂ)) else 0

/-- The Dirac atom coefficient `(0, 0, 1)` of `d𝖪_pair` at `t = 0`. -/
def pairKernelAtom {E : Type*} [Zero E] : E × ℂ × ℂ := (0, 0, 1)

/-- The exact total-variation measure `d|𝖪_pair|` on `ℝ` for a given field norm `N_W = ‖F_a‖` and
filter rate `ϖ`: `1_{t ≥ 0} e^{-ϖ t} (N_W + 1 + ϖ) dt + δ₀(dt)` (equation
`pairmeasurev4:kernel`). -/
noncomputable def pairTVMeasure (N_W ϖ : ℝ) : Measure ℝ :=
  (volume.restrict (Ici (0 : ℝ))).withDensity
      (fun t => ENNReal.ofReal (Real.exp (-(ϖ * t)) * (N_W + 1 + ϖ))) +
    Measure.dirac 0

/-- Convolution of a bounded measurable scalar input `j` with the finite operator-valued measure
`d𝖪_pair(t) = 1_{t ≥ 0} e^{-ϖ t} (-F_a, 1, -ϖ) dt + (0, 0, 1) δ₀(dt)` equals
`(W(t), k(t), j(t) - ϖ k(t))` with `W = -F_a k`. -/
theorem pairKernel_conv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (Fa : E) {ϖ J : ℝ} (hϖ : 0 < ϖ) {j : ℝ → ℂ} (hj_meas : AEStronglyMeasurable j volume)
    (hj_bd : ∀ s, ‖j s‖ ≤ J) (t : ℝ) :
    Integrable (fun s => j s • pairKernelCont Fa ϖ (t - s)) ∧
      (∫ s, j s • pairKernelCont Fa ϖ (t - s)) + j t • pairKernelAtom =
        (-(causalFilter ϖ j t) • Fa, causalFilter ϖ j t, j t - (ϖ : ℂ) * causalFilter ϖ j t) := by
  have hint := causalFilter_integrableOn hϖ hj_meas hj_bd t
  set f : ℝ → ℂ := (Iic t).indicator (fun s => ((Real.exp (-(ϖ * (t - s))) : ℝ) : ℂ) * j s)
    with hfdef
  have hfint : Integrable f :=
    (integrable_indicator_iff measurableSet_Iic).mpr hint
  have hvec : (fun s => j s • pairKernelCont Fa ϖ (t - s)) =
      fun s => f s • (-Fa, (1 : ℂ), -(ϖ : ℂ)) := by
    funext s
    simp only [pairKernelCont, hfdef, sub_nonneg]
    by_cases hst : s ≤ t
    · simp only [hst, ↓reduceIte, indicator_of_mem (mem_Iic.mpr hst), smul_smul, mul_comm]
    · have hnot : s ∉ Iic t := hst
      simp only [hst, ↓reduceIte, smul_zero, indicator_of_notMem hnot, zero_smul]
  rw [hvec]
  refine ⟨hfint.smul_const (-Fa, (1 : ℂ), -(ϖ : ℂ)), ?_⟩
  rw [integral_smul_const, hfdef, integral_indicator measurableSet_Iic]
  change (causalFilter ϖ j t) • (-Fa, (1 : ℂ), -(ϖ : ℂ)) + j t • (0, 0, 1) = _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [smul_neg, neg_smul]
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_neg, mul_one]
    ring

/-- The exact weighted `q`-th moment of the total-variation measure `pairTVMeasure N_W ϖ`:
`∫ |t|^q e^{c a |t|} d|𝖪_pair|(t) = (N_W + 1 + ϖ) · q! / (ϖ - c a)^{q+1} + (if q = 0 then 1 else 0)`. -/
theorem pairTVMeasure_moment {N_W ϖ c a : ℝ} (hN : 0 ≤ N_W) (hϖ : 0 < ϖ)
    (hκ : 0 < ϖ - c * a) (q : ℕ) :
    Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)) (pairTVMeasure N_W ϖ) ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) ∂(pairTVMeasure N_W ϖ) =
        (N_W + 1 + ϖ) * (q.factorial / (ϖ - c * a) ^ (q + 1)) + if q = 0 then 1 else 0 := by
  have hcoef : 0 ≤ N_W + 1 + ϖ := by linarith
  set μ₁ : Measure ℝ := (volume.restrict (Ici (0 : ℝ))).withDensity
    (fun t => ENNReal.ofReal (Real.exp (-(ϖ * t)) * (N_W + 1 + ϖ))) with hμ₁def
  set φ : ℝ → ℝ := fun t => |t| ^ q * Real.exp (c * a * |t|) with hφdef
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_nonneg : ∀ t, 0 ≤ φ t := fun t => by rw [hφdef]; positivity
  -- Integrability on `Ioi 0` of `t^q e^{-(ϖ - ca) t}`
  have hgam_int : IntegrableOn (fun t : ℝ => t ^ q * Real.exp (-((ϖ - c * a) * t))) (Ioi 0) := by
    set κ := (ϖ - c * a) / 2 with hκdef
    have hκ2 : 0 < κ := by linarith
    have hdom : IntegrableOn (fun t : ℝ => ((q.factorial : ℝ) / κ ^ q) * Real.exp (-κ * t)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hκ2).const_mul _
    refine hdom.mono' (by fun_prop : Continuous fun t : ℝ => t ^ q * Real.exp (-((ϖ - c * a) * t))).aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow := Real.pow_div_factorial_le_exp (κ * t) (by positivity) q
    have hfac : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
    have h1 : t ^ q * Real.exp (-(κ * t)) ≤ (q.factorial : ℝ) / κ ^ q := by
      have hmul : (κ * t) ^ q ≤ Real.exp (κ * t) * (q.factorial : ℝ) := by
        rwa [div_le_iff₀ hfac] at hpow
      rw [mul_pow] at hmul
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have he : Real.exp (-((ϖ - c * a) * t)) = Real.exp (-(κ * t)) * Real.exp (-κ * t) := by
      rw [← Real.exp_add]; congr 1; rw [hκdef]; ring
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hIoi_eq : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-(ϖ * t)) * (N_W + 1 + ϖ) * φ t =
        (N_W + 1 + ϖ) * (t ^ q * Real.exp (-((ϖ - c * a) * t))) := by
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only [φ]
    rw [abs_of_pos ht0]
    have e : Real.exp (-(ϖ * t)) * Real.exp (c * a * t) = Real.exp (-((ϖ - c * a) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(ϖ * t)) * (N_W + 1 + ϖ) * (t ^ q * Real.exp (c * a * t))
        = (N_W + 1 + ϖ) * (t ^ q * (Real.exp (-(ϖ * t)) * Real.exp (c * a * t))) := by ring
      _ = (N_W + 1 + ϖ) * (t ^ q * Real.exp (-((ϖ - c * a) * t))) := by rw [e]
  have hd_meas : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(ϖ * t)) * (N_W + 1 + ϖ))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hμ₁_int : Integrable φ μ₁ := by
    rw [hμ₁def, integrable_withDensity_iff hd_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    change IntegrableOn _ (Ici (0 : ℝ))
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hgam_mul : IntegrableOn (fun t : ℝ => (N_W + 1 + ϖ) * (t ^ q * Real.exp (-((ϖ - c * a) * t))))
        (Ioi 0) := hgam_int.const_mul (N_W + 1 + ϖ)
    refine hgam_mul.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hcoef)]
    rw [mul_comm (φ t), hIoi_eq t ht, mul_comm]
  have hdirac_int : Integrable φ (Measure.dirac 0) := integrable_dirac (by simp)
  have hint : Integrable φ (pairTVMeasure N_W ϖ) := hμ₁_int.add_measure hdirac_int
  refine ⟨hint, ?_⟩
  change ∫ t, φ t ∂(μ₁ + Measure.dirac 0) = _
  rw [integral_add_measure hμ₁_int hdirac_int]
  have h1 : ∫ t, φ t ∂μ₁ = (N_W + 1 + ϖ) * (q.factorial / (ϖ - c * a) ^ (q + 1)) := by
    rw [hμ₁def, integral_withDensity_eq_integral_toReal_smul hd_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    change ∫ t in Ici (0 : ℝ), _ = _
    rw [integral_Ici_eq_integral_Ioi]
    have hcongr : ∫ t in Ioi (0 : ℝ),
        (ENNReal.ofReal (Real.exp (-(ϖ * t)) * (N_W + 1 + ϖ))).toReal • φ t =
        ∫ t in Ioi (0 : ℝ), (N_W + 1 + ϖ) * (t ^ q * Real.exp (-((ϖ - c * a) * t))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hcoef), hIoi_eq t ht]
    rw [hcongr, integral_const_mul, gamma_moment hκ q]
  have h2 : ∫ t, φ t ∂(Measure.dirac 0) = if q = 0 then 1 else 0 := by
    rw [integral_dirac' _ 0 hφ_cont.stronglyMeasurable]
    simp only [hφdef, abs_zero, mul_zero, Real.exp_zero, mul_one]
    cases q with
    | zero => simp
    | succ k => simp
  rw [h1, h2]

/-- **Lemma `pairmeasurev4:lemma` (abstract Banach-space form)**: given any complex Banach space `E`,
a linear operator `A : E →ₗ[ℂ] E`, a functional `ℓ : E → ℂ`, a vector `Fa : E` with `ℓ Fa = 1` and
`∀ c : ℂ, ℓ (c • Fa) = c`, an observation norm value `N_W ≥ 0` with `N_W ≤ C_F * P`, and a filter
rate `ϖ` with `c_ϖ * P ≤ ϖ ≤ C_ϖ * P` and `2 * a ≤ ϖ` (`a > 0`, `P ≥ 1`, `0 < c_ϖ`, `0 < c ≤ 1`):
1. For every continuous bounded `j : ℝ → ℂ`, `k = causalFilter ϖ j`, `W = -k • Fa` solve the
   augmented system with `R = W + k • Fa = 0`, `k' = j - ϖ k = ϖ ℓ W + j`, and
   `W' = A W + k • A Fa - (ϖ ℓ W) • Fa - j • Fa`.
2. For every bounded measurable `j : ℝ → ℂ`, convolution with `d𝖪_pair` gives `(W, k, j - ϖ k)`.
3. For every `q : ℕ`, the weighted total variation obeys
   `∫ |t|^q e^{ca|t|} d|𝖪_pair|(t) ≤ (2 * (C_F + C_ϖ + 1) * q! / c_ϖ + 1) / a^q`. -/
theorem pairmeasurev4_abstract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →ₗ[ℂ] E) (ℓ : E → ℂ) (Fa : E)
    (hℓ_smul : ∀ c : ℂ, ℓ (c • Fa) = c)
    {N_W C_F P ϖ c_ϖ C_ϖ a c : ℝ} (hN0 : 0 ≤ N_W) (hCF : 0 ≤ C_F) (hP1 : 1 ≤ P)
    (hNW : N_W ≤ C_F * P) (hcϖ : 0 < c_ϖ) (hϖ_lo : c_ϖ * P ≤ ϖ) (hϖ_hi : ϖ ≤ C_ϖ * P)
    (ha : 0 < a) (hϖ2a : 2 * a ≤ ϖ) (hc1 : c ≤ 1) :
    -- (1) Exact classical solution for every bounded continuous `j`
    (∀ (j : ℝ → ℂ) (J : ℝ), Continuous j → (∀ s, ‖j s‖ ≤ J) →
      let k := causalFilter ϖ j
      let W := fun t => -(k t) • Fa
      ∀ t : ℝ,
        W t + k t • Fa = 0 ∧
        HasDerivAt k ((ϖ : ℂ) * ℓ (W t) + j t) t ∧
        HasDerivAt k (j t - (ϖ : ℂ) * k t) t ∧
        HasDerivAt W (A (W t) + k t • A Fa - ((ϖ : ℂ) * ℓ (W t)) • Fa - j t • Fa) t) ∧
    -- (2) Finite operator-valued measure representation for every bounded measurable `j`
    (∀ (j : ℝ → ℂ) (J : ℝ), AEStronglyMeasurable j volume → (∀ s, ‖j s‖ ≤ J) → ∀ t : ℝ,
      Integrable (fun s => j s • pairKernelCont Fa ϖ (t - s)) ∧
      (∫ s, j s • pairKernelCont Fa ϖ (t - s)) + j t • pairKernelAtom =
        (-(causalFilter ϖ j t) • Fa, causalFilter ϖ j t, j t - (ϖ : ℂ) * causalFilter ϖ j t)) ∧
    -- (3) Weighted total variation moments for every `q : ℕ`
    (∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)) (pairTVMeasure N_W ϖ) ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) ∂(pairTVMeasure N_W ϖ) ≤
        (2 * (C_F + C_ϖ + 1) * q.factorial / c_ϖ + 1) / a ^ q) := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hϖ0 : 0 < ϖ := lt_of_lt_of_le (by positivity) hϖ2a
  have hCϖ0 : 0 ≤ C_ϖ := by
    have : 0 ≤ C_ϖ * P := le_trans hϖ0.le hϖ_hi
    exact nonneg_of_mul_nonneg_left this hP0
  refine ⟨?_, ?_, ?_⟩
  · intro j J hj_cont hj_bd k W t
    have hk := causalFilter_hasDerivAt hϖ0 hj_cont hj_bd t
    have hℓW : ℓ (W t) = -(k t) := hℓ_smul (-(k t))
    have hR0 : W t + k t • Fa = 0 := by
      simp only [W, neg_smul, neg_add_cancel]
    have hk' : (ϖ : ℂ) * ℓ (W t) + j t = j t - (ϖ : ℂ) * k t := by
      rw [hℓW]; ring
    have hWderiv : HasDerivAt W (-(j t - (ϖ : ℂ) * k t) • Fa) t := by
      exact hk.neg.smul_const Fa
    have hAW : A (W t) + k t • A Fa = 0 := by
      simp only [W, neg_smul, map_neg, map_smul, neg_add_cancel]
    have hWrhs : A (W t) + k t • A Fa - ((ϖ : ℂ) * ℓ (W t)) • Fa - j t • Fa =
        -(j t - (ϖ : ℂ) * k t) • Fa := by
      rw [hAW, hℓW, zero_sub]
      module
    refine ⟨hR0, hk' ▸ hk, hk, hWrhs ▸ hWderiv⟩
  · intro j J hj_meas hj_bd t
    exact pairKernel_conv_eq Fa hϖ0 hj_meas hj_bd t
  · intro q
    have hca : c * a ≤ a := mul_le_of_le_one_left ha.le hc1
    have hκ_ge : ϖ / 2 ≤ ϖ - c * a := by linarith
    have hκ : 0 < ϖ - c * a := lt_of_lt_of_le (by positivity) hκ_ge
    obtain ⟨hint, heq⟩ := pairTVMeasure_moment hN0 hϖ0 hκ q
    refine ⟨hint, ?_⟩
    rw [heq]
    have hcoef : N_W + 1 + ϖ ≤ (C_F + C_ϖ + 1) * P := by nlinarith
    have hpow : (ϖ / 2) ^ (q + 1) ≤ (ϖ - c * a) ^ (q + 1) :=
      pow_le_pow_left₀ (by positivity) hκ_ge (q + 1)
    have hfac : (0 : ℝ) ≤ q.factorial := Nat.cast_nonneg _
    have hdiv : (q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1) ≤
        2 ^ (q + 1) * q.factorial / ϖ ^ (q + 1) := by
      have h1 := div_le_div_of_nonneg_left hfac (by positivity : (0 : ℝ) < (ϖ / 2) ^ (q + 1)) hpow
      refine h1.trans (le_of_eq ?_)
      rw [div_pow]
      field_simp
    have hϖq : (2 * a) ^ q ≤ ϖ ^ q := pow_le_pow_left₀ (by positivity) hϖ2a q
    have h2q : 2 ^ (q + 1) / ϖ ^ (q + 1) ≤ 2 / (ϖ * a ^ q) := by
      rw [pow_succ, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [mul_pow] at hϖq
      have h2a : 2 ^ q * a ^ q * (2 * ϖ) ≤ ϖ ^ q * (2 * ϖ) :=
        mul_le_mul_of_nonneg_right hϖq (by positivity)
      linarith
    have hPϖ : P / ϖ ≤ 1 / c_ϖ := by
      rw [div_le_div_iff₀ hϖ0 hcϖ]; linarith
    have hterm1 : (N_W + 1 + ϖ) * (q.factorial / (ϖ - c * a) ^ (q + 1)) ≤
        (2 * (C_F + C_ϖ + 1) * q.factorial / c_ϖ) / a ^ q := by
      calc (N_W + 1 + ϖ) * (q.factorial / (ϖ - c * a) ^ (q + 1))
          ≤ ((C_F + C_ϖ + 1) * P) * (2 ^ (q + 1) * q.factorial / ϖ ^ (q + 1)) :=
            mul_le_mul hcoef hdiv (by positivity) (by positivity)
        _ = (C_F + C_ϖ + 1) * q.factorial * P * (2 ^ (q + 1) / ϖ ^ (q + 1)) := by ring
        _ ≤ (C_F + C_ϖ + 1) * q.factorial * P * (2 / (ϖ * a ^ q)) :=
            mul_le_mul_of_nonneg_left h2q (by positivity)
        _ = 2 * (C_F + C_ϖ + 1) * q.factorial * (P / ϖ) / a ^ q := by ring
        _ ≤ 2 * (C_F + C_ϖ + 1) * q.factorial * (1 / c_ϖ) / a ^ q := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hPϖ (by positivity)
        _ = (2 * (C_F + C_ϖ + 1) * q.factorial / c_ϖ) / a ^ q := by ring
    have hatom : (if q = 0 then (1 : ℝ) else 0) ≤ 1 / a ^ q := by
      cases q with
      | zero => simp
      | succ k => simp; positivity
    have hsplit : (2 * (C_F + C_ϖ + 1) * q.factorial / c_ϖ + 1) / a ^ q =
        (2 * (C_F + C_ϖ + 1) * q.factorial / c_ϖ) / a ^ q + 1 / a ^ q := add_div _ _ _
    linarith

end PairMeasureAbstract

/-! ### Constructed-family regularity of `F_a = refCol` and unconditional `pairmeasurev4_family` -/

section PairMeasureFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper: a continuous function on `[0, ∞)` with polynomial growth `≤ K (1 + x)^2` lies in
`L²(ouMeasure a)` whenever `a ≥ 1`. -/
lemma memLp_of_poly2_bound {a K : ℝ} (ha : 1 ≤ a) (_hK : 0 ≤ K) {g : ℝ → ℂ}
    (hcont : ContinuousOn g (Ici 0)) (hbd : ∀ x, 0 ≤ x → ‖g x‖ ≤ K * (1 + x) ^ 2) :
    MemLp g 2 (ouMeasure a) := by
  have ha0 : 0 < a := by linarith
  have hmeas : AEStronglyMeasurable g (ouMeasure a) :=
    ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_ac
      (ouMeasure_ac' a)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hdom : IntegrableOn (fun x => K ^ 2 * ((1 + x) ^ 4 * gw 1 x)) (Ioi 0) :=
    integrableOn_poly4_gw.const_mul (K ^ 2)
  refine hdom.mono' ?_ ?_
  · exact ((hcont.mono Ioi_subset_Ici_self).norm.pow 2 |>.mul
      (continuous_ouW a).continuousOn).aestronglyMeasurable measurableSet_Ioi |>.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => by
        simp only [Pi.mul_apply, Pi.pow_apply, ENNReal.toReal_ofReal (ouW_pos a x).le])
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 ≤ x := le_of_lt hx
    simp only [ENNReal.toReal_ofReal (ouW_pos a x).le]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (ouW_pos a x).le)]
    have hg1 : ‖g x‖ ^ 2 ≤ K ^ 2 * (1 + x) ^ 4 := by
      calc ‖g x‖ ^ 2 ≤ (K * (1 + x) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd x hx0) 2
        _ = K ^ 2 * (1 + x) ^ 4 := by ring
    have hgw : ouW a x ≤ gw 1 x := by
      rw [ouW_eq_exp]; unfold gw
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
      linarith
    calc ‖g x‖ ^ 2 * ouW a x ≤ (K ^ 2 * (1 + x) ^ 4) * gw 1 x :=
          mul_le_mul hg1 hgw (ouW_pos a x).le (by positivity)
      _ = K ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by ring

/-- Helper: `L²(ouMeasure a)` norm squared of `toLpOU a (fun x => (g x : ℂ))` equals
`∫_{Ioi 0} (g x)^2 * gw a x`. -/
lemma norm_toLpOU_ofReal_sq {a : ℝ} (_ha : 0 < a) {g : ℝ → ℝ}
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)) :
    ‖toLpOU a (fun x => (g x : ℂ))‖ ^ 2 = ∫ x in Ioi (0 : ℝ), g x ^ 2 * gw a x := by
  rw [toLpOU_eq_of_memLp hg, norm_toLp_sq, integral_ouMeasure_real]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_exp, gw, mul_comm]

set_option maxHeartbeats 4000000 in
/-- **Regularity and bounds for the actual reference column `F_a = refCol` of the constructed
family**: for all large `β`, uniformly in `ν ∈ [1/2, 1]`, at the matching zero,
`F_a = refCol a f' w'` lies in `pairFormDomain ha` with exact continuous representatives
`(-x f', -x w' - 2)` on `[0, ∞)`, satisfies `pinX ha ω P w' F_a = 1`, `‖F_a‖_{X²} ≤ C P`, and
`y0Norm ha Pr P M F_a ≤ C P`. -/
theorem refCol_family_props (hF : ColdFamily K K') {ω : ℝ → ℝ} (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0)
    {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        (∀ x, 0 ≤ x → Pr.F x =
          profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) x) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        let a := (mZero K K' β ν).2.2.2.1
        let P := Pstar a
        let Fa := refCol a (asmF' K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν))
        1 ≤ a ∧ 1 ≤ P ∧
        pairFormDomain ha Fa ∧
        (∀ x, 0 ≤ x → ouRep ha Fa.1 x = ((-(x * asmF' K K' β ν (mZero K K' β ν) x) : ℝ) : ℂ) ∧
          ouRep ha Fa.2 x = ((-(x * asmW' K K' β ν (mZero K K' β ν) x) - 2 : ℝ) : ℂ)) ∧
        pinNormDenom ω P (asmW' K K' β ν (mZero K K' β ν)) ≠ 0 ∧
        pinX ha ω P (asmW' K K' β ν (mZero K K' β ν)) Fa = 1 ∧
        ‖Fa‖ ≤ C * P ∧
        y0Norm ha Pr P M Fa ≤ C * P := by
  obtain ⟨C₁, hC₁, βFa, hFa⟩ := Fa_family hF
  obtain ⟨C₂, hC₂, βHC_ex⟩ := highv4_coefficients_family hF hω hωs hd₀ hM
  obtain ⟨βHC, hHC⟩ := βHC_ex (1 / 2) (by norm_num)
  obtain ⟨βCP, hCP⟩ := coupledProfile_family hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨C₁ + 2 * C₂, by positivity,
    max (max (max βFa βHC) βCP) (max βZ βA), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβFa, hβHC⟩, hβCP⟩, hβZ, hβA⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have F := hA β hβA ν hν _ hy hy0
  obtain ⟨hpt, hFaInt, hFaL2⟩ := hFa β hβFa ν hν
  obtain ⟨hco, -, -, hpin_ne, -, -, hFa_strip, hFa_wInt, hFa_w⟩ := hHC β hβHC ν hν
  obtain ⟨Pr, hPrE, hPrF, hPrμ, -, -, -, -⟩ := hCP β hβCP ν hν
  set y := mZero K K' β ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  set f := asmF K K' β ν y with hfdef
  set f' := asmF' K K' β ν y with hf'def
  set w := asmW K K' β ν y with hwdef
  set w' := asmW' K K' β ν y with hw'def
  have ha1 : 1 ≤ a := by linarith [F.ha]
  have ha0 : 0 < a := by linarith
  have hP1 : 1 ≤ P := by linarith [F.hPb]
  have hP0 : 0 < P := F.Pb_pos
  have hν0 : 0 < ν := by linarith [hν.1]
  -- Continuity of `f, f', w, w'` on `[0, ∞)` from `F.ode`
  have hcf : ContinuousOn f (Ici 0) := fun x hx => (F.ode x hx).1.continuousAt.continuousWithinAt
  have hcf' : ContinuousOn f' (Ici 0) := fun x hx => (F.ode x hx).2.1.continuousAt.continuousWithinAt
  have hcw : ContinuousOn w (Ici 0) := fun x hx => (F.ode x hx).2.2.1.continuousAt.continuousWithinAt
  have hcw' : ContinuousOn w' (Ici 0) := fun x hx => (F.ode x hx).2.2.2.continuousAt.continuousWithinAt
  -- Component functions and their derivatives
  set gu : ℝ → ℂ := fun x => ((-(x * f' x) : ℝ) : ℂ) with hgudef
  set gv : ℝ → ℂ := fun x => ((-(x * w' x) - 2 : ℝ) : ℂ) with hgvdef
  set gu' : ℝ → ℂ := fun x =>
    ((-(f' x + x * ((a * x * f' x - (μ - Real.exp (w x)) * f x) / ν)) : ℝ) : ℂ) with hgu'def
  set gv' : ℝ → ℂ := fun x =>
    ((-(w' x + x * (a * x * w' x - 1 / ν * Real.exp (w x) * f x + 2 * a)) : ℝ) : ℂ) with hgv'def
  -- Bounds on `[0, 1]` for `f'` and `w'`
  obtain ⟨Bf, hBf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hcf'.mono Icc_subset_Ici_self)
  obtain ⟨Bw, hBw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hcw'.mono Icc_subset_Ici_self)
  have hf'_poly : ∀ x, 0 ≤ x → |f' x| ≤ (max Bf 0 + 30 * P) * (1 + x) := by
    intro x hx
    rcases le_or_gt x 1 with hx1 | hx1
    · have h1 : |f' x| ≤ max Bf 0 := (hBf x ⟨hx, hx1⟩).trans (le_max_left _ _)
      have h2 : max Bf 0 ≤ (max Bf 0 + 30 * P) * (1 + x) := by nlinarith [le_max_right Bf 0]
      linarith
    · have h1 := (hpt x hx).1
      rw [abs_mul, abs_of_nonneg hx] at h1
      have h2 : |f' x| ≤ x * |f' x| := le_mul_of_one_le_left (abs_nonneg _) hx1.le
      nlinarith [le_max_right Bf 0]
  have hw'_poly : ∀ x, 0 ≤ x → |w' x| ≤ (max Bw 0 + 30 * P + 2) * (1 + x) := by
    intro x hx
    rcases le_or_gt x 1 with hx1 | hx1
    · have h1 : |w' x| ≤ max Bw 0 := (hBw x ⟨hx, hx1⟩).trans (le_max_left _ _)
      have h2 : max Bw 0 ≤ (max Bw 0 + 30 * P + 2) * (1 + x) := by nlinarith [le_max_right Bw 0]
      linarith
    · have h1 := (hpt x hx).2
      have h2 : |x * w' x| ≤ 30 * P * (1 + x) + 2 := by
        have := abs_sub (x * w' x + 2) 2
        rw [add_sub_cancel_right, abs_two] at this; linarith
      rw [abs_mul, abs_of_nonneg hx] at h2
      have h3 : |w' x| ≤ x * |w' x| := le_mul_of_one_le_left (abs_nonneg _) hx1.le
      nlinarith [le_max_right Bw 0]
  -- Bounds for `f`, `e^w`, `μ`
  have hf_poly : ∀ x, 0 ≤ x → f x ≤ 4 * P * (1 + x) := fun x hx => by
    have hfe := F.f_envelope hx
    rcases le_total x 1 with h | h
    · nlinarith [hfe.1 h]
    · have h4 : (1 + x) ^ ((1 : ℝ) / 4) ≤ 1 + x := by
        calc (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = 1 + x := Real.rpow_one _
      nlinarith [hfe.2 h]
  have hE_le : ∀ x, 0 ≤ x → Real.exp (w x) ≤ C₂ * P ^ 2 := fun x hx => by
    have h1 := hco x x hx hx
    rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (F.fpos x hx).le)] at h1
    linarith [F.hμ.1, mul_nonneg (Real.exp_pos (w x)).le (F.fpos x hx).le]
  have hEf_le : ∀ x, 0 ≤ x → Real.exp (w x) * f x ≤ C₂ * P ^ 2 := fun x hx => by
    have h1 := hco x x hx hx
    rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (F.fpos x hx).le)] at h1
    linarith [F.hμ.1, Real.exp_pos (w x)]
  have hμ_le : μ ≤ C₂ * P ^ 2 := by
    have h1 := hco 0 0 le_rfl le_rfl
    rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (F.fpos 0 le_rfl).le)] at h1
    linarith [Real.exp_pos (w 0), mul_nonneg (Real.exp_pos (w 0)).le (F.fpos 0 le_rfl).le]
  -- `Nice` for `gu` and `gv`
  have hNiceU : Nice a gu gu' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Complex.continuous_ofReal.continuousOn.comp
        ((continuousOn_id.mul hcf').neg) (mapsTo_univ _ _)
    · exact Complex.continuous_ofReal.continuousOn.comp
        ((hcf'.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul hcf').sub
          ((continuousOn_const.sub (Real.continuous_exp.continuousOn.comp hcw (mapsTo_univ _ _))).mul
            hcf)).div_const ν))).neg) (mapsTo_univ _ _)
    · intro x hx
      have h1 := ((hasDerivAt_id' x).fun_mul (F.ode x hx.le).2.1).neg.ofReal_comp
      refine h1.congr_deriv ?_
      simp only [hgu'def]; push_cast; ring
    · refine memLp_of_poly2_bound ha1 (by positivity : 0 ≤ 30 * P)
        (Complex.continuous_ofReal.continuousOn.comp ((continuousOn_id.mul hcf').neg) (mapsTo_univ _ _))
        fun x hx => ?_
      rw [hgudef, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      have h1 := (hpt x hx).1
      have h2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
      nlinarith
    · set Ku : ℝ := (max Bf 0 + 30 * P) + ν⁻¹ * (30 * a * P + 8 * C₂ * P ^ 3) with hKudef
      have hKu0 : 0 ≤ Ku := by
        have := le_max_right Bf 0
        positivity
      refine memLp_of_poly2_bound ha1 hKu0
        (Complex.continuous_ofReal.continuousOn.comp
          ((hcf'.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul hcf').sub
            ((continuousOn_const.sub (Real.continuous_exp.continuousOn.comp hcw (mapsTo_univ _ _))).mul
              hcf)).div_const ν))).neg) (mapsTo_univ _ _))
        fun x hx => ?_
      rw [hgu'def, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      have h1x : 1 ≤ 1 + x := by linarith
      have hx1x : x ≤ 1 + x := by linarith
      have h1x2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
      have ht1 : |f' x| ≤ (max Bf 0 + 30 * P) * (1 + x) ^ 2 :=
        (hf'_poly x hx).trans (mul_le_mul_of_nonneg_left h1x2 (by linarith [le_max_right Bf 0]))
      have ht2 : |x * (a * x * f' x)| ≤ 30 * a * P * (1 + x) ^ 2 := by
        rw [show x * (a * x * f' x) = a * x * (x * f' x) by ring, abs_mul, abs_mul,
          abs_of_pos ha0, abs_of_nonneg hx]
        calc a * x * |x * f' x| ≤ a * (1 + x) * (30 * P * (1 + x)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx1x ha0.le) (hpt x hx).1 (abs_nonneg _) (by positivity)
          _ = 30 * a * P * (1 + x) ^ 2 := by ring
      have ht3 : |x * ((μ - Real.exp (w x)) * f x)| ≤ 8 * C₂ * P ^ 3 * (1 + x) ^ 2 := by
        have hμE : |μ - Real.exp (w x)| ≤ 2 * C₂ * P ^ 2 := by
          have := abs_sub μ (Real.exp (w x))
          rw [abs_of_pos F.hμ.1, abs_of_pos (Real.exp_pos _)] at this
          linarith [hE_le x hx]
        rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_pos (F.fpos x hx)]
        calc x * (|μ - Real.exp (w x)| * f x)
            ≤ (1 + x) * (2 * C₂ * P ^ 2 * (4 * P * (1 + x))) :=
              mul_le_mul hx1x (mul_le_mul hμE (hf_poly x hx) (F.fpos x hx).le (by positivity))
                (mul_nonneg (abs_nonneg _) (F.fpos x hx).le) (by positivity)
          _ = 8 * C₂ * P ^ 3 * (1 + x) ^ 2 := by ring
      have ht23 : |x * ((a * x * f' x - (μ - Real.exp (w x)) * f x) / ν)| ≤
          ν⁻¹ * (30 * a * P + 8 * C₂ * P ^ 3) * (1 + x) ^ 2 := by
        rw [show x * ((a * x * f' x - (μ - Real.exp (w x)) * f x) / ν) =
          ν⁻¹ * (x * (a * x * f' x) - x * ((μ - Real.exp (w x)) * f x)) by ring,
          abs_mul, abs_of_pos (inv_pos.mpr hν0)]
        have := (abs_sub _ _).trans (add_le_add ht2 ht3)
        have := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hν0.le)
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    · refine memLp_of_poly2_bound ha1 (by positivity : 0 ≤ 30 * P)
        ((Complex.continuous_ofReal.continuousOn.comp continuousOn_id (mapsTo_univ _ _)).mul
          (Complex.continuous_ofReal.continuousOn.comp
            ((continuousOn_id.mul hcf').neg) (mapsTo_univ _ _))) fun x hx => ?_
      rw [hgudef, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hx, abs_neg]
      calc x * |x * f' x| ≤ (1 + x) * (30 * P * (1 + x)) :=
            mul_le_mul (by linarith) (hpt x hx).1 (abs_nonneg _) (by linarith)
        _ = 30 * P * (1 + x) ^ 2 := by ring
  have hNiceV : Nice a gv gv' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Complex.continuous_ofReal.continuousOn.comp
        (((continuousOn_id.mul hcw').neg).sub continuousOn_const) (mapsTo_univ _ _)
    · exact Complex.continuous_ofReal.continuousOn.comp
        ((hcw'.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul hcw').sub
          (((continuousOn_const.mul (Real.continuous_exp.continuousOn.comp hcw (mapsTo_univ _ _))).mul
            hcf))).add continuousOn_const))).neg) (mapsTo_univ _ _)
    · intro x hx
      have h1 := ((((hasDerivAt_id' x).fun_mul (F.ode x hx.le).2.2.2).neg).sub_const 2).ofReal_comp
      refine h1.congr_deriv ?_
      simp only [hgv'def]; push_cast; ring
    · refine memLp_of_poly2_bound ha1 (by positivity : 0 ≤ 30 * P)
        (Complex.continuous_ofReal.continuousOn.comp
          (((continuousOn_id.mul hcw').neg).sub continuousOn_const) (mapsTo_univ _ _))
        fun x hx => ?_
      rw [hgvdef, Complex.norm_real, Real.norm_eq_abs,
        show -(x * w' x) - 2 = -(x * w' x + 2) by ring, abs_neg]
      have h1 := (hpt x hx).2
      have h2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
      nlinarith
    · set Kv : ℝ := (max Bw 0 + 30 * P + 2) + (30 * a * P + 2 * a + ν⁻¹ * C₂ * P ^ 2 + 2 * a)
        with hKvdef
      have hKv0 : 0 ≤ Kv := by
        have := le_max_right Bw 0
        positivity
      refine memLp_of_poly2_bound ha1 hKv0
        (Complex.continuous_ofReal.continuousOn.comp
          ((hcw'.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul hcw').sub
            (((continuousOn_const.mul (Real.continuous_exp.continuousOn.comp hcw (mapsTo_univ _ _))).mul
              hcf))).add continuousOn_const))).neg) (mapsTo_univ _ _))
        fun x hx => ?_
      rw [hgv'def, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      have h1x : 1 ≤ 1 + x := by linarith
      have hx1x : x ≤ 1 + x := by linarith
      have h1x2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
      have ht1 : |w' x| ≤ (max Bw 0 + 30 * P + 2) * (1 + x) ^ 2 :=
        (hw'_poly x hx).trans (mul_le_mul_of_nonneg_left h1x2 (by linarith [le_max_right Bw 0]))
      have hxw : |x * w' x| ≤ (30 * P + 2) * (1 + x) := by
        have h1 := (hpt x hx).2
        have h2 := abs_sub (x * w' x + 2) 2
        rw [add_sub_cancel_right, abs_two] at h2
        nlinarith
      have ht2 : |x * (a * x * w' x)| ≤ (30 * a * P + 2 * a) * (1 + x) ^ 2 := by
        rw [show x * (a * x * w' x) = a * x * (x * w' x) by ring, abs_mul, abs_mul,
          abs_of_pos ha0, abs_of_nonneg hx]
        calc a * x * |x * w' x| ≤ a * (1 + x) * ((30 * P + 2) * (1 + x)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx1x ha0.le) hxw (abs_nonneg _) (by positivity)
          _ = (30 * a * P + 2 * a) * (1 + x) ^ 2 := by ring
      have ht3 : |x * (1 / ν * Real.exp (w x) * f x)| ≤ ν⁻¹ * C₂ * P ^ 2 * (1 + x) ^ 2 := by
        rw [show x * (1 / ν * Real.exp (w x) * f x) = ν⁻¹ * x * (Real.exp (w x) * f x) by ring,
          abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hx,
          abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (F.fpos x hx).le)]
        calc ν⁻¹ * x * (Real.exp (w x) * f x)
            ≤ ν⁻¹ * (1 + x) ^ 2 * (C₂ * P ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hx1x.trans h1x2) (inv_nonneg.mpr hν0.le))
                (hEf_le x hx) (mul_nonneg (Real.exp_pos _).le (F.fpos x hx).le) (by positivity)
          _ = ν⁻¹ * C₂ * P ^ 2 * (1 + x) ^ 2 := by ring
      have ht4 : |x * (2 * a)| ≤ 2 * a * (1 + x) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hx, abs_of_pos (by positivity : 0 < 2 * a)]
        nlinarith
      have hcomb : |x * (a * x * w' x - 1 / ν * Real.exp (w x) * f x + 2 * a)| ≤
          (30 * a * P + 2 * a + ν⁻¹ * C₂ * P ^ 2 + 2 * a) * (1 + x) ^ 2 := by
        rw [show x * (a * x * w' x - 1 / ν * Real.exp (w x) * f x + 2 * a) =
          x * (a * x * w' x) - x * (1 / ν * Real.exp (w x) * f x) + x * (2 * a) by ring]
        have htri : |x * (a * x * w' x) - x * (1 / ν * Real.exp (w x) * f x) + x * (2 * a)| ≤
            |x * (a * x * w' x)| + |x * (1 / ν * Real.exp (w x) * f x)| + |x * (2 * a)| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    · refine memLp_of_poly2_bound ha1 (by positivity : 0 ≤ 30 * P)
        ((Complex.continuous_ofReal.continuousOn.comp continuousOn_id (mapsTo_univ _ _)).mul
          (Complex.continuous_ofReal.continuousOn.comp
            (((continuousOn_id.mul hcw').neg).sub continuousOn_const) (mapsTo_univ _ _))) fun x hx => ?_
      rw [hgvdef, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hx, show -(x * w' x) - 2 = -(x * w' x + 2) by ring, abs_neg]
      calc x * |x * w' x + 2| ≤ (1 + x) * (30 * P * (1 + x)) :=
            mul_le_mul (by linarith) (hpt x hx).2 (abs_nonneg _) (by linarith)
        _ = 30 * P * (1 + x) ^ 2 := by ring
  -- Assemble all `R10Defs` properties of `Fa`
  set Fa := refCol a f' w' with hFadef
  have hFa1_eq : Fa.1 = hNiceU.memL.toLp gu := toLpOU_eq_of_memLp hNiceU.memL
  have hFa2_eq : Fa.2 = hNiceV.memL.toLp gv := toLpOU_eq_of_memLp hNiceV.memL
  have hdom : pairFormDomain ha0 Fa :=
    ⟨hFa1_eq ▸ (hNiceU.mem_formDomain ha0).1, hFa2_eq ▸ (hNiceV.mem_formDomain ha0).1⟩
  have hrep : ∀ x, 0 ≤ x → ouRep ha0 Fa.1 x = gu x ∧ ouRep ha0 Fa.2 x = gv x := fun x hx =>
    ⟨hFa1_eq ▸ hNiceU.ouRep_eq ha0 hx, hFa2_eq ▸ hNiceV.ouRep_eq ha0 hx⟩
  -- `pinX ha0 ω P w' Fa = 1`
  have hpin_eq : pinX ha0 ω P w' Fa = 1 := by
    unfold pinX pinRawX pinNormDenom
    have hcongr : pinRawC ω P (ouRep ha0 Fa.2) = pinRawC ω P gv := by
      unfold pinRawC
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [(hrep x (le_of_lt hx)).2]
    rw [hcongr, hgvdef, pinRawC_ofReal]
    have hne : (pinRaw ω P (fun x => -(x * w' x) - 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpin_ne
    exact div_self hne
  -- `‖Fa‖ ≤ C₁ * P`
  have hFa_norm : ‖Fa‖ ≤ C₁ * P := by
    have h1 : ‖Fa.1‖ ^ 2 = ∫ x in Ioi (0 : ℝ), (x * f' x) ^ 2 * gw a x := by
      have := norm_toLpOU_ofReal_sq ha0 hNiceU.memL
      simp only [neg_sq] at this
      exact this
    have h2 : ‖Fa.2‖ ^ 2 = ∫ x in Ioi (0 : ℝ), (x * w' x + 2) ^ 2 * gw a x := by
      have := norm_toLpOU_ofReal_sq ha0 hNiceV.memL
      refine this.trans (setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_)
      ring
    have hsum_ge1 : ∫ x in Ioi (0 : ℝ), (x * f' x) ^ 2 * gw a x ≤
        ∫ x in Ioi (0 : ℝ), ((x * f' x) ^ 2 + (x * w' x + 2) ^ 2) * gw a x := by
      have hi1 : IntegrableOn (fun x => (x * f' x) ^ 2 * gw a x) (Ioi 0) := by
        have := integrableOn_sq_of_memLp ha0 hNiceU.memL
        refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
        simp only [hgudef, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq, ouW_eq_exp, gw]
        ring
      exact setIntegral_mono_on hi1 hFaInt measurableSet_Ioi fun x _ =>
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (x * w' x + 2)]) (gw_pos a x).le
    have hsum_ge2 : ∫ x in Ioi (0 : ℝ), (x * w' x + 2) ^ 2 * gw a x ≤
        ∫ x in Ioi (0 : ℝ), ((x * f' x) ^ 2 + (x * w' x + 2) ^ 2) * gw a x := by
      have hi2 : IntegrableOn (fun x => (x * w' x + 2) ^ 2 * gw a x) (Ioi 0) := by
        have := integrableOn_sq_of_memLp ha0 hNiceV.memL
        refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
        simp only [hgvdef, Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_exp, gw]
        have : (-(x * w' x) - 2) ^ 2 = (x * w' x + 2) ^ 2 := by ring
        rw [this, mul_comm]
      exact setIntegral_mono_on hi2 hFaInt measurableSet_Ioi fun x _ =>
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (x * f' x)]) (gw_pos a x).le
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [← Real.sqrt_sq (norm_nonneg Fa.1), h1]
      exact (Real.sqrt_le_sqrt hsum_ge1).trans hFaL2
    · rw [← Real.sqrt_sq (norm_nonneg Fa.2), h2]
      exact (Real.sqrt_le_sqrt hsum_ge2).trans hFaL2
  -- `y0Norm ha0 Pr P M Fa ≤ 2 * C₂ * P`
  have hFa_y0 : y0Norm ha0 Pr P M Fa ≤ 2 * C₂ * P := by
    have hstrip : ∀ x ∈ obsStrip P M, ‖ouRep ha0 Fa.1 x‖ ≤ C₂ * P ∧ ‖ouRep ha0 Fa.2 x‖ ≤ C₂ * P := by
      intro x hx
      rw [(hrep x hx.1).1, (hrep x hx.1).2, hgudef, hgvdef,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact hFa_strip x hx.1 hx.2
    have hSE_sq : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), (√(Real.exp (w x)) * -(x * f' x)) ^ 2 * gw a x := by
      have hae : ((Pr.SE.op Fa.1 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
          fun x => (√(Pr.E x) : ℂ) * gu x := by
        filter_upwards [Pr.SE.op_ae Fa.1, toLpOU_coeFn_of_memLp hNiceU.memL] with x h1 h2
        rw [h1]
        change (Pr.SE.f x : ℂ) * ((toLpOU a gu : Lp ℂ 2 (ouMeasure a)) x) = (√(Pr.E x) : ℂ) * gu x
        rw [h2]; rfl
      have hsq : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ^ 2 =
          ∫ x, ‖(Pr.SE.op Fa.1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) := by
        conv_lhs => rw [← Lp.toLp_coeFn (Pr.SE.op Fa.1) (Lp.memLp _)]
        exact norm_toLp_sq (Lp.memLp (Pr.SE.op Fa.1))
      rw [hsq]
      have hc1 : ∫ x, ‖(Pr.SE.op Fa.1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) =
          ∫ x, ‖(√(Pr.E x) : ℂ) * gu x‖ ^ 2 ∂(ouMeasure a) :=
        integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
      rw [hc1, integral_ouMeasure_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [hPrE, profE, max_eq_left (le_of_lt hx), hgudef, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, ouW_eq_exp, gw, mul_comm]
    have hSE_le : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤ C₂ * P := by
      rw [← Real.sqrt_sq (norm_nonneg _), hSE_sq]
      exact hFa_w
    have hle := y0Norm_le (ha := ha0) (Pr := Pr) (P := P) (M := M) (B₁ := C₂ * P) (B₂ := C₂ * P)
      (by positivity) hstrip hSE_le
    linarith
  refine ⟨ha0, Pr, hPrE, hPrF, hPrμ, ha1, hP1, hdom, hrep, hpin_ne, hpin_eq, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- **Lemma `pairmeasurev4:lemma` (complete unconditional theorem for the constructed family)**:
for any `ColdFamily K K'`, any continuous pin test function `ω` supported in `(-1, 1)` with
`∫ ω ϑ' ≠ 0`, any observation strip width `M > 0`, any filter-rate comparability bounds
`0 < c_ϖ ≤ C_ϖ`, any exponential weight `0 < c ≤ 1`, and any moment order `q : ℕ`, there is a
constant `C` (independent of `β, ν, ϖ, j`) such that for all sufficiently large `β` and all
`ν ∈ [1/2, 1]`, at the matching zero `mZero K K' β ν` (`P = P_*(a)`, `F_a = refCol`), for EVERY
filter rate `ϖ ∈ [c_ϖ P, C_ϖ P]` with `ϖ ≥ 2a` and EVERY linear operator `𝒜` on `X²`:
1. The causal response `k(t) = ∫_{-∞}^t e^{-ϖ(t-s)} j(s) ds`, `W = -k F_a` solves the correlated
   paired-input system with `R = W + k F_a = 0`, `ℓ F_a = 1`, `k' = j - ϖ k = ϖ ℓ W + j`, and
   `W' = 𝒜 W + k 𝒜 F_a - (ϖ ℓ W) F_a - j F_a` for every bounded continuous `j`.
2. The kernel into `(W, k, k')` is the operator-valued finite measure
   `d𝖪_pair(t) = 1_{t ≥ 0} e^{-ϖ t} (-F_a, 1, -ϖ) dt + (0, 0, 1) δ₀(dt)` for every bounded
   measurable `j`.
3. The weighted `q`-th total-variation moment obeys
   `∫ |t|^q e^{c a |t|} d|𝖪_pair|(t) ≤ C / a^q` for BOTH the `Y₀` observation norm and the
   combined `Y₀ + X²` norm. -/
theorem pairmeasurev4_family (hF : ColdFamily K K') {ω : ℝ → ℝ} (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0)
    {M c_ϖ C_ϖ c : ℝ} (hM : 0 < M) (hcϖ : 0 < c_ϖ) (hc1 : c ≤ 1) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        (∀ x, 0 ≤ x → Pr.F x =
          profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) x) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        let a := (mZero K K' β ν).2.2.2.1
        let P := Pstar a
        let w' := asmW' K K' β ν (mZero K K' β ν)
        let Fa := refCol a (asmF' K K' β ν (mZero K K' β ν)) w'
        pairFormDomain ha Fa ∧
        pinX ha ω P w' Fa = 1 ∧
        ∀ ϖ : ℝ, c_ϖ * P ≤ ϖ → ϖ ≤ C_ϖ * P → 2 * a ≤ ϖ →
          -- (1) Exact causal ODE response for any linear generator `𝒜` on `X²`
          (∀ (𝒜 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
            (j : ℝ → ℂ) (J : ℝ), Continuous j → (∀ s, ‖j s‖ ≤ J) →
            let k := causalFilter ϖ j
            let W := fun t => -(k t) • Fa
            ∀ t : ℝ,
              W t + k t • Fa = 0 ∧
              HasDerivAt k ((ϖ : ℂ) * pinX ha ω P w' (W t) + j t) t ∧
              HasDerivAt k (j t - (ϖ : ℂ) * k t) t ∧
              HasDerivAt W (𝒜 (W t) + k t • 𝒜 Fa -
                ((ϖ : ℂ) * pinX ha ω P w' (W t)) • Fa - j t • Fa) t) ∧
          -- (2) Finite operator-valued measure representation
          (∀ (j : ℝ → ℂ) (J : ℝ), AEStronglyMeasurable j volume → (∀ s, ‖j s‖ ≤ J) → ∀ t : ℝ,
            Integrable (fun s => j s • pairKernelCont Fa ϖ (t - s)) ∧
            (∫ s, j s • pairKernelCont Fa ϖ (t - s)) + j t • pairKernelAtom =
              (-(causalFilter ϖ j t) • Fa, causalFilter ϖ j t,
                j t - (ϖ : ℂ) * causalFilter ϖ j t)) ∧
          -- (3a) Weighted total variation in `𝒴 = Y₀ × ℂ²`
          (Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|))
              (pairTVMeasure (y0Norm ha Pr P M Fa) ϖ) ∧
            ∫ t, |t| ^ q * Real.exp (c * a * |t|)
              ∂(pairTVMeasure (y0Norm ha Pr P M Fa) ϖ) ≤ C / a ^ q) ∧
          -- (3b) Weighted total variation with the ordinary `X²` norm of `W` included
          (Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|))
              (pairTVMeasure (y0Norm ha Pr P M Fa + ‖Fa‖) ϖ) ∧
            ∫ t, |t| ^ q * Real.exp (c * a * |t|)
              ∂(pairTVMeasure (y0Norm ha Pr P M Fa + ‖Fa‖) ϖ) ≤ C / a ^ q) := by
  obtain ⟨CF, hCF, β₁, hRef⟩ := refCol_family_props hF hω hωs hd₀ hM
  set C := 2 * (2 * CF + max C_ϖ 0 + 1) * q.factorial / c_ϖ + 1 with hCdef
  refine ⟨C, by positivity, β₁, fun β hβ ν hν => ?_⟩
  obtain ⟨ha0, Pr, hPrE, hPrF, hPrμ, ha1, hP1, hdom, -, -, hpin1, hFa_X, hFa_Y0⟩ :=
    hRef β hβ ν hν
  set a := (mZero K K' β ν).2.2.2.1
  set P := Pstar a
  set w' := asmW' K K' β ν (mZero K K' β ν)
  set Fa := refCol a (asmF' K K' β ν (mZero K K' β ν)) w'
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hpin_smul : ∀ z : ℂ, pinX ha0 ω P w' (z • Fa) = z := fun z => by
    rw [pinX_smul hP0 hω hωs z hdom.2, hpin1, mul_one]
  refine ⟨ha0, Pr, hPrE, hPrF, hPrμ, hdom, hpin1, fun ϖ hϖ_lo hϖ_hi hϖ2a => ?_⟩
  have hϖ_hi' : ϖ ≤ max C_ϖ 0 * P :=
    hϖ_hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0.le)
  have hFa_Y0' : y0Norm ha0 Pr P M Fa ≤ 2 * CF * P := by
    have : y0Norm ha0 Pr P M Fa ≤ CF * P := hFa_Y0
    nlinarith
  have hFa_sum' : y0Norm ha0 Pr P M Fa + ‖Fa‖ ≤ 2 * CF * P := by
    have h1 : y0Norm ha0 Pr P M Fa ≤ CF * P := hFa_Y0
    have h2 : ‖Fa‖ ≤ CF * P := hFa_X
    linarith
  have habs1 := fun 𝒜 => pairmeasurev4_abstract 𝒜 (pinX ha0 ω P w') Fa hpin_smul
    (y0Norm_nonneg ha0 Pr P M Fa) (by linarith : 0 ≤ 2 * CF) hP1 hFa_Y0'
    hcϖ hϖ_lo hϖ_hi' ha0 hϖ2a hc1
  have habs2 := pairmeasurev4_abstract (LinearMap.id) (pinX ha0 ω P w') Fa hpin_smul
    (add_nonneg (y0Norm_nonneg ha0 Pr P M Fa) (norm_nonneg Fa)) (by linarith : 0 ≤ 2 * CF) hP1
    hFa_sum' hcϖ hϖ_lo hϖ_hi' ha0 hϖ2a hc1
  refine ⟨fun 𝒜 => (habs1 𝒜).1, (habs2).2.1, (habs1 LinearMap.id).2.2 q, habs2.2.2 q⟩

end PairMeasureFamily

/-! ### Part 2: Lemma `driftkernelv4:multiplier` -/

section DriftMultiplier

/-- **Adjoint duality for the bounded extension of `R_Q(z) D`**: on a complex Hilbert space `H`,
if `G : H →L[ℂ] H` represents `D^* R_Q^*` in the sense `⟨G h, u⟩ = ⟨h, R_Q (D u)⟩` for all `u` in
a subspace `Dom`, then `F := G†` (the Hilbert adjoint) is a bounded operator on `H` extending
`R_Q ∘ D` on `Dom` with `‖F‖ = ‖G‖`. -/
theorem bounded_extension_of_adjoint_graph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Dom : Set H}
    (RQD : Dom → H) (G : H →L[ℂ] H)
    (hadj : ∀ (h : H) (u : Dom), inner ℂ (G h) (u : H) = inner ℂ h (RQD u)) :
    let F : H →L[ℂ] H := ContinuousLinearMap.adjoint G
    ‖F‖ = ‖G‖ ∧ ∀ u : Dom, F (u : H) = RQD u := by
  intro F
  refine ⟨ContinuousLinearMap.adjoint.norm_map G, fun u => ?_⟩
  apply ext_inner_left ℂ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_right, hadj h u]

/-- **Complex derivative from the first resolvent identity**: if `R : ℂ → A` is continuous on an
open set `U` and satisfies `R z - R w = -(z - w) • (R z * R w)` for `z, w ∈ U`, then
`HasDerivAt R (-(R z * R z)) z` for every `z ∈ U`. -/
theorem hasDerivAt_of_resolvent_id {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {R : ℂ → A} {U : Set ℂ} (hU : IsOpen U) (hcont : ContinuousOn R U)
    (hres : ∀ z ∈ U, ∀ w ∈ U, R z - R w = -(z - w) • (R z * R w))
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt R (-(R z * R z)) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun w : ℂ => -(R w * R z)) (𝓝[≠] z) (𝓝 (-(R z * R z))) := by
    have hc : ContinuousAt R z := hcont.continuousAt (hU.mem_nhds hz)
    exact ((hc.mul continuousAt_const).neg).tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hz), self_mem_nhdsWithin] with w hw hne
  have hsub : w - z ≠ 0 := sub_ne_zero.mpr hne
  rw [slope_def_module, hres w hw z hz, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hsub,
    one_smul]

/-- **Exact derivative formula `∂_z^j F_D(z) = (-1)^j j! R_Q(z)^j F_D(z)`** on an open set `U`:
from `∂_z R_Q = -R_Q²` and `∂_z F_D = -R_Q F_D` on `U`. -/
theorem iteratedDeriv_multiplier_eq {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {RQ FD : ℂ → A} {U : Set ℂ} (hU : IsOpen U)
    (hRQ : ∀ z ∈ U, HasDerivAt RQ (-(RQ z * RQ z)) z)
    (hFD : ∀ z ∈ U, HasDerivAt FD (-(RQ z * FD z)) z) :
    ∀ j : ℕ, ∀ z ∈ U,
      iteratedDeriv j FD z = (((-1 : ℂ) ^ j * (j.factorial : ℂ)) • (RQ z ^ j * FD z)) := by
  intro j
  induction j with
  | zero =>
    intro z _
    simp [iteratedDeriv_zero]
  | succ j ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j FD =ᶠ[𝓝 z]
        fun w => (((-1 : ℂ) ^ j * (j.factorial : ℂ)) • (RQ w ^ j * FD w)) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hpow := resolvent_pow_hasDerivAt (hRQ z hz) j
    have hprod := hpow.mul (hFD z hz)
    have hsmul := hprod.const_smul ((-1 : ℂ) ^ j * (j.factorial : ℂ))
    change deriv (((-1 : ℂ) ^ j * (j.factorial : ℂ)) • ((fun w => RQ w ^ j) * FD)) z = _
    rw [hsmul.deriv]
    have h1 : (-((j : ℂ) • RQ z ^ (j + 1))) * FD z + RQ z ^ j * -(RQ z * FD z) =
        -(((j : ℂ) + 1) • (RQ z ^ (j + 1) * FD z)) := by
      rw [neg_mul, smul_mul_assoc, mul_neg, ← mul_assoc, ← pow_succ, add_smul, one_smul]
      abel
    rw [h1, smul_neg, smul_smul, ← neg_smul]
    simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

/-- **Lemma `driftkernelv4:multiplier`** (*The bounded reduced dilation multiplier*, paper lines
18890–18983): given a reduced resolvent `R_Q` and bounded extension `F_D` of `R_Q D` holomorphic
on an open neighborhood `U` of `{|Re z| ≤ b a}` satisfying the resolvent/multiplier derivative
identities, the ordinary and ambient burning bounds (`driftkernelv4:ambientburn`), and the adjoint
graph bound (`driftkernelv4:graph`), proves (`driftkernelv4:low`), (`driftkernelv4:high`),
the exact derivative formula `∂_z^j F_D(z) = (-1)^j j! R_Q(z)^j F_D(z)`, and (`driftkernelv4:lowderiv`),
(`driftkernelv4:highderiv`) for EVERY integer `j : ℕ`. -/
theorem driftkernelv4_multiplier {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {RQ FD : ℂ → A} {U : Set ℂ} {a b P Cstar N₀ Qnorm : ℝ}
    (ha : 1 ≤ a) (_hb : 0 < b) (hb1 : b ≤ 1) (hP : 1 ≤ P) (hCstar : 1 ≤ Cstar)
    (hN₀ : 1 ≤ N₀) (hQ : Qnorm ≤ N₀)
    (hU : IsOpen U) (hsub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U)
    (hRQ_deriv : ∀ z ∈ U, HasDerivAt RQ (-(RQ z * RQ z)) z)
    (hFD_deriv : ∀ z ∈ U, HasDerivAt FD (-(RQ z * FD z)) z)
    (hRQ_low : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖RQ z‖ ≤ N₀ * (a + |z.im|) ^ (-(3 / 4 : ℝ)))
    (hRQ_high : ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
      ‖RQ z‖ ≤ N₀ / (a + |z.im|))
    (hRC : ∀ z : ℂ, |z.re| ≤ b * a →
      ∃ RC : ℝ, 0 ≤ RC ∧
        (a + |z.im| ≤ Cstar * P ^ 2 → RC ≤ N₀ * (a + |z.im|) ^ (-(1 / 2 : ℝ))) ∧
        (Cstar * P ^ 2 ≤ a + |z.im| → RC ≤ N₀ * P / (a + |z.im|)) ∧
        ‖FD z‖ ≤ N₀ / a * (Qnorm + (a + ‖z‖) * ‖RQ z‖ + P * RC)) :
    let K_low := (2 + 2 * Cstar ^ (1 / 4 : ℝ)) * N₀ ^ 2
    let K_high := 5 * N₀ ^ 2
    DifferentiableOn ℂ FD U ∧
    (∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 → ‖FD z‖ ≤ K_low * P) ∧
    (∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| → ‖FD z‖ ≤ K_high) ∧
    (∀ j : ℕ, ∀ z ∈ U,
      iteratedDeriv j FD z = (((-1 : ℂ) ^ j * (j.factorial : ℂ)) • (RQ z ^ j * FD z))) ∧
    (∀ j : ℕ, ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖iteratedDeriv j FD z‖ ≤
        (j.factorial * N₀ ^ j * K_low) * P * (a + |z.im|) ^ (-(3 * (j : ℝ) / 4))) ∧
    (∀ j : ℕ, ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
      ‖iteratedDeriv j FD z‖ ≤
        (j.factorial * N₀ ^ j * K_high) * (a + |z.im|) ^ (-(j : ℝ))) := by
  intro K_low K_high
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hN₀0 : 0 ≤ N₀ := by linarith
  have hC0 : 0 < Cstar := by linarith
  have hdiff : DifferentiableOn ℂ FD U := fun z hz =>
    (hFD_deriv z hz).differentiableAt.differentiableWithinAt
  have haz_le : ∀ z : ℂ, |z.re| ≤ b * a → a + ‖z‖ ≤ 2 * (a + |z.im|) := fun z hz => by
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    have h2 : |z.re| ≤ a := hz.trans (by nlinarith)
    linarith [abs_nonneg z.im]
  have hlow0 : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 → ‖FD z‖ ≤ K_low * P := by
    intro z hz hR_hi
    set R := a + |z.im| with hRdef
    have hR1 : 1 ≤ R := by linarith [abs_nonneg z.im]
    have hR0 : 0 < R := by linarith
    obtain ⟨RC, hRC0, hRC_lo, -, hgr⟩ := hRC z hz
    have hRQ := hRQ_low z hz hR_hi
    have hRC1 : RC ≤ N₀ := by
      have h1 : R ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
      calc RC ≤ N₀ * R ^ (-(1 / 2 : ℝ)) := hRC_lo hR_hi
        _ ≤ N₀ * 1 := mul_le_mul_of_nonneg_left h1 hN₀0
        _ = N₀ := mul_one _
    have hR14 : R ^ (1 / 4 : ℝ) ≤ Cstar ^ (1 / 4 : ℝ) * P ^ (1 / 2 : ℝ) := by
      calc R ^ (1 / 4 : ℝ) ≤ (Cstar * P ^ 2) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hR0.le hR_hi (by norm_num)
        _ = Cstar ^ (1 / 4 : ℝ) * (P ^ 2) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow hC0.le (sq_nonneg P)
        _ = Cstar ^ (1 / 4 : ℝ) * P ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast P 2, ← Real.rpow_mul hP0.le]; norm_num
    have hP12 : P ^ (1 / 2 : ℝ) ≤ P := by
      calc P ^ (1 / 2 : ℝ) ≤ P ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
        _ = P := Real.rpow_one P
    have ht2 : (a + ‖z‖) * ‖RQ z‖ ≤ 2 * Cstar ^ (1 / 4 : ℝ) * N₀ * P := by
      have h1 : (a + ‖z‖) * ‖RQ z‖ ≤ (2 * R) * (N₀ * R ^ (-(3 / 4 : ℝ))) :=
        mul_le_mul (haz_le z hz) hRQ (norm_nonneg _) (by positivity)
      have h2 : 2 * R * (N₀ * R ^ (-(3 / 4 : ℝ))) = 2 * N₀ * R ^ (1 / 4 : ℝ) := by
        have e : R * R ^ (-(3 / 4 : ℝ)) = R ^ (1 / 4 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one R]
          rw [← Real.rpow_add hR0]; norm_num
        calc 2 * R * (N₀ * R ^ (-(3 / 4 : ℝ))) = 2 * N₀ * (R * R ^ (-(3 / 4 : ℝ))) := by ring
          _ = 2 * N₀ * R ^ (1 / 4 : ℝ) := by rw [e]
      calc (a + ‖z‖) * ‖RQ z‖ ≤ 2 * N₀ * R ^ (1 / 4 : ℝ) := h1.trans h2.le
        _ ≤ 2 * N₀ * (Cstar ^ (1 / 4 : ℝ) * P ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hR14 (by positivity)
        _ ≤ 2 * N₀ * (Cstar ^ (1 / 4 : ℝ) * P) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP12 (by positivity)) (by positivity)
        _ = 2 * Cstar ^ (1 / 4 : ℝ) * N₀ * P := by ring
    have hNa : N₀ / a ≤ N₀ := div_le_self hN₀0 ha
    have hsum : Qnorm + (a + ‖z‖) * ‖RQ z‖ + P * RC ≤ (2 + 2 * Cstar ^ (1 / 4 : ℝ)) * N₀ * P := by
      have hNP : N₀ ≤ N₀ * P := le_mul_of_one_le_right hN₀0 hP
      have hPRC : P * RC ≤ N₀ * P := by
        have := mul_le_mul_of_nonneg_left hRC1 hP0.le; linarith
      linarith
    have hsum0 : 0 ≤ (2 + 2 * Cstar ^ (1 / 4 : ℝ)) * N₀ * P := by positivity
    calc ‖FD z‖ ≤ N₀ / a * (Qnorm + (a + ‖z‖) * ‖RQ z‖ + P * RC) := hgr
      _ ≤ N₀ / a * ((2 + 2 * Cstar ^ (1 / 4 : ℝ)) * N₀ * P) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ N₀ * ((2 + 2 * Cstar ^ (1 / 4 : ℝ)) * N₀ * P) :=
          mul_le_mul_of_nonneg_right hNa hsum0
      _ = K_low * P := by simp only [K_low]; ring
  have hhigh0 : ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| → ‖FD z‖ ≤ K_high := by
    intro z hz hR_lo
    set R := a + |z.im| with hRdef
    have hR0 : 0 < R := by linarith [abs_nonneg z.im]
    obtain ⟨RC, hRC0, -, hRC_hi, hgr⟩ := hRC z hz
    have hRQ := hRQ_high z hz hR_lo
    have hPR : P ^ 2 ≤ R := by nlinarith [sq_nonneg P]
    have ht2 : (a + ‖z‖) * ‖RQ z‖ ≤ 2 * N₀ := by
      calc (a + ‖z‖) * ‖RQ z‖ ≤ (2 * R) * (N₀ / R) :=
            mul_le_mul (haz_le z hz) hRQ (norm_nonneg _) (by positivity)
        _ = 2 * N₀ := by field_simp
    have ht3 : P * RC ≤ N₀ := by
      calc P * RC ≤ P * (N₀ * P / R) := mul_le_mul_of_nonneg_left (hRC_hi hR_lo) hP0.le
        _ = N₀ * (P ^ 2 / R) := by ring
        _ ≤ N₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hR0).mpr hPR) hN₀0
        _ = N₀ := mul_one _
    have hNa : N₀ / a ≤ N₀ := div_le_self hN₀0 ha
    have hsum : Qnorm + (a + ‖z‖) * ‖RQ z‖ + P * RC ≤ 4 * N₀ := by linarith
    calc ‖FD z‖ ≤ N₀ / a * (Qnorm + (a + ‖z‖) * ‖RQ z‖ + P * RC) := hgr
      _ ≤ N₀ / a * (4 * N₀) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ N₀ * (4 * N₀) := mul_le_mul_of_nonneg_right hNa (by positivity)
      _ ≤ 5 * N₀ ^ 2 := by nlinarith
  have hiter := iteratedDeriv_multiplier_eq hU hRQ_deriv hFD_deriv
  refine ⟨hdiff, hlow0, hhigh0, hiter, ?_, ?_⟩
  · intro j z hz hR_hi
    rw [hiter j z (hsub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    set R := a + |z.im| with hRdef
    have hR0 : 0 < R := by linarith [abs_nonneg z.im]
    cases j with
    | zero =>
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, mul_zero,
        zero_div, neg_zero, Real.rpow_zero, mul_one]
      exact hlow0 z hz hR_hi
    | succ k =>
      have hRQ := hRQ_low z hz hR_hi
      have hpow : ‖RQ z ^ (k + 1)‖ ≤ N₀ ^ (k + 1) * R ^ (-(3 * ((k + 1 : ℕ) : ℝ) / 4)) := by
        calc ‖RQ z ^ (k + 1)‖ ≤ ‖RQ z‖ ^ (k + 1) := norm_pow_le' (RQ z) (Nat.succ_pos k)
          _ ≤ (N₀ * R ^ (-(3 / 4 : ℝ))) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hRQ (k + 1)
          _ = N₀ ^ (k + 1) * (R ^ (-(3 / 4 : ℝ))) ^ (k + 1) := mul_pow _ _ _
          _ = N₀ ^ (k + 1) * R ^ (-(3 * ((k + 1 : ℕ) : ℝ) / 4)) := by
              rw [← Real.rpow_natCast (R ^ (-(3 / 4 : ℝ))) (k + 1), ← Real.rpow_mul hR0.le]
              congr 2; ring
      have hFD := hlow0 z hz hR_hi
      have hprod : ‖RQ z ^ (k + 1) * FD z‖ ≤
          (N₀ ^ (k + 1) * K_low) * P * R ^ (-(3 * ((k + 1 : ℕ) : ℝ) / 4)) := by
        calc ‖RQ z ^ (k + 1) * FD z‖ ≤ ‖RQ z ^ (k + 1)‖ * ‖FD z‖ := norm_mul_le _ _
          _ ≤ (N₀ ^ (k + 1) * R ^ (-(3 * ((k + 1 : ℕ) : ℝ) / 4))) * (K_low * P) :=
              mul_le_mul hpow hFD (norm_nonneg _) (by positivity)
          _ = (N₀ ^ (k + 1) * K_low) * P * R ^ (-(3 * ((k + 1 : ℕ) : ℝ) / 4)) := by ring
      calc ((k + 1).factorial : ℝ) * ‖RQ z ^ (k + 1) * FD z‖
          ≤ ((k + 1).factorial : ℝ) *
              ((N₀ ^ (k + 1) * K_low) * P * R ^ (-(3 * ((k + 1 : ℕ) : ℝ) / 4))) :=
            mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
        _ = ((k + 1).factorial * N₀ ^ (k + 1) * K_low) * P *
              R ^ (-(3 * ((k + 1 : ℕ) : ℝ) / 4)) := by ring
  · intro j z hz hR_lo
    rw [hiter j z (hsub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    set R := a + |z.im| with hRdef
    have hR0 : 0 < R := by linarith [abs_nonneg z.im]
    cases j with
    | zero =>
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, neg_zero,
        Real.rpow_zero, mul_one]
      exact hhigh0 z hz hR_lo
    | succ k =>
      have hRQ := hRQ_high z hz hR_lo
      have hpow : ‖RQ z ^ (k + 1)‖ ≤ N₀ ^ (k + 1) * R ^ (-(((k + 1 : ℕ) : ℝ))) := by
        calc ‖RQ z ^ (k + 1)‖ ≤ ‖RQ z‖ ^ (k + 1) := norm_pow_le' (RQ z) (Nat.succ_pos k)
          _ ≤ (N₀ / R) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hRQ (k + 1)
          _ = N₀ ^ (k + 1) * (R ^ (k + 1))⁻¹ := by rw [div_pow, div_eq_mul_inv]
          _ = N₀ ^ (k + 1) * R ^ (-(((k + 1 : ℕ) : ℝ))) := by
              rw [Real.rpow_neg hR0.le, Real.rpow_natCast]
      have hFD := hhigh0 z hz hR_lo
      have hprod : ‖RQ z ^ (k + 1) * FD z‖ ≤
          (N₀ ^ (k + 1) * K_high) * R ^ (-(((k + 1 : ℕ) : ℝ))) := by
        calc ‖RQ z ^ (k + 1) * FD z‖ ≤ ‖RQ z ^ (k + 1)‖ * ‖FD z‖ := norm_mul_le _ _
          _ ≤ (N₀ ^ (k + 1) * R ^ (-(((k + 1 : ℕ) : ℝ)))) * K_high :=
              mul_le_mul hpow hFD (norm_nonneg _) (by positivity)
          _ = (N₀ ^ (k + 1) * K_high) * R ^ (-(((k + 1 : ℕ) : ℝ))) := by ring
      calc ((k + 1).factorial : ℝ) * ‖RQ z ^ (k + 1) * FD z‖
          ≤ ((k + 1).factorial : ℝ) *
              ((N₀ ^ (k + 1) * K_high) * R ^ (-(((k + 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
        _ = ((k + 1).factorial * N₀ ^ (k + 1) * K_high) * R ^ (-(((k + 1 : ℕ) : ℝ))) := by ring

end DriftMultiplier

/-! ### Part 3: Theorem `driftkernelv4:theorem` (Positive time moments of the dilation kernel) -/

section DriftTheorem

/-- Helper: on the `j`-th dyadic band `ω ∈ band a j`, we always have `rad a j / 2 ≤ a + |ω|`. -/
lemma half_rad_le_a_add_abs {a : ℝ} (ha : 0 < a) {j : ℕ} {ω : ℝ} (hω : ω ∈ band a j) :
    rad a j / 2 ≤ a + |ω| := by
  cases j with
  | zero =>
    rw [rad_zero]
    linarith [abs_nonneg ω]
  | succ k =>
    rw [rad_succ]
    have h1 : rad a k ≤ |ω| := hω.1
    linarith

/-- Helper: `∑' j : ℕ, (rad a j) ^ (-s) = a ^ (-s) / (1 - 2 ^ (-s))` and summability for `s > 0`,
`a > 0`. -/
lemma summable_rad_rpow_neg {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Summable (fun j : ℕ => (rad a j) ^ (-s)) ∧
      ∑' j : ℕ, (rad a j) ^ (-s) = a ^ (-s) * (1 - (2 : ℝ) ^ (-s))⁻¹ := by
  have h2lt : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h2nn : 0 ≤ (2 : ℝ) ^ (-s) := Real.rpow_nonneg (by norm_num) _
  have hterm : (fun j : ℕ => (rad a j) ^ (-s)) = fun j : ℕ => a ^ (-s) * ((2 : ℝ) ^ (-s)) ^ j := by
    funext j
    unfold rad
    rw [Real.mul_rpow (by positivity) ha.le, ← Real.rpow_natCast (2 : ℝ) j,
      ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ) (-s), Real.rpow_mul (by norm_num),
      Real.rpow_natCast, mul_comm]
  rw [hterm]
  refine ⟨(summable_geometric_of_lt_one h2nn h2lt).mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one h2nn h2lt]

/-- Numerical bound: `(1 - 2 ^ (-(1/2)))⁻¹ ≤ 4`. -/
lemma inv_one_sub_two_rpow_neg_half_le : (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
  have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnn : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  have hpos : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
  rw [inv_le_comm₀ hpos (by norm_num)]
  linarith

/-- Numerical bound: `(1 - 2 ^ (-(1/4)))⁻¹ ≤ 7`. -/
lemma inv_one_sub_two_rpow_neg_quarter_le : (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ ≤ 7 := by
  have h1 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 6 / 7 := by
    have h4 : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = 1 / 2 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnn : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have hpow : (6 / 7 : ℝ) ^ 4 > 1 / 2 := by norm_num
    by_contra hlt
    have hlt' : (6 / 7 : ℝ) < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := lt_of_not_ge hlt
    have := pow_lt_pow_left₀ hlt' (by norm_num) (by norm_num : 4 ≠ 0)
    linarith
  have hpos : 0 < 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by linarith
  rw [inv_le_comm₀ hpos (by norm_num)]
  linarith

/-- **Theorem `driftkernelv4:theorem`** (*Positive time moments of the dilation kernel*, paper lines
18985–19023): there is an absolute constant `C_D > 0` such that for any complex Banach space `E`,
`a ≥ 1`, `P ≥ 1`, `C_* ≥ 1`, `0 < c < b`, `N_1, N_2, N_3 ≥ 0`, and any `F_D : ℂ → E` holomorphic on
an open neighborhood `U` of `{|Re z| ≤ b a}` satisfying the derivative bounds of Lemma
`driftkernelv4:multiplier` for orders `j = 1, 2, 3`, there exists a single Bochner integrable
`H_D : ℝ → E` representing `t K_D` (`∫ e^{-iωt} H_D(t) dt = -F_D'(iω)`) such that:
1. For every integer `q ≥ 1`,
   `∫ |t|^{q-1} e^{ca|t|} ‖H_D(t)‖ dt ≤ C_D * ((q-1)! / (b-c)^{q-1}) * max(N_1, N_2, N_3) * a * P / a^q`.
2. Setting `K_D(t) = H_D(t) / t` for `t ≠ 0` (and `0` at `t = 0`), for every integer `q ≥ 1`,
   `∫ |t|^q e^{ca|t|} ‖K_D(t)‖ dt ≤ C_D * ((q-1)! / (b-c)^{q-1}) * max(N_1, N_2, N_3) * a * P / a^q`. -/
theorem driftkernelv4_theorem :
    ∃ C_D : ℝ, 0 < C_D ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {F_D : ℂ → E} {U : Set ℂ} {a b c P Cstar N₁ N₂ N₃ : ℝ},
      1 ≤ a → 0 < c → c < b → 1 ≤ P → 1 ≤ Cstar → 0 ≤ N₁ → 0 ≤ N₂ → 0 ≤ N₃ →
      IsOpen U → (∀ z : ℂ, |z.re| ≤ b * a → z ∈ U) → DifferentiableOn ℂ F_D U →
      (∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
        ‖deriv F_D z‖ ≤ N₁ * P * (a + |z.im|) ^ (-(3 / 4 : ℝ)) ∧
        ‖deriv (deriv F_D) z‖ ≤ N₂ * P * (a + |z.im|) ^ (-(3 / 2 : ℝ)) ∧
        ‖deriv (deriv (deriv F_D)) z‖ ≤ N₃ * P * (a + |z.im|) ^ (-(9 / 4 : ℝ))) →
      (∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
        ‖deriv F_D z‖ ≤ N₁ * (a + |z.im|) ^ (-(1 : ℝ)) ∧
        ‖deriv (deriv F_D) z‖ ≤ N₂ * (a + |z.im|) ^ (-(2 : ℝ)) ∧
        ‖deriv (deriv (deriv F_D)) z‖ ≤ N₃ * (a + |z.im|) ^ (-(3 : ℝ))) →
      ∃ H_D : ℝ → E,
        Integrable H_D ∧
        (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • H_D t =
          -(deriv F_D ((ω : ℂ) * I))) ∧
        (∀ q : ℕ, 1 ≤ q →
          let Nmax := max N₁ (max N₂ N₃)
          Integrable (fun t => |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖H_D t‖) ∧
          ∫ t, |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖H_D t‖ ≤
            C_D * ((q - 1).factorial / (b - c) ^ (q - 1)) * Nmax * a * P / a ^ q) ∧
        (let K_D : ℝ → E := fun t => if t = 0 then 0 else ((t : ℂ)⁻¹) • H_D t
         ∀ q : ℕ, 1 ≤ q →
          let Nmax := max N₁ (max N₂ N₃)
          Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_D t‖) ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_D t‖ ≤
            C_D * ((q - 1).factorial / (b - c) ^ (q - 1)) * Nmax * a * P / a ^ q) := by
  obtain ⟨C, hC, hinv⟩ := Dyadic.derivative_band_inversion
  refine ⟨32 * C, by positivity, ?_⟩
  intro E _ _ _ F_D U a b c P Cstar N₁ N₂ N₃ ha hc hcb hP hCstar hN₁ hN₂ hN₃ hU hsub hFD hlo hhi
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  set Nmax := max N₁ (max N₂ N₃) with hNmaxdef
  have hNmax0 : 0 ≤ Nmax := le_trans hN₁ (le_max_left _ _)
  have hN₁le : N₁ ≤ Nmax := le_max_left _ _
  have hN₂le : N₂ ≤ Nmax := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN₃le : N₃ ≤ Nmax := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Unified bounds on the entire strip `|Re z| ≤ b a` (high range implies low range since `R, P ≥ 1`)
  have hunif : ∀ z : ℂ, |z.re| ≤ b * a →
      ‖deriv F_D z‖ ≤ Nmax * P * (a + |z.im|) ^ (-(3 / 4 : ℝ)) ∧
      ‖deriv (deriv F_D) z‖ ≤ Nmax * P * (a + |z.im|) ^ (-(3 / 2 : ℝ)) ∧
      ‖deriv (deriv (deriv F_D)) z‖ ≤ Nmax * P * (a + |z.im|) ^ (-(9 / 4 : ℝ)) := by
    intro z hz
    set R := a + |z.im| with hRdef
    have hR1 : 1 ≤ R := by linarith [abs_nonneg z.im]
    have hR0 : 0 < R := by linarith
    rcases le_total R (Cstar * P ^ 2) with hle | hge
    · obtain ⟨h1, h2, h3⟩ := hlo z hz hle
      refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;>
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by assumption) hP0.le)
          (Real.rpow_nonneg hR0.le _)
    · obtain ⟨h1, h2, h3⟩ := hhi z hz hge
      have h1P : N₁ ≤ Nmax * P := hN₁le.trans (le_mul_of_one_le_right hNmax0 hP)
      have h2P : N₂ ≤ Nmax * P := hN₂le.trans (le_mul_of_one_le_right hNmax0 hP)
      have h3P : N₃ ≤ Nmax * P := hN₃le.trans (le_mul_of_one_le_right hNmax0 hP)
      refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
      · exact mul_le_mul h1P (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num))
          (Real.rpow_nonneg hR0.le _) (by positivity)
      · exact mul_le_mul h2P (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num))
          (Real.rpow_nonneg hR0.le _) (by positivity)
      · exact mul_le_mul h3P (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num))
          (Real.rpow_nonneg hR0.le _) (by positivity)
  -- Define band parameters `B_j = 8 Nmax P R_j^{-3/4}` and `L_j = R_j^{3/4}`
  set B : ℕ → ℝ := fun j => 8 * Nmax * P * (rad a j) ^ (-(3 / 4 : ℝ)) with hBdef
  set L : ℕ → ℝ := fun j => (rad a j) ^ (3 / 4 : ℝ) with hLdef
  have hrad1 : ∀ j, 1 ≤ rad a j := fun j => by
    unfold rad
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have hB0 : ∀ j, 0 ≤ B j := fun j => by
    rw [hBdef]; have := rad_pos ha0 j; positivity
  have hL0 : ∀ j, 0 < L j := fun j => Real.rpow_pos_of_pos (rad_pos ha0 j) _
  have hLR : ∀ j, L j ≤ rad a j := fun j => by
    rw [hLdef]
    calc (rad a j) ^ (3 / 4 : ℝ) ≤ (rad a j) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (hrad1 j) (by norm_num)
      _ = rad a j := Real.rpow_one _
  have hW_eq : bandWeight a B L = fun j => (8 * Nmax * P) * (rad a j) ^ (-(1 / 2 : ℝ)) := by
    funext j
    unfold bandWeight
    rw [hBdef, hLdef]
    have hRj := rad_pos ha0 j
    have e1 : rad a j / (rad a j) ^ (3 / 4 : ℝ) = (rad a j) ^ (1 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (rad a j)]
      rw [← Real.rpow_sub hRj]; norm_num
    rw [e1, mul_assoc, ← Real.rpow_add hRj]
    norm_num
  obtain ⟨hsum_rad, htsum_rad⟩ := summable_rad_rpow_neg ha0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hW_sum : Summable (bandWeight a B L) := by
    rw [hW_eq]; exact hsum_rad.mul_left _
  have hW_tsum_le : ∑' j, bandWeight a B L j ≤ 32 * Nmax * P * a ^ (-(1 / 2 : ℝ)) := by
    rw [hW_eq, tsum_mul_left, htsum_rad]
    have hinv4 := inv_one_sub_two_rpow_neg_half_le
    calc 8 * Nmax * P * (a ^ (-(1 / 2 : ℝ)) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹)
        = 8 * Nmax * P * a ^ (-(1 / 2 : ℝ)) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by ring
      _ ≤ 8 * Nmax * P * a ^ (-(1 / 2 : ℝ)) * 4 :=
          mul_le_mul_of_nonneg_left hinv4 (by positivity)
      _ = 32 * Nmax * P * a ^ (-(1 / 2 : ℝ)) := by ring
  -- Boundedness on the strip
  have hBd : ∀ z : ℂ, |z.re| ≤ b * a → ‖deriv F_D z‖ ≤ Nmax * P := by
    intro z hz
    have h1 := (hunif z hz).1
    have hR1 : 1 ≤ a + |z.im| := by linarith [abs_nonneg z.im]
    calc ‖deriv F_D z‖ ≤ Nmax * P * (a + |z.im|) ^ (-(3 / 4 : ℝ)) := h1
      _ ≤ Nmax * P * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)) (by positivity)
      _ = Nmax * P := mul_one _
  -- Band bounds on the boundary lines `σ = ±b a`
  have hband : ∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω ∈ band a j,
      ‖deriv F_D (σ + ω * I)‖ ≤ B j ∧
      ‖deriv (deriv F_D) (σ + ω * I)‖ ≤ B j / L j ∧
      ‖deriv (deriv (deriv F_D)) (σ + ω * I)‖ ≤ B j / L j ^ 2 := by
    intro σ hσ j ω hω
    have hre : |((σ : ℂ) + ω * I).re| ≤ b * a := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      rcases hσ with rfl | rfl
      · rw [abs_neg, abs_of_pos (by linarith [mul_pos (lt_trans hc hcb) ha0])]
      · rw [abs_of_pos (by linarith [mul_pos (lt_trans hc hcb) ha0])]
    have him : |((σ : ℂ) + ω * I).im| = |ω| := by simp
    obtain ⟨h1, h2, h3⟩ := hunif ((σ : ℂ) + ω * I) hre
    rw [him] at h1 h2 h3
    have hRj := rad_pos ha0 j
    have hhalf : rad a j / 2 ≤ a + |ω| := half_rad_le_a_add_abs ha0 hω
    have h2pow : ∀ α : ℝ, 0 ≤ α → α ≤ 3 →
        (a + |ω|) ^ (-α) ≤ 8 * (rad a j) ^ (-α) := fun α hα0 hα3 => by
      have h1' : (a + |ω|) ^ (-α) ≤ (rad a j / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
      have h2' : (rad a j / 2) ^ (-α) = 2 ^ α * (rad a j) ^ (-α) := by
        rw [div_eq_mul_inv, Real.mul_rpow hRj.le (by norm_num), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
      have h3' : (2 : ℝ) ^ α ≤ 8 := by
        calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hα3
          _ = 8 := by norm_num
      rw [h2'] at h1'
      exact h1'.trans (mul_le_mul_of_nonneg_right h3' (Real.rpow_nonneg hRj.le _))
    refine ⟨?_, ?_, ?_⟩
    · rw [hBdef]
      calc ‖deriv F_D (σ + ω * I)‖ ≤ Nmax * P * (a + |ω|) ^ (-(3 / 4 : ℝ)) := h1
        _ ≤ Nmax * P * (8 * (rad a j) ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (h2pow (3 / 4) (by norm_num) (by norm_num)) (by positivity)
        _ = 8 * Nmax * P * (rad a j) ^ (-(3 / 4 : ℝ)) := by ring
    · rw [hBdef, hLdef]
      have e : 8 * Nmax * P * (rad a j) ^ (-(3 / 4 : ℝ)) / (rad a j) ^ (3 / 4 : ℝ) =
          8 * Nmax * P * (rad a j) ^ (-(3 / 2 : ℝ)) := by
        rw [mul_div_assoc, ← Real.rpow_sub hRj]; norm_num
      rw [e]
      calc ‖deriv (deriv F_D) (σ + ω * I)‖ ≤ Nmax * P * (a + |ω|) ^ (-(3 / 2 : ℝ)) := h2
        _ ≤ Nmax * P * (8 * (rad a j) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (h2pow (3 / 2) (by norm_num) (by norm_num)) (by positivity)
        _ = 8 * Nmax * P * (rad a j) ^ (-(3 / 2 : ℝ)) := by ring
    · rw [hBdef, hLdef]
      have e : 8 * Nmax * P * (rad a j) ^ (-(3 / 4 : ℝ)) / ((rad a j) ^ (3 / 4 : ℝ)) ^ 2 =
          8 * Nmax * P * (rad a j) ^ (-(9 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hRj.le, mul_div_assoc, ← Real.rpow_sub hRj]
        norm_num
      rw [e]
      calc ‖deriv (deriv (deriv F_D)) (σ + ω * I)‖ ≤ Nmax * P * (a + |ω|) ^ (-(9 / 4 : ℝ)) := h3
        _ ≤ Nmax * P * (8 * (rad a j) ^ (-(9 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (h2pow (9 / 4) (by norm_num) (by norm_num)) (by positivity)
        _ = 8 * Nmax * P * (rad a j) ^ (-(9 / 4 : ℝ)) := by ring
  -- Apply `Dyadic.derivative_band_inversion` and negate to get `H_D = -H` (`t K_D`)
  obtain ⟨H, hHint, hHfourier, hHmom⟩ :=
    hinv ha0 hc hcb hB0 hL0 hLR hW_sum hU hsub hFD hBd hband
  refine ⟨fun t => -H t, hHint.neg, ?_, ?_, ?_⟩
  · intro ω
    have e : (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • -H t) =
        fun t : ℝ => -(Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • H t) := by
      funext t; rw [smul_neg]
    rw [e, integral_neg, hHfourier ω]
  · intro q hq
    obtain ⟨hmi, hmb⟩ := hHmom (q - 1)
    have hnorm_eq : (fun t : ℝ => |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖-H t‖) =
        fun t : ℝ => |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖H t‖ := by
      funext t; rw [norm_neg]
    rw [hnorm_eq]
    refine ⟨hmi, ?_⟩
    have hbc : 0 < b - c := by linarith
    have ha12 : a ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
    have hpow_q : a ^ (q - 1) * a = a ^ q := by
      conv_rhs => rw [← Nat.sub_add_cancel hq, pow_succ]
    calc ∫ t, |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖H t‖
        ≤ C * ((q - 1).factorial / ((b - c) * a) ^ (q - 1)) * ∑' j, bandWeight a B L j := hmb
      _ ≤ C * ((q - 1).factorial / ((b - c) * a) ^ (q - 1)) * (32 * Nmax * P * a ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hW_tsum_le (by positivity)
      _ ≤ C * ((q - 1).factorial / ((b - c) * a) ^ (q - 1)) * (32 * Nmax * P * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha12 (by positivity)) (by positivity)
      _ = 32 * C * ((q - 1).factorial / (b - c) ^ (q - 1)) * Nmax * a * P / a ^ q := by
          rw [mul_pow, ← hpow_q]; field_simp
  · intro K_D q hq
    obtain ⟨hmi, hmb⟩ := hHmom (q - 1)
    have hae_eq : (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_D t‖) =ᵐ[volume]
        fun t : ℝ => |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖H t‖ := by
      have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with t ht
      simp only [K_D, ht, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        norm_neg]
      have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
      have hpow : |t| ^ q = |t| ^ (q - 1) * |t| := by
        conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]
      rw [hpow]
      field_simp
    have hintK : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_D t‖) :=
      hmi.congr hae_eq.symm
    refine ⟨hintK, ?_⟩
    rw [integral_congr_ae hae_eq]
    have hbc : 0 < b - c := by linarith
    have ha12 : a ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
    have hpow_q : a ^ (q - 1) * a = a ^ q := by
      conv_rhs => rw [← Nat.sub_add_cancel hq, pow_succ]
    calc ∫ t, |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖H t‖
        ≤ C * ((q - 1).factorial / ((b - c) * a) ^ (q - 1)) * ∑' j, bandWeight a B L j := hmb
      _ ≤ C * ((q - 1).factorial / ((b - c) * a) ^ (q - 1)) * (32 * Nmax * P * a ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hW_tsum_le (by positivity)
      _ ≤ C * ((q - 1).factorial / ((b - c) * a) ^ (q - 1)) * (32 * Nmax * P * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha12 (by positivity)) (by positivity)
      _ = 32 * C * ((q - 1).factorial / (b - c) ^ (q - 1)) * Nmax * a * P / a ^ q := by
          rw [mul_pow, ← hpow_q]; field_simp

end DriftTheorem

/-! ### Part 4: Corollary `driftkernelv4:commutator` -/

section DriftCommutator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Corollary `driftkernelv4:commutator` (unweighted)**: given any Bochner integrable
`H_D : ℝ → X →L[ℂ] X` with `∫ ‖H_D τ‖ dτ ≤ M`, define the off-zero representative
`K_D(τ) = τ⁻¹ H_D(τ)`. For any `ε`-Lipschitz `b₀ : ℝ → ℝ` and any strongly measurable
`h : ℝ → X` with `‖h s‖ ≤ H` almost everywhere:
1. For every `t`, the off-diagonal integrand `s ↦ (b₀(t) - b₀(s)) K_D(t - s) h(s)` is Bochner
   integrable on `{t}ᶜ` (and on `ℝ`, with equal integrals).
2. For every `t`, `‖∫ s in {t}ᶜ, (b₀(t) - b₀(s)) K_D(t - s) h(s)‖ ≤ ε * H * M`.
3. In `L^∞(ℝ; X)`, `eLpNorm (fun t => ∫ s in {t}ᶜ, ...) ⊤ volume ≤ ENNReal.ofReal (ε * H * M)`. -/
theorem driftkernelv4_commutator {H_D : ℝ → X →L[ℂ] X} {b₀ : ℝ → ℝ} {h : ℝ → X}
    {ε H M : ℝ} (hε : 0 ≤ ε) (hH : 0 ≤ H) (hHD : Integrable H_D)
    (hM : ∫ τ, ‖H_D τ‖ ≤ M) (hb : ∀ t s, |b₀ t - b₀ s| ≤ ε * |t - s|)
    (hh_meas : AEStronglyMeasurable h volume) (hh_bd : ∀ᵐ s, ‖h s‖ ≤ H) :
    let K_D : ℝ → X →L[ℂ] X := fun τ => if τ = 0 then 0 else ((τ : ℂ)⁻¹) • H_D τ
    let C_op : ℝ → X := fun t => ∫ s in ({t}ᶜ : Set ℝ), ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)
    (∀ t : ℝ,
      IntegrableOn (fun s => ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)) ({t}ᶜ : Set ℝ) ∧
      Integrable (fun s => ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)) ∧
      C_op t = ∫ s, ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s) ∧
      ‖C_op t‖ ≤ ε * H * M) ∧
    eLpNorm C_op ⊤ volume ≤ ENNReal.ofReal (ε * H * M) := by
  intro K_D C_op
  have hb_cont : Continuous b₀ := by
    refine continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff.mpr fun δ hδ => ?_
    refine ⟨δ / (ε + 1), by positivity, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    calc |b₀ s - b₀ t| = |b₀ t - b₀ s| := abs_sub_comm _ _
      _ ≤ ε * |t - s| := hb t s
      _ = ε * |s - t| := by rw [abs_sub_comm]
      _ < (ε + 1) * (δ / (ε + 1)) := by
          have h1 : ε * |s - t| ≤ (ε + 1) * |s - t| := by nlinarith [abs_nonneg (s - t)]
          have h2 : (ε + 1) * |s - t| < (ε + 1) * (δ / (ε + 1)) :=
            mul_lt_mul_of_pos_left hs (by linarith)
          linarith
      _ = δ := by field_simp
  have hKD_meas : AEStronglyMeasurable K_D volume := by
    have h1 : AEStronglyMeasurable (fun τ : ℝ => ((τ : ℂ)⁻¹) • H_D τ) volume :=
      (Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable).smul hHD.aestronglyMeasurable
    refine h1.congr ?_
    have hne0 : ∀ᵐ τ : ℝ, τ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with τ hτ
    simp only [K_D, hτ, ↓reduceIte]
  have hM0 : 0 ≤ M := le_trans (integral_nonneg fun _ => norm_nonneg _) hM
  have hpoint : ∀ t : ℝ,
      IntegrableOn (fun s => ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)) ({t}ᶜ : Set ℝ) ∧
      Integrable (fun s => ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)) ∧
      C_op t = ∫ s, ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s) ∧
      ‖C_op t‖ ≤ ε * H * M := by
    intro t
    have hdom : Integrable (fun s : ℝ => ε * H * ‖H_D (t - s)‖) :=
      (hHD.norm.comp_sub_left t).const_mul (ε * H)
    have hmeas_s : AEStronglyMeasurable
        (fun s : ℝ => ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)) volume := by
      have hKshift : AEStronglyMeasurable (fun s : ℝ => K_D (t - s)) volume :=
        hKD_meas.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)
      have happ : AEStronglyMeasurable (fun s : ℝ => K_D (t - s) (h s)) volume :=
        isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hKshift.prodMk hh_meas)
      exact (Complex.continuous_ofReal.comp (continuous_const.sub hb_cont)).aestronglyMeasurable.smul
        happ
    have hbd_ae : ∀ᵐ s : ℝ, ‖((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)‖ ≤
        ε * H * ‖H_D (t - s)‖ := by
      filter_upwards [hh_bd] with s hs
      by_cases hts : t - s = 0
      · simp only [K_D, hts, ↓reduceIte, zero_apply, smul_zero, norm_zero]
        positivity
      · simp only [K_D, hts, ↓reduceIte, smul_apply, smul_smul, norm_smul,
          norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖H_D (t - s) (h s)‖ ≤ ‖H_D (t - s)‖ * H :=
          (H_D (t - s)).le_opNorm (h s) |>.trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
        have habs : |t - s| ≠ 0 := abs_ne_zero.mpr hts
        calc |b₀ t - b₀ s| * |t - s|⁻¹ * ‖H_D (t - s) (h s)‖
            ≤ (ε * |t - s|) * |t - s|⁻¹ * (‖H_D (t - s)‖ * H) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hb t s) (by positivity)) h1
                (norm_nonneg _) (by positivity)
          _ = ε * H * ‖H_D (t - s)‖ := by field_simp
    have hint_all : Integrable (fun s => ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)) :=
      hdom.mono' hmeas_s hbd_ae
    have heq_int : C_op t = ∫ s, ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s) := by
      change ∫ s in ({t}ᶜ : Set ℝ), _ = _
      have hae_compl : ({t}ᶜ : Set ℝ) =ᵐ[volume] Set.univ := by
        rw [ae_eq_univ]; simp
      rw [setIntegral_congr_set hae_compl, setIntegral_univ]
    have hnorm : ‖C_op t‖ ≤ ε * H * M := by
      rw [heq_int]
      have h1 := norm_integral_le_of_norm_le hdom hbd_ae
      rw [integral_const_mul, integral_sub_left_eq_self (fun τ => ‖H_D τ‖) volume t] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hM (by positivity))
    exact ⟨hint_all.integrableOn, hint_all, heq_int, hnorm⟩
  refine ⟨hpoint, ?_⟩
  have hqmp_sub : QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 - p.2)
      (volume.prod volume) volume := by
    refine ⟨continuous_sub.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
    rw [Measure.map_apply continuous_sub.measurable hs,
      Measure.prod_apply (continuous_sub.measurable hs)]
    have h0 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' s)) = 0 := fun x => by
      have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' s) =
          (fun y : ℝ => x - y) ⁻¹' s := rfl
      rw [hpre, (Measure.measurePreserving_sub_left volume x).measure_preimage hs.nullMeasurableSet,
        hs0]
    simp [h0]
  have hC_meas : AEStronglyMeasurable C_op volume := by
    have hprod_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ => ((b₀ p.1 - b₀ p.2 : ℝ) : ℂ) • K_D (p.1 - p.2) (h p.2))
        (volume.prod volume) :=
      (Complex.continuous_ofReal.comp
        ((hb_cont.comp continuous_fst).sub (hb_cont.comp continuous_snd))).aestronglyMeasurable.smul
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          ((hKD_meas.comp_quasiMeasurePreserving hqmp_sub).prodMk
            (hh_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
    exact hprod_meas.integral_prod_right'.congr (ae_of_all _ fun t => (hpoint t).2.2.1.symm)
  rw [eLpNorm_exponent_top hC_meas]
  exact eLpNormEssSup_le_of_ae_bound (C := ε * H * M) (ae_of_all _ fun t => (hpoint t).2.2.2)

/-- **Corollary `driftkernelv4:commutator` (with an exponential time weight)**: if
`w : ℝ → ℝ` is positive with `w t ≤ e^{c a |t - s|} w s`, `w s * ‖h s‖ ≤ H` a.e., and
`∫ e^{c a |τ|} ‖H_D τ‖ dτ ≤ M`, then for every `t`:
1. the off-diagonal integrand is Bochner integrable on `{t}ᶜ` (and on `ℝ`, with equal integrals),
2. `w t * ‖∫ s in {t}ᶜ, (b₀(t) - b₀(s)) K_D(t - s) h(s)‖ ≤ ε * H * M`. -/
theorem driftkernelv4_commutator_weighted {H_D : ℝ → X →L[ℂ] X} {b₀ w : ℝ → ℝ} {h : ℝ → X}
    {ε H M c a : ℝ} (hε : 0 ≤ ε) (hH : 0 ≤ H)
    (hHD_meas : AEStronglyMeasurable H_D volume)
    (hHD_w : Integrable (fun τ : ℝ => Real.exp (c * a * |τ|) * ‖H_D τ‖))
    (hM : ∫ τ, Real.exp (c * a * |τ|) * ‖H_D τ‖ ≤ M)
    (hb : ∀ t s, |b₀ t - b₀ s| ≤ ε * |t - s|)
    (hw_pos : ∀ s, 0 < w s) (hw_var : ∀ t s, w t ≤ Real.exp (c * a * |t - s|) * w s)
    (hh_meas : AEStronglyMeasurable h volume) (hh_bd : ∀ᵐ s, w s * ‖h s‖ ≤ H) :
    let K_D : ℝ → X →L[ℂ] X := fun τ => if τ = 0 then 0 else ((τ : ℂ)⁻¹) • H_D τ
    let C_op : ℝ → X := fun t => ∫ s in ({t}ᶜ : Set ℝ), ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)
    ∀ t : ℝ,
      IntegrableOn (fun s => ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)) ({t}ᶜ : Set ℝ) ∧
      Integrable (fun s => ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)) ∧
      C_op t = ∫ s, ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s) ∧
      w t * ‖C_op t‖ ≤ ε * H * M := by
  intro K_D C_op t
  have hb_cont : Continuous b₀ := by
    refine continuous_iff_continuousAt.mpr fun t₀ => Metric.continuousAt_iff.mpr fun δ hδ => ?_
    refine ⟨δ / (ε + 1), by positivity, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    calc |b₀ s - b₀ t₀| = |b₀ t₀ - b₀ s| := abs_sub_comm _ _
      _ ≤ ε * |t₀ - s| := hb t₀ s
      _ = ε * |s - t₀| := by rw [abs_sub_comm]
      _ < (ε + 1) * (δ / (ε + 1)) := by
          have h1 : ε * |s - t₀| ≤ (ε + 1) * |s - t₀| := by nlinarith [abs_nonneg (s - t₀)]
          have h2 : (ε + 1) * |s - t₀| < (ε + 1) * (δ / (ε + 1)) :=
            mul_lt_mul_of_pos_left hs (by linarith)
          linarith
      _ = δ := by field_simp
  have hKD_meas : AEStronglyMeasurable K_D volume := by
    have h1 : AEStronglyMeasurable (fun τ : ℝ => ((τ : ℂ)⁻¹) • H_D τ) volume :=
      (Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable).smul hHD_meas
    refine h1.congr ?_
    have hne0 : ∀ᵐ τ : ℝ, τ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with τ hτ
    simp only [K_D, hτ, ↓reduceIte]
  have hwt0 : 0 < w t := hw_pos t
  have hdom_w : Integrable (fun s : ℝ => (ε * H / w t) * (Real.exp (c * a * |t - s|) * ‖H_D (t - s)‖)) :=
    (hHD_w.comp_sub_left t).const_mul (ε * H / w t)
  have hmeas_s : AEStronglyMeasurable
      (fun s : ℝ => ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)) volume := by
    have hKshift : AEStronglyMeasurable (fun s : ℝ => K_D (t - s)) volume :=
      hKD_meas.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)
    exact (Complex.continuous_ofReal.comp (continuous_const.sub hb_cont)).aestronglyMeasurable.smul
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hKshift.prodMk hh_meas))
  have hbd_ae : ∀ᵐ s : ℝ, ‖((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)‖ ≤
      (ε * H / w t) * (Real.exp (c * a * |t - s|) * ‖H_D (t - s)‖) := by
    filter_upwards [hh_bd] with s hs
    by_cases hts : t - s = 0
    · simp only [K_D, hts, ↓reduceIte, zero_apply, smul_zero, norm_zero]
      positivity
    · simp only [K_D, hts, ↓reduceIte, smul_apply, smul_smul, norm_smul,
        norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖H_D (t - s) (h s)‖ ≤ ‖H_D (t - s)‖ * ‖h s‖ := (H_D (t - s)).le_opNorm (h s)
      have hwh : w t * ‖h s‖ ≤ Real.exp (c * a * |t - s|) * H := by
        calc w t * ‖h s‖ ≤ Real.exp (c * a * |t - s|) * w s * ‖h s‖ :=
              mul_le_mul_of_nonneg_right (hw_var t s) (norm_nonneg _)
          _ = Real.exp (c * a * |t - s|) * (w s * ‖h s‖) := by ring
          _ ≤ Real.exp (c * a * |t - s|) * H :=
              mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      have hhs : ‖h s‖ ≤ Real.exp (c * a * |t - s|) * H / w t := by
        rw [le_div_iff₀ hwt0]; linarith
      have habs : |t - s| ≠ 0 := abs_ne_zero.mpr hts
      calc |b₀ t - b₀ s| * |t - s|⁻¹ * ‖H_D (t - s) (h s)‖
          ≤ (ε * |t - s|) * |t - s|⁻¹ * (‖H_D (t - s)‖ * (Real.exp (c * a * |t - s|) * H / w t)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hb t s) (by positivity))
              (h1.trans (mul_le_mul_of_nonneg_left hhs (norm_nonneg _)))
              (norm_nonneg _) (by positivity)
        _ = (ε * H / w t) * (Real.exp (c * a * |t - s|) * ‖H_D (t - s)‖) := by field_simp
  have hint_all : Integrable (fun s => ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)) :=
    hdom_w.mono' hmeas_s hbd_ae
  have heq_int : C_op t = ∫ s, ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s) := by
    change ∫ s in ({t}ᶜ : Set ℝ), _ = _
    have hae_compl : ({t}ᶜ : Set ℝ) =ᵐ[volume] Set.univ := by
      rw [ae_eq_univ]; simp
    rw [setIntegral_congr_set hae_compl, setIntegral_univ]
  have hnorm : w t * ‖C_op t‖ ≤ ε * H * M := by
    rw [heq_int]
    have h1 := norm_integral_le_of_norm_le hdom_w hbd_ae
    rw [integral_const_mul,
      integral_sub_left_eq_self (fun τ => Real.exp (c * a * |τ|) * ‖H_D τ‖) volume t] at h1
    have h2 : w t * ‖∫ s, ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)‖ ≤
        w t * ((ε * H / w t) * M) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hM (by positivity))) hwt0.le
    refine h2.trans (le_of_eq ?_)
    field_simp
  exact ⟨hint_all.integrableOn, hint_all, heq_int, hnorm⟩

/-- **End-to-end Corollary `driftkernelv4:commutator` directly from Theorem `driftkernelv4:theorem`
(and Lemma `driftkernelv4:multiplier`)**: given the multiplier bounds of `driftkernelv4:theorem`
for `F_D : ℂ → (X →L[ℂ] X)`, the resulting kernel `K_D(τ) = H_D(τ) / τ` satisfies both the
unweighted `L^∞` commutator bound `≤ C_D N a ε P / a · H` and its exponentially weighted
counterpart with rate `c a`. -/
theorem driftkernelv4_commutator_of_theorem :
    ∃ C_D : ℝ, 0 < C_D ∧
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      {F_D : ℂ → X →L[ℂ] X} {U : Set ℂ} {a b c P Cstar N₁ N₂ N₃ : ℝ},
      1 ≤ a → 0 < c → c < b → 1 ≤ P → 1 ≤ Cstar → 0 ≤ N₁ → 0 ≤ N₂ → 0 ≤ N₃ →
      IsOpen U → (∀ z : ℂ, |z.re| ≤ b * a → z ∈ U) → DifferentiableOn ℂ F_D U →
      (∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
        ‖deriv F_D z‖ ≤ N₁ * P * (a + |z.im|) ^ (-(3 / 4 : ℝ)) ∧
        ‖deriv (deriv F_D) z‖ ≤ N₂ * P * (a + |z.im|) ^ (-(3 / 2 : ℝ)) ∧
        ‖deriv (deriv (deriv F_D)) z‖ ≤ N₃ * P * (a + |z.im|) ^ (-(9 / 4 : ℝ))) →
      (∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
        ‖deriv F_D z‖ ≤ N₁ * (a + |z.im|) ^ (-(1 : ℝ)) ∧
        ‖deriv (deriv F_D) z‖ ≤ N₂ * (a + |z.im|) ^ (-(2 : ℝ)) ∧
        ‖deriv (deriv (deriv F_D)) z‖ ≤ N₃ * (a + |z.im|) ^ (-(3 : ℝ))) →
      ∃ H_D : ℝ → X →L[ℂ] X,
        Integrable H_D ∧
        (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • H_D t =
          -(deriv F_D ((ω : ℂ) * I))) ∧
        let K_D : ℝ → X →L[ℂ] X := fun τ => if τ = 0 then 0 else ((τ : ℂ)⁻¹) • H_D τ
        let Nmax := max N₁ (max N₂ N₃)
        (∀ {b₀ : ℝ → ℝ} {h : ℝ → X} {ε H : ℝ}, 0 ≤ ε → 0 ≤ H →
          (∀ t s, |b₀ t - b₀ s| ≤ ε * |t - s|) →
          AEStronglyMeasurable h volume → (∀ᵐ s, ‖h s‖ ≤ H) →
          let C_op : ℝ → X := fun t =>
            ∫ s in ({t}ᶜ : Set ℝ), ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)
          (∀ t : ℝ,
            IntegrableOn (fun s => ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)) ({t}ᶜ : Set ℝ) ∧
            ‖C_op t‖ ≤ (C_D * Nmax * a) * ε * P / a * H) ∧
          eLpNorm C_op ⊤ volume ≤ ENNReal.ofReal ((C_D * Nmax * a) * ε * P / a * H)) ∧
        (∀ {b₀ w : ℝ → ℝ} {h : ℝ → X} {ε H : ℝ}, 0 ≤ ε → 0 ≤ H →
          (∀ t s, |b₀ t - b₀ s| ≤ ε * |t - s|) →
          (∀ s, 0 < w s) → (∀ t s, w t ≤ Real.exp (c * a * |t - s|) * w s) →
          AEStronglyMeasurable h volume → (∀ᵐ s, w s * ‖h s‖ ≤ H) →
          ∀ t : ℝ,
            IntegrableOn (fun s => ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)) ({t}ᶜ : Set ℝ) ∧
            w t * ‖∫ s in ({t}ᶜ : Set ℝ), ((b₀ t - b₀ s : ℝ) : ℂ) • K_D (t - s) (h s)‖ ≤
              (C_D * Nmax * a) * ε * P / a * H) := by
  obtain ⟨C_D, hCD, hthm⟩ := driftkernelv4_theorem
  refine ⟨C_D, hCD, ?_⟩
  intro X _ _ _ F_D U a b c P Cstar N₁ N₂ N₃ ha hc hcb hP hCstar hN₁ hN₂ hN₃ hU hsub hFD hlo hhi
  obtain ⟨H_D, hHD_int, hHD_fourier, hHD_mom, -⟩ :=
    hthm ha hc hcb hP hCstar hN₁ hN₂ hN₃ hU hsub hFD hlo hhi
  obtain ⟨h1_int, h1_bd⟩ := hHD_mom 1 le_rfl
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    mul_one] at h1_int h1_bd
  have hM0 : ∫ τ, ‖H_D τ‖ ≤ C_D * max N₁ (max N₂ N₃) * a * P / a := by
    have hle : ∀ τ : ℝ, ‖H_D τ‖ ≤ Real.exp (c * a * |τ|) * ‖H_D τ‖ := fun τ =>
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
    exact (integral_mono hHD_int.norm h1_int hle).trans h1_bd
  refine ⟨H_D, hHD_int, hHD_fourier, ?_, ?_⟩
  · intro b₀ h ε H hε hH hb hh_meas hh_bd
    obtain ⟨hpt, hlinf⟩ := driftkernelv4_commutator hε hH hHD_int hM0 hb hh_meas hh_bd
    have heq : ε * H * (C_D * max N₁ (max N₂ N₃) * a * P / a) =
        C_D * max N₁ (max N₂ N₃) * a * ε * P / a * H := by ring
    rw [heq] at hpt hlinf
    exact ⟨fun t => ⟨(hpt t).1, (hpt t).2.2.2⟩, hlinf⟩
  · intro b₀ w h ε H hε hH hb hw_pos hw_var hh_meas hh_bd t
    have hres := driftkernelv4_commutator_weighted hε hH hHD_int.aestronglyMeasurable
      h1_int h1_bd hb hw_pos hw_var hh_meas hh_bd t
    have heq : ε * H * (C_D * max N₁ (max N₂ N₃) * a * P / a) =
        C_D * max N₁ (max N₂ N₃) * a * ε * P / a * H := by ring
    rw [heq] at hres
    exact ⟨hres.1, hres.2.2.2⟩

end DriftCommutator

end ThermoBlowup.Wave2

