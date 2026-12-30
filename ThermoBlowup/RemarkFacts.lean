import ThermoBlowup.DyadicInversion
import ThermoBlowup.ObstructionFamily
import ThermoBlowup.DynStmt2
import ThermoBlowup.DynV1
import ThermoBlowup.Wave2_K4
import ThermoBlowup.GreenIdent9
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Facts stated in the remarks of the paper

The remarks of the paper are comments, but some of them state small facts. They are proved here.

* Remarks on the fuel at spatial infinity (paper lines 584, 3618, 11098): for the constructed family `√(E f)` is not
  integrable at infinity, and neither is `x^m E f` for `m ≥ 1` (`reaction_not_integrable`).
* Remark on the localized centroid (line 3122): the exact local identity (`localized_centroid_identity`).
* Remark after Corollary `interframev4:prepared` (line 12435): the hot frame integral of a scalar response with
  `‖1_{x ≥ x_h}Y/(1 + x)‖_X ≤ N(a)/P` is at most `N(a)R^{1/4}/√P` (`burning_input_consequence`).
* Remark `v3:band-pattern` (line 14399): the sufficient scale pattern (`band_pattern`, `band_pattern_moments`).
* Remark `v3:band-derivatives` (line 14418): Cauchy's estimate gives the derivative hypotheses (`band_derivatives`).
* Remark on the filter transient (line 17740): `W_φ(0) = φ` and `k_φ'(0) = ϖc_φ` (`filter_transient`).
* Remark `ct23:tangent` (i) (line 29057): `F_a` is the derivative of the reference state with respect to the phase
  (`reference_state_phase_derivative`).
* Remark on fixed domains (line 30956): spatially constant solutions for which the temperature exceeds its initial value
  (`constant_solutions_exceed`, `constant_source_linear_growth`).
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Remarks

/-! ### Fuel at spatial infinity -/

/-- A function that is asymptotic to `c x^r`, `c > 0`, `r ≥ −1`, is not integrable at infinity. -/
theorem not_integrableOn_of_asymptotic {h : ℝ → ℝ} {c r : ℝ} (hc : 0 < c) (hr : -1 ≤ r)
    (hlim : Tendsto (fun x => h x / (c * x ^ r)) atTop (𝓝 1)) (R : ℝ) : ¬ IntegrableOn h (Ioi R) := by
  intro hint
  have h1 : ∀ᶠ x in atTop, (1 / 2 : ℝ) < h x / (c * x ^ r) := hlim.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨X, hX⟩ := (h1.and (eventually_ge_atTop (max 1 R))).exists_forall_of_atTop
  set T := max X (max 1 R) with hT_def
  have hT1 : 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTR : R ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hT : 0 < T := by linarith only [hT1]
  have hpow : IntegrableOn (fun x : ℝ => x ^ r) (Ioi T) := by
    refine Integrable.mono' ((hint.mono_set (Ioi_subset_Ioi hTR)).const_mul (2 / c)) ?_ ?_
    · exact (measurable_id.pow_const r).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : T < x := hx
      have hx0 : 0 < x := by linarith only [hx', hT]
      have h2 := (hX x ((le_max_left _ _).trans hx'.le)).1
      have hp : 0 < x ^ r := Real.rpow_pos_of_pos hx0 _
      rw [Real.norm_of_nonneg hp.le]
      rw [lt_div_iff₀ (by positivity)] at h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith only [h2]
  rw [integrableOn_Ioi_rpow_iff hT] at hpow
  linarith only [hpow, hr]

/-- **Remarks on the fuel at spatial infinity** (paper lines 584–590, 3618–3636, 11098–11106), for the constructed family and
all large `β`: `√(E_βf_β)` is not integrable at infinity, and neither is `x^mE_βf_β` for any `m ≥ 1`, because
`E_βf_β ~ AB x^{−2+μ/a}` with `A, B > 0` and `μ/a > 0`. -/
theorem reaction_not_integrable {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁,
      let V := fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) x
      (∀ R : ℝ, ¬ IntegrableOn (fun x => √(V x)) (Ioi R)) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ R : ℝ, ¬ IntegrableOn (fun x => x ^ m * V x) (Ioi R) := by
  obtain ⟨β₁, h1⟩ := family_hot_asymptotics hF hν1 hν2
  obtain ⟨βc, hcore⟩ := core_facts hF
  refine ⟨max β₁ βc, fun β hβ => ?_⟩
  intro V
  obtain ⟨A, B, hA, hB, h2, -⟩ := h1 β ((le_max_left _ _).trans hβ)
  obtain ⟨ha400, -, -, -, -, -, hμpos, -, -⟩ := hcore β ((le_max_right _ _).trans hβ) ν ⟨hν1, hν2.le⟩
  have ha : 0 < famA K K' ν β := by linarith only [ha400]
  set α := famMu K K' ν β / famA K K' ν β with hα_def
  have hα : 0 < α := div_pos hμpos ha
  have hAB : 0 < A * B := mul_pos hA hB
  refine ⟨fun R => ?_, fun m hm R => ?_⟩
  · refine not_integrableOn_of_asymptotic (c := √(A * B)) (r := (-2 + α) / 2) (Real.sqrt_pos.mpr hAB)
      (by linarith only [hα]) ?_ R
    have h3 := (Real.continuous_sqrt.tendsto 1).comp h2
    rw [Real.sqrt_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hp : 0 ≤ x ^ (-2 + α) := Real.rpow_nonneg hx.le _
    show √(V x / (A * B * x ^ (-2 + α))) = √(V x) / (√(A * B) * x ^ ((-2 + α) / 2))
    rw [Real.sqrt_div' _ (mul_nonneg hAB.le hp), Real.sqrt_mul hAB.le]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
    congr 1; ring
  · refine not_integrableOn_of_asymptotic (c := A * B) (r := (m : ℝ) + (-2 + α)) hAB ?_ ?_ R
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith only [this, hα]
    · refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hp : 0 < x ^ (-2 + α) := Real.rpow_pos_of_pos hx _
      have hm0 : 0 < x ^ m := pow_pos hx _
      show V x / (A * B * x ^ (-2 + α)) = x ^ m * V x / (A * B * x ^ ((m : ℝ) + (-2 + α)))
      rw [show x ^ ((m : ℝ) + (-2 + α)) = x ^ m * x ^ (-2 + α) by rw [Real.rpow_add hx, Real.rpow_natCast]]
      field_simp

/-! ### The localized centroid -/

/-- **Remark on the localized centroid** (paper lines 3122–3141): the exact local identity
`∫_{−Z}^Z (ζ − c₀)qf dζ = [(ζ − c₀)f']_{−Z}^Z − [f]_{−Z}^Z − ∫(ζ − c₀)ε_νf' dζ + ∫(ζ − c₀)δ_μf dζ` for a solution of the fuel
equation `f'' − ε_νf' + δ_μf = qf` in inner variables. -/
theorem localized_centroid_identity {Z c₀ : ℝ} {f f' f'' q ε δ : ℝ → ℝ} (hZ : 0 ≤ Z)
    (hf : ∀ ζ ∈ Icc (-Z) Z, HasDerivAt f (f' ζ) ζ) (hf' : ∀ ζ ∈ Icc (-Z) Z, HasDerivAt f' (f'' ζ) ζ)
    (hq : ContinuousOn q (Icc (-Z) Z)) (hε : ContinuousOn ε (Icc (-Z) Z)) (hδ : ContinuousOn δ (Icc (-Z) Z))
    (hode : ∀ ζ ∈ Icc (-Z) Z, f'' ζ - ε ζ * f' ζ + δ ζ * f ζ = q ζ * f ζ) :
    ∫ ζ in (-Z)..Z, (ζ - c₀) * (q ζ * f ζ) =
      ((Z - c₀) * f' Z - (-Z - c₀) * f' (-Z)) - (f Z - f (-Z)) -
        (∫ ζ in (-Z)..Z, (ζ - c₀) * (ε ζ * f' ζ)) + ∫ ζ in (-Z)..Z, (ζ - c₀) * (δ ζ * f ζ) := by
  have hle : -Z ≤ Z := by linarith only [hZ]
  have hu : uIcc (-Z) Z = Icc (-Z) Z := uIcc_of_le hle
  have cf : ContinuousOn f (Icc (-Z) Z) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have cf' : ContinuousOn f' (Icc (-Z) Z) := fun x hx => (hf' x hx).continuousAt.continuousWithinAt
  have cl : ContinuousOn (fun ζ : ℝ => ζ - c₀) (Icc (-Z) Z) := (continuous_id.sub continuous_const).continuousOn
  have i1 : IntervalIntegrable (fun ζ => (ζ - c₀) * (q ζ * f ζ)) volume (-Z) Z :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact cl.mul (hq.mul cf))
  have i2 : IntervalIntegrable (fun ζ => (ζ - c₀) * (ε ζ * f' ζ)) volume (-Z) Z :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact cl.mul (hε.mul cf'))
  have i3 : IntervalIntegrable (fun ζ => (ζ - c₀) * (δ ζ * f ζ)) volume (-Z) Z :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact cl.mul (hδ.mul cf))
  have hG : ∫ ζ in (-Z)..Z, ((ζ - c₀) * (q ζ * f ζ) + (ζ - c₀) * (ε ζ * f' ζ) - (ζ - c₀) * (δ ζ * f ζ)) =
      ((Z - c₀) * f' Z - f Z) - ((-Z - c₀) * f' (-Z) - f (-Z)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ζ => (ζ - c₀) * f' ζ - f ζ) (fun x hx => ?_)
      ((i1.add i2).sub i3)
    rw [hu] at hx
    have h1 := (((hasDerivAt_id x).sub_const c₀).mul (hf' x hx)).sub (hf x hx)
    refine h1.congr_deriv ?_
    have h2 := hode x hx
    have h3 : f'' x = q x * f x + ε x * f' x - δ x * f x := by linarith only [h2]
    simp only [id]; rw [h3]; ring
  rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2] at hG
  linarith only [hG]

/-! ### The dyadic scale pattern -/

/-- The sum `∑_j min{1, (X/2^j)^ε}` is at most `log₂ max(X, 1) + 1 + 1/(1 − 2^{−ε})`. -/
theorem sum_min_one_rpow {X ε : ℝ} (hε : 0 < ε) (hX : 0 ≤ X) :
    Summable (fun j : ℕ => min 1 ((X / 2 ^ j) ^ ε)) ∧
    ∑' j : ℕ, min 1 ((X / 2 ^ j) ^ ε) ≤ Real.logb 2 (max X 1) + 1 + (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
  set n : ℕ := ⌈Real.logb 2 (max X 1)⌉₊ with hn
  have hX1 : 1 ≤ max X 1 := le_max_right _ _
  have hX0 : 0 < max X 1 := by linarith only [hX1]
  have hlog0 : 0 ≤ Real.logb 2 (max X 1) := Real.logb_nonneg one_lt_two hX1
  have hXn : X ≤ 2 ^ n := by
    have h1 : Real.logb 2 (max X 1) ≤ n := Nat.le_ceil _
    have h2 := (Real.logb_le_iff_le_rpow one_lt_two hX0).mp h1
    rw [Real.rpow_natCast] at h2
    exact (le_max_left _ _).trans h2
  set r : ℝ := (2 : ℝ) ^ (-ε) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [hε])
  have hnn : ∀ j : ℕ, 0 ≤ min 1 ((X / 2 ^ j) ^ ε) := fun j => le_min zero_le_one (Real.rpow_nonneg (by positivity) _)
  have htail : ∀ i : ℕ, min 1 ((X / 2 ^ (i + n)) ^ ε) ≤ r ^ i := fun i => by
    refine (min_le_right _ _).trans ?_
    have h2 : X / 2 ^ (i + n) ≤ (2 ^ i)⁻¹ := by
      rw [div_le_iff₀ (by positivity), pow_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]; exact hXn
    calc (X / 2 ^ (i + n)) ^ ε ≤ ((2 ^ i)⁻¹ : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h2 hε.le
      _ = r ^ i := by
        rw [hr, ← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) i, ← Real.rpow_mul zero_le_two, Real.inv_rpow (by positivity),
          ← Real.rpow_natCast 2 i, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]
        congr 1; ring
  have hsum_tail : Summable (fun i : ℕ => min 1 ((X / 2 ^ (i + n)) ^ ε)) :=
    Summable.of_nonneg_of_le (fun i => hnn _) htail (summable_geometric_of_lt_one hr0 hr1)
  have hsum : Summable (fun j : ℕ => min 1 ((X / 2 ^ j) ^ ε)) := (summable_nat_add_iff n).mp hsum_tail
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add n]
  have h1 : ∑ j ∈ Finset.range n, min 1 ((X / 2 ^ j) ^ ε) ≤ n := by
    calc ∑ j ∈ Finset.range n, min 1 ((X / 2 ^ j) ^ ε) ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => min_le_left _ _
      _ = n := by simp
  have h2 : ∑' i : ℕ, min 1 ((X / 2 ^ (i + n)) ^ ε) ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact hsum_tail.tsum_le_tsum htail (summable_geometric_of_lt_one hr0 hr1)
  have h3 : (n : ℝ) ≤ Real.logb 2 (max X 1) + 1 := (Nat.ceil_lt_add_one hlog0).le
  linarith only [h1, h2, h3]

open Dyadic (rad rad_pos band dyadic_inversion) in
/-- **Remark `v3:band-pattern`** (paper lines 14399–14416). Let `1 ≤ a ≤ P`, `log P ≤ C₀a`, `C_* > 0`, `ε > 0`. If
`A_j ≤ 𝒩g` for `R_j ≤ C_*P²` and `A_j ≤ 𝒩g(C_*P²/R_j)^ε` for `R_j > C_*P²`, `R_j = 2^ja`, then
`∑_jA_j ≤ C a 𝒩g` with `C = C(C₀, C_*, ε)`: there are `O(a)` low bands and the high bands have a geometric sum. -/
theorem band_pattern {C₀ Cstar ε : ℝ} (hC₀ : 0 ≤ C₀) (hCstar : 0 < Cstar) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a P G : ℝ} {A : ℕ → ℝ}, 1 ≤ a → a ≤ P → Real.log P ≤ C₀ * a → 0 ≤ G → (∀ j, 0 ≤ A j) →
      (∀ j, rad a j ≤ Cstar * P ^ 2 → A j ≤ G) →
      (∀ j, Cstar * P ^ 2 < rad a j → A j ≤ G * (Cstar * P ^ 2 / rad a j) ^ ε) →
      Summable A ∧ ∑' j, A j ≤ C * a * G := by
  have hr1 : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [hε])
  have hinv : 0 < (1 - (2 : ℝ) ^ (-ε))⁻¹ := inv_pos.mpr (by linarith only [hr1])
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK0 : 0 ≤ Real.logb 2 (max Cstar 1) := Real.logb_nonneg one_lt_two (le_max_right _ _)
  refine ⟨Real.logb 2 (max Cstar 1) + 2 * C₀ / Real.log 2 + 1 + (1 - (2 : ℝ) ^ (-ε))⁻¹, by positivity, ?_⟩
  intro a P G A ha haP hlogP hG hA hlow hhigh
  have ha0 : 0 < a := by linarith only [ha]
  have hP1 : 1 ≤ P := ha.trans haP
  have hP0 : 0 < P := by linarith only [hP1]
  set X : ℝ := Cstar * P ^ 2 / a with hX_def
  have hX0 : 0 ≤ X := by positivity
  have hXr : ∀ j : ℕ, X / 2 ^ j = Cstar * P ^ 2 / rad a j := fun j => by
    rw [hX_def, div_div]; unfold rad; congr 1; ring
  have hAle : ∀ j, A j ≤ G * min 1 ((X / 2 ^ j) ^ ε) := fun j => by
    have hrj : 0 < rad a j := rad_pos ha0 j
    rw [hXr j]
    rcases le_or_gt (rad a j) (Cstar * P ^ 2) with h | h
    · have h1 : 1 ≤ Cstar * P ^ 2 / rad a j := by rw [le_div_iff₀ hrj, one_mul]; exact h
      rw [min_eq_left (Real.one_le_rpow h1 hε.le), mul_one]; exact hlow j h
    · have h1 : Cstar * P ^ 2 / rad a j ≤ 1 := by rw [div_le_one hrj]; exact h.le
      rw [min_eq_right (Real.rpow_le_one (by positivity) h1 hε.le)]; exact hhigh j h
  obtain ⟨hs1, hs2⟩ := sum_min_one_rpow hε hX0
  have hsA : Summable A := Summable.of_nonneg_of_le hA hAle (hs1.mul_left G)
  refine ⟨hsA, ?_⟩
  have h1 : ∑' j, A j ≤ G * (Real.logb 2 (max X 1) + 1 + (1 - (2 : ℝ) ^ (-ε))⁻¹) := by
    refine (hsA.tsum_le_tsum hAle (hs1.mul_left G)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hs2 hG
  have hXle : max X 1 ≤ max Cstar 1 * P ^ 2 := by
    have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
    refine max_le ?_ ?_
    · calc X ≤ Cstar * P ^ 2 := div_le_self (by positivity) ha
        _ ≤ max Cstar 1 * P ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) hP2
  have h2 : Real.logb 2 (max X 1) ≤ Real.logb 2 (max Cstar 1) + 2 * C₀ / Real.log 2 * a := by
    have h3 : Real.logb 2 (max X 1) ≤ Real.logb 2 (max Cstar 1 * P ^ 2) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) hXle
    refine h3.trans ?_
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
    have h4 : (2 : ℕ) * Real.logb 2 P ≤ 2 * C₀ / Real.log 2 * a := by
      unfold Real.logb
      rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hlog2]
      push_cast
      linarith only [hlogP]
    linarith only [h4]
  refine h1.trans ?_
  have h5 : Real.logb 2 (max X 1) + 1 + (1 - (2 : ℝ) ^ (-ε))⁻¹ ≤
      (Real.logb 2 (max Cstar 1) + 2 * C₀ / Real.log 2 + 1 + (1 - (2 : ℝ) ^ (-ε))⁻¹) * a := by
    have h6 : Real.logb 2 (max Cstar 1) ≤ Real.logb 2 (max Cstar 1) * a := le_mul_of_one_le_right hK0 ha
    have h7 : (1 - (2 : ℝ) ^ (-ε))⁻¹ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ * a := le_mul_of_one_le_right hinv.le ha
    nlinarith only [h2, h6, h7, ha]
  calc G * (Real.logb 2 (max X 1) + 1 + (1 - (2 : ℝ) ^ (-ε))⁻¹) ≤ G * _ := mul_le_mul_of_nonneg_left h5 hG
    _ = _ := by ring

/-- **Remark `v3:band-derivatives`** (paper lines 14418–14426): Cauchy's estimate. If `M` is holomorphic near the closed disk of
radius `R/N` about `z` and `‖M‖ ≤ BA` on this disk, then `‖M^{(k)}(z)‖ ≤ DAR^{−k}` for `k = 0, 1, 2` with
`D = 2B max{1, N²}`. -/
theorem band_derivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {M : ℂ → E} {U : Set ℂ}
    (hU : IsOpen U) (hM : DifferentiableOn ℂ M U) {z : ℂ} {R N B A : ℝ} (hR : 0 < R) (hN : 0 < N)
    (hsub : Metric.closedBall z (R / N) ⊆ U) (hb : ∀ w ∈ Metric.closedBall z (R / N), ‖M w‖ ≤ B * A) :
    ‖M z‖ ≤ 2 * B * max 1 (N ^ 2) * A ∧ ‖deriv M z‖ ≤ 2 * B * max 1 (N ^ 2) * A / R ∧
      ‖deriv (deriv M) z‖ ≤ 2 * B * max 1 (N ^ 2) * A / R ^ 2 := by
  have hr : 0 < R / N := div_pos hR hN
  have h0 : ‖M z‖ ≤ B * A := hb z (Metric.mem_closedBall_self hr.le)
  have hBA : 0 ≤ B * A := (norm_nonneg _).trans h0
  have hm1 : 1 ≤ max 1 (N ^ 2) := le_max_left _ _
  have hm2 : N ^ 2 ≤ max 1 (N ^ 2) := le_max_right _ _
  have hmN : N ≤ max 1 (N ^ 2) := by
    rcases le_total N 1 with h | h
    · exact h.trans hm1
    · exact (le_self_pow₀ h two_ne_zero).trans hm2
  have hd : DiffContOnCl ℂ M (Metric.ball z (R / N)) :=
    (hM.mono hsub).diffContOnCl_ball (Subset.refl _)
  have hs : ∀ w ∈ Metric.sphere z (R / N), ‖M w‖ ≤ B * A := fun w hw => hb w (Metric.sphere_subset_closedBall hw)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [h0, hBA, hm1]
  · have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd hs
    refine h1.trans ?_
    rw [div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hR.le
    calc B * A * N ≤ B * A * max 1 (N ^ 2) := mul_le_mul_of_nonneg_left hmN hBA
      _ ≤ 2 * (B * A * max 1 (N ^ 2)) := by
          linarith only [mul_nonneg hBA (zero_le_one.trans hm1)]
      _ = _ := by ring
  · have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hd hs
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    refine h2.trans ?_
    rw [div_pow, div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h3 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [h3]
    calc 2 * (B * A) * N ^ 2 = 2 * (B * A * N ^ 2) := by ring
      _ ≤ 2 * (B * A * max 1 (N ^ 2)) := by linarith only [mul_le_mul_of_nonneg_left hm2 hBA]
      _ = _ := by ring

open Dyadic (rad band dyadic_inversion) in
/-- **Remark `v3:band-pattern`, conclusion**: under the scale pattern the moments `(v3:kernel-moments)` hold with the gain
`𝒩(a)g`: `∫|t|^qe^{ca|t|}‖K(t)‖dt ≤ C_q D a·𝒩g/a^q`. (The choices `g = P^{−1}` and `g = 1` are the prepared and the burning
gains.) -/
theorem band_pattern_moments {C₀ Cstar ε b c : ℝ} (hC₀ : 0 ≤ C₀) (hCstar : 0 < Cstar) (hε : 0 < ε) (hc : 0 < c)
    (hcb : c < b) :
    ∃ C : ℕ → ℝ, (∀ q, 0 < C q) ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {a P D Bd G : ℝ} {A : ℕ → ℝ} {M : ℂ → E} {U : Set ℂ},
      1 ≤ a → a ≤ P → Real.log P ≤ C₀ * a → 0 ≤ D → 0 ≤ G → (∀ j, 0 ≤ A j) →
      (∀ j, rad a j ≤ Cstar * P ^ 2 → A j ≤ G) →
      (∀ j, Cstar * P ^ 2 < rad a j → A j ≤ G * (Cstar * P ^ 2 / rad a j) ^ ε) →
      IsOpen U → (∀ z : ℂ, |z.re| ≤ b * a → z ∈ U) → DifferentiableOn ℂ M U →
      (∀ z : ℂ, |z.re| ≤ b * a → ‖M z‖ ≤ Bd) →
      (∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω ∈ band a j,
        ‖M (σ + ω * Complex.I)‖ ≤ D * A j ∧ ‖deriv M (σ + ω * Complex.I)‖ ≤ D * A j / rad a j ∧
        ‖deriv (deriv M) (σ + ω * Complex.I)‖ ≤ D * A j / rad a j ^ 2) →
      ∃ K : ℝ → E, Integrable K ∧
        (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-(ω * t * Complex.I)) • K t = M (ω * Complex.I)) ∧
        ∀ q : ℕ, Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ ≤ C q * D * a * G / a ^ q := by
  obtain ⟨C₁, hC₁, hinv⟩ := dyadic_inversion.{u_1}
  obtain ⟨C₂, hC₂, hpat⟩ := band_pattern hC₀ hCstar hε
  have hbc : 0 < b - c := by linarith only [hcb]
  refine ⟨fun q => C₁ * C₂ * q.factorial / (b - c) ^ q, fun q => by positivity, ?_⟩
  intro E _ _ _ a P D Bd G A M U ha haP hlogP hD hG hA hlow hhigh hU hsub hM hBd hband
  have ha0 : 0 < a := by linarith only [ha]
  obtain ⟨hsA, hsum⟩ := hpat ha haP hlogP hG hA hlow hhigh
  obtain ⟨K, hK1, hK2, _, hK4⟩ := hinv ha0 hc hcb hD hA hsA hU hsub hM hBd hband
  refine ⟨K, hK1, hK2, fun q => ⟨(hK4 q).1, (hK4 q).2.trans ?_⟩⟩
  calc C₁ * (q.factorial / ((b - c) * a) ^ q) * D * ∑' j, A j
      ≤ C₁ * (q.factorial / ((b - c) * a) ^ q) * D * (C₂ * a * G) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C₁ * C₂ * q.factorial / (b - c) ^ q * D * a * G / a ^ q := by
        rw [mul_pow]; field_simp

/-! ### The filter transient -/

open Wave2 (impulseW impulseK') in
/-- **Remark on the filter transient** (paper lines 17740–17747): the unregularized impulse has `W_φ(0) = φ` and
`k_φ'(0) = ϖc_φ`. -/
theorem filter_transient {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {ϖ a : ℝ}
    (hϖ : a < ϖ) {φ χ F : Y} {c : ℂ} (hsplit : φ = χ + c • F) :
    impulseW ϖ a c χ F 0 = φ ∧ impulseK' ϖ a c 0 = ϖ * c := by
  have hne : ((ϖ - a : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (sub_pos.mpr hϖ).ne'
  constructor
  · unfold impulseW
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, Complex.ofReal_one, one_smul]
    rw [div_mul_cancel₀ _ hne, hsplit]
  · unfold impulseK'
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    rw [div_mul_cancel₀ _ hne]

/-! ### The phase direction -/

open Dyn in
/-- **Remark `ct23:tangent` (i)** (paper lines 29062–29072): at fixed `(β, K)` the derivatives of the physical reference state
`(L/q)f(X/λ)`, `Θ + q^{−1}[w₀(X/λ) − 𝒲 − 2h]`, `λ² = e^{𝒲−B+2h}`, with respect to the phase `h` are `(L/q)Df` and
`q^{−1}(Dw₀ − 2)`: the column `F_a = DS − 2J_T` is the derivative of the reference state with respect to the phase. -/
theorem reference_state_phase_derivative :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ (ρ : ℕ) (y : ChartState), β₁ ≤ y.β → ∀ X : ℝ,
      let yh : ℝ → ChartState := fun h => { y with h := h }
      HasDerivAt (fun h => (ν * (yh h).q)⁻¹ * Dyn.profF ν y.β (X / (yh h).lam ρ))
        ((ν * y.q)⁻¹ * refFaU ν y.β (X / y.lam ρ)) y.h ∧
      HasDerivAt (fun h => (yh h).Theta ρ + ((yh h).q)⁻¹ * (Dyn.profW ν y.β (X / (yh h).lam ρ) - calW y.β - 2 * h))
        (y.q⁻¹ * refFaV ν y.β (X / y.lam ρ)) y.h := by
  obtain ⟨β₁, hβ₁, hall⟩ := Dyn.V.prof_physODE_and_smooth
  refine ⟨β₁, hβ₁, fun ν hν ρ y hy X => ?_⟩
  intro yh
  have hode := (hall ν hν y.β hy).1 (X / y.lam ρ)
  have hlam : HasDerivAt (fun h => X / (yh h).lam ρ) (-(X / y.lam ρ)) y.h := by
    have h1 : (fun h => X / (yh h).lam ρ) =
        fun h => X * Real.exp (-((calW y.β - chartB ρ y.β y.K) / 2 + h)) := by
      funext h
      show X / Real.exp ((calW y.β - chartB ρ y.β y.K) / 2 + h) = _
      rw [Real.exp_neg, div_eq_mul_inv]
    have h2 : X / y.lam ρ = X * Real.exp (-((calW y.β - chartB ρ y.β y.K) / 2 + y.h)) := congrFun h1 y.h
    rw [h1, h2]
    have h3 := ((((hasDerivAt_id y.h).const_add ((calW y.β - chartB ρ y.β y.K) / 2)).neg).exp).const_mul X
    refine h3.congr_deriv ?_
    simp only [id, Pi.neg_apply]; ring
  have hF : HasDerivAt (Dyn.profF ν y.β) (profF' ν y.β (X / y.lam ρ)) (X / (yh y.h).lam ρ) := hode.1
  have hW : HasDerivAt (Dyn.profW ν y.β) (profW' ν y.β (X / y.lam ρ)) (X / (yh y.h).lam ρ) := hode.2.2.1
  constructor
  · refine ((hF.comp y.h hlam).const_mul (ν * y.q)⁻¹).congr_deriv ?_
    unfold refFaU; ring
  · have h1 := ((((hW.comp y.h hlam).sub_const (calW y.β)).sub ((hasDerivAt_id y.h).const_mul 2)).const_mul
      (y.q)⁻¹).const_add (y.Theta ρ)
    refine h1.congr_deriv ?_
    unfold refFaV; ring

/-! ### Spatially constant solutions on bounded intervals -/

/-- **Remark on fixed domains** (paper lines 30956–30958), first estimate. For constant data `Y₀, T₀ > 0` and the source
`Y^me^T` there are a time `τ₁ > 0` and functions `Y`, `T` of time with `Y' = −Y^me^T`, `T' = Y^me^T > 0`. As functions of
`(τ, X)` which do not depend on `X` they solve `Y_τ = d₁Y_{XX} − Y^me^T`, `T_τ = d₂T_{XX} + Y^me^T` with homogeneous
Neumann conditions, for all `d₁, d₂`, and `T(τ) > T₀` for `0 < τ < τ₁`: the bound `‖T(τ)‖_∞ ≤ ‖T₀‖_∞` fails. -/
theorem constant_solutions_exceed (m : ℕ) {Y₀ T₀ : ℝ} (hY₀ : 0 < Y₀) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∃ Y T : ℝ → ℝ, Y 0 = Y₀ ∧ T 0 = T₀ ∧
      (∀ τ ∈ Ico 0 τ₁, 0 < Y τ ∧ HasDerivAt Y (-(Y τ ^ m * Real.exp (T τ))) τ ∧
        HasDerivAt T (Y τ ^ m * Real.exp (T τ)) τ) ∧
      (∀ d₁ d₂ : ℝ, ∀ τ ∈ Ico 0 τ₁, ∀ X : ℝ,
        let F : ℝ → ℝ → ℝ := fun t _ => Y t
        let G : ℝ → ℝ → ℝ := fun t _ => T t
        deriv (fun t => F t X) τ = d₁ * deriv (deriv (F τ)) X - F τ X ^ m * Real.exp (G τ X) ∧
        deriv (fun t => G t X) τ = d₂ * deriv (deriv (G τ)) X + F τ X ^ m * Real.exp (G τ X) ∧
        deriv (F τ) X = 0 ∧ deriv (G τ) X = 0) ∧
      ∀ τ ∈ Ioo 0 τ₁, T₀ < T τ := by
  let v : ℝ × ℝ → ℝ × ℝ := fun p => (-(p.1 ^ m * Real.exp p.2), p.1 ^ m * Real.exp p.2)
  have hv : ContDiff ℝ 1 v := by
    have h1 : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 ^ m * Real.exp p.2 :=
      (contDiff_fst.pow m).mul contDiff_snd.exp
    exact h1.neg.prodMk h1
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    (hv.contDiffAt (x := (Y₀, T₀))).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h1 : ∀ t ∈ Ioo (0 - ε) (0 + ε), HasDerivAt (fun t => (α t).1) (-((α t).1 ^ m * Real.exp (α t).2)) t :=
    fun t ht => (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t ht)
  have h2 : ∀ t ∈ Ioo (0 - ε) (0 + ε), HasDerivAt (fun t => (α t).2) ((α t).1 ^ m * Real.exp (α t).2) t :=
    fun t ht => (hasFDerivAt_snd (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t ht)
  have h0 : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith only [hε], by linarith only [hε]⟩
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (α t).1 := by
    refine (h1 0 h0).continuousAt.eventually (lt_mem_nhds ?_)
    show 0 < (α 0).1
    rw [hα0]; exact hY₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hpos
  set τ₁ := min ε δ with hτ₁
  have hτ0 : 0 < τ₁ := lt_min hε hδ
  have hmem : ∀ τ ∈ Ico 0 τ₁, τ ∈ Ioo (0 - ε) (0 + ε) := fun τ hτ =>
    ⟨by linarith only [hτ.1, hε], by linarith only [hτ.2, min_le_left ε δ]⟩
  have hYpos : ∀ τ ∈ Ico 0 τ₁, 0 < (α τ).1 := fun τ hτ => hball (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]; exact lt_of_lt_of_le hτ.2 (min_le_right _ _))
  refine ⟨τ₁, hτ0, fun t => (α t).1, fun t => (α t).2, by show (α 0).1 = Y₀; rw [hα0], by show (α 0).2 = T₀; rw [hα0],
    fun τ hτ => ⟨hYpos τ hτ, h1 τ (hmem τ hτ), h2 τ (hmem τ hτ)⟩, fun d₁ d₂ τ hτ X => ?_, fun τ hτ => ?_⟩
  · intro F G
    have hF : deriv (F τ) = 0 := by funext x; exact deriv_const x _
    have hG : deriv (G τ) = 0 := by funext x; exact deriv_const x _
    have hF2 : deriv (deriv (F τ)) X = 0 := by rw [hF]; exact deriv_const X _
    have hG2 : deriv (deriv (G τ)) X = 0 := by rw [hG]; exact deriv_const X _
    refine ⟨?_, ?_, congrFun hF X, congrFun hG X⟩
    · rw [hF2, mul_zero, zero_sub]; exact (h1 τ (hmem τ hτ)).deriv
    · rw [hG2, mul_zero, zero_add]; exact (h2 τ (hmem τ hτ)).deriv
  · have hmono : StrictMonoOn (fun t => (α t).2) (Icc 0 τ) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 τ) (fun t ht => ?_) (fun t ht => ?_)
      · exact (h2 t (hmem t ⟨ht.1, lt_of_le_of_lt ht.2 hτ.2⟩)).continuousAt.continuousWithinAt
      · rw [interior_Icc] at ht
        have ht' : t ∈ Ico 0 τ₁ := ⟨ht.1.le, lt_trans ht.2 hτ.2⟩
        rw [(h2 t (hmem t ht')).deriv]
        exact mul_pos (pow_pos (hYpos t ht') m) (Real.exp_pos _)
    have h3 : (α 0).2 < (α τ).2 := hmono (left_mem_Icc.mpr hτ.1.le) (right_mem_Icc.mpr hτ.1.le) hτ.1
    rw [hα0] at h3
    exact h3

/-- **Remark on fixed domains**, second estimate: for the constant source pair `(1, 1)` and constant data the solution is
`(Y₀ + τ, T₀ + τ)`; it grows linearly, so there is no bound uniform in time. -/
theorem constant_source_linear_growth (Y₀ T₀ : ℝ) :
    let Y : ℝ → ℝ := fun τ => Y₀ + τ
    let T : ℝ → ℝ := fun τ => T₀ + τ
    (∀ τ, HasDerivAt Y 1 τ ∧ HasDerivAt T 1 τ) ∧ Y 0 = Y₀ ∧ T 0 = T₀ ∧ Tendsto T atTop atTop := by
  intro Y T
  exact ⟨fun τ => ⟨(hasDerivAt_id τ).const_add Y₀, (hasDerivAt_id τ).const_add T₀⟩, add_zero _, add_zero _,
    tendsto_atTop_add_const_left _ _ tendsto_id⟩

/-! ### A burning-input consequence of the weighted frame row -/

open AgmonScalar in
/-- **Remark on burning inputs** (paper lines 12435–12449): the weighted estimate `(interframev4:weighted)` with `s = 1` applies
to inputs that are only controlled in the weighted norm. If a scalar response `Y` satisfies
`‖1_{y ≥ x_h}Y/(1 + y)‖_X ≤ N/P`, then for `|x − 1| ≤ c₁/a` its hot frame integral `∫_{x_h}^∞ 𝓕_z(x, y)Y(y)dy` is at most
`C(c₁)N R^{1/4}/√P`, `R = |z|`, because `m(x)^{−1/2} ≤ C(c₁)√P`. -/
theorem burning_input_consequence {a ν μ c₁ : ℝ} (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) {z : ℂ} (h : (thermalData (zero_lt_one.trans_le ha1)).Good z) (hR : 4225 ≤ ‖z‖) (haR : a ^ 2 ≤ ‖z‖)
    (hc₁ : 0 ≤ c₁) {x P : ℝ} (hx0 : 0 ≤ x) (hx : |x - 1| ≤ c₁ / a) (hP : Real.exp (a / 2) ≤ P) {xh : ℝ} (hxh : 0 ≤ xh)
    {Y : ℝ → ℂ} (hYm : AEStronglyMeasurable Y (volume.restrict (Ioi xh))) {N : ℝ}
    (hYi : IntegrableOn (fun y => ouW a y * ‖Y y‖ ^ 2 / (1 + y) ^ 2) (Ioi xh))
    (hY : √(∫ y in Ioi xh, ouW a y * ‖Y y‖ ^ 2 / (1 + y) ^ 2) ≤ N / P) :
    IntegrableOn (fun y => frameKernel (zero_lt_one.trans_le ha1) ν μ z x y * Y y) (Ioi xh) ∧
    ‖∫ y in Ioi xh, frameKernel (zero_lt_one.trans_le ha1) ν μ z x y * Y y‖ ≤
      √(3 * 2 ^ 16 * 720 * (2 + c₁) ^ 6 * Real.exp (c₁ + c₁ ^ 2 / 2)) * N * √(√‖z‖) / √P := by
  have ha : 0 < a := zero_lt_one.trans_le ha1
  obtain ⟨h1, h2⟩ := GreenIdent.frame_hot ha hν1 hν2 hμ0 hμ1 h hR haR hx0 hxh hYm hYi
  refine ⟨h1, h2.trans ?_⟩
  have hP0 : 0 < P := (Real.exp_pos _).trans_le hP
  have hca : c₁ / a ≤ c₁ := div_le_self hc₁ ha1
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have hx3 : x ≤ 1 + c₁ / a := by linarith only [hx2]
  have hN0 : 0 ≤ N / P := (Real.sqrt_nonneg _).trans hY
  -- the Gaussian weight at `x`
  have hw : (ouW a x)⁻¹ ≤ Real.exp (c₁ + c₁ ^ 2 / 2) * P := by
    have e1 : (ouW a x)⁻¹ = Real.exp (a * x ^ 2 / 2) := by unfold ouW; rw [← Real.exp_neg, neg_neg]
    have e2 : a * x ^ 2 / 2 ≤ (c₁ + c₁ ^ 2 / 2) + a / 2 := by
      have h3 : x ^ 2 ≤ (1 + c₁ / a) ^ 2 := pow_le_pow_left₀ hx0 hx3 2
      have h4 : a * (1 + c₁ / a) ^ 2 = a + 2 * c₁ + c₁ ^ 2 / a := by field_simp; ring
      have h5 : c₁ ^ 2 / a ≤ c₁ ^ 2 := div_le_self (sq_nonneg _) ha1
      have h6 := mul_le_mul_of_nonneg_left h3 ha.le
      rw [h4] at h6
      linarith only [h5, h6]
    rw [e1]
    calc Real.exp (a * x ^ 2 / 2) ≤ Real.exp ((c₁ + c₁ ^ 2 / 2) + a / 2) := Real.exp_le_exp.mpr e2
      _ = Real.exp (c₁ + c₁ ^ 2 / 2) * Real.exp (a / 2) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
  have hx6 : (1 + x) ^ (2 + 4) ≤ (2 + c₁) ^ 6 :=
    pow_le_pow_left₀ (by linarith only [hx0]) (by linarith only [hx3, hca]) 6
  have hfac : ((2 + 4).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  have hin : 3 * 2 ^ 16 * ((2 + 4).factorial : ℝ) * (1 + x) ^ (2 + 4) * √‖z‖ / ouW a x ≤
      (3 * 2 ^ 16 * 720 * (2 + c₁) ^ 6 * Real.exp (c₁ + c₁ ^ 2 / 2)) * √‖z‖ * P := by
    rw [hfac, div_eq_mul_inv]
    calc 3 * 2 ^ 16 * 720 * (1 + x) ^ (2 + 4) * √‖z‖ * (ouW a x)⁻¹
        ≤ 3 * 2 ^ 16 * 720 * (2 + c₁) ^ 6 * √‖z‖ * (Real.exp (c₁ + c₁ ^ 2 / 2) * P) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx6 (by norm_num))
            (Real.sqrt_nonneg _)) hw (inv_nonneg.mpr (ouW_pos a x).le) (by positivity)
      _ = _ := by ring
  set K₁ : ℝ := 3 * 2 ^ 16 * 720 * (2 + c₁) ^ 6 * Real.exp (c₁ + c₁ ^ 2 / 2)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hsP : 0 < √P := Real.sqrt_pos.mpr hP0
  calc _ ≤ √(K₁ * √‖z‖ * P) * (N / P) :=
        mul_le_mul (Real.sqrt_le_sqrt hin) hY (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = √K₁ * √(√‖z‖) * √P * (N / P) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hK₁]
    _ = √K₁ * N * √(√‖z‖) * (√P / P) := by ring
    _ = _ := by rw [Real.sqrt_div_self', mul_one_div]

end ThermoBlowup.Remarks
