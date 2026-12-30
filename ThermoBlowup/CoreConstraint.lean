/-
# The cold core fixes the constraint constant (Lemma `fuelcommonv4:core`)

> **Lemma `fuelcommonv4:core`.** For the constructed profiles, set `h = f m_ν/m`. Uniformly for
> `ν ∈ [1/2, 1]`, as `β → ∞`, `C_h = 1/√(ν(2-ν)) + o(1) ≤ 2/√3 + o(1)`. In particular `C_h ≤ 2`
> for all sufficiently large `β`.

Here `m = e^{-ax²/2}`, `m_ν = e^{-ax²/(2ν)}`, `M_a = ∫_0^∞ m`, and
`C_h = M_a ∫_0^∞ |h|² m / |∫_0^∞ h m|²` is the constant of the constrained Gaussian Poincaré
inequality (`fuelcommonv4:poincare`, formalized in `GaussPoincare.lean` / `HilbertLemmas.lean`).

The proof in the paper isolates the two profile inputs it uses ("Here are the precise profile
inputs and why they suffice"): with `F_β = f/(βν)`,

* (`fuelcommonv4:coreconv`) `sup_{0 ≤ y ≤ R} |F_β(y/√a) - 1| → 0` for every fixed `R`, uniformly
  in `ν`;
* (`fuelcommonv4:globalenvelope`) `0 < F_β(x) ≤ C(1+x)^{1/4}` for `x ≥ 0`.

These are consequences of the regional construction (Kummer core, the cold, middle and hot
regions); here they are the hypotheses, and the lemma is proved from them exactly as in the
paper: after `y = √a x`, `C_h = M₀ I₂/I₁²` with `M₀ = ∫_0^∞ e^{-y²/2} = √(π/2)`,
`I₁ = ∫_0^∞ F_β(y/√a) e^{-y²/(2ν)}` and `I₂ = ∫_0^∞ F_β(y/√a)² e^{-(2/ν-1)y²/2}`, and Gaussian
dominated convergence gives `I₁ = M₀√ν + o(1)`, `I₂ = M₀/√(2/ν-1) + o(1)`.

The family is indexed by an arbitrary countably generated filter `l` (for instance `β → ∞` jointly
with an arbitrary `ν ∈ [1/2, 1]`, which is the uniformity in `ν`), and `a ≥ 1`.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- The constraint constant `C_h = M_a ∫_0^∞ h² m / (∫_0^∞ h m)²`, `m = e^{-ax²/2}`. -/
noncomputable def constraintConst (a : ℝ) (h : ℝ → ℝ) : ℝ :=
  (∫ x in Ioi 0, exp (-(a * x ^ 2) / 2)) * (∫ x in Ioi 0, h x ^ 2 * exp (-(a * x ^ 2) / 2)) /
    (∫ x in Ioi 0, h x * exp (-(a * x ^ 2) / 2)) ^ 2

/-- `M₀ = ∫_0^∞ e^{-y²/2} dy = √(π/2)`. -/
noncomputable def M0 : ℝ := √(π / 2)

lemma M0_pos : 0 < M0 := sqrt_pos.mpr (by positivity)

/-- `∫_0^∞ e^{-cy²/2} dy = M₀/√c`. -/
lemma integral_gauss_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioi 0, exp (-(c * y ^ 2) / 2) = M0 / √c := by
  have h := integral_gaussian_Ioi (c / 2)
  have e : (fun y : ℝ => exp (-(c * y ^ 2) / 2)) = fun y => exp (-(c / 2) * y ^ 2) := by
    funext y; congr 1; ring
  rw [e, h, M0]
  have h1 : √(π / (c / 2)) / 2 = √(π / (2 * c)) := by
    rw [show π / (c / 2) = 2 ^ 2 * (π / (2 * c)) by field_simp,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
    ring
  have h2 : √(π / 2) / √c = √(π / (2 * c)) := by
    rw [← sqrt_div (by positivity), div_div]
  rw [h1, h2]

/-- Scaling invariance `C_{ch} = C_h` (`c ≠ 0`). -/
lemma constraintConst_smul (a c : ℝ) (hc : c ≠ 0) (h : ℝ → ℝ) :
    constraintConst a (fun x => c * h x) = constraintConst a h := by
  unfold constraintConst
  have e1 : ∫ x in Ioi 0, (c * h x) ^ 2 * exp (-(a * x ^ 2) / 2) =
      c ^ 2 * ∫ x in Ioi 0, h x ^ 2 * exp (-(a * x ^ 2) / 2) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have e2 : ∫ x in Ioi 0, c * h x * exp (-(a * x ^ 2) / 2) =
      c * ∫ x in Ioi 0, h x * exp (-(a * x ^ 2) / 2) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e1, e2]
  by_cases h0 : ∫ x in Ioi 0, h x * exp (-(a * x ^ 2) / 2) = 0
  · simp [h0]
  · field_simp

/-- The substitution `x = y/√a` on `(0, ∞)`. -/
lemma integral_Ioi_rescale {a : ℝ} (ha : 0 < a) (G : ℝ → ℝ) :
    ∫ x in Ioi 0, G x = (√a)⁻¹ * ∫ y in Ioi 0, G (y / √a) := by
  have hs0 : 0 < √a := sqrt_pos.mpr ha
  have hs : 0 < (√a)⁻¹ := inv_pos.mpr hs0
  have h := integral_comp_mul_left_Ioi G 0 hs
  rw [mul_zero, inv_inv, smul_eq_mul] at h
  have e : (fun y => G (y / √a)) = fun y => G ((√a)⁻¹ * y) := by
    funext y; rw [div_eq_inv_mul]
  rw [e, h]
  field_simp

/-- **The exact rescaled form** of the constant: for `h = F m_ν/m`,
`C_h = M₀ I₂/I₁²` with `I₁ = ∫_0^∞ F(y/√a) e^{-y²/(2ν)}` and
`I₂ = ∫_0^∞ F(y/√a)² e^{-(2/ν-1)y²/2}`. -/
theorem constraintConst_eq {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) (F : ℝ → ℝ) :
    constraintConst a (fun x => F x * exp (-(a * x ^ 2) / (2 * ν)) / exp (-(a * x ^ 2) / 2)) =
      M0 * (∫ y in Ioi 0, F (y / √a) ^ 2 * exp (-((2 / ν - 1) * y ^ 2) / 2)) /
        (∫ y in Ioi 0, F (y / √a) * exp (-((1 / ν) * y ^ 2) / 2)) ^ 2 := by
  unfold constraintConst
  have hs0 : 0 < √a := sqrt_pos.mpr ha
  have hsq : √a ^ 2 = a := sq_sqrt ha.le
  have e1 : ∀ x : ℝ, F x * exp (-(a * x ^ 2) / (2 * ν)) / exp (-(a * x ^ 2) / 2) *
      exp (-(a * x ^ 2) / 2) = F x * exp (-((1 / ν) * (a * x ^ 2)) / 2) := by
    intro x
    rw [div_mul_cancel₀ _ (exp_pos _).ne']
    congr 2; field_simp
  have e2 : ∀ x : ℝ, (F x * exp (-(a * x ^ 2) / (2 * ν)) / exp (-(a * x ^ 2) / 2)) ^ 2 *
      exp (-(a * x ^ 2) / 2) = F x ^ 2 * exp (-((2 / ν - 1) * (a * x ^ 2)) / 2) := by
    intro x
    have hE : exp (-(a * x ^ 2) / (2 * ν)) ^ 2 / exp (-(a * x ^ 2) / 2) =
        exp (-((2 / ν - 1) * (a * x ^ 2)) / 2) := by
      rw [sq, ← exp_add, ← exp_sub]; congr 1; field_simp; ring
    calc (F x * exp (-(a * x ^ 2) / (2 * ν)) / exp (-(a * x ^ 2) / 2)) ^ 2 *
          exp (-(a * x ^ 2) / 2)
        = F x ^ 2 * (exp (-(a * x ^ 2) / (2 * ν)) ^ 2 / exp (-(a * x ^ 2) / 2)) := by
          field_simp
      _ = _ := by rw [hE]
  simp_rw [e1, e2]
  have hM : ∫ x in Ioi 0, exp (-(a * x ^ 2) / 2) = M0 / √a := integral_gauss_Ioi ha
  have hscale : ∀ c : ℝ, ∀ y : ℝ, c * (a * (y / √a) ^ 2) = c * y ^ 2 := by
    intro c y; rw [div_pow, hsq]; field_simp
  have hI1 : ∫ x in Ioi 0, F x * exp (-((1 / ν) * (a * x ^ 2)) / 2) =
      (√a)⁻¹ * ∫ y in Ioi 0, F (y / √a) * exp (-((1 / ν) * y ^ 2) / 2) := by
    rw [integral_Ioi_rescale ha]
    congr 2; funext y; rw [hscale]
  have hI2 : ∫ x in Ioi 0, F x ^ 2 * exp (-((2 / ν - 1) * (a * x ^ 2)) / 2) =
      (√a)⁻¹ * ∫ y in Ioi 0, F (y / √a) ^ 2 * exp (-((2 / ν - 1) * y ^ 2) / 2) := by
    rw [integral_Ioi_rescale ha]
    congr 2; funext y; rw [hscale]
  rw [hM, hI1, hI2]
  set J₁ := ∫ y in Ioi 0, F (y / √a) * exp (-((1 / ν) * y ^ 2) / 2)
  set J₂ := ∫ y in Ioi 0, F (y / √a) ^ 2 * exp (-((2 / ν - 1) * y ^ 2) / 2)
  by_cases h0 : J₁ = 0
  · simp [h0]
  · field_simp

/-! ### Gaussian dominated convergence -/

lemma integrable_gauss_bound (B : ℝ) :
    Integrable (fun y : ℝ => B * (1 + y) * exp (-(1 / 2) * y ^ 2)) := by
  have h1 := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  have h2 := integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  have := (h1.add h2).const_mul B
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply]; ring

/-- The weight bound `|G(y)| e^{-cy²/2} ≤ B(1+y)e^{-y²/2}` for `c ≥ 1`. -/
lemma weighted_le {G : ℝ → ℝ} {c B y : ℝ} (hc : 1 ≤ c) (hb : |G y| ≤ B * (1 + y)) :
    ‖G y * exp (-(c * y ^ 2) / 2)‖ ≤ B * (1 + y) * exp (-(1 / 2) * y ^ 2) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  have he : exp (-(c * y ^ 2) / 2) ≤ exp (-(1 / 2) * y ^ 2) := by
    apply exp_le_exp.mpr
    have : 0 ≤ y ^ 2 := sq_nonneg y
    nlinarith
  exact mul_le_mul hb he (exp_pos _).le (le_trans (abs_nonneg _) hb)

lemma integrableOn_weighted {G : ℝ → ℝ} {c B : ℝ} (hc : 1 ≤ c)
    (hG : ContinuousOn G (Ioi 0)) (hb : ∀ y, 0 < y → |G y| ≤ B * (1 + y)) :
    IntegrableOn (fun y => G y * exp (-(c * y ^ 2) / 2)) (Ioi 0) := by
  refine (integrable_gauss_bound B).integrableOn.mono'
    ((hG.mul (by fun_prop : Continuous fun y : ℝ => exp (-(c * y ^ 2) / 2)).continuousOn).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact weighted_le hc (hb y hy)

/-- **Gaussian dominated convergence**: if `G_i(y) → 0` for every `y > 0` and
`|G_i(y)| ≤ B(1+y)`, then `∫_0^∞ G_i(y) e^{-c_i y²/2} dy → 0` whenever `c_i ≥ 1`. -/
lemma tendsto_weighted_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (G : ι → ℝ → ℝ) (c : ι → ℝ) {B : ℝ} (hc : ∀ i, 1 ≤ c i)
    (hG : ∀ i, ContinuousOn (G i) (Ioi 0)) (hb : ∀ i, ∀ y, 0 < y → |G i y| ≤ B * (1 + y))
    (hlim : ∀ y, 0 < y → Tendsto (fun i => G i y) l (𝓝 0)) :
    Tendsto (fun i => ∫ y in Ioi 0, G i y * exp (-(c i * y ^ 2) / 2)) l (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (F := fun i y => G i y * exp (-(c i * y ^ 2) / 2)) (f := fun _ => (0 : ℝ))
    (fun y => B * (1 + y) * exp (-(1 / 2) * y ^ 2))
    (Eventually.of_forall fun i => ((hG i).mul
      (by fun_prop : Continuous fun y : ℝ => exp (-(c i * y ^ 2) / 2)).continuousOn).aestronglyMeasurable
        measurableSet_Ioi)
    (Eventually.of_forall fun i => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact weighted_le (hc i) (hb i y hy))
    (integrable_gauss_bound B).integrableOn
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have h0 := hlim y hy
      have hbdd : ∀ i, |exp (-(c i * y ^ 2) / 2)| ≤ 1 := fun i => by
        rw [abs_of_pos (exp_pos _), exp_le_one_iff]
        have : 0 ≤ c i * y ^ 2 := mul_nonneg (le_trans zero_le_one (hc i)) (sq_nonneg y)
        linarith
      rw [Metric.tendsto_nhds] at h0 ⊢
      intro ε hε
      filter_upwards [h0 ε hε] with i hi
      rw [Real.dist_eq, sub_zero] at hi ⊢
      rw [abs_mul]
      calc |G i y| * |exp (-(c i * y ^ 2) / 2)| ≤ |G i y| * 1 :=
            mul_le_mul_of_nonneg_left (hbdd i) (abs_nonneg _)
        _ < ε := by rw [mul_one]; exact hi)
  simpa using h

/-! ### The ratio -/

/-- An elementary perturbation bound for `M Y/X²`. -/
lemma ratio_close {M X Y U W : ℝ} (hM : 0 < M) (hX : M / 4 ≤ X) (hX2 : X ≤ 2 * M)
    (hU : M / 2 ≤ U) (hU2 : U ≤ M) (hW0 : 0 ≤ W) (hW : W ≤ M) :
    |M * Y / X ^ 2 - M * W / U ^ 2| ≤ 16 / M * |Y - W| + 192 / M * |X - U| := by
  have hX0 : 0 < X := by linarith
  have hU0 : 0 < U := by linarith
  have e : M * Y / X ^ 2 - M * W / U ^ 2 =
      M * (Y - W) / X ^ 2 + M * W * (U - X) * (U + X) / (X ^ 2 * U ^ 2) := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_mul, abs_of_pos hM, abs_of_pos (by positivity : 0 < X ^ 2)]
    have hX2' : (M / 4) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hX 2
    calc M * |Y - W| / X ^ 2 ≤ M * |Y - W| / (M / 4) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hX2'
      _ = 16 / M * |Y - W| := by field_simp; ring
  · rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hM, abs_of_nonneg hW0,
      abs_of_pos (by linarith : 0 < U + X), abs_of_pos (by positivity : 0 < X ^ 2 * U ^ 2),
      abs_sub_comm U X]
    have hden : (M / 4) ^ 2 * (M / 2) ^ 2 ≤ X ^ 2 * U ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hX 2) (pow_le_pow_left₀ (by positivity) hU 2)
        (by positivity) (by positivity)
    have hnum : M * W * |X - U| * (U + X) ≤ M * M * |X - U| * (3 * M) := by
      have h1 : M * W ≤ M * M := mul_le_mul_of_nonneg_left hW hM.le
      have h2 : U + X ≤ 3 * M := by linarith
      have h3 : 0 ≤ |X - U| := abs_nonneg _
      calc M * W * |X - U| * (U + X) ≤ M * M * |X - U| * (U + X) := by
            have := mul_le_mul_of_nonneg_right h1 h3
            exact mul_le_mul_of_nonneg_right this (by linarith)
        _ ≤ M * M * |X - U| * (3 * M) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    calc M * W * |X - U| * (U + X) / (X ^ 2 * U ^ 2)
        ≤ M * M * |X - U| * (3 * M) / (X ^ 2 * U ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ M * M * |X - U| * (3 * M) / ((M / 4) ^ 2 * (M / 2) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 192 / M * |X - U| := by field_simp; ring

/-- `1/√(ν(2-ν)) = M₀ (M₀/√(2/ν-1)) / (M₀√ν)²`. -/
lemma target_eq {ν : ℝ} (hν : 0 < ν) (hν2 : ν < 2) :
    1 / √(ν * (2 - ν)) = M0 * (M0 / √(2 / ν - 1)) / (M0 / √(1 / ν)) ^ 2 := by
  have hM := M0_pos
  have hq : 0 < 2 / ν - 1 := by rw [sub_pos, lt_div_iff₀ hν]; linarith
  have h1 : √(ν * (2 - ν)) = ν * √(2 / ν - 1) := by
    rw [show ν * (2 - ν) = ν ^ 2 * (2 / ν - 1) by field_simp, sqrt_mul (by positivity),
      sqrt_sq hν.le]
  have h2 : √(1 / ν) ^ 2 = 1 / ν := sq_sqrt (by positivity)
  have h3 : 0 < √(2 / ν - 1) := sqrt_pos.mpr hq
  have h4 : 0 < √(1 / ν) := sqrt_pos.mpr (by positivity)
  rw [h1, div_pow, h2]
  field_simp

/-- `1/√(ν(2-ν)) ≤ 2/√3` on `[1/2, 1]`. -/
lemma target_le {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : 1 / √(ν * (2 - ν)) ≤ 2 / √3 := by
  have h34 : 3 / 4 ≤ ν * (2 - ν) := by nlinarith [hν.1, hν.2]
  have hs : √3 / 2 ≤ √(ν * (2 - ν)) := by
    rw [show √3 / 2 = √(3 / 4) by
      rw [sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt h34
  have h3 : 0 < √3 := by positivity
  rw [div_le_div_iff₀ (by linarith) h3]
  linarith

/-- **A Gaussian moment converges**: if `Φ_i(y) → 1` for every `y > 0` and
`|Φ_i(y)| ≤ B(1+y)`, then `∫_0^∞ Φ_i(y) e^{-c_i y²/2} dy - M₀/√c_i → 0` for `c_i ≥ 1`. -/
lemma tendsto_gauss_moment {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (Φ : ι → ℝ → ℝ) (c : ι → ℝ) {B : ℝ} (hc : ∀ i, 1 ≤ c i)
    (hΦc : ∀ i, ContinuousOn (Φ i) (Ioi 0)) (hΦb : ∀ i y, 0 < y → |Φ i y| ≤ B * (1 + y))
    (hΦlim : ∀ y, 0 < y → Tendsto (fun i => Φ i y) l (𝓝 1)) :
    Tendsto (fun i => (∫ y in Ioi 0, Φ i y * exp (-(c i * y ^ 2) / 2)) - M0 / √(c i)) l
      (𝓝 0) := by
  have h := tendsto_weighted_integral (fun i y => Φ i y - 1) c hc (B := B + 1)
    (fun i => (hΦc i).sub continuousOn_const)
    (fun i y hy => by
      have := hΦb i y hy
      calc |Φ i y - 1| ≤ |Φ i y| + |1| := abs_sub _ _
        _ ≤ B * (1 + y) + 1 := by rw [abs_one]; linarith
        _ ≤ (B + 1) * (1 + y) := by nlinarith)
    (fun y hy => by
      have := (hΦlim y hy).sub (tendsto_const_nhds (x := (1 : ℝ)))
      rwa [sub_self] at this)
  refine h.congr (fun i => ?_)
  have hint1 : IntegrableOn (fun y => Φ i y * exp (-(c i * y ^ 2) / 2)) (Ioi 0) :=
    integrableOn_weighted (hc i) (hΦc i) (hΦb i)
  have hint2 : IntegrableOn (fun y => (1 : ℝ) * exp (-(c i * y ^ 2) / 2)) (Ioi 0) :=
    integrableOn_weighted (G := fun _ => 1) (B := 1) (hc i) continuousOn_const
      (fun y hy => by rw [abs_one]; linarith)
  have e : (fun y => (Φ i y - 1) * exp (-(c i * y ^ 2) / 2)) =
      fun y => Φ i y * exp (-(c i * y ^ 2) / 2) - (1 : ℝ) * exp (-(c i * y ^ 2) / 2) := by
    funext y; ring
  rw [e, integral_sub hint1 hint2]
  simp only [one_mul]
  rw [integral_gauss_Ioi (by linarith [hc i])]

/-- The ratio step: if `X - U → 0` and `Y - W → 0` with `U ∈ [M₀/2, M₀]`, `W ∈ [0, M₀]`, then
`M₀Y/X² - M₀W/U² → 0`. -/
lemma tendsto_ratio {ι : Type*} {l : Filter ι} (X Y U W : ι → ℝ)
    (hX : Tendsto (fun i => X i - U i) l (𝓝 0)) (hY : Tendsto (fun i => Y i - W i) l (𝓝 0))
    (hU : ∀ i, M0 / 2 ≤ U i ∧ U i ≤ M0) (hW : ∀ i, 0 ≤ W i ∧ W i ≤ M0) :
    Tendsto (fun i => M0 * Y i / X i ^ 2 - M0 * W i / U i ^ 2) l (𝓝 0) := by
  have hM := M0_pos
  have hXev : ∀ᶠ i in l, |X i - U i| ≤ M0 / 4 := by
    have := (Metric.tendsto_nhds.mp hX) (M0 / 4) (by positivity)
    filter_upwards [this] with i hi
    rw [Real.dist_eq, sub_zero] at hi
    exact hi.le
  have hbound : ∀ᶠ i in l, ‖M0 * Y i / X i ^ 2 - M0 * W i / U i ^ 2‖ ≤
      16 / M0 * |Y i - W i| + 192 / M0 * |X i - U i| := by
    filter_upwards [hXev] with i hi
    rw [Real.norm_eq_abs]
    obtain ⟨hU1, hU2⟩ := hU i
    obtain ⟨hW1, hW2⟩ := hW i
    have hX1 : M0 / 4 ≤ X i := by have := (abs_le.mp hi).1; linarith
    have hX2 : X i ≤ 2 * M0 := by have := (abs_le.mp hi).2; linarith
    exact ratio_close hM hX1 hX2 hU1 hU2 hW1 hW2
  have hlim0 : Tendsto (fun i => 16 / M0 * |Y i - W i| + 192 / M0 * |X i - U i|) l (𝓝 0) := by
    have h1 := (hY.abs).const_mul (16 / M0)
    have h2 := (hX.abs).const_mul (192 / M0)
    have h3 := h1.add h2
    rw [abs_zero, mul_zero, mul_zero, add_zero] at h3
    exact h3
  exact squeeze_zero_norm' hbound hlim0

/-- **Lemma `fuelcommonv4:core`, rescaled form.** Under `fuelcommonv4:coreconv` and
`fuelcommonv4:globalenvelope`, `M₀ I₂/I₁² - 1/√(ν(2-ν)) → 0`, uniformly in the sense of an
arbitrary countably generated index filter. -/
theorem core_constraint_rescaled {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a ν : ι → ℝ) (F : ι → ℝ → ℝ) {C : ℝ}
    (ha : ∀ i, 1 ≤ a i) (hν : ∀ i, ν i ∈ Icc (1 / 2 : ℝ) 1)
    (hcont : ∀ i, ContinuousOn (F i) (Ici 0))
    (hconv : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ Icc 0 R, |F i (y / √(a i)) - 1| ≤ ε)
    (henv : ∀ i, ∀ x, 0 ≤ x → 0 < F i x ∧ F i x ≤ C * (1 + x) ^ (1 / 4 : ℝ)) :
    Tendsto (fun i => M0 * (∫ y in Ioi 0, F i (y / √(a i)) ^ 2 *
        exp (-((2 / ν i - 1) * y ^ 2) / 2)) /
        (∫ y in Ioi 0, F i (y / √(a i)) * exp (-((1 / ν i) * y ^ 2) / 2)) ^ 2 -
        1 / √(ν i * (2 - ν i))) l (𝓝 0) := by
  -- replace the envelope constant by `C' = max C 0 ≥ 0`
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have henv' : ∀ i x, 0 ≤ x → 0 < F i x ∧ F i x ≤ max C 0 * (1 + x) ^ (1 / 4 : ℝ) :=
    fun i x hx => ⟨(henv i x hx).1, (henv i x hx).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (by linarith) _))⟩
  have hν0 : ∀ i, 0 < ν i := fun i => by linarith [(hν i).1]
  have hc1 : ∀ i, 1 ≤ 1 / ν i := fun i => by
    rw [le_div_iff₀ (hν0 i)]; linarith [(hν i).2]
  have hc2 : ∀ i, 1 ≤ 2 / ν i - 1 := fun i => by
    have : 2 ≤ 2 / ν i := by rw [le_div_iff₀ (hν0 i)]; linarith [(hν i).2]
    linarith
  have hsa : ∀ i, 1 ≤ √(a i) := fun i => by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (ha i)
  -- the rescaled profile and its square
  have hΦc : ∀ i, ContinuousOn (fun y => F i (y / √(a i))) (Ioi 0) := fun i =>
    (hcont i).comp (continuous_id.div_const _).continuousOn (fun y hy =>
      mem_Ici.mpr (div_nonneg (le_of_lt hy) (le_trans zero_le_one (hsa i))))
  have hpos : ∀ i y, 0 < y → 0 < F i (y / √(a i)) := fun i y hy =>
    (henv' i _ (div_nonneg hy.le (le_trans zero_le_one (hsa i)))).1
  have hrp : ∀ i y, 0 < y → ∀ r : ℝ, r ≤ 1 → 0 ≤ r → (1 + y / √(a i)) ^ r ≤ 1 + y := by
    intro i y hy r hr hr0
    have hyy : y / √(a i) ≤ y := div_le_self hy.le (hsa i)
    have hy0 : 0 ≤ y / √(a i) := div_nonneg hy.le (le_trans zero_le_one (hsa i))
    calc (1 + y / √(a i)) ^ r ≤ (1 + y / √(a i)) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by linarith) hr
      _ ≤ 1 + y := by rw [rpow_one]; linarith
  have hΦb : ∀ i y, 0 < y → |F i (y / √(a i))| ≤ max C 0 * (1 + y) := by
    intro i y hy
    have hy0 : 0 ≤ y / √(a i) := div_nonneg hy.le (le_trans zero_le_one (hsa i))
    rw [abs_of_pos (hpos i y hy)]
    exact (henv' i _ hy0).2.trans
      (mul_le_mul_of_nonneg_left (hrp i y hy _ (by norm_num) (by norm_num)) hC0)
  have hΦ2b : ∀ i y, 0 < y → |F i (y / √(a i)) ^ 2| ≤ max C 0 ^ 2 * (1 + y) := by
    intro i y hy
    have hy0 : 0 ≤ y / √(a i) := div_nonneg hy.le (le_trans zero_le_one (hsa i))
    rw [abs_of_nonneg (sq_nonneg _)]
    have h2 := (henv' i _ hy0).2
    have h3 : ((1 + y / √(a i)) ^ (1 / 4 : ℝ)) ^ 2 ≤ 1 + y := by
      rw [← rpow_natCast, ← rpow_mul (by linarith)]
      exact hrp i y hy _ (by norm_num) (by norm_num)
    calc F i (y / √(a i)) ^ 2 ≤ (max C 0 * (1 + y / √(a i)) ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (hpos i y hy).le h2 2
      _ = max C 0 ^ 2 * ((1 + y / √(a i)) ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ ≤ max C 0 ^ 2 * (1 + y) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have hΦlim : ∀ y, 0 < y → Tendsto (fun i => F i (y / √(a i))) l (𝓝 1) := by
    intro y hy
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hconv y (ε / 2) (by linarith)] with i hi
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hi y ⟨hy.le, le_rfl⟩) (by linarith)
  have hΦ2lim : ∀ y, 0 < y → Tendsto (fun i => F i (y / √(a i)) ^ 2) l (𝓝 1) := by
    intro y hy
    have := (hΦlim y hy).pow 2
    rwa [one_pow] at this
  have hI1 := tendsto_gauss_moment (fun i y => F i (y / √(a i))) (fun i => 1 / ν i) hc1
    hΦc hΦb hΦlim
  have hI2 := tendsto_gauss_moment (fun i y => F i (y / √(a i)) ^ 2) (fun i => 2 / ν i - 1)
    hc2 (fun i => (hΦc i).pow 2) hΦ2b hΦ2lim
  -- bounds on the limits
  have hUb : ∀ i, M0 / 2 ≤ M0 / √(1 / ν i) ∧ M0 / √(1 / ν i) ≤ M0 := by
    intro i
    have hM := M0_pos
    have hs1 : 1 ≤ √(1 / ν i) := by
      have := sqrt_le_sqrt (hc1 i); rwa [sqrt_one] at this
    have hs2 : √(1 / ν i) ≤ 2 := by
      rw [show (2 : ℝ) = √(2 ^ 2) by rw [sqrt_sq (by norm_num)]]
      apply sqrt_le_sqrt
      rw [div_le_iff₀ (hν0 i)]; nlinarith [(hν i).1]
    constructor
    · rw [le_div_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  have hWb : ∀ i, 0 ≤ M0 / √(2 / ν i - 1) ∧ M0 / √(2 / ν i - 1) ≤ M0 := by
    intro i
    have hM := M0_pos
    have hs1 : 1 ≤ √(2 / ν i - 1) := by
      have := sqrt_le_sqrt (hc2 i); rwa [sqrt_one] at this
    constructor
    · positivity
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  have hR := tendsto_ratio
    (fun i => ∫ y in Ioi 0, F i (y / √(a i)) * exp (-((1 / ν i) * y ^ 2) / 2))
    (fun i => ∫ y in Ioi 0, F i (y / √(a i)) ^ 2 * exp (-((2 / ν i - 1) * y ^ 2) / 2))
    (fun i => M0 / √(1 / ν i)) (fun i => M0 / √(2 / ν i - 1)) hI1 hI2 hUb hWb
  refine hR.congr (fun i => ?_)
  rw [target_eq (hν0 i) (by linarith [(hν i).2])]

/-- **Lemma `fuelcommonv4:core`.** For `h = f m_ν/m` with `f = βν F_β`, under the two profile
inputs `fuelcommonv4:coreconv` and `fuelcommonv4:globalenvelope`,
`C_h = 1/√(ν(2-ν)) + o(1)`, uniformly in `ν ∈ [1/2, 1]`; moreover `1/√(ν(2-ν)) ≤ 2/√3`, and
`C_h ≤ 2` eventually. -/
theorem core_constraint {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a β ν : ι → ℝ) (F : ι → ℝ → ℝ) {C : ℝ}
    (ha : ∀ i, 1 ≤ a i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, ν i ∈ Icc (1 / 2 : ℝ) 1)
    (hcont : ∀ i, ContinuousOn (F i) (Ici 0))
    (hconv : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ Icc 0 R, |F i (y / √(a i)) - 1| ≤ ε)
    (henv : ∀ i, ∀ x, 0 ≤ x → 0 < F i x ∧ F i x ≤ C * (1 + x) ^ (1 / 4 : ℝ)) :
    Tendsto (fun i => constraintConst (a i) (fun x => β i * ν i * F i x *
        exp (-(a i * x ^ 2) / (2 * ν i)) / exp (-(a i * x ^ 2) / 2)) -
        1 / √(ν i * (2 - ν i))) l (𝓝 0) ∧
      (∀ i, 1 / √(ν i * (2 - ν i)) ≤ 2 / √3) ∧
      ∀ᶠ i in l, constraintConst (a i) (fun x => β i * ν i * F i x *
        exp (-(a i * x ^ 2) / (2 * ν i)) / exp (-(a i * x ^ 2) / 2)) ≤ 2 := by
  have hν0 : ∀ i, 0 < ν i := fun i => by linarith [(hν i).1]
  have hid : ∀ i, constraintConst (a i) (fun x => β i * ν i * F i x *
      exp (-(a i * x ^ 2) / (2 * ν i)) / exp (-(a i * x ^ 2) / 2)) =
      M0 * (∫ y in Ioi 0, F i (y / √(a i)) ^ 2 * exp (-((2 / ν i - 1) * y ^ 2) / 2)) /
        (∫ y in Ioi 0, F i (y / √(a i)) * exp (-((1 / ν i) * y ^ 2) / 2)) ^ 2 := by
    intro i
    have hc : β i * ν i ≠ 0 := (mul_pos (hβ i) (hν0 i)).ne'
    have e : (fun x => β i * ν i * F i x * exp (-(a i * x ^ 2) / (2 * ν i)) /
        exp (-(a i * x ^ 2) / 2)) = fun x => β i * ν i *
          (F i x * exp (-(a i * x ^ 2) / (2 * ν i)) / exp (-(a i * x ^ 2) / 2)) := by
      funext x; ring
    rw [e, constraintConst_smul _ _ hc,
      constraintConst_eq (lt_of_lt_of_le zero_lt_one (ha i)) (hν0 i)]
  have hlim := core_constraint_rescaled a ν F ha hν hcont hconv henv
  have hlim' : Tendsto (fun i => constraintConst (a i) (fun x => β i * ν i * F i x *
      exp (-(a i * x ^ 2) / (2 * ν i)) / exp (-(a i * x ^ 2) / 2)) -
      1 / √(ν i * (2 - ν i))) l (𝓝 0) := by
    refine hlim.congr (fun i => ?_)
    rw [hid i]
  refine ⟨hlim', fun i => target_le (hν i), ?_⟩
  have hgap : 0 < 2 - 2 / √3 := by
    have h3 : 1 < √3 := by
      rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    have : 2 / √3 < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  filter_upwards [(Metric.tendsto_nhds.mp hlim') _ hgap] with i hi
  rw [Real.dist_eq, sub_zero] at hi
  have := target_le (hν i)
  have := (abs_lt.mp hi).2
  linarith

end ThermoBlowup
