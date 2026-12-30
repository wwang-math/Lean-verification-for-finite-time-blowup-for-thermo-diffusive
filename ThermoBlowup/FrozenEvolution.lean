import ThermoBlowup.ChartIdentities
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The frozen augmented evolution: `uc8:trick`, `fimiv7:representation`, `fimiv7:residues`,
`fimiv7:reduced`

* `frozenB`, `frozenB_eigen_iff`, `trick_resolvent`, `trick_column`, `trick_semigroup`
  (Lemma `uc8:trick`): the frozen operator `B(w, κ) = (𝒜(w + κF) - (Pℓw)F, Pℓw)` of
  `fimiv7:Bs`; `Φ = (φ - κF, κ)` is an eigenvector for `λ` iff `𝒜φ = λφ` and `Pℓ(φ - κF) = λκ`;
  `λ(w, κ) - B(w, κ) = ((λ - 𝒜)ρ - jF, j)` with `ρ = w + κF`, `j = λκ - Pℓw`; for an eigenvector of
  `B_{s₀}`, `(λ - 𝒜_s)ρ = -(𝒜_s - 𝒜_{s₀})φ - κ(𝒜_s - λ)(F_s - F_{s₀})` and
  `j = -(P_sℓ_s - P_{s₀}ℓ_{s₀})(φ - κF_{s₀})`; and the integral form
  `T(t)P⁻r = ∫₀^∞ e^{-λσ}T(t + σ)P⁻(λ - B)r dσ` from the resolvent identity on the stable range
  and the semigroup law.
* `voc_backward` (Proposition `fimiv7:representation`, the unstable coordinates): if
  `a' = λa + f` on `[s, S]` then `a(s) = e^{-λ(S-s)}a(S) - ∫_s^S e^{λ(s-t)}f(t) dt`.
* `vandermonde_two`, `vandermonde_bound`, `residues_det`, `residues_fast`, `residues_combine`
  (Lemma `fimiv7:residues`): the elimination behind the residue bounds. From
  `x₁A₁ + x₂A₂ = G₁`, `x₁²A₁ + x₂²A₂ = G₂`: `x₁(x₂ - x₁)A₁ = x₂G₁ - G₂`,
  `x₂(x₂ - x₁)A₂ = G₂ - x₁G₁`, hence `‖A₁‖ + ‖A₂‖ ≤ 2(‖G₁‖ + ‖G₂‖)/d`; for
  `x₁ ∈ [e^{-1.1}, ·]`, `x₂ ∈ [e^{-2.2}, e^{-1.8}]` one may take
  `d = e^{-2.2}(e^{-1.1} - e^{-1.8}) > 0`; the evaluation at `τ = 1/P²` gives
  `‖A_f‖ ≤ (‖F₃‖ + ‖A₁‖ + ‖A₂‖)/y₀`; and the two bounds close when the coupling is small.
* `reduced_max`, `reduced_residue` (Lemma `fimiv7:reduced`): if
  `H(z) = Res(z) - Π_j/(z - λ_j)` is holomorphic in the disc `|z - λ_j| < r` and continuous on
  its closure, and `‖Res‖ ≤ M` on the circle, then `‖H‖ ≤ M + ‖Π_j‖/r` on the closed disc
  (maximum modulus principle); and `Π_j = (2πi)⁻¹∮ Res` gives `‖Π_j‖ ≤ rM`.

The semigroup `e^{tB_s}P_s⁻`, its resolvent identity on the stable range, the holomorphy of the
observed resolvents and the Riesz formula for `Π_j` are hypotheses.

> **Lemma `uc8:trick`.** Let `r = (w, κ) ∈ D(B_s)`, `ρ = w + κF_s`, `λ_* > 0`. Then
> `e^{tB_s}P_s⁻r = ∫₀^∞ e^{-λ_*σ}e^{(t+σ)B_s}P_s⁻[((λ_* - 𝒜_s)ρ, 0) + (-F_sj, j)]dσ`,
> `j = λ_*κ - P_sℓ_sw`. If `r = Φ_j^{(s₀)}` is an unstable eigenvector of `B_{s₀}` with eigenvalue
> `λ_*`, then `(λ_* - 𝒜_s)ρ = -(𝒜_s - 𝒜_{s₀})φ_j - k_j(𝒜_s - λ_*)(F_s - F_{s₀})` and
> `j = -(P_sℓ_s - P_{s₀}ℓ_{s₀})(φ_j - k_jF_{s₀})`.

> **Proposition `fimiv7:representation`.** `(W̄, k̄)(s) = e^{B_s(s-s₀)}P_s⁻(W̄, k̄)(s₀)
> + Σ_j e^{-λ_{j,s}(S-s)}Ψ_j((W̄, k̄)(S))Φ_j + ∫_{s₀}^S 𝖪_s(s - t)𝔉_s(t)dt`.

> **Lemma `fimiv7:residues`.** `‖Φ_jΨ_j(·, 0)‖_{𝒢→𝒴} ≤ N(a)/P` for `j ∈ {1, 2}`,
> `‖Φ_fΨ_f(·, 0)‖_{𝒢→𝒴} ≤ N(a)P`, and the burning analogues.

> **Lemma `fimiv7:reduced`.** For `|z - λ_j| ≤ εa/2`,
> `‖Q_p(z - 𝓛)⁻¹(I - Π_j)g‖_{Y₀} + |ℓ(z - 𝓛)⁻¹(I - Π_j)g| ≤ N(a)P⁻¹‖g‖_𝒢`, and
> `‖Q_pΠ_jg‖_{Y₀} + |ℓΠ_jg| ≤ N(a)P⁻¹‖g‖_𝒢`.
-/

namespace ThermoBlowup

open MeasureTheory Set Metric

/-! ### `uc8:trick` -/

section Trick

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The frozen augmented operator of `fimiv7:Bs`, `B(w, κ) = (𝒜(w + κF) - (Pℓw)F, Pℓw)`. -/
def frozenB (A : V →ₗ[ℝ] V) (ℓ : V →ₗ[ℝ] ℝ) (F : V) (P : ℝ) (x : V × ℝ) : V × ℝ :=
  (A (x.1 + x.2 • F) - (P * ℓ x.1) • F, P * ℓ x.1)

/-- **`fimiv7:spectral` in the `(W, k)` coordinates.** `(φ - κF, κ)` is an eigenvector of `B` for
`λ` iff `𝒜φ = λφ` and `Pℓ(φ - κF) = λκ`. -/
theorem frozenB_eigen_iff (A : V →ₗ[ℝ] V) (ℓ : V →ₗ[ℝ] ℝ) (F φ : V) (P lam κ : ℝ) :
    frozenB A ℓ F P (φ - κ • F, κ) = lam • (φ - κ • F, κ) ↔
      A φ = lam • φ ∧ P * ℓ (φ - κ • F) = lam * κ := by
  have h1 : φ - κ • F + κ • F = φ := sub_add_cancel φ (κ • F)
  rw [Prod.ext_iff]
  show A (φ - κ • F + κ • F) - (P * ℓ (φ - κ • F)) • F = lam • (φ - κ • F) ∧
      P * ℓ (φ - κ • F) = lam * κ ↔ _
  rw [h1]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, h₂⟩
    rw [h₂] at h₁
    calc A φ = (A φ - (lam * κ) • F) + (lam * κ) • F := (sub_add_cancel _ _).symm
      _ = lam • φ := by rw [h₁]; module
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, h₂⟩
    rw [h₁, h₂]
    module

/-- **Lemma `uc8:trick`, the resolvent identity.** With `ρ = w + κF` and `j = λκ - Pℓw`,
`λ(w, κ) - B(w, κ) = (λρ - 𝒜ρ - jF, j)`. -/
theorem trick_resolvent (A : V →ₗ[ℝ] V) (ℓ : V →ₗ[ℝ] ℝ) (F : V) (P lam : ℝ) (w : V) (κ : ℝ) :
    lam • (w, κ) - frozenB A ℓ F P (w, κ) =
      (lam • (w + κ • F) - A (w + κ • F) - (lam * κ - P * ℓ w) • F, lam * κ - P * ℓ w) := by
  refine Prod.ext ?_ ?_
  · show lam • w - (A (w + κ • F) - (P * ℓ w) • F) =
      lam • (w + κ • F) - A (w + κ • F) - (lam * κ - P * ℓ w) • F
    module
  · show lam * κ - P * ℓ w = lam * κ - P * ℓ w
    rfl

/-- **Lemma `uc8:trick`, equation `uc8:trickcolumn`.** If `𝒜₀φ = λφ` and `P₀ℓ₀(φ - κF₀) = λκ`
(so that `(φ - κF₀, κ)` is an eigenvector of `B_{s₀}`), then for `ρ = (φ - κF₀) + κF`,
`λρ - 𝒜ρ = -(𝒜φ - 𝒜₀φ) - κ(𝒜F - 𝒜F₀ - λ(F - F₀))` and
`λκ - Pℓ(φ - κF₀) = -(Pℓ(φ - κF₀) - P₀ℓ₀(φ - κF₀))`. -/
theorem trick_column (A A₀ : V →ₗ[ℝ] V) (ℓ ℓ₀ : V →ₗ[ℝ] ℝ) {F F₀ φ : V} {P P₀ lam κ : ℝ}
    (heig : A₀ φ = lam • φ) (hk : P₀ * ℓ₀ (φ - κ • F₀) = lam * κ) :
    lam • ((φ - κ • F₀) + κ • F) - A ((φ - κ • F₀) + κ • F) =
        -(A φ - A₀ φ) - κ • (A F - A F₀ - lam • (F - F₀)) ∧
      lam * κ - P * ℓ (φ - κ • F₀) = -(P * ℓ (φ - κ • F₀) - P₀ * ℓ₀ (φ - κ • F₀)) := by
  refine ⟨?_, by rw [hk]; ring⟩
  rw [heig]
  simp only [map_add, map_sub, map_smul]
  module

end Trick

/-- **Lemma `uc8:trick`, the integral form.** Let `T` satisfy `T(t + σ) = T(t)T(σ)` for `σ > 0`,
and suppose the resolvent identity on the stable range holds for `r`:
`P⁻r = ∫₀^∞ e^{-λσ}T(σ)P⁻y dσ` with `y = (λ - B)r`, the integrand being integrable. Then
`T(t)P⁻r = ∫₀^∞ e^{-λσ}T(t + σ)P⁻y dσ`. -/
theorem trick_semigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : ℝ → X →L[ℝ] X} {Pm : X →L[ℝ] X} {r y : X} {lam t : ℝ}
    (hsemi : ∀ σ, 0 < σ → T (t + σ) = (T t).comp (T σ))
    (hint : IntegrableOn (fun σ => Real.exp (-(lam * σ)) • T σ (Pm y)) (Ioi 0))
    (hres : Pm r = ∫ σ in Ioi 0, Real.exp (-(lam * σ)) • T σ (Pm y)) :
    T t (Pm r) = ∫ σ in Ioi 0, Real.exp (-(lam * σ)) • T (t + σ) (Pm y) := by
  rw [hres, ← (T t).integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
  simp only [map_smul, hsemi σ (mem_Ioi.mp hσ), ContinuousLinearMap.comp_apply]

/-! ### `fimiv7:representation` -/

/-- **Proposition `fimiv7:representation`, the unstable coordinates.** If `a' = λa + f` on
`[s, S]` with `f` continuous, then `a(s) = e^{-λ(S-s)}a(S) - ∫_s^S e^{λ(s-t)}f(t) dt`: each
unstable coordinate is integrated backward from the endpoint `S`. -/
theorem voc_backward {a f : ℝ → ℝ} {lam s S : ℝ} (hsS : s ≤ S)
    (ha : ∀ t ∈ Icc s S, HasDerivAt a (lam * a t + f t) t) (hf : ContinuousOn f (Icc s S)) :
    a s = Real.exp (-(lam * (S - s))) * a S - ∫ t in s..S, Real.exp (lam * (s - t)) * f t := by
  have hg : ∀ t ∈ uIcc s S, HasDerivAt (fun t => Real.exp (lam * (s - t)) * a t)
      (Real.exp (lam * (s - t)) * f t) t := by
    intro t ht
    rw [uIcc_of_le hsS] at ht
    have h1 : HasDerivAt (fun x => Real.exp (lam * (s - x)))
        (Real.exp (lam * (s - t)) * (lam * -1)) t :=
      (((hasDerivAt_id' t).const_sub s).const_mul lam).exp
    have h2 := h1.mul (ha t ht)
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun t => Real.exp (lam * (s - t)) * f t) volume s S := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hsS]
    exact ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul hf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg hint]
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul]
  have he : Real.exp (lam * (s - S)) = Real.exp (-(lam * (S - s))) := by
    congr 1
    ring
  rw [he]
  ring

/-! ### `fimiv7:residues` -/

/-- **Lemma `fimiv7:residues`, the Vandermonde step.** From `x₁A₁ + x₂A₂ = G₁` and
`x₁²A₁ + x₂²A₂ = G₂`: `x₁(x₂ - x₁)A₁ = x₂G₁ - G₂` and `x₂(x₂ - x₁)A₂ = G₂ - x₁G₁`. -/
theorem vandermonde_two {E : Type*} [AddCommGroup E] [Module ℝ E] {A₁ A₂ G₁ G₂ : E}
    {x₁ x₂ : ℝ} (h1 : x₁ • A₁ + x₂ • A₂ = G₁) (h2 : (x₁ ^ 2) • A₁ + (x₂ ^ 2) • A₂ = G₂) :
    (x₁ * (x₂ - x₁)) • A₁ = x₂ • G₁ - G₂ ∧ (x₂ * (x₂ - x₁)) • A₂ = G₂ - x₁ • G₁ := by
  subst h1 h2
  constructor <;> module

/-- **Lemma `fimiv7:residues`, the frame residues.** If the two Vandermonde minors are at least
`d > 0` in modulus and `|x₁|, |x₂| ≤ 1`, then `‖A₁‖ + ‖A₂‖ ≤ 2(‖G₁‖ + ‖G₂‖)/d`. -/
theorem vandermonde_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A₁ A₂ G₁ G₂ : E} {x₁ x₂ d : ℝ} (hd : 0 < d) (hx₁ : d ≤ |x₁ * (x₂ - x₁)|)
    (hx₂ : d ≤ |x₂ * (x₂ - x₁)|) (hx₁1 : |x₁| ≤ 1) (hx₂1 : |x₂| ≤ 1)
    (h1 : x₁ • A₁ + x₂ • A₂ = G₁) (h2 : (x₁ ^ 2) • A₁ + (x₂ ^ 2) • A₂ = G₂) :
    ‖A₁‖ + ‖A₂‖ ≤ 2 * (‖G₁‖ + ‖G₂‖) / d := by
  obtain ⟨e1, e2⟩ := vandermonde_two h1 h2
  have n1 : |x₁ * (x₂ - x₁)| * ‖A₁‖ ≤ ‖G₁‖ + ‖G₂‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, e1]
    calc ‖x₂ • G₁ - G₂‖ ≤ ‖x₂ • G₁‖ + ‖G₂‖ := norm_sub_le _ _
      _ = |x₂| * ‖G₁‖ + ‖G₂‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖G₁‖ + ‖G₂‖ := by nlinarith [norm_nonneg G₁]
  have n2 : |x₂ * (x₂ - x₁)| * ‖A₂‖ ≤ ‖G₁‖ + ‖G₂‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, e2]
    calc ‖G₂ - x₁ • G₁‖ ≤ ‖G₂‖ + ‖x₁ • G₁‖ := norm_sub_le _ _
      _ = ‖G₂‖ + |x₁| * ‖G₁‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖G₁‖ + ‖G₂‖ := by nlinarith [norm_nonneg G₁]
  have m1 : d * ‖A₁‖ ≤ ‖G₁‖ + ‖G₂‖ :=
    le_trans (mul_le_mul_of_nonneg_right hx₁ (norm_nonneg _)) n1
  have m2 : d * ‖A₂‖ ≤ ‖G₁‖ + ‖G₂‖ :=
    le_trans (mul_le_mul_of_nonneg_right hx₂ (norm_nonneg _)) n2
  rw [le_div_iff₀ hd]
  linarith

/-- **Lemma `fimiv7:residues`, the determinant.** For `x₁ ≥ e^{-1.1}` and
`x₂ ∈ [e^{-2.2}, e^{-1.8}]` both Vandermonde minors are at least
`e^{-2.2}(e^{-1.1} - e^{-1.8}) > 0`. -/
theorem residues_det {x₁ x₂ : ℝ} (h₁ : Real.exp (-1.1) ≤ x₁) (h₂ : Real.exp (-2.2) ≤ x₂)
    (h₂' : x₂ ≤ Real.exp (-1.8)) :
    0 < Real.exp (-2.2) * (Real.exp (-1.1) - Real.exp (-1.8)) ∧
      Real.exp (-2.2) * (Real.exp (-1.1) - Real.exp (-1.8)) ≤ |x₁ * (x₂ - x₁)| ∧
      Real.exp (-2.2) * (Real.exp (-1.1) - Real.exp (-1.8)) ≤ |x₂ * (x₂ - x₁)| := by
  have e1 : Real.exp (-1.8) < Real.exp (-1.1) := Real.exp_lt_exp.mpr (by norm_num)
  have e2 : Real.exp (-2.2) < Real.exp (-1.1) := Real.exp_lt_exp.mpr (by norm_num)
  have p := Real.exp_pos (-2.2)
  have d0 : 0 < Real.exp (-1.1) - Real.exp (-1.8) := by linarith
  have hx₁ : 0 < x₁ := lt_of_lt_of_le (Real.exp_pos _) h₁
  have hx₂ : 0 < x₂ := lt_of_lt_of_le p h₂
  have hdiff : Real.exp (-1.1) - Real.exp (-1.8) ≤ x₁ - x₂ := by linarith
  refine ⟨mul_pos p d0, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hx₁, abs_of_neg (by linarith : x₂ - x₁ < 0), neg_sub]
    exact mul_le_mul (by linarith) hdiff d0.le hx₁.le
  · rw [abs_mul, abs_of_pos hx₂, abs_of_neg (by linarith : x₂ - x₁ < 0), neg_sub]
    exact mul_le_mul h₂ hdiff d0.le hx₂.le

/-- **Lemma `fimiv7:residues`, the fast residue.** If `y₁A₁ + y₂A₂ + y_fA_f = F₃` with
`y_f ≥ y₀ > 0` and `|y₁|, |y₂| ≤ 1`, then `‖A_f‖ ≤ (‖F₃‖ + ‖A₁‖ + ‖A₂‖)/y₀`. -/
theorem residues_fast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A₁ A₂ Af F₃ : E} {y₁ y₂ yf y₀ : ℝ} (hy₀ : 0 < y₀) (hyf : y₀ ≤ yf) (hy₁ : |y₁| ≤ 1)
    (hy₂ : |y₂| ≤ 1) (h : y₁ • A₁ + y₂ • A₂ + yf • Af = F₃) :
    ‖Af‖ ≤ (‖F₃‖ + ‖A₁‖ + ‖A₂‖) / y₀ := by
  have e : yf • Af = F₃ - y₁ • A₁ - y₂ • A₂ := by rw [← h]; abel
  have hyf0 : 0 ≤ yf := by linarith
  have n : yf * ‖Af‖ ≤ ‖F₃‖ + ‖A₁‖ + ‖A₂‖ := by
    calc yf * ‖Af‖ = ‖yf • Af‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hyf0]
      _ = ‖F₃ - y₁ • A₁ - y₂ • A₂‖ := by rw [e]
      _ ≤ ‖F₃ - y₁ • A₁‖ + ‖y₂ • A₂‖ := norm_sub_le _ _
      _ ≤ ‖F₃‖ + ‖y₁ • A₁‖ + ‖y₂ • A₂‖ := by
        have := norm_sub_le F₃ (y₁ • A₁)
        linarith
      _ = ‖F₃‖ + |y₁| * ‖A₁‖ + |y₂| * ‖A₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖F₃‖ + ‖A₁‖ + ‖A₂‖ := by nlinarith [norm_nonneg A₁, norm_nonneg A₂]
  rw [le_div_iff₀ hy₀]
  have := mul_le_mul_of_nonneg_right hyf (norm_nonneg Af)
  linarith

/-- **Lemma `fimiv7:residues`, closing the two bounds.** If `S ≤ K₁ + cA_f`,
`A_f ≤ K₃ + c₃S`, `S ≥ 0` and `cc₃ ≤ 1/2`, then `S ≤ 2(K₁ + cK₃)` and
`A_f ≤ K₃ + 2c₃(K₁ + cK₃)`. With `c = Cx_f`, `x_f ≤ e^{-cP²/a}`, this gives
`‖A₁‖ + ‖A₂‖ ≤ N(a)/P` and `‖A_f‖ ≤ N(a)P`. -/
theorem residues_combine {S Af K₁ K₃ c c₃ : ℝ} (hS0 : 0 ≤ S) (hc : 0 ≤ c) (hc₃ : 0 ≤ c₃)
    (hsmall : c * c₃ ≤ 1 / 2) (h1 : S ≤ K₁ + c * Af) (h3 : Af ≤ K₃ + c₃ * S) :
    S ≤ 2 * (K₁ + c * K₃) ∧ Af ≤ K₃ + 2 * c₃ * (K₁ + c * K₃) := by
  have hS : S ≤ 2 * (K₁ + c * K₃) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hc, mul_nonneg (sub_nonneg.mpr hsmall) hS0]
  refine ⟨hS, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hS hc₃]

/-! ### `fimiv7:reduced` -/

/-- **Lemma `fimiv7:reduced`, the reduced resolvent.** If `H(z) = Res(z) - (z - λ)⁻¹Π` on the
circle `|z - λ| = r`, `H` is complex differentiable in the open disc and continuous on its
closure, and `‖Res‖ ≤ M` on the circle, then `‖H(z)‖ ≤ M + ‖Π‖/r` on the closed disc. Applied to
the observed resolvent `z ↦ (Q_p, ℓ)(z - 𝓛)⁻¹g` this is `fimiv7:reducedbound`. -/
theorem reduced_max {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {H Res : ℂ → F} {Pj : F} {lam : ℂ} {r M : ℝ} (hr : 0 < r)
    (hH : DiffContOnCl ℂ H (ball lam r))
    (hdecomp : ∀ ζ ∈ sphere lam r, H ζ = Res ζ - (ζ - lam)⁻¹ • Pj)
    (hM : ∀ ζ ∈ sphere lam r, ‖Res ζ‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall lam r) :
    ‖H z‖ ≤ M + ‖Pj‖ / r := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hH (fun ζ hζ => ?_) ?_
  · rw [frontier_ball lam hr.ne'] at hζ
    have hnorm : ‖ζ - lam‖ = r := mem_sphere_iff_norm.mp hζ
    rw [hdecomp ζ hζ]
    calc ‖Res ζ - (ζ - lam)⁻¹ • Pj‖ ≤ ‖Res ζ‖ + ‖(ζ - lam)⁻¹ • Pj‖ := norm_sub_le _ _
      _ = ‖Res ζ‖ + ‖Pj‖ / r := by rw [norm_smul, norm_inv, hnorm, inv_mul_eq_div]
      _ ≤ M + ‖Pj‖ / r := by linarith [hM ζ hζ]
  · rwa [closure_ball lam hr.ne']

/-- **Lemma `fimiv7:reduced`, the projection.** If `Π = (2πi)⁻¹∮_{|ζ-λ|=r} Res(ζ) dζ` and
`‖Res‖ ≤ M` on the circle, then `‖Π‖ ≤ rM`. -/
theorem reduced_residue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Res : ℂ → F} {Pj : F} {lam : ℂ} {r M : ℝ} (hr : 0 ≤ r)
    (hP : Pj = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(lam, r), Res ζ)
    (hM : ∀ ζ ∈ sphere lam r, ‖Res ζ‖ ≤ M) : ‖Pj‖ ≤ r * M := by
  have h := circleIntegral.norm_integral_le_of_norm_le_const hr hM
  have hnorm : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [abs_of_pos Real.pi_pos]
  rw [hP, norm_smul, hnorm]
  have hpi : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(lam, r), Res ζ‖ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * M) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpi.le)
    _ = r * M := by field_simp

end ThermoBlowup
