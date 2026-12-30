/-
Copyright (c) 2026. All rights reserved.

# The residue rows of the bracket (proof of Proposition `centralprojv4:resolvent`)

For the pole split `Φ_z = P_f/z + R_f` of the fuel resolvent with `P_fg = (⟨h, g⟩/⟨h, F⟩)F`:

* **The double pole** (equation `centralprojv4:doublepole`): if `TF = 0` and `V = μ - E`, then
  `‖DP_fg‖ ≤ (‖P_f‖/‖F‖)(|∫_0^∞ mEF|/C₀)‖g‖` (`frameD_commonProj_le`).
* **The residue row**: writing `F = k·1 + (F - k·1)` with `B_z^{reg}1 = 1`, the form-domain row of
  `B_z^{reg}(F - k·1)` and `‖√r·1‖ ≤ √(∫rm)` give
  `‖√rB_z^{reg}P_fg‖ ≤ (‖P_f‖/‖F‖)(|k|√(∫rm) + (4N²(D + (a/2)N²))^{1/4}√(∫r))‖g‖` with
  `N = 4‖F - k·1‖`, `D = 16∫_0^∞ mF'²` (`sr_frameBreg_commonProj_le`).
-/
import ThermoBlowup.CPAssemble
import ThermoBlowup.CPNull
import ThermoBlowup.FuelResidue

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section FamilyRows

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma repr_add_smul_h0 (ha : 0 < a) (u : 𝓗) (c : ℂ) {n : ℕ} (hn : n ≠ 0) :
    ((hermiteBasis ha).repr (u + c • (hermiteBasis ha 0 : 𝓗)) : ℕ → ℂ) n =
      ((hermiteBasis ha).repr u : ℕ → ℂ) n := by
  rw [map_add, map_smul, HilbertBasis.repr_self]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, lp.single_apply,
    Pi.single_eq_of_ne hn, smul_zero, add_zero]

lemma formTerm_add_smul_h0 (ha : 0 < a) (u : 𝓗) (c : ℂ) :
    (fun n : ℕ => 2 * a * n *
      ‖((hermiteBasis ha).repr (u + c • (hermiteBasis ha 0 : 𝓗)) : ℕ → ℂ) n‖ ^ 2) =
    fun n : ℕ => 2 * a * n * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2 := by
  funext n
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [repr_add_smul_h0 ha u c h.ne']

/-- Adding a multiple of `h₀` does not change the derivative seminorm. -/
lemma formNormSq_add_smul_h0 (ha : 0 < a) (u : 𝓗) (c : ℂ) :
    formNormSq ha (u + c • (hermiteBasis ha 0 : 𝓗)) = formNormSq ha u := by
  unfold formNormSq
  rw [formTerm_add_smul_h0 ha u c]

lemma mem_formDomain_add_smul_h0 (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) (c : ℂ) :
    u + c • (hermiteBasis ha 0 : 𝓗) ∈ formDomain ha := by
  show Summable _
  rw [formTerm_add_smul_h0 ha u c]
  exact hu

/-- `⟨h₀, w⟩ = (∫_0^∞ mg)/C₀` for a real representative `g` of `w`. -/
lemma inner_h0_of_ae (ha : 0 < a) (w : 𝓗) (g : ℝ → ℝ)
    (hw : (w : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (g x : ℂ)) :
    ⟪(hermiteBasis ha 0 : 𝓗), w⟫_ℂ =
      (((∫ x in Ioi 0, ouW a x * g x) / hermC a 0 : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have e : (fun x => ⟪(hermiteBasis ha 0 : 𝓗) x, w x⟫_ℂ) =ᵐ[ouMeasure a]
      fun x => (((hermC a 0)⁻¹ * g x : ℝ) : ℂ) := by
    filter_upwards [hermiteBasis_apply ha 0, hw] with x h1 h2
    rw [h1, h2, hermFun_zero, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast; ring
  rw [integral_congr_ae e, integral_complex_ofReal, integral_ouMeasure_real]
  congr 1
  rw [div_eq_inv_mul, ← integral_const_mul]
  congr 1; funext x; ring

end FamilyRows

section FamilyRowsH

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
  {hvec : Lp ℂ 2 (ouMeasure a)}

/-- `‖P_fg‖`-coefficient: `P_fg = c•F` with `‖c‖ ≤ (‖P_f‖/‖F‖)‖g‖`. -/
lemma commonProj_coeff_le (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (g : 𝓗) :
    ‖inner ℂ hvec g / inner ℂ hvec (F : 𝓗)‖ ≤
      ‖commonProj hvec (F : 𝓗)‖ / ‖(F : 𝓗)‖ * ‖g‖ := by
  have hhF := H.hhF
  have hh : hvec ≠ 0 := by
    intro h0; apply hhF; rw [h0, inner_zero_left]
  have hF0 : (F : 𝓗) ≠ 0 := by
    intro h0; apply hhF; rw [h0, inner_zero_right]
  have hFn : 0 < ‖(F : 𝓗)‖ := norm_pos_iff.mpr hF0
  have hin : 0 < ‖inner ℂ hvec (F : 𝓗)‖ := norm_pos_iff.mpr hhF
  rw [norm_commonProj hvec (F : 𝓗) hh, norm_div]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) hvec g
  have e : ‖hvec‖ * ‖(F : 𝓗)‖ / ‖inner ℂ hvec (F : 𝓗)‖ / ‖(F : 𝓗)‖ * ‖g‖ =
      ‖hvec‖ * ‖g‖ / ‖inner ℂ hvec (F : 𝓗)‖ := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right h1 hin.le

/-- **The double pole** (equation `centralprojv4:doublepole`): for `TF = 0`, `V = μ - E` and a real
representative `φ` of `F`, `‖DP_fg‖ ≤ (‖P_f‖/‖F‖)(|∫_0^∞ mEφ|/C₀)‖g‖`. -/
theorem frameD_commonProj_le (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec)
    {E : ℝ → ℝ} (hVE : ∀ x, V x = μ - E x) {φ : ℝ → ℝ}
    (hφ : ((F : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (φ x : ℂ)) (g : 𝓗) :
    ‖frameD ha ν μ (commonProj hvec (F : 𝓗) g)‖ ≤
      ‖commonProj hvec (F : 𝓗)‖ / ‖(F : 𝓗)‖ *
        (|∫ x in Ioi 0, ouW a x * (E x * φ x)| / hermC a 0) * ‖g‖ := by
  have hC0 := hermC_pos ha 0
  have hnull := frameD_null ha hν1 hν2 V hV hK0 hK μ F H.hF
  -- the coefficient of `DF`
  have hcoef : ⟪(hermiteBasis ha 0 : 𝓗), mulOp V hV hK0 hK (F : 𝓗)⟫_ℂ -
      (μ : ℂ) * ⟪(hermiteBasis ha 0 : 𝓗), (F : 𝓗)⟫_ℂ =
      (((∫ x in Ioi 0, ouW a x * (-(E x * φ x))) / hermC a 0 : ℝ) : ℂ) := by
    rw [← inner_smul_right, ← inner_sub_right]
    apply inner_h0_of_ae ha
    filter_upwards [Lp.coeFn_sub (mulOp V hV hK0 hK (F : 𝓗)) ((μ : ℂ) • (F : 𝓗)),
      mulOp_ae V hV hK0 hK (F : 𝓗), Lp.coeFn_smul (μ : ℂ) (F : 𝓗), hφ] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, h4, hVE x, smul_eq_mul]
    push_cast; ring
  rw [hcoef] at hnull
  have hDF : ‖frameD ha ν μ (F : 𝓗)‖ =
      |∫ x in Ioi 0, ouW a x * (E x * φ x)| / hermC a 0 := by
    rw [hnull, norm_smul, (hermiteBasis ha).orthonormal.1 0, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hC0]
    congr 1
    simp only [mul_neg, integral_neg, abs_neg]
  rw [commonProj_apply, map_smul, norm_smul, hDF]
  have h1 := commonProj_coeff_le H g
  calc ‖inner ℂ hvec g / inner ℂ hvec (F : 𝓗)‖ *
        (|∫ x in Ioi 0, ouW a x * (E x * φ x)| / hermC a 0)
      ≤ ‖commonProj hvec (F : 𝓗)‖ / ‖(F : 𝓗)‖ * ‖g‖ *
          (|∫ x in Ioi 0, ouW a x * (E x * φ x)| / hermC a 0) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-- **The residue row** of the bracket: with `F = k·1 + (F - k·1)` and `B_z^{reg}1 = 1`,
`‖√rB_z^{reg}P_fg‖ ≤ (‖P_f‖/‖F‖)(|k|√(∫rm) + (4N²(D + (a/2)N²))^{1/4}√(∫r))‖g‖`. -/
theorem sr_frameBreg_commonProj_le (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec)
    (hν1' : 1 / 2 ≤ ν) (hν2' : ν ≤ 1) {μf : ℝ} (hμ0 : 0 ≤ μf) (hμa : μf ≤ a) (z : ℂ)
    (Sr : Mult) (k : ℝ) {n₀ d₀ Rint Rm : ℝ}
    (hn₀ : ‖(F : 𝓗) - ((k * hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗)‖ ≤ n₀)
    (hd₀ : formNormSq ha (F : 𝓗) ≤ d₀)
    (hSi : IntegrableOn (fun x => Sr.f x ^ 2) (Ioi 0)) (hS : ∫ x in Ioi 0, Sr.f x ^ 2 ≤ Rint)
    (hmi : IntegrableOn (fun x => Sr.f x ^ 2 * ouW a x) (Ioi 0))
    (hm : ∫ x in Ioi 0, Sr.f x ^ 2 * ouW a x ≤ Rm) (g : 𝓗) :
    ‖(Sr.op (frameBreg ha ν μf z (commonProj hvec (F : 𝓗) g)) : 𝓗)‖ ≤
      ‖commonProj hvec (F : 𝓗)‖ / ‖(F : 𝓗)‖ *
        (|k| * Real.sqrt Rm + Real.sqrt (Real.sqrt (4 * (4 * n₀) ^ 2 *
          (16 * d₀ + a / 2 * (4 * n₀) ^ 2))) * Real.sqrt Rint) * ‖g‖ := by
  have hC0 := hermC_pos ha 0
  obtain ⟨one, -, hone⟩ := frameBreg_one ha ν μf z
  -- the constant function is `C₀h₀`
  set one' : 𝓗 := ((hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗) with hone'd
  have hone' : frameBreg ha ν μf z one' = one' := by
    have h := (frameBreg_one ha ν μf z)
    obtain ⟨o, ho, hfix⟩ := h
    -- `frameBreg_one` is stated for the explicit witness `C₀h₀`
    have : o = one' := by
      apply Lp.ext
      have h2 : ((one' : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] fun _ => (1 : ℂ) := by
        filter_upwards [Lp.coeFn_smul (((hermC a 0 : ℝ) : ℂ)) (hermiteBasis ha 0 : 𝓗),
          hermiteBasis_apply ha 0] with x h1 h2
        rw [h1, Pi.smul_apply, h2, hermFun_zero, smul_eq_mul]
        have hc' : ((hermC a 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC0.ne'
        push_cast
        field_simp
      exact ho.trans h2.symm
    rw [← this]; exact hfix
  have hFdom : (F : 𝓗) ∈ formDomain ha := mem_formDomain_of_ouDomain ha F
  set G : 𝓗 := (F : 𝓗) - ((k * hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗) with hGd
  have hGdom : G ∈ formDomain ha := by
    rw [hGd, sub_eq_add_neg, ← neg_smul]
    exact mem_formDomain_add_smul_h0 ha hFdom _
  have hGform : formNormSq ha G = formNormSq ha (F : 𝓗) := by
    rw [hGd, sub_eq_add_neg, ← neg_smul]
    exact formNormSq_add_smul_h0 ha _ _
  have hFsplit : (F : 𝓗) = (k : ℂ) • one' + G := by
    rw [hGd, hone'd, smul_smul]
    push_cast
    abel
  -- the two pieces
  obtain ⟨hBdom, hBform⟩ := frameBreg_form_bound ha hν1' hν2' hμ0 hμa z hGdom
  have hBn : ‖frameBreg ha ν μf z G‖ ≤ 4 * n₀ := by
    refine ((frameBreg ha ν μf z).le_opNorm G).trans ?_
    exact mul_le_mul (norm_frameBreg_le_four ha hν1' hν2' hμ0 hμa z) hn₀ (norm_nonneg _)
      (by norm_num)
  have hBD : formNormSq ha (frameBreg ha ν μf z G) ≤ 16 * d₀ := by
    rw [hGform] at hBform
    linarith
  have hrow := row_form ha Sr hBdom hBn hBD hSi hS
  have hone_row : ‖(Sr.op one' : 𝓗)‖ ≤ Real.sqrt Rm := by
    rw [hone'd, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC0]
    have h := sr_hermite_zero_le ha Sr hmi hm
    calc hermC a 0 * ‖(Sr.op (hermiteBasis ha 0 : 𝓗) : 𝓗)‖
        ≤ hermC a 0 * (Real.sqrt Rm / hermC a 0) := mul_le_mul_of_nonneg_left h hC0.le
      _ = Real.sqrt Rm := by field_simp
  have hBF : ‖(Sr.op (frameBreg ha ν μf z (F : 𝓗)) : 𝓗)‖ ≤
      |k| * Real.sqrt Rm + Real.sqrt (Real.sqrt (4 * (4 * n₀) ^ 2 *
        (16 * d₀ + a / 2 * (4 * n₀) ^ 2))) * Real.sqrt Rint := by
    rw [hFsplit, map_add, map_smul, hone', map_add, map_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ hrow)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hone_row (abs_nonneg _)
  rw [commonProj_apply, map_smul, map_smul, norm_smul]
  have h1 := commonProj_coeff_le H g
  calc ‖inner ℂ hvec g / inner ℂ hvec (F : 𝓗)‖ *
        ‖(Sr.op (frameBreg ha ν μf z (F : 𝓗)) : 𝓗)‖
      ≤ ‖commonProj hvec (F : 𝓗)‖ / ‖(F : 𝓗)‖ * ‖g‖ *
          (|k| * Real.sqrt Rm + Real.sqrt (Real.sqrt (4 * (4 * n₀) ^ 2 *
            (16 * d₀ + a / 2 * (4 * n₀) ^ 2))) * Real.sqrt Rint) :=
        mul_le_mul h1 hBF (norm_nonneg _) (by positivity)
    _ = _ := by ring

end FamilyRowsH

section FamilyRowsAux

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `‖F - kC₀h₀‖² = ∫_0^∞ m(φ - k)²` for a real representative `φ` of `F`. -/
lemma norm_sub_const_sq (ha : 0 < a) (F : 𝓗) {φ : ℝ → ℝ}
    (hφ : (F : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (φ x : ℂ)) (k : ℝ) :
    ‖F - ((k * hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗)‖ ^ 2 =
      ∫ x in Ioi 0, ouW a x * (φ x - k) ^ 2 := by
  have hC := hermC_pos ha 0
  have hc' : ((hermC a 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  rw [norm_sq_eq_integral]
  have e : (fun x => ‖(F - ((k * hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗) : 𝓗) x‖ ^ 2)
      =ᵐ[ouMeasure a] fun x => (φ x - k) ^ 2 := by
    filter_upwards [Lp.coeFn_sub F (((k * hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗)),
      Lp.coeFn_smul ((k * hermC a 0 : ℝ) : ℂ) (hermiteBasis ha 0 : 𝓗),
      hermiteBasis_apply ha 0, hφ] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, hermFun_zero, smul_eq_mul]
    have e2 : (φ x : ℂ) - ((k * hermC a 0 : ℝ) : ℂ) * (((hermC a 0)⁻¹ : ℝ) : ℂ) =
        ((φ x - k : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [e2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae e, integral_ouMeasure_real]

/-- **The total reaction mass** `∫_0^∞ r`, split into the tails and the strip:
`∫_0^∞ f ≤ T + B(x_+ - x_-)`. -/
lemma integral_Ioi_tail_strip {f : ℝ → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {B : ℝ}
    (hfB : ∀ x, f x ≤ B) {P c₀ Z₁ T : ℝ}
    (hTi : IntegrableOn f (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, f x ≤ T) (hle : xof P c₀ (-Z₁) ≤ xof P c₀ Z₁) :
    IntegrableOn f (Ioi 0) ∧ ∫ x in Ioi 0, f x ≤ T + B * (xof P c₀ Z₁ - xof P c₀ (-Z₁)) := by
  have hB0 : 0 ≤ B := (hf0 0).trans (hfB 0)
  have hSsub : Ioi 0 \ tailSet P c₀ Z₁ ⊆ Ioo (xof P c₀ (-Z₁)) (xof P c₀ Z₁) := by
    rintro x ⟨-, hxt⟩
    simp only [tailSet, mem_union, mem_Iic, mem_Ici, not_or, not_le] at hxt
    exact ⟨hxt.1, hxt.2⟩
  have hvol : volume (Ioi 0 \ tailSet P c₀ Z₁) ≤
      ENNReal.ofReal (xof P c₀ Z₁ - xof P c₀ (-Z₁)) := by
    have := measure_mono (μ := volume) hSsub
    rwa [Real.volume_Ioo] at this
  have hSfin : volume (Ioi 0 \ tailSet P c₀ Z₁) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hSm : MeasurableSet (Ioi 0 \ tailSet P c₀ Z₁) :=
    measurableSet_Ioi.diff (measurableSet_tailSet _ _ _)
  have hSi : IntegrableOn f (Ioi 0 \ tailSet P c₀ Z₁) := by
    refine Measure.integrableOn_of_bounded (M := B) hSfin hfm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hfB x
  have hU : Ioi (0 : ℝ) = (Ioi 0 ∩ tailSet P c₀ Z₁) ∪ (Ioi 0 \ tailSet P c₀ Z₁) :=
    (Set.inter_union_diff _ _).symm
  have hint : IntegrableOn f (Ioi 0) := by rw [hU]; exact hTi.union hSi
  refine ⟨hint, ?_⟩
  rw [hU, setIntegral_union (Set.disjoint_sdiff_inter.symm) hSm hTi hSi]
  have h2 : ∫ x in Ioi 0 \ tailSet P c₀ Z₁, f x ≤ B * (xof P c₀ Z₁ - xof P c₀ (-Z₁)) := by
    calc ∫ x in Ioi 0 \ tailSet P c₀ Z₁, f x ≤ ∫ _ in Ioi 0 \ tailSet P c₀ Z₁, B :=
          setIntegral_mono_on hSi (integrableOn_const hSfin) hSm (fun x _ => hfB x)
      _ = (volume (Ioi 0 \ tailSet P c₀ Z₁)).toReal * B := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ (xof P c₀ Z₁ - xof P c₀ (-Z₁)) * B := by
          apply mul_le_mul_of_nonneg_right _ hB0
          calc (volume (Ioi 0 \ tailSet P c₀ Z₁)).toReal
              ≤ (ENNReal.ofReal (xof P c₀ Z₁ - xof P c₀ (-Z₁))).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
            _ = xof P c₀ Z₁ - xof P c₀ (-Z₁) := ENNReal.toReal_ofReal (by linarith)
      _ = B * (xof P c₀ Z₁ - xof P c₀ (-Z₁)) := by ring
  linarith

/-- **The Kummer scale against `P`**: for `a ≥ 400` and `P ≤ 8√a e^{a/2}`, `P ≤ 7a G(a/2)`. -/
lemma P_le_kumG_half {a P : ℝ} (ha : 400 ≤ a) (hP : P ≤ 8 * Real.sqrt a * Real.exp (a / 2)) :
    P ≤ 7 * a * kumG (a / 2) := by
  have ha0 : 0 < a := by linarith
  have he6 : Real.exp 6 ≤ 729 := by
    have h1 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    have h3 : Real.exp 1 ^ 6 ≤ 3 ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 6
    rw [h1]; norm_num at h3 ⊢; linarith
  have hs3 : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ (a / 2) ^ 3 := by
    have h1 : (200 : ℝ) ^ 3 ≤ (a / 2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    nlinarith
  have hK := kumG_lower (s := a / 2) (by linarith) hs3
  -- `√π e^{a/2}/(2√(a/2)) ≥ P/(7a)`
  have hsa : Real.sqrt (a / 2) * Real.sqrt 2 = Real.sqrt a := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hsa0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hs2 : 0 < Real.sqrt (a / 2) := Real.sqrt_pos.mpr (by positivity)
  have hpi : (7 : ℝ) / 4 ≤ Real.sqrt π := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; nlinarith [Real.pi_gt_d2]
  have hs2' : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  have hE : 0 < Real.exp (a / 2) := Real.exp_pos _
  -- `P ≤ 7a·√π e^{a/2}/(2√(a/2))`
  have h1 : P ≤ 7 * a * (Real.sqrt π * Real.exp (a / 2) / (2 * Real.sqrt (a / 2))) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    -- `P·2√(a/2) ≤ 8√a e^{a/2}·2√(a/2) = 8√2·a e^{a/2}... ≤ 7a√π e^{a/2}`
    have h2 : P * (2 * Real.sqrt (a / 2)) ≤
        8 * Real.sqrt a * Real.exp (a / 2) * (2 * Real.sqrt (a / 2)) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    have h3 : 8 * Real.sqrt a * Real.exp (a / 2) * (2 * Real.sqrt (a / 2)) =
        16 * a * Real.exp (a / 2) / Real.sqrt 2 := by
      have hs2'' : 0 < Real.sqrt 2 := by positivity
      rw [eq_div_iff hs2''.ne']
      calc 8 * Real.sqrt a * Real.exp (a / 2) * (2 * Real.sqrt (a / 2)) * Real.sqrt 2
          = 16 * Real.exp (a / 2) * (Real.sqrt a * (Real.sqrt (a / 2) * Real.sqrt 2)) := by ring
        _ = 16 * Real.exp (a / 2) * (Real.sqrt a * Real.sqrt a) := by rw [hsa]
        _ = 16 * a * Real.exp (a / 2) := by rw [hsq]; ring
    have h4 : 16 * a * Real.exp (a / 2) / Real.sqrt 2 ≤ 7 * a * Real.sqrt π * Real.exp (a / 2) := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : 16 ≤ 7 * Real.sqrt π * Real.sqrt 2 := by
        have h6 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have h7 : (7 : ℝ) / 5 ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        nlinarith
      have h8 : 0 ≤ a * Real.exp (a / 2) := by positivity
      nlinarith
    linarith
  calc P ≤ 7 * a * (Real.sqrt π * Real.exp (a / 2) / (2 * Real.sqrt (a / 2))) := h1
    _ ≤ 7 * a * kumG (a / 2) := mul_le_mul_of_nonneg_left hK (by positivity)

end FamilyRowsAux

section CPArith

/-- The polynomial constant of the coupled resolvent on the pocket circles:
`|z|‖R(z)‖ ≤ N` with `N` built from the normalized inputs. -/
noncomputable def cpNres (a C₁ ρ₁ δ₁ κ₁ m₂ μ₁ R₂ τ₁ M₁ : ℝ) : ℝ :=
  C₁ + ρ₁ + 6 + 2 * (4 * ρ₁ + 4 * C₁ + 24 * (1 + C₁) + δ₁) +
    (5 * κ₁ + m₂ + μ₁) * (M₁ * (3 * Real.sqrt (72 * R₂ + 4 * a) +
      2 * (74 * (1 + C₁) * Real.sqrt R₂ + τ₁ + 24 * Real.sqrt (2 * a) * (1 + C₁) +
        Real.sqrt (2 * a) * δ₁)))

lemma cp_d_le {a ν μ : ℝ} (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) : (1 - ν) * a * √2 + μ ≤ 2 * a := by
  have hs : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1 : (1 - ν) * a * √2 ≤ 1 / 2 * a * (3 / 2) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hs
      (Real.sqrt_nonneg _) (by positivity)
  linarith

lemma cpTR_le {a ρf eR Rint C₁ : ℝ} (ha1 : 1 ≤ a) (hC₁ : 0 ≤ C₁) (hρf0 : 0 ≤ ρf)
    (hρf : ρf ≤ 12 * (1 + C₁) / a) (heR0 : 0 ≤ eR) (heR : eR ≤ 130 * (1 + C₁) ^ 2 / a) :
    cpTR a ρf eR Rint ≤ 74 * (1 + C₁) * Real.sqrt Rint := by
  have ha0 : 0 < a := by linarith
  unfold cpTR
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  set c := 1 + C₁ with hcd
  have hc0 : 0 ≤ c := by linarith
  have hρa : ρf * a ≤ 12 * c := by rwa [le_div_iff₀ ha0] at hρf
  have hea : eR * a ≤ 130 * c ^ 2 := by rwa [le_div_iff₀ ha0] at heR
  -- `Y·a³ ≤ 29786112c⁴`
  have hY : 4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2) ≤ (74 * c) ^ 4 := by
    have h1 : (ρf * a) ^ 2 ≤ (12 * c) ^ 2 := pow_le_pow_left₀ (by positivity) hρa 2
    have h2 : 16 * eR * a + a ^ 2 / 2 * (4 * ρf) ^ 2 ≤ 3232 * c ^ 2 := by
      have : a ^ 2 / 2 * (4 * ρf) ^ 2 = 8 * (ρf * a) ^ 2 := by ring
      rw [this]; nlinarith
    have h3 : 4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2) * a ^ 3 ≤
        64 * 144 * 3232 * c ^ 4 := by
      have e : 4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2) * a ^ 3 =
          64 * (ρf * a) ^ 2 * (16 * eR * a + a ^ 2 / 2 * (4 * ρf) ^ 2) := by ring
      rw [e]
      have h4 : 0 ≤ 16 * eR * a + a ^ 2 / 2 * (4 * ρf) ^ 2 := by positivity
      calc 64 * (ρf * a) ^ 2 * (16 * eR * a + a ^ 2 / 2 * (4 * ρf) ^ 2)
          ≤ 64 * (12 * c) ^ 2 * (3232 * c ^ 2) := by gcongr
        _ = 64 * 144 * 3232 * c ^ 4 := by ring
    have ha3 : 1 ≤ a ^ 3 := one_le_pow₀ ha1
    have hY0 : 0 ≤ 4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2) := by positivity
    have h5 : 4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2) ≤
        4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2) * a ^ 3 :=
      le_mul_of_one_le_right hY0 ha3
    have h6 : (64 * 144 * 3232 : ℝ) * c ^ 4 ≤ (74 * c) ^ 4 := by
      rw [mul_pow]; gcongr; norm_num
    linarith
  have hc4 : (74 * c) ^ 4 = ((74 * c) ^ 2) ^ 2 := by ring
  calc Real.sqrt (Real.sqrt (4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2)))
      ≤ Real.sqrt (Real.sqrt ((74 * c) ^ 4)) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hY)
    _ = 74 * c := by
        rw [hc4, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]

lemma cpRG_le {a Rint Rm R₂ : ℝ} {z : ℂ} (ha0 : 0 < a) (hz0 : 0 < ‖z‖) (hR0 : 0 ≤ Rint)
    (hR : Rint * ‖z‖ ^ 2 ≤ R₂) (hRm0 : 0 ≤ Rm) (hRm : Rm ≤ 2 * a * hermC a 0 ^ 2) :
    cpRG a Rint Rm z ≤ Real.sqrt (72 * R₂ + 4 * a) / ‖z‖ := by
  have hC := hermC_pos ha0 0
  unfold cpRG
  rw [le_div_iff₀ hz0]
  have h1 : 2 * Rm / (hermC a 0 ^ 2 * ‖z‖ ^ 2) * ‖z‖ ^ 2 ≤ 4 * a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 2 * Rm * ‖z‖ ^ 2 ≤ 2 * (2 * a * hermC a 0 ^ 2) * ‖z‖ ^ 2 := by gcongr
    linarith
  have hA0 : 0 ≤ 72 * Rint + 2 * Rm / (hermC a 0 ^ 2 * ‖z‖ ^ 2) := by positivity
  calc Real.sqrt (72 * Rint + 2 * Rm / (hermC a 0 ^ 2 * ‖z‖ ^ 2)) * ‖z‖
      = Real.sqrt ((72 * Rint + 2 * Rm / (hermC a 0 ^ 2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2) := by
        rw [Real.sqrt_mul hA0, Real.sqrt_sq hz0.le]
    _ ≤ Real.sqrt (72 * R₂ + 4 * a) := by
        apply Real.sqrt_le_sqrt
        calc (72 * Rint + 2 * Rm / (hermC a 0 ^ 2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2
            = 72 * (Rint * ‖z‖ ^ 2) + 2 * Rm / (hermC a 0 ^ 2 * ‖z‖ ^ 2) * ‖z‖ ^ 2 := by ring
          _ ≤ 72 * R₂ + 4 * a := by linarith

lemma sqrt_Rm_div_le {a Rm : ℝ} (ha0 : 0 < a) (hRm : Rm ≤ 2 * a * hermC a 0 ^ 2) :
    Real.sqrt Rm / hermC a 0 ≤ Real.sqrt (2 * a) := by
  have hC := hermC_pos ha0 0
  rw [div_le_iff₀ hC]
  calc Real.sqrt Rm ≤ Real.sqrt (2 * a * hermC a 0 ^ 2) := Real.sqrt_le_sqrt hRm
    _ = Real.sqrt (2 * a) * hermC a 0 := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC.le]

lemma cpRK_le {a ν μ ρf δP τP σ₀ eR Rint C₁ δ₁ τ₁ R₂ : ℝ} {z : ℂ} (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hz0 : 0 < ‖z‖) (hC₁ : 0 ≤ C₁)
    (hρf0 : 0 ≤ ρf) (hρf : ρf ≤ 12 * (1 + C₁) / a) (heR0 : 0 ≤ eR)
    (heR : eR ≤ 130 * (1 + C₁) ^ 2 / a) (hδ0 : 0 ≤ δP) (hδ : δP ≤ δ₁ * ‖z‖) (hτ : τP ≤ τ₁)
    (hσ0 : 0 ≤ σ₀) (hσ : σ₀ ≤ Real.sqrt (2 * a)) (hR0 : 0 ≤ Rint) (hR : Rint * ‖z‖ ^ 2 ≤ R₂) :
    cpRK a ν μ ρf δP (cpTR a ρf eR Rint) τP σ₀ z ≤
      (74 * (1 + C₁) * Real.sqrt R₂ + τ₁ + 24 * Real.sqrt (2 * a) * (1 + C₁) +
        Real.sqrt (2 * a) * δ₁) / ‖z‖ := by
  have ha0 : 0 < a := by linarith
  have hTR := cpTR_le (Rint := Rint) ha1 hC₁ hρf0 hρf heR0 heR
  have hsR : Real.sqrt Rint * ‖z‖ ≤ Real.sqrt R₂ := by
    rw [← Real.sqrt_sq hz0.le, ← Real.sqrt_mul hR0]; exact Real.sqrt_le_sqrt hR
  have hd := cp_d_le ha1 hν1 hν2 hμ0 hμ1
  have hdρ : ((1 - ν) * a * √2 + μ) * ρf ≤ 24 * (1 + C₁) := by
    have h1 : ((1 - ν) * a * √2 + μ) * ρf ≤ 2 * a * (12 * (1 + C₁) / a) :=
      mul_le_mul hd hρf hρf0 (by positivity)
    have h2 : 2 * a * (12 * (1 + C₁) / a) = 24 * (1 + C₁) := by field_simp; ring
    linarith
  have hd0 : 0 ≤ ((1 - ν) * a * √2 + μ) * ρf := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  unfold cpRK
  rw [le_div_iff₀ hz0]
  have e : (cpTR a ρf eR Rint + (τP + σ₀ * (((1 - ν) * a * √2 + μ) * ρf)) / ‖z‖ +
      σ₀ * δP / ‖z‖ ^ 2) * ‖z‖ =
      cpTR a ρf eR Rint * ‖z‖ + (τP + σ₀ * (((1 - ν) * a * √2 + μ) * ρf)) +
        σ₀ * (δP / ‖z‖) := by
    field_simp
  rw [e]
  have h1 : cpTR a ρf eR Rint * ‖z‖ ≤ 74 * (1 + C₁) * Real.sqrt R₂ := by
    calc cpTR a ρf eR Rint * ‖z‖ ≤ 74 * (1 + C₁) * Real.sqrt Rint * ‖z‖ :=
          mul_le_mul_of_nonneg_right hTR hz0.le
      _ = 74 * (1 + C₁) * (Real.sqrt Rint * ‖z‖) := by ring
      _ ≤ 74 * (1 + C₁) * Real.sqrt R₂ := mul_le_mul_of_nonneg_left hsR (by positivity)
  have h2 : σ₀ * (((1 - ν) * a * √2 + μ) * ρf) ≤ Real.sqrt (2 * a) * (24 * (1 + C₁)) :=
    mul_le_mul hσ hdρ hd0 (Real.sqrt_nonneg _)
  have h3 : σ₀ * (δP / ‖z‖) ≤ Real.sqrt (2 * a) * δ₁ := by
    have h4 : δP / ‖z‖ ≤ δ₁ := by rwa [div_le_iff₀ hz0]
    have h5 : 0 ≤ δ₁ := by
      have := hδ0.trans hδ
      exact nonneg_of_mul_nonneg_left this hz0
    exact mul_le_mul hσ h4 (by positivity) (Real.sqrt_nonneg _)
  linarith

lemma cpKK_le {a ν μ κΦ m₁ κ₁ m₂ μ₁ : ℝ} {z : ℂ} (ha0 : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hz0 : 0 < ‖z‖) (hκ : κΦ ≤ κ₁) (hm0 : 0 ≤ m₁) (hm : a * m₁ ≤ m₂ * ‖z‖)
    (hμκ : μ * κΦ ≤ μ₁ * ‖z‖) :
    cpKK a ν μ κΦ m₁ z ≤ 4 * κ₁ + m₂ + μ₁ := by
  unfold cpKK
  have hs : (1 - ν) * √2 ≤ 1 := by
    have h1 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : 0 ≤ 1 - ν := by linarith
    nlinarith [Real.sqrt_nonneg 2]
  have h1 : (1 - ν) * a * √2 * m₁ ≤ m₂ * ‖z‖ := by
    have hνs : 0 ≤ (1 - ν) * √2 := by
      have : 0 ≤ 1 - ν := by linarith
      positivity
    have ham : 0 ≤ a * m₁ := mul_nonneg ha0.le hm0
    calc (1 - ν) * a * √2 * m₁ = ((1 - ν) * √2) * (a * m₁) := by ring
      _ ≤ 1 * (a * m₁) := mul_le_mul_of_nonneg_right hs ham
      _ ≤ m₂ * ‖z‖ := by linarith
  have h2 : ((1 - ν) * a * √2 * m₁ + μ * κΦ) / ‖z‖ ≤ m₂ + μ₁ := by
    rw [div_le_iff₀ hz0]; linarith
  linarith

lemma cpAK_le {a ν μ p ρf δP C₁ ρ₁ δ₁ : ℝ} {z : ℂ} (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hz0 : 0 < ‖z‖) (hC₁ : 0 ≤ C₁) (hp : p ≤ C₁)
    (hρf0 : 0 ≤ ρf) (hρf : ρf ≤ 12 * (1 + C₁) / a) (hρ₁ : ρf * ‖z‖ ≤ ρ₁) (hδ : δP ≤ δ₁ * ‖z‖) :
    cpAK a ν μ p ρf δP z ≤ (4 * ρ₁ + 4 * C₁ + 24 * (1 + C₁) + δ₁) / ‖z‖ := by
  have ha0 : 0 < a := by linarith
  have hd := cp_d_le ha1 hν1 hν2 hμ0 hμ1
  have hdρ : ((1 - ν) * a * √2 + μ) * ρf ≤ 24 * (1 + C₁) := by
    have h1 : ((1 - ν) * a * √2 + μ) * ρf ≤ 2 * a * (12 * (1 + C₁) / a) :=
      mul_le_mul hd hρf hρf0 (by positivity)
    have h2 : 2 * a * (12 * (1 + C₁) / a) = 24 * (1 + C₁) := by field_simp; ring
    linarith
  unfold cpAK
  rw [le_div_iff₀ hz0]
  have e : (4 * ρf + (4 * p + ((1 - ν) * a * √2 + μ) * ρf) / ‖z‖ + δP / ‖z‖ ^ 2) * ‖z‖ =
      4 * (ρf * ‖z‖) + (4 * p + ((1 - ν) * a * √2 + μ) * ρf) + δP / ‖z‖ := by
    field_simp
  rw [e]
  have h3 : δP / ‖z‖ ≤ δ₁ := by rwa [div_le_iff₀ hz0]
  linarith

/-- **The arithmetic of the assembled resolvent bound**: with the normalized inputs,
`‖R(z)‖ ≤ N/|z|`. -/
theorem cp_rhs_le {a ν μ : ℝ} {z : ℂ} (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hz0 : 0 < ‖z‖)
    {p ρf eR δP τP κΦ m₁ Rint Rm Mw C₁ ρ₁ δ₁ κ₁ m₂ μ₁ R₂ τ₁ M₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hp0 : 0 ≤ p) (hp : p ≤ C₁)
    (hρf0 : 0 ≤ ρf) (hρf : ρf ≤ 12 * (1 + C₁) / a) (hρ₁ : ρf * ‖z‖ ≤ ρ₁)
    (heR0 : 0 ≤ eR) (heR : eR ≤ 130 * (1 + C₁) ^ 2 / a)
    (hδ0 : 0 ≤ δP) (hδ : δP ≤ δ₁ * ‖z‖) (hτ0 : 0 ≤ τP) (hτ : τP ≤ τ₁)
    (hκ0 : 0 ≤ κΦ) (hκ : κΦ ≤ κ₁) (hm0 : 0 ≤ m₁) (hm : a * m₁ ≤ m₂ * ‖z‖)
    (hμκ : μ * κΦ ≤ μ₁ * ‖z‖) (hR0 : 0 ≤ Rint) (hR : Rint * ‖z‖ ^ 2 ≤ R₂)
    (hRm0 : 0 ≤ Rm) (hRm : Rm ≤ 2 * a * hermC a 0 ^ 2) (hMw0 : 0 ≤ Mw) (hMw : Mw ≤ M₁) :
    (p / ‖z‖ + ρf) + 3 * (2 / ‖z‖) + 2 * cpAK a ν μ p ρf δP z +
      (κΦ + cpKK a ν μ κΦ m₁ z) * (Mw * (3 * cpRG a Rint Rm z +
        2 * cpRK a ν μ ρf δP (cpTR a ρf eR Rint) τP (Real.sqrt Rm / hermC a 0) z)) ≤
    cpNres a C₁ ρ₁ δ₁ κ₁ m₂ μ₁ R₂ τ₁ M₁ / ‖z‖ := by
  have ha0 : 0 < a := by linarith
  have hC := hermC_pos ha0 0
  have hAK := cpAK_le ha1 hν1 hν2 hμ0 hμ1 hz0 hC₁ hp hρf0 hρf hρ₁ hδ
  have hKK := cpKK_le ha0 hν1 hν2 hz0 hκ hm0 hm hμκ
  have hRG := cpRG_le ha0 hz0 hR0 hR hRm0 hRm
  have hσ := sqrt_Rm_div_le ha0 hRm
  have hRK := cpRK_le ha1 hν1 hν2 hμ0 hμ1 hz0 hC₁ hρf0 hρf heR0 heR hδ0 hδ hτ
    (by positivity) hσ hR0 hR
  -- nonnegativity of the pieces
  have hKK0 : 0 ≤ cpKK a ν μ κΦ m₁ z := by
    unfold cpKK
    have : 0 ≤ 1 - ν := by linarith
    positivity
  have hRG0 : 0 ≤ cpRG a Rint Rm z := Real.sqrt_nonneg _
  have hTR0 : 0 ≤ cpTR a ρf eR Rint := by unfold cpTR; positivity
  have hRK0 : 0 ≤ cpRK a ν μ ρf δP (cpTR a ρf eR Rint) τP (Real.sqrt Rm / hermC a 0) z := by
    unfold cpRK
    have : 0 ≤ 1 - ν := by linarith
    positivity
  -- the column factor and the row factor
  have hcol : κΦ + cpKK a ν μ κΦ m₁ z ≤ 5 * κ₁ + m₂ + μ₁ := by linarith
  have hrow : 3 * cpRG a Rint Rm z +
      2 * cpRK a ν μ ρf δP (cpTR a ρf eR Rint) τP (Real.sqrt Rm / hermC a 0) z ≤
      (3 * Real.sqrt (72 * R₂ + 4 * a) +
        2 * (74 * (1 + C₁) * Real.sqrt R₂ + τ₁ + 24 * Real.sqrt (2 * a) * (1 + C₁) +
          Real.sqrt (2 * a) * δ₁)) / ‖z‖ := by
    rw [add_div, mul_div_assoc, mul_div_assoc]
    linarith
  have hrow0 : 0 ≤ 3 * cpRG a Rint Rm z +
      2 * cpRK a ν μ ρf δP (cpTR a ρf eR Rint) τP (Real.sqrt Rm / hermC a 0) z := by positivity
  have hprod : (κΦ + cpKK a ν μ κΦ m₁ z) * (Mw * (3 * cpRG a Rint Rm z +
        2 * cpRK a ν μ ρf δP (cpTR a ρf eR Rint) τP (Real.sqrt Rm / hermC a 0) z)) ≤
      (5 * κ₁ + m₂ + μ₁) * (M₁ * ((3 * Real.sqrt (72 * R₂ + 4 * a) +
        2 * (74 * (1 + C₁) * Real.sqrt R₂ + τ₁ + 24 * Real.sqrt (2 * a) * (1 + C₁) +
          Real.sqrt (2 * a) * δ₁)) / ‖z‖)) := by
    apply mul_le_mul hcol (mul_le_mul hMw hrow hrow0 (hMw0.trans hMw)) (by positivity)
      (by linarith)
  have hfirst : p / ‖z‖ + ρf ≤ (C₁ + ρ₁) / ‖z‖ := by
    rw [add_div]
    have h1 : p / ‖z‖ ≤ C₁ / ‖z‖ := div_le_div_of_nonneg_right hp hz0.le
    have h2 : ρf ≤ ρ₁ / ‖z‖ := by rw [le_div_iff₀ hz0]; exact hρ₁
    linarith
  unfold cpNres
  have e : (C₁ + ρ₁ + 6 + 2 * (4 * ρ₁ + 4 * C₁ + 24 * (1 + C₁) + δ₁) +
      (5 * κ₁ + m₂ + μ₁) * (M₁ * (3 * Real.sqrt (72 * R₂ + 4 * a) +
        2 * (74 * (1 + C₁) * Real.sqrt R₂ + τ₁ + 24 * Real.sqrt (2 * a) * (1 + C₁) +
          Real.sqrt (2 * a) * δ₁)))) / ‖z‖ =
      (C₁ + ρ₁) / ‖z‖ + 3 * (2 / ‖z‖) + 2 * ((4 * ρ₁ + 4 * C₁ + 24 * (1 + C₁) + δ₁) / ‖z‖) +
      (5 * κ₁ + m₂ + μ₁) * (M₁ * ((3 * Real.sqrt (72 * R₂ + 4 * a) +
        2 * (74 * (1 + C₁) * Real.sqrt R₂ + τ₁ + 24 * Real.sqrt (2 * a) * (1 + C₁) +
          Real.sqrt (2 * a) * δ₁)) / ‖z‖)) := by
    field_simp; ring
  rw [e]
  linarith

end CPArith

end ThermoBlowup
