/-
# The half-line Sobolev inequality at infinity (`outerdiagv4:moments`, `ordinarykernelv4:bands`)

* `sobolev_halfline`: if `w` is continuous on `[x₀, ∞)`, differentiable on `(x₀, ∞)` with a
  continuous derivative, and `w, w' ∈ L²(x₀, ∞)`, then `|w(x₀)|⁴ ≤ 4‖w‖²‖w'‖²`. The proof uses
  `(|w|²)' = 2⟨w, w'⟩`, the decay `|w|² → 0` (integrable function with integrable derivative) and
  the arithmetic–geometric inequality with a free parameter, closed by a discriminant.
* `conjRep_sobolev`: for `u` in the Hermite domain, the conjugated representative `w = √m ŷ`
  satisfies `|w(x)|⁴ ≤ 4‖u‖²‖w'‖²` for `x ≥ 0`, with `w' = √m(ŷ' - (ax/2)ŷ)` and
  `‖w'‖² ≤ 2∫m|ŷ'|² + (a/2)‖Bu‖²`: the Sobolev step of Lemma `outerdiagv4:moments` for the actual
  functions.
-/
import ThermoBlowup.HermiteIdent

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup

/-- From `lg ≤ l²A + B` for all `l > 0` (with `g, A, B ≥ 0`): `g² ≤ 4AB`. -/
lemma sq_le_four_mul_of_forall {g A B : ℝ} (hg : 0 ≤ g) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → l * g ≤ l ^ 2 * A + B) : g ^ 2 ≤ 4 * A * B := by
  have hd : discrim A (-g) B ≤ 0 := by
    apply discrim_le_zero
    intro x
    rcases le_or_gt x 0 with hx | hx
    · nlinarith [mul_nonneg hA (mul_self_nonneg x), mul_nonneg hg (neg_nonneg.mpr hx)]
    · have := h x hx
      nlinarith
  unfold discrim at hd
  nlinarith

/-- **The half-line Sobolev (Agmon) inequality** for complex functions. -/
theorem sobolev_halfline {w w' : ℝ → ℂ} {x₀ : ℝ} (hwc : ContinuousOn w (Ici x₀))
    (hw'c : ContinuousOn w' (Ici x₀)) (hd : ∀ t, x₀ < t → HasDerivAt w (w' t) t)
    (hi : IntegrableOn (fun t => ‖w t‖ ^ 2) (Ioi x₀))
    (hi' : IntegrableOn (fun t => ‖w' t‖ ^ 2) (Ioi x₀)) :
    ‖w x₀‖ ^ 4 ≤ 4 * (∫ t in Ioi x₀, ‖w t‖ ^ 2) * ∫ t in Ioi x₀, ‖w' t‖ ^ 2 := by
  have hderiv : ∀ t ∈ Ioi x₀, HasDerivAt (fun t => ‖w t‖ ^ 2)
      (2 * inner ℝ (w t) (w' t)) t := fun t ht => (hd t ht).norm_sq
  have hbound : ∀ t, |2 * inner ℝ (w t) (w' t)| ≤ ‖w t‖ ^ 2 + ‖w' t‖ ^ 2 := by
    intro t
    have h1 := abs_real_inner_le_norm (w t) (w' t)
    have h2 : 2 * (‖w t‖ * ‖w' t‖) ≤ ‖w t‖ ^ 2 + ‖w' t‖ ^ 2 := by
      nlinarith [sq_nonneg (‖w t‖ - ‖w' t‖)]
    rw [abs_mul, abs_two]
    linarith
  have hgc : ContinuousOn (fun t => 2 * inner ℝ (w t) (w' t)) (Ioi x₀) :=
    continuousOn_const.mul ((hwc.mono Ioi_subset_Ici_self).inner (hw'c.mono Ioi_subset_Ici_self))
  have hg'int : IntegrableOn (fun t => 2 * inner ℝ (w t) (w' t)) (Ioi x₀) :=
    Integrable.mono' (hi.add hi') (hgc.aestronglyMeasurable measurableSet_Ioi)
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hbound t)
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv hg'int hi
  have hcont : ContinuousWithinAt (fun t => ‖w t‖ ^ 2) (Ici x₀) x₀ :=
    ((hwc x₀ self_mem_Ici).norm).pow 2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hg'int hlim
  have hA : 0 ≤ ∫ t in Ioi x₀, ‖w t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
  have hB : 0 ≤ ∫ t in Ioi x₀, ‖w' t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
  have key : ∀ l : ℝ, 0 < l → l * ‖w x₀‖ ^ 2 ≤
      l ^ 2 * (∫ t in Ioi x₀, ‖w t‖ ^ 2) + ∫ t in Ioi x₀, ‖w' t‖ ^ 2 := by
    intro l hl
    have hpt : ∀ t, -(2 * inner ℝ (w t) (w' t)) ≤ l * ‖w t‖ ^ 2 + l⁻¹ * ‖w' t‖ ^ 2 := by
      intro t
      have h1 := abs_real_inner_le_norm (w t) (w' t)
      have h2 : 2 * (‖w t‖ * ‖w' t‖) ≤ l * ‖w t‖ ^ 2 + l⁻¹ * ‖w' t‖ ^ 2 := by
        have h0 : 0 ≤ (l * ‖w t‖ - ‖w' t‖) ^ 2 * l⁻¹ := by positivity
        have e : (l * ‖w t‖ - ‖w' t‖) ^ 2 * l⁻¹ =
            l * ‖w t‖ ^ 2 + l⁻¹ * ‖w' t‖ ^ 2 - 2 * (‖w t‖ * ‖w' t‖) := by
          field_simp; ring
        linarith
      have h3 := neg_abs_le (inner ℝ (w t) (w' t))
      linarith
    have hmono : ∫ t in Ioi x₀, -(2 * inner ℝ (w t) (w' t)) ≤
        ∫ t in Ioi x₀, (l * ‖w t‖ ^ 2 + l⁻¹ * ‖w' t‖ ^ 2) :=
      setIntegral_mono_on hg'int.neg ((hi.const_mul l).add (hi'.const_mul l⁻¹))
        measurableSet_Ioi (fun t _ => hpt t)
    rw [integral_neg, hftc, integral_add (hi.const_mul l) (hi'.const_mul l⁻¹),
      integral_const_mul, integral_const_mul] at hmono
    have h4 : ‖w x₀‖ ^ 2 ≤ l * (∫ t in Ioi x₀, ‖w t‖ ^ 2) + l⁻¹ * ∫ t in Ioi x₀, ‖w' t‖ ^ 2 := by
      linarith
    calc l * ‖w x₀‖ ^ 2
        ≤ l * (l * (∫ t in Ioi x₀, ‖w t‖ ^ 2) + l⁻¹ * ∫ t in Ioi x₀, ‖w' t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h4 hl.le
      _ = l ^ 2 * (∫ t in Ioi x₀, ‖w t‖ ^ 2) + ∫ t in Ioi x₀, ‖w' t‖ ^ 2 := by
          field_simp
  have := sq_le_four_mul_of_forall (by positivity) hA hB key
  calc ‖w x₀‖ ^ 4 = (‖w x₀‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := this

section OU

variable {a : ℝ}

/-- The conjugated representative `w = √m ŷ`, with `√m = e^{-ax²/4}`. -/
noncomputable def conjRep (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) (x : ℝ) : ℂ :=
  (Real.exp (-(a * x ^ 2) / 4) : ℂ) * ouRep ha u x

/-- Its derivative `w' = √m(ŷ' - (ax/2)ŷ)`. -/
noncomputable def conjRepD (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) (x : ℝ) : ℂ :=
  (Real.exp (-(a * x ^ 2) / 4) : ℂ) * (ouRepD ha u x - ((a * x / 2 : ℝ) : ℂ) * ouRep ha u x)

lemma norm_sqrtm_mul_sq (a x : ℝ) (z : ℂ) :
    ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * z‖ ^ 2 = ouW a x * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
  congr 1
  rw [sq, ← Real.exp_add, ouW]
  congr 1
  ring

lemma hasDerivAt_conjRep (ha : 0 < a) (u : ouDomain ha) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (conjRep ha u) (conjRepD ha u t) t := by
  have hq : HasDerivAt (fun x : ℝ => -(a * x ^ 2) / 4) (-(a * t / 2)) t := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert ((h2.const_mul a).neg).div_const 4 using 1
    ring
  have h1 : HasDerivAt (fun x : ℝ => ((Real.exp (-(a * x ^ 2) / 4) : ℝ) : ℂ))
      ((Real.exp (-(a * t ^ 2) / 4) * (-(a * t / 2)) : ℝ) : ℂ) t := hq.exp.ofReal_comp
  have h2 := (ouRep_domain ha u).2.2.1 t ht
  have h3 := h1.mul h2
  have e : ((Real.exp (-(a * t ^ 2) / 4) * (-(a * t / 2)) : ℝ) : ℂ) * ouRep ha u t +
      ((Real.exp (-(a * t ^ 2) / 4) : ℝ) : ℂ) * ouRepD ha u t = conjRepD ha u t := by
    simp only [conjRepD]
    push_cast
    ring
  rw [e] at h3
  exact h3

lemma memLp_ouRep (ha : 0 < a) (u : ouDomain ha) :
    MemLp (ouRep ha (u : Lp ℂ 2 (ouMeasure a))) 2 (ouMeasure a) :=
  (Lp.memLp (u : Lp ℂ 2 (ouMeasure a))).ae_eq
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).2.1

lemma memLp_ouRepD_sub (ha : 0 < a) (u : ouDomain ha) :
    MemLp (fun t => ouRepD ha u t - ((a * t / 2 : ℝ) : ℂ) * ouRep ha u t) 2 (ouMeasure a) := by
  have h1 := (ouRepD_L2 ha u).1
  have h2 := (ouRep_moment_L2 ha u).1
  have e : (fun t => ouRepD ha u t - ((a * t / 2 : ℝ) : ℂ) * ouRep ha u t) =
      ouRepD ha u - ((a / 2 : ℝ) : ℂ) • (fun x : ℝ => (x : ℂ) * ouRep ha u x) := by
    funext t
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [e]
  exact h1.sub (h2.const_smul _)

lemma integrableOn_conjRep_sq (ha : 0 < a) (u : ouDomain ha) :
    IntegrableOn (fun t => ‖conjRep ha u t‖ ^ 2) (Ioi 0) := by
  have hm := memLp_ouRep ha u
  have h := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  refine (integrableOn_ouW_mul ha h).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [conjRep]
  rw [norm_sqrtm_mul_sq]

lemma integrableOn_conjRepD_sq (ha : 0 < a) (u : ouDomain ha) :
    IntegrableOn (fun t => ‖conjRepD ha u t‖ ^ 2) (Ioi 0) := by
  have hm := memLp_ouRepD_sub ha u
  have h := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  refine (integrableOn_ouW_mul ha h).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [conjRepD]
  rw [norm_sqrtm_mul_sq]

/-- `‖w'‖² ≤ 2∫m|ŷ'|² + (a/2)‖Bu‖²`. -/
lemma integral_conjRepD_sq (ha : 0 < a) (u : ouDomain ha) :
    ∫ t in Ioi 0, ‖conjRepD ha u t‖ ^ 2 ≤ 2 * formNormSq ha u + a / 2 * ‖seqB u‖ ^ 2 := by
  have e1 : ∫ t in Ioi 0, ‖conjRepD ha u t‖ ^ 2 =
      ∫ t, ‖ouRepD ha u t - ((a * t / 2 : ℝ) : ℂ) * ouRep ha u t‖ ^ 2 ∂(ouMeasure a) := by
    rw [integral_ouMeasure_real]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [conjRepD]
    rw [norm_sqrtm_mul_sq]
  rw [e1]
  have hpt : ∀ t, ‖ouRepD ha u t - ((a * t / 2 : ℝ) : ℂ) * ouRep ha u t‖ ^ 2 ≤
      2 * ‖ouRepD ha u t‖ ^ 2 + a ^ 2 / 2 * ‖(t : ℂ) * ouRep ha u t‖ ^ 2 := by
    intro t
    have h := norm_sub_le (ouRepD ha u t) (((a * t / 2 : ℝ) : ℂ) * ouRep ha u t)
    have e : ‖((a * t / 2 : ℝ) : ℂ) * ouRep ha u t‖ = a / 2 * ‖(t : ℂ) * ouRep ha u t‖ := by
      rw [show ((a * t / 2 : ℝ) : ℂ) * ouRep ha u t = ((a / 2 : ℝ) : ℂ) * ((t : ℂ) * ouRep ha u t) by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < a / 2)]
    rw [e] at h
    set X := ‖ouRepD ha u t‖ with hX
    set Z := ‖(t : ℂ) * ouRep ha u t‖ with hZ
    set W := ‖ouRepD ha u t - ((a * t / 2 : ℝ) : ℂ) * ouRep ha u t‖ with hW
    have h0 : 0 ≤ W := norm_nonneg _
    have hX0 : 0 ≤ X := norm_nonneg _
    have hZ0 : 0 ≤ Z := norm_nonneg _
    have h3 : W ^ 2 ≤ (X + a / 2 * Z) ^ 2 := pow_le_pow_left₀ h0 h 2
    have h4 : (X + a / 2 * Z) ^ 2 ≤ 2 * X ^ 2 + a ^ 2 / 2 * Z ^ 2 := by
      nlinarith [sq_nonneg (X - a / 2 * Z)]
    linarith
  have hm := memLp_ouRepD_sub ha u
  have iL := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have i1 := (memLp_two_iff_integrable_sq_norm (ouRepD_L2 ha u).1.aestronglyMeasurable).mp (ouRepD_L2 ha u).1
  have i2 := (memLp_two_iff_integrable_sq_norm (ouRep_moment_L2 ha u).1.aestronglyMeasurable).mp
    (ouRep_moment_L2 ha u).1
  have j1 : Integrable (fun t => 2 * ‖ouRepD ha u t‖ ^ 2) (ouMeasure a) := i1.const_mul 2
  have j2 : Integrable (fun t : ℝ => a ^ 2 / 2 * ‖(t : ℂ) * ouRep ha u t‖ ^ 2) (ouMeasure a) :=
    i2.const_mul (a ^ 2 / 2)
  have j12 : Integrable (fun t : ℝ => 2 * ‖ouRepD ha u t‖ ^ 2 +
      a ^ 2 / 2 * ‖(t : ℂ) * ouRep ha u t‖ ^ 2) (ouMeasure a) := j1.add j2
  have hmono := integral_mono iL j12 hpt
  have hsum : ∫ t, (2 * ‖ouRepD ha u t‖ ^ 2 + a ^ 2 / 2 * ‖(t : ℂ) * ouRep ha u t‖ ^ 2)
      ∂(ouMeasure a) = 2 * formNormSq ha u + a ^ 2 / 2 * (‖seqB u‖ ^ 2 / a) := by
    rw [integral_add j1 j2, integral_const_mul, integral_const_mul, (ouRepD_L2 ha u).2,
      (ouRep_moment_L2 ha u).2]
  calc ∫ t, ‖ouRepD ha u t - ((a * t / 2 : ℝ) : ℂ) * ouRep ha u t‖ ^ 2 ∂(ouMeasure a)
      ≤ ∫ t, (2 * ‖ouRepD ha u t‖ ^ 2 + a ^ 2 / 2 * ‖(t : ℂ) * ouRep ha u t‖ ^ 2)
          ∂(ouMeasure a) := hmono
    _ = 2 * formNormSq ha u + a ^ 2 / 2 * (‖seqB u‖ ^ 2 / a) := hsum
    _ = 2 * formNormSq ha u + a / 2 * ‖seqB u‖ ^ 2 := by
        have ha' : a ≠ 0 := ha.ne'
        rw [show a ^ 2 / 2 * (‖seqB u‖ ^ 2 / a) = a / 2 * ‖seqB u‖ ^ 2 by
          field_simp]

/-- **The half-line Sobolev bound for the Hermite domain** (`outerdiagv4:moments`): for `x ≥ 0`
the conjugated representative `w = √m ŷ` of `u ∈ D(A)` satisfies
`|w(x)|⁴ ≤ 4‖u‖²‖w'‖² ≤ 4‖u‖²(2∫m|ŷ'|² + (a/2)‖Bu‖²)`, so `sup|√m ŷ| ≤ (2‖u‖‖w'‖)^{1/2}`. -/
theorem conjRep_sobolev (ha : 0 < a) (u : ouDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep ha u x‖ ^ 4 ≤
        4 * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 * ∫ t in Ioi 0, ‖conjRepD ha u t‖ ^ 2 ∧
      ∫ t in Ioi 0, ‖conjRepD ha u t‖ ^ 2 ≤ 2 * formNormSq ha u + a / 2 * ‖seqB u‖ ^ 2 := by
  have hf := mem_formDomain_of_ouDomain ha u
  have hrc : ContinuousOn (ouRep ha u) (Ici 0) := (ouRep_spec ha hf).1
  have hdc : ContinuousOn (ouRepD ha u) (Ici 0) := (ouRep_domain ha u).1
  have hec : Continuous (fun t : ℝ => ((Real.exp (-(a * t ^ 2) / 4) : ℝ) : ℂ)) := by fun_prop
  have hlin : Continuous (fun t : ℝ => ((a * t / 2 : ℝ) : ℂ)) := by fun_prop
  have hsub' : Ici x ⊆ Ici 0 := Ici_subset_Ici.mpr hx
  have hwc : ContinuousOn (conjRep ha u) (Ici x) := (hec.continuousOn.mul hrc).mono hsub'
  have hw'c : ContinuousOn (conjRepD ha u) (Ici x) :=
    (hec.continuousOn.mul (hdc.sub (hlin.continuousOn.mul hrc))).mono hsub'
  have hd : ∀ t, x < t → HasDerivAt (conjRep ha u) (conjRepD ha u t) t :=
    fun t ht => hasDerivAt_conjRep ha u (lt_of_le_of_lt hx ht)
  have hsub : Ioi x ⊆ Ioi 0 := Ioi_subset_Ioi hx
  have hi := (integrableOn_conjRep_sq ha u).mono_set hsub
  have hi' := (integrableOn_conjRepD_sq ha u).mono_set hsub
  have hS := sobolev_halfline hwc hw'c hd hi hi'
  have hA : ∫ t in Ioi x, ‖conjRep ha u t‖ ^ 2 ≤ ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
    calc ∫ t in Ioi x, ‖conjRep ha u t‖ ^ 2 ≤ ∫ t in Ioi 0, ‖conjRep ha u t‖ ^ 2 :=
          setIntegral_mono_set (integrableOn_conjRep_sq ha u)
            (Eventually.of_forall fun t => sq_nonneg _) (ae_of_all _ fun y hy => hsub hy)
      _ = ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
          rw [norm_sq_eq_integral_ouRep ha hf, integral_ouMeasure_real]
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          simp only [conjRep]
          rw [norm_sqrtm_mul_sq]
  have hB : ∫ t in Ioi x, ‖conjRepD ha u t‖ ^ 2 ≤ ∫ t in Ioi 0, ‖conjRepD ha u t‖ ^ 2 :=
    setIntegral_mono_set (integrableOn_conjRepD_sq ha u)
      (Eventually.of_forall fun t => sq_nonneg _) (ae_of_all _ fun y hy => hsub hy)
  have hB0 : 0 ≤ ∫ t in Ioi x, ‖conjRepD ha u t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => sq_nonneg _
  refine ⟨hS.trans ?_, integral_conjRepD_sq ha u⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hB hB0 (by positivity)

/-- **The conjugated supremum bound** (`outerdiagv4:moments`): if `‖u‖ ≤ n` and
`‖(√m ŷ)'‖ ≤ D`, then `|√m ŷ|² ≤ 2nD` on `[0, ∞)`; with `D = CPn` this is the bound
`sup|√m Φ| ≤ (2CP)^{1/2}n` fed into `sobolev_sup_chain`. -/
theorem conjRep_sq_le (ha : 0 < a) (u : ouDomain ha) {x : ℝ} (hx : 0 ≤ x) {n D : ℝ}
    (hn : ‖(u : Lp ℂ 2 (ouMeasure a))‖ ≤ n) (hD : 0 ≤ D)
    (hd : ∫ t in Ioi 0, ‖conjRepD ha u t‖ ^ 2 ≤ D ^ 2) :
    ‖conjRep ha u x‖ ^ 2 ≤ 2 * n * D := by
  have h := (conjRep_sobolev ha u hx).1
  have hn0 : 0 ≤ n := (norm_nonneg _).trans hn
  have hI0 : 0 ≤ ∫ t in Ioi 0, ‖conjRepD ha u t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => sq_nonneg _
  have hu2 : ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have h4 : (‖conjRep ha u x‖ ^ 2) ^ 2 ≤ (2 * n * D) ^ 2 := by
    calc (‖conjRep ha u x‖ ^ 2) ^ 2 = ‖conjRep ha u x‖ ^ 4 := by ring
      _ ≤ 4 * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 * ∫ t in Ioi 0, ‖conjRepD ha u t‖ ^ 2 := h
      _ ≤ 4 * n ^ 2 * D ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu2 (by norm_num)) hd hI0 (by positivity)
      _ = (2 * n * D) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4

end OU

end ThermoBlowup
