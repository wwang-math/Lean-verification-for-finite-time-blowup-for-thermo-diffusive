/-
# Task F, part 8: Lax–Milgram for the Robin problem and its Green elements (Theorem
`nativesectorv4:green`, coercivity and existence)

* `rotated_lax_milgram`: on a complex Hilbert space, a bounded operator `A` with
  `C‖v‖² ≤ Re(ω⟨Av, v⟩)` (`‖ω‖ ≤ 1`, `C > 0`) is a continuous linear bijection.
* `Problem`: a Robin space with a measurable complex potential `W`, `|W| ≤ C_W W₀`, a Robin
  coefficient `θ`, and a rotation `ω` (`|ω| = 1`) with `Re ω ≥ c_ω > 0`,
  `Re(ωW) ≥ c_W W₀`, `Re(ωθ) ≥ c_θ > 0`. The sesquilinear form
  `𝔞(u, v) = ∫ ū'v' + ∫ W ūv + θ ū(L)v(L)` is `⟨Tu, v⟩` (`form_eq`), and
  `c_ω‖u'‖² + c_W∫W₀|u|² + c_θ|u(L)|² ≤ Re(ω𝔞(u, u))` (`re_form_ge`: coercivity after
  rotation).
* `green y` (`y ≥ L`): the element of `V` with `𝔞(g_y, v) = v(y)` for every `v ∈ V`
  (`green_spec`), unique (`green_unique`), with `‖g_y‖ ≤ (1 + √(y - L))/c` (`norm_green_le`).
-/
import ThermoBlowup.SectorGreen

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.SectorGreen

/-! ### Lax–Milgram with a rotation -/

section LaxMilgram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma rotated_bounded_below (A : E →L[ℂ] E) {ω : ℂ} (hω : ‖ω‖ ≤ 1) {C : ℝ}
    (hcoer : ∀ v, C * ‖v‖ ^ 2 ≤ (ω * inner ℂ (A v) v).re) (v : E) : C * ‖v‖ ≤ ‖A v‖ := by
  have h1 : (ω * inner ℂ (A v) v).re ≤ ‖A v‖ * ‖v‖ :=
    calc (ω * inner ℂ (A v) v).re ≤ ‖ω * inner ℂ (A v) v‖ := Complex.re_le_norm _
      _ = ‖ω‖ * ‖inner ℂ (A v) v‖ := norm_mul _ _
      _ ≤ 1 * (‖A v‖ * ‖v‖) := mul_le_mul hω (norm_inner_le_norm _ _) (norm_nonneg _)
          zero_le_one
      _ = ‖A v‖ * ‖v‖ := one_mul _
  have h2 := (hcoer v).trans h1
  rcases (norm_nonneg v).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have h3 : C * ‖v‖ * ‖v‖ ≤ ‖A v‖ * ‖v‖ := by rw [mul_assoc, ← sq]; exact h2
    exact le_of_mul_le_mul_right h3 hpos

variable [CompleteSpace E]

/-- **Lax–Milgram with a rotation**: `A` is injective and surjective. -/
theorem rotated_lax_milgram (A : E →L[ℂ] E) {ω : ℂ} (hω : ‖ω‖ ≤ 1) {C : ℝ} (hC : 0 < C)
    (hcoer : ∀ v, C * ‖v‖ ^ 2 ≤ (ω * inner ℂ (A v) v).re) : A.ker = ⊥ ∧ A.range = ⊤ := by
  have hb := rotated_bounded_below A hω hcoer
  have hanti : AntilipschitzWith (Real.toNNReal C⁻¹) A := by
    refine ContinuousLinearMap.antilipschitz_of_bound A fun v => ?_
    rw [Real.coe_toNNReal _ (inv_pos.mpr hC).le, inv_mul_eq_div, le_div_iff₀ hC]
    linarith [hb v]
  refine ⟨?_, ?_⟩
  · rw [LinearMap.ker_eq_bot]
    exact hanti.injective
  · have hclosed : IsClosed (A.range : Set E) := hanti.isClosed_range A.uniformContinuous
    have := hclosed.completeSpace_coe
    rw [← A.range.orthogonal_orthogonal, Submodule.eq_top_iff']
    intro v w hw
    have hw0 : inner ℂ (A w) w = 0 := hw _ ⟨w, rfl⟩
    have h1 := hcoer w
    rw [hw0, mul_zero, Complex.zero_re] at h1
    have h2 : ‖w‖ = 0 := by
      have h3 : ‖w‖ ^ 2 ≤ 0 := by
        by_contra hneg
        push Not at hneg
        linarith [mul_pos hC hneg]
      nlinarith [norm_nonneg w]
    rw [norm_eq_zero.mp h2, inner_zero_left]

end LaxMilgram

/-! ### The Robin problem -/

/-- **The data of the Robin problem**: a complex potential `W` dominated by `W₀`, a Robin
coefficient `θ`, and a unit rotation `ω` making the form coercive. -/
structure Problem where
  S : Robin
  W : ℝ → ℂ
  measW : Measurable W
  CW : ℝ
  boundW : ∀ t, ‖W t‖ ≤ CW * S.W₀ t
  θ : ℂ
  ω : ℂ
  normω : ‖ω‖ = 1
  cω : ℝ
  cω_pos : 0 < cω
  reω : cω ≤ ω.re
  cW : ℝ
  cW_pos : 0 < cW
  coerW : ∀ t, cW * S.W₀ t ≤ (ω * W t).re
  cθ : ℝ
  cθ_pos : 0 < cθ
  coerθ : cθ ≤ (ω * θ).re

namespace Problem

open Robin

variable (P : Problem)

/-- The multiplier `W̄/W₀` on `L²(W₀dt)`. -/
noncomputable def mW (t : ℝ) : ℂ := conj (P.W t) / (P.S.W₀ t : ℂ)

lemma measurable_mW : Measurable P.mW :=
  (Complex.continuous_conj.measurable.comp P.measW).div
    (Complex.measurable_ofReal.comp P.S.meas)

lemma norm_mW_le (t : ℝ) : ‖P.mW t‖ ≤ P.CW := by
  rw [mW, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (W₀_pos t), div_le_iff₀ (W₀_pos t)]
  exact P.boundW t

/-- The multiplication by `W̄/W₀`. -/
noncomputable def opM : Lp ℂ 2 P.S.μ₂ →L[ℂ] Lp ℂ 2 P.S.μ₂ :=
  cmulOp P.mW P.measurable_mW P.norm_mW_le

/-- The operator `T(w, U, c) = (w, (W̄/W₀)U, θ̄c)`, so that `⟨Tu, v⟩ = 𝔞(u, v)`. -/
noncomputable def opT : P.S.H →L[ℂ] P.S.H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
    (P.S.dwL.prod ((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
      ((P.opM.comp P.S.fnL).prod (conj P.θ • P.S.bvL))))

lemma dw_opT (v : P.S.H) : dw (P.opT v) = dw v := rfl
lemma fn_opT (v : P.S.H) : fn (P.opT v) = P.opM (fn v) := rfl
lemma bv_opT (v : P.S.H) : bv (P.opT v) = conj P.θ * bv v := rfl

lemma integrable_W_mul (U U' : Lp ℂ 2 P.S.μ₂) :
    Integrable (fun t => P.W t * (conj ((U : ℝ → ℂ) t) * (U' : ℝ → ℂ) t)) P.S.μ₁ := by
  have h2 : Integrable (fun t => conj ((U : ℝ → ℂ) t) * (U' : ℝ → ℂ) t) P.S.μ₂ := by
    have := L2.integrable_inner (𝕜 := ℂ) U U'
    refine this.congr (ae_of_all _ fun t => ?_)
    simp only [RCLike.inner_apply']
  have h3 : Integrable (fun t => P.S.W₀ t • (conj ((U : ℝ → ℂ) t) * (U' : ℝ → ℂ) t)) P.S.μ₁ :=
    (integrable_μ₂_iff _).mp h2
  refine (h3.norm.const_mul P.CW).mono'
    ((P.measW.aestronglyMeasurable).mul
      (((continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable U).mono_ac μ₁_ac))).mul
        ((Lp.aestronglyMeasurable U').mono_ac μ₁_ac))) (ae_of_all _ fun t => ?_)
  rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (W₀_pos t), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (P.boundW t) (norm_nonneg _)

/-- `⟨M U, U'⟩ = ∫ W ŪU' dt`. -/
lemma inner_opM (U U' : Lp ℂ 2 P.S.μ₂) :
    inner ℂ (P.opM U) U' = ∫ t, P.W t * (conj ((U : ℝ → ℂ) t) * (U' : ℝ → ℂ) t) ∂P.S.μ₁ := by
  rw [L2.inner_def, integral_μ₂]
  refine integral_congr_ae ?_
  filter_upwards [μ₁_ac.ae_le (cmulOp_ae P.mW P.measurable_mW P.norm_mW_le U)] with t ht
  rw [opM, ht, RCLike.inner_apply', mW, Complex.real_smul, map_mul, map_div₀, Complex.conj_conj,
    Complex.conj_ofReal]
  field_simp [(W₀_pos (S := P.S) t).ne']

/-- **The sesquilinear form**: `⟨Tu, v⟩ = ⟨u', v'⟩ + ∫ W ŪV + θ c̄_u c_v`. -/
lemma form_eq (u v : P.S.H) :
    inner ℂ (P.opT u) v = inner ℂ (dw u) (dw v) +
      (∫ t, P.W t * (conj ((fn u : ℝ → ℂ) t) * (fn v : ℝ → ℂ) t) ∂P.S.μ₁) +
        P.θ * (conj (bv u) * bv v) := by
  rw [inner_H, dw_opT, fn_opT, bv_opT, inner_opM, map_mul, Complex.conj_conj]
  ring

/-- `Re(ω⟨MU, U⟩) ≥ c_W‖U‖²`. -/
lemma re_inner_opM (U : Lp ℂ 2 P.S.μ₂) : P.cW * ‖U‖ ^ 2 ≤ (P.ω * inner ℂ (P.opM U) U).re := by
  have hU : ‖U‖ ^ 2 = ∫ t, P.S.W₀ t * ‖(U : ℝ → ℂ) t‖ ^ 2 ∂P.S.μ₁ := by
    rw [norm_sq_eq_integral, integral_μ₂]; rfl
  have h1 : Integrable (fun t => P.S.W₀ t * ‖(U : ℝ → ℂ) t‖ ^ 2) P.S.μ₁ := by
    have hsq : Integrable (fun t => ‖(U : ℝ → ℂ) t‖ ^ 2) P.S.μ₂ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
    unfold μ₂ at hsq
    rw [integrable_withDensity_iff measurable_density
      (ae_of_all _ fun t => ENNReal.ofReal_lt_top)] at hsq
    refine hsq.congr (ae_of_all _ fun t => ?_)
    simp only [ENNReal.toReal_ofReal (W₀_pos (S := P.S) t).le]
    exact mul_comm _ _
  have hint := P.integrable_W_mul U U
  have hint2 : Integrable (fun t => P.ω * (P.W t * (conj ((U : ℝ → ℂ) t) * (U : ℝ → ℂ) t)))
      P.S.μ₁ := hint.const_mul _
  rw [inner_opM, ← integral_const_mul, hU, ← integral_const_mul]
  have hre : (∫ t, P.ω * (P.W t * (conj ((U : ℝ → ℂ) t) * (U : ℝ → ℂ) t)) ∂P.S.μ₁).re =
      ∫ t, (P.ω * (P.W t * (conj ((U : ℝ → ℂ) t) * (U : ℝ → ℂ) t))).re ∂P.S.μ₁ := by
    have := integral_re hint2
    simpa using this.symm
  rw [hre]
  refine integral_mono (h1.const_mul _) hint2.re (fun t => ?_)
  show P.cW * (P.S.W₀ t * ‖(U : ℝ → ℂ) t‖ ^ 2) ≤
    (P.ω * (P.W t * (conj ((U : ℝ → ℂ) t) * (U : ℝ → ℂ) t))).re
  have e : (P.ω * (P.W t * (conj ((U : ℝ → ℂ) t) * (U : ℝ → ℂ) t))).re =
      (P.ω * P.W t).re * ‖(U : ℝ → ℂ) t‖ ^ 2 := by
    rw [Complex.conj_mul', ← mul_assoc, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (P.coerW t) (sq_nonneg _)

/-- **Coercivity after rotation** on the whole space `H`:
`c_ω‖u'‖² + c_W∫W₀|u|² + c_θ|u(L)|² ≤ Re(ω𝔞(u, u))`. -/
theorem re_form_ge (v : P.S.H) :
    P.cω * ‖dw v‖ ^ 2 + P.cW * ‖fn v‖ ^ 2 + P.cθ * ‖bv v‖ ^ 2 ≤
      (P.ω * inner ℂ (P.opT v) v).re := by
  have e1 : (P.ω * inner ℂ (dw v) (dw v)).re = P.ω.re * ‖dw v‖ ^ 2 := by
    have h : inner ℂ (dw v) (dw v) = ((‖dw v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h, Complex.re_mul_ofReal]
  have e3 : (P.ω * (P.θ * (conj (bv v) * bv v))).re = (P.ω * P.θ).re * ‖bv v‖ ^ 2 := by
    rw [Complex.conj_mul', ← mul_assoc, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have hform : P.ω * inner ℂ (P.opT v) v = P.ω * inner ℂ (dw v) (dw v) +
      P.ω * inner ℂ (P.opM (fn v)) (fn v) + P.ω * (P.θ * (conj (bv v) * bv v)) := by
    rw [inner_H, dw_opT, fn_opT, bv_opT, map_mul, Complex.conj_conj]; ring
  rw [hform, Complex.add_re, Complex.add_re, e1, e3]
  have h1 := P.re_inner_opM (fn v)
  have h2 : P.cω * ‖dw v‖ ^ 2 ≤ P.ω.re * ‖dw v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right P.reω (sq_nonneg _)
  have h3 : P.cθ * ‖bv v‖ ^ 2 ≤ (P.ω * P.θ).re * ‖bv v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right P.coerθ (sq_nonneg _)
  linarith

/-- The coercivity constant `c = min(c_ω, c_W, c_θ)`. -/
noncomputable def cmin : ℝ := min P.cω (min P.cW P.cθ)

lemma cmin_pos : 0 < P.cmin := lt_min P.cω_pos (lt_min P.cW_pos P.cθ_pos)

lemma coercive (v : P.S.H) : P.cmin * ‖v‖ ^ 2 ≤ (P.ω * inner ℂ (P.opT v) v).re := by
  have h := P.re_form_ge v
  have e1 : P.cmin ≤ P.cω := min_le_left _ _
  have e2 : P.cmin ≤ P.cW := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : P.cmin ≤ P.cθ := (min_le_right _ _).trans (min_le_right _ _)
  rw [norm_H_sq]
  nlinarith [mul_le_mul_of_nonneg_right e1 (sq_nonneg ‖dw v‖),
    mul_le_mul_of_nonneg_right e2 (sq_nonneg ‖fn v‖),
    mul_le_mul_of_nonneg_right e3 (sq_nonneg ‖bv v‖)]

/-! ### The operator on `V` and the Green elements -/

/-- `A = Π_V T|_V`, so that `⟨Au, v⟩ = 𝔞(u, v)` on `V`. -/
noncomputable def opA : P.S.V →L[ℂ] P.S.V :=
  P.S.V.orthogonalProjectionOnto ∘L P.opT ∘L P.S.V.subtypeL

lemma inner_opA (u v : P.S.V) : inner ℂ (P.opA u) v = inner ℂ (P.opT u) (v : P.S.H) := by
  simp only [opA, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v _

lemma opA_coercive (v : P.S.V) : P.cmin * ‖v‖ ^ 2 ≤ (P.ω * inner ℂ (P.opA v) v).re := by
  rw [inner_opA]
  exact P.coercive v

lemma opA_bij : P.opA.ker = ⊥ ∧ P.opA.range = ⊤ := by
  have := @rotated_lax_milgram (P.S.V) _ _ _ P.opA P.ω P.normω.le P.cmin P.cmin_pos
  apply this
  intro v
  rw [inner_opA]
  exact P.coercive v

/-- **The Lax–Milgram isomorphism** `A : V ≃ V`. -/
noncomputable def laxMilgram : P.S.V ≃L[ℂ] P.S.V :=
  ContinuousLinearEquiv.ofBijective P.opA P.opA_bij.1 P.opA_bij.2

/-- **The Green element** `g_y = A⁻¹(Riesz(δ_y))`. -/
noncomputable def green (y : ℝ) : P.S.V :=
  P.laxMilgram.symm ((toDual ℂ P.S.V).symm (P.S.evL y))

/-- **The weak equation of the Green element**: `𝔞(g_y, v) = v(y)` for every `v ∈ V`. -/
theorem green_spec {y : ℝ} (hy : P.S.L ≤ y) (v : P.S.V) :
    inner ℂ (P.opT (P.green y)) (v : P.S.H) = rep (v : P.S.H) y := by
  rw [← inner_opA]
  have h : P.opA (P.green y) = (toDual ℂ P.S.V).symm (P.S.evL y) := by
    have := P.laxMilgram.apply_symm_apply ((toDual ℂ P.S.V).symm (P.S.evL y))
    exact this
  rw [h, toDual_symm_apply, evL_apply hy]

/-- **Uniqueness**: an element of `V` solving the weak equation is `g_y`. -/
theorem green_unique {y : ℝ} {u : P.S.V}
    (hu : ∀ v : P.S.V, inner ℂ (P.opT u) (v : P.S.H) = rep (v : P.S.H) y) (hy : P.S.L ≤ y) :
    u = P.green y := by
  have h0 : ∀ v : P.S.V, inner ℂ (P.opT ((u : P.S.H) - (P.green y : P.S.H))) (v : P.S.H) = 0 := by
    intro v
    rw [map_sub, inner_sub_left, hu v, P.green_spec hy v, sub_self]
  have h1 := P.coercive ((u : P.S.H) - (P.green y : P.S.H))
  have h2 := h0 (u - P.green y)
  rw [Submodule.coe_sub] at h2
  rw [h2, mul_zero, Complex.zero_re] at h1
  have h3 : ‖(u : P.S.H) - (P.green y : P.S.H)‖ = 0 := by
    have := P.cmin_pos
    have h4 : ‖(u : P.S.H) - (P.green y : P.S.H)‖ ^ 2 ≤ 0 := by
      by_contra hneg
      push Not at hneg
      linarith [mul_pos this hneg]
    nlinarith [norm_nonneg ((u : P.S.H) - (P.green y : P.S.H))]
  have := norm_eq_zero.mp h3
  exact Subtype.ext (sub_eq_zero.mp this)

lemma norm_components_le (v : P.S.H) : ‖dw v‖ ≤ ‖v‖ ∧ ‖fn v‖ ≤ ‖v‖ ∧ ‖bv v‖ ≤ ‖v‖ := by
  have h := norm_H_sq v
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩ <;>
  nlinarith [sq_nonneg ‖dw v‖, sq_nonneg ‖fn v‖, sq_nonneg ‖bv v‖]

/-- `|v(y)| ≤ (1 + √(y - L))‖v‖`. -/
lemma norm_rep_le_norm (v : P.S.H) {y : ℝ} (hy : P.S.L ≤ y) :
    ‖rep v y‖ ≤ (1 + √(y - P.S.L)) * ‖v‖ := by
  have h := norm_rep_le v hy
  obtain ⟨h1, -, h3⟩ := P.norm_components_le v
  have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (y - P.S.L))
  nlinarith

/-- **The size of the Green element**: `‖g_y‖ ≤ (1 + √(y - L))/c`. -/
theorem norm_green_le {y : ℝ} (hy : P.S.L ≤ y) :
    ‖(P.green y : P.S.H)‖ ≤ (1 + √(y - P.S.L)) / P.cmin := by
  have h1 := P.coercive (P.green y : P.S.H)
  rw [P.green_spec hy (P.green y)] at h1
  have h2 : (P.ω * rep (P.green y : P.S.H) y).re ≤ ‖rep (P.green y : P.S.H) y‖ := by
    calc (P.ω * rep (P.green y : P.S.H) y).re ≤ ‖P.ω * rep (P.green y : P.S.H) y‖ :=
          Complex.re_le_norm _
      _ = ‖rep (P.green y : P.S.H) y‖ := by rw [norm_mul, P.normω, one_mul]
  have h3 := P.norm_rep_le_norm (P.green y : P.S.H) hy
  rw [le_div_iff₀ P.cmin_pos]
  rcases (norm_nonneg (P.green y : P.S.H)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; positivity
  · have h4 : P.cmin * ‖(P.green y : P.S.H)‖ * ‖(P.green y : P.S.H)‖ ≤
        (1 + √(y - P.S.L)) * ‖(P.green y : P.S.H)‖ := by
      rw [mul_assoc, ← sq]; linarith
    have := le_of_mul_le_mul_right h4 hpos
    linarith

end Problem

end ThermoBlowup.SectorGreen
