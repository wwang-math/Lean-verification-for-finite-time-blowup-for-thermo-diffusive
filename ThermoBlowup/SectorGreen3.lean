/-
# Task F, part 9: the Green kernel, its symmetry and continuity (Theorem `nativesectorv4:green`)

* `tri_fubini`: `∫_L^t f(r)∫_L^r w = ∫_L^t w(s)∫_s^t f` for integrable `f, w` (Fubini on a
  triangle); consequences: `mem_V_of_ae` (an element whose function component is a.e. its
  continuous representative lies in `V`) and the product rule `prod_rule` for absolutely
  continuous functions given by integrals.
* `conjH`: complex conjugation, which preserves `V` (`conjH_mem`).
* `kernel y t := G(t, y) = conj(g_y(t))`: the Green kernel. It solves the weak equation
  `∫ ∂_tG(·,y) v' + ∫ W G(·,y) v + θ G(L,y) v(L) = v(y)` for every `v ∈ V` (`kernel_weak`),
  is **symmetric** `G(t, y) = G(y, t)` (`kernel_symm`, from the bilinear Green identity
  `form_conj_symm`), and is **continuous** on `[L, ∞)²` (`kernel_holder`, `continuousOn_kernel`).
-/
import ThermoBlowup.SectorGreen2

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.SectorGreen

/-! ### Fubini on a triangle -/

/-- **Fubini on a triangle**: `∫_L^t f(r)∫_L^r w = ∫_L^t w(s)∫_s^t f`. -/
theorem tri_fubini {L t : ℝ} (hLt : L ≤ t) {f w : ℝ → ℂ}
    (hf : IntegrableOn f (Ioc L t)) (hw : IntegrableOn w (Ioc L t)) :
    ∫ r in L..t, f r * ∫ s in L..r, w s = ∫ s in L..t, w s * ∫ r in s..t, f r := by
  set μ : Measure ℝ := volume.restrict (Ioc L t) with hμ
  set D : Set (ℝ × ℝ) := {p | p.2 ≤ p.1} with hD
  have hDm : MeasurableSet D := measurableSet_le measurable_snd measurable_fst
  set F : ℝ → ℝ → ℂ := fun r s => D.indicator (fun p => f p.1 * w p.2) (r, s) with hF
  have hint : Integrable (Function.uncurry F) (μ.prod μ) := by
    have h0 : Integrable (fun p : ℝ × ℝ => f p.1 * w p.2) (μ.prod μ) :=
      Integrable.mul_prod (μ := μ) (ν := μ) hf hw
    exact (h0.indicator hDm).congr (ae_of_all _ fun p => rfl)
  have hswap := integral_integral_swap hint
  -- the inner integrals
  have hL : ∀ r ∈ Ioc L t, ∫ s, F r s ∂μ = f r * ∫ s in L..r, w s := by
    intro r hr
    have e1 : (fun s => F r s) = (Iic r).indicator (fun s => f r * w s) := by
      funext s
      simp only [hF, hD, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iic]
    have e2 : Iic r ∩ Ioc L t = Ioc L r := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hr.2⟩
    rw [e1, integral_indicator measurableSet_Iic, integral_const_mul, hμ,
      Measure.restrict_restrict measurableSet_Iic, intervalIntegral.integral_of_le hr.1.le, e2]
  have hR : ∀ s ∈ Ioc L t, ∫ r, F r s ∂μ = w s * ∫ r in s..t, f r := by
    intro s hs
    have e1 : (fun r => F r s) = (Ici s).indicator (fun r => f r * w s) := by
      funext r
      simp only [hF, hD, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ici]
    rw [e1, integral_indicator measurableSet_Ici, integral_mul_const, hμ,
      Measure.restrict_restrict measurableSet_Ici, intervalIntegral.integral_of_le hs.2,
      mul_comm]
    congr 1
    have e2 : Ici s ∩ Ioc L t = Icc s t := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, lt_of_lt_of_le hs.1 h1, h3⟩
    rw [e2, integral_Icc_eq_integral_Ioc]
  have e3 : ∫ r, ∫ s, F r s ∂μ ∂μ = ∫ r in L..t, f r * ∫ s in L..r, w s := by
    rw [intervalIntegral.integral_of_le hLt, hμ]
    exact setIntegral_congr_fun measurableSet_Ioc hL
  have e4 : ∫ s, ∫ r, F r s ∂μ ∂μ = ∫ s in L..t, w s * ∫ r in s..t, f r := by
    rw [intervalIntegral.integral_of_le hLt, hμ]
    exact setIntegral_congr_fun measurableSet_Ioc hR
  rw [← e3, ← e4]
  exact hswap

/-- `∫_L^t ∫_L^r w dr = ∫_L^t (t - s)w(s)ds`. -/
lemma integral_primitive {L t : ℝ} (hLt : L ≤ t) {w : ℝ → ℂ} (hw : IntegrableOn w (Ioc L t)) :
    ∫ r in L..t, (∫ s in L..r, w s) = ∫ s in L..t, ((t - s : ℝ) : ℂ) * w s := by
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Ioc L t) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have := tri_fubini hLt h1 hw
  simp only [one_mul, intervalIntegral.integral_const] at this
  rw [this]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [Complex.real_smul, mul_one]
  ring

/-! ### Absolutely continuous calculus -/

/-- The product rule for functions given by integrals:
`∫_L^t (m'G + mw) = m(t)G(t) - m(L)G(L)`. -/
theorem prod_rule {L t : ℝ} (hLt : L ≤ t) {m m' G w : ℝ → ℂ}
    (hm : ∀ r ∈ Icc L t, m r = m L + ∫ s in L..r, m' s)
    (hG : ∀ r ∈ Icc L t, G r = G L + ∫ s in L..r, w s)
    (hm' : IntegrableOn m' (Ioc L t)) (hw : IntegrableOn w (Ioc L t))
    (hmc : ContinuousOn m (Icc L t)) (hGc : ContinuousOn G (Icc L t)) :
    ∫ r in L..t, (m' r * G r + m r * w r) = m t * G t - m L * G L := by
  have hm'I : IntervalIntegrable m' volume L t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hLt).mpr hm'
  have hwI : IntervalIntegrable w volume L t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hLt).mpr hw
  have hGc' : ContinuousOn G (uIcc L t) := by rwa [uIcc_of_le hLt]
  have hmc' : ContinuousOn m (uIcc L t) := by rwa [uIcc_of_le hLt]
  have h1 : IntervalIntegrable (fun r => m' r * G r) volume L t := hm'I.mul_continuousOn hGc'
  have h2 : IntervalIntegrable (fun r => m r * w r) volume L t := hwI.continuousOn_mul hmc'
  rw [intervalIntegral.integral_add h1 h2]
  -- `∫ m' G = G(L)∫ m' + ∫ m'(r) ∫_L^r w`
  have hprim : IntervalIntegrable (fun r => m' r * ∫ s in L..r, w s) volume L t := by
    have hc : ContinuousOn (fun r => ∫ s in L..r, w s) (uIcc L t) :=
      intervalIntegral.continuousOn_primitive_interval' (hwI) (by
        rw [uIcc_of_le hLt]; exact left_mem_Icc.mpr hLt)
    exact hm'I.mul_continuousOn hc
  have e1 : ∫ r in L..t, m' r * G r =
      G L * (∫ r in L..t, m' r) + ∫ r in L..t, m' r * ∫ s in L..r, w s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hm'I.const_mul _) hprim]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hLt] at hr
    rw [hG r hr]
    ring
  have e2 : ∫ r in L..t, m' r * ∫ s in L..r, w s = ∫ s in L..t, w s * (m t - m s) := by
    rw [tri_fubini hLt hm' hw]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hLt] at hs
    rw [hm t ⟨hLt, le_rfl⟩, hm s hs, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left hm'I
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
          (hm'.mono_set (Ioc_subset_Ioc_right hs.2)))]
  have hws : IntervalIntegrable (fun s => w s * m s) volume L t := hwI.mul_continuousOn hmc'
  have e3 : ∫ s in L..t, w s * (m t - m s) = m t * (∫ s in L..t, w s) - ∫ s in L..t, m s * w s := by
    rw [← intervalIntegral.integral_const_mul]
    have : ∫ s in L..t, m s * w s = ∫ s in L..t, w s * m s :=
      intervalIntegral.integral_congr fun s _ => mul_comm _ _
    rw [this, ← intervalIntegral.integral_sub (hwI.const_mul _) hws]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  have hmt : ∫ r in L..t, m' r = m t - m L := by
    rw [hm t ⟨hLt, le_rfl⟩]; ring
  have hGt : ∫ s in L..t, w s = G t - G L := by
    rw [hG t ⟨hLt, le_rfl⟩]; ring
  rw [e1, e2, e3, hmt, hGt]
  ring

namespace Robin

variable {S : Robin}

/-- Interval integrals over `[s, t] ⊂ [L, ∞)` see only `μ₁`-a.e. classes. -/
lemma intervalIntegral_congr_μ₁ {f g : ℝ → ℂ} (h : f =ᵐ[S.μ₁] g) {s t : ℝ} (hs : S.L ≤ s)
    (hst : s ≤ t) : ∫ r in s..t, f r = ∫ r in s..t, g r := by
  refine intervalIntegral.integral_congr_ae ?_
  have h' := (ae_restrict_iff' measurableSet_Ioi).mp h
  filter_upwards [h'] with r hr hrI
  rw [uIoc_of_le hst] at hrI
  exact hr (lt_of_le_of_lt hs hrI.1)

lemma memLp_fn_μ₁ (U : Lp ℂ 2 S.μ₂) : MemLp (U : ℝ → ℂ) 2 S.μ₁ :=
  (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable U).mono_ac μ₁_ac)).mpr
    (integrable_fn_sq U).1

/-- **Membership in `V` from the representative**: if `U = c + ∫_L^· w` a.e., then
`(w, U, c) ∈ V`. -/
theorem mem_V_of_ae {v : S.H} (h : (fn v : ℝ → ℂ) =ᵐ[S.μ₁] rep v) : v ∈ S.V := by
  intro t ht
  rw [ell_apply ht, intervalIntegral_congr_μ₁ h le_rfl ht]
  have hw : IntegrableOn (dw v : ℝ → ℂ) (Ioc S.L t) := integrableOn_dw (dw v) t
  have e1 : ∫ r in S.L..t, rep v r =
      ((t - S.L : ℝ) : ℂ) * bv v + ∫ r in S.L..t, ∫ s in S.L..r, (dw v : ℝ → ℂ) s := by
    have hc : IntervalIntegrable (fun r => ∫ s in S.L..r, (dw v : ℝ → ℂ) s) volume S.L t := by
      refine ContinuousOn.intervalIntegrable ?_
      exact intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_dw (dw v) le_rfl ht) (by rw [uIcc_of_le ht]; exact left_mem_Icc.mpr ht)
    simp only [rep]
    rw [intervalIntegral.integral_add intervalIntegrable_const hc, intervalIntegral.integral_const,
      Complex.real_smul]
  rw [e1, integral_primitive ht hw]
  ring

/-! ### Complex conjugation on `V` -/

/-- Conjugation on `L²`. -/
noncomputable def conjLp {μ : Measure ℝ} (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (Lp.memLp f).star.toLp _

lemma conjLp_ae {μ : Measure ℝ} (f : Lp ℂ 2 μ) :
    ((conjLp f : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] fun t => conj ((f : ℝ → ℂ) t) := by
  filter_upwards [(Lp.memLp f).star.coeFn_toLp] with t ht
  rw [conjLp, ht]
  rfl

/-- **Conjugation** `(w, U, c) ↦ (w̄, Ū, c̄)`. -/
noncomputable def conjH (v : S.H) : S.H := trip (conjLp (dw v)) (conjLp (fn v)) (conj (bv v))

lemma rep_conjH (v : S.H) {t : ℝ} (ht : S.L ≤ t) : rep (conjH v) t = conj (rep v t) := by
  simp only [rep, conjH, dw_mk, bv_mk, map_add]
  congr 1
  rw [intervalIntegral_congr_μ₁ (conjLp_ae (dw v)) le_rfl ht, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht, integral_conj]

lemma conjH_mem {v : S.H} (hv : v ∈ S.V) : conjH v ∈ S.V := by
  refine mem_V_of_ae ?_
  have h1 : ((fn (conjH v) : Lp ℂ 2 S.μ₂) : ℝ → ℂ) =ᵐ[S.μ₁] fun t => conj ((fn v : ℝ → ℂ) t) :=
    μ₁_ac.ae_le (conjLp_ae (fn v))
  have h2 := fn_ae_rep hv
  have h3 : ∀ᵐ t ∂S.μ₁, S.L < t := by
    rw [μ₁, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun t ht => ht
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
  rw [ht1, ht2, rep_conjH v ht3.le]

end Robin

namespace Problem

open Robin

variable (P : Problem)

/-- **The bilinear Green identity**: `𝔞(u, v̄) = 𝔞(v, ū)`. -/
theorem form_conj_symm (u v : P.S.H) :
    inner ℂ (P.opT u) (conjH v) = inner ℂ (P.opT v) (conjH u) := by
  have key : ∀ u v : P.S.H, inner ℂ (P.opT u) (conjH v) =
      (∫ t, conj ((dw u : ℝ → ℂ) t) * conj ((dw v : ℝ → ℂ) t) ∂P.S.μ₁) +
      (∫ t, P.W t * (conj ((fn u : ℝ → ℂ) t) * conj ((fn v : ℝ → ℂ) t)) ∂P.S.μ₁) +
        P.θ * (conj (bv u) * conj (bv v)) := by
    intro u v
    rw [form_eq]
    simp only [conjH, dw_mk, fn_mk, bv_mk]
    congr 2
    · rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [conjLp_ae (dw v)] with t ht
      rw [RCLike.inner_apply', ht]
    · refine integral_congr_ae ?_
      filter_upwards [μ₁_ac.ae_le (conjLp_ae (fn v))] with t ht
      rw [ht]
  rw [key u v, key v u]
  congr 1
  · congr 1
    · exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
    · exact integral_congr_ae (ae_of_all _ fun t => by simp only; ring)
  · ring

/-- **The Green kernel** `G(t, y) = conj(g_y(t))`. -/
noncomputable def kernel (t y : ℝ) : ℂ := conj (rep (P.green y : P.S.H) t)

/-- `G(t, y) - G(s, y) = ∫_s^t ∂_rG(r, y)dr` with `∂_rG(·, y) = conj(g_y')`. -/
lemma kernel_sub {y s t : ℝ} (hs : P.S.L ≤ s) (hst : s ≤ t) :
    P.kernel t y - P.kernel s y = ∫ r in s..t, conj ((dw (P.green y : P.S.H) : ℝ → ℂ) r) := by
  rw [kernel, kernel, ← map_sub, rep_sub hs hst, intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_of_le hst, integral_conj]

/-- `G(L, y) = conj(g_y(L))` is the boundary value. -/
lemma kernel_L (y : ℝ) : P.kernel P.S.L y = conj (bv (P.green y : P.S.H)) := by
  rw [kernel, rep_L]

/-- **The weak equation of the kernel**: for every `v ∈ V`,
`∫ ∂_tG(·,y) v' + ∫ W G(·,y) v + θ G(L,y) v(L) = v(y)`, i.e. `-∂²G + WG = δ_y`,
`∂_tG(L, y) = θG(L, y)`. -/
theorem kernel_weak {y : ℝ} (hy : P.S.L ≤ y) (v : P.S.V) :
    (∫ t, conj ((dw (P.green y : P.S.H) : ℝ → ℂ) t) * (dw (v : P.S.H) : ℝ → ℂ) t ∂P.S.μ₁) +
      (∫ t, P.W t * (P.kernel t y * (fn (v : P.S.H) : ℝ → ℂ) t) ∂P.S.μ₁) +
        P.θ * (P.kernel P.S.L y * bv (v : P.S.H)) = rep (v : P.S.H) y := by
  rw [← P.green_spec hy v, form_eq, kernel_L]
  congr 2
  · rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun t => by simp only [RCLike.inner_apply'])
  · refine integral_congr_ae ?_
    have h1 := fn_ae_rep (P.green y).2
    have h3 : ∀ᵐ t ∂P.S.μ₁, P.S.L < t := by
      rw [μ₁, ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun t ht => ht
    filter_upwards [h1, h3] with t ht _
    rw [ht, kernel]

/-- **Symmetry of the Green kernel** under transposition. -/
theorem kernel_symm {t y : ℝ} (ht : P.S.L ≤ t) (hy : P.S.L ≤ y) : P.kernel t y = P.kernel y t := by
  have h1 := P.green_spec hy ⟨conjH (P.green t : P.S.H), conjH_mem (P.green t).2⟩
  have h2 := P.green_spec ht ⟨conjH (P.green y : P.S.H), conjH_mem (P.green y).2⟩
  simp only at h1 h2
  rw [rep_conjH _ hy] at h1
  rw [rep_conjH _ ht] at h2
  have h3 := P.form_conj_symm (P.green y : P.S.H) (P.green t : P.S.H)
  rw [h1, h2] at h3
  rw [kernel, kernel]
  exact h3.symm

/-- `|G(t, y) - G(s, y)| ≤ √(t - s)‖g_y‖`. -/
lemma norm_kernel_sub_le {y s t : ℝ} (hs : P.S.L ≤ s) (hst : s ≤ t) :
    ‖P.kernel t y - P.kernel s y‖ ≤ √(t - s) * ‖(P.green y : P.S.H)‖ := by
  rw [kernel, kernel, ← map_sub, Complex.norm_conj]
  exact (norm_rep_sub_le _ hs hst).trans (mul_le_mul_of_nonneg_left
    (P.norm_components_le _).1 (Real.sqrt_nonneg _))

lemma norm_kernel_sub_le' {y s t T : ℝ} (hs : P.S.L ≤ s) (ht : P.S.L ≤ t) (hy : P.S.L ≤ y)
    (hyT : y ≤ T) : ‖P.kernel t y - P.kernel s y‖ ≤
      √|t - s| * ((1 + √(T - P.S.L)) / P.cmin) := by
  have hg : ‖(P.green y : P.S.H)‖ ≤ (1 + √(T - P.S.L)) / P.cmin :=
    (P.norm_green_le hy).trans (div_le_div_of_nonneg_right (by
      gcongr) P.cmin_pos.le)
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact (P.norm_kernel_sub_le hs hst).trans (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _))
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts), norm_sub_rev]
    exact (P.norm_kernel_sub_le ht hts).trans (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _))

/-- **Hölder continuity of the Green kernel** on `[L, T]²`:
`|G(t, y) - G(t', y')| ≤ (√|t - t'| + √|y - y'|)(1 + √(T - L))/c`. -/
theorem kernel_holder {T t t' y y' : ℝ} (ht : t ∈ Icc P.S.L T) (ht' : t' ∈ Icc P.S.L T)
    (hy : y ∈ Icc P.S.L T) (hy' : y' ∈ Icc P.S.L T) :
    ‖P.kernel t y - P.kernel t' y'‖ ≤
      (√|t - t'| + √|y - y'|) * ((1 + √(T - P.S.L)) / P.cmin) := by
  have h1 := P.norm_kernel_sub_le' ht'.1 ht.1 hy.1 hy.2 (s := t') (t := t)
  have h2 : ‖P.kernel t' y - P.kernel t' y'‖ ≤ √|y - y'| * ((1 + √(T - P.S.L)) / P.cmin) := by
    rw [P.kernel_symm ht'.1 hy.1, P.kernel_symm ht'.1 hy'.1]
    exact P.norm_kernel_sub_le' hy'.1 hy.1 ht'.1 ht'.2
  calc ‖P.kernel t y - P.kernel t' y'‖ =
        ‖(P.kernel t y - P.kernel t' y) + (P.kernel t' y - P.kernel t' y')‖ := by ring_nf
    _ ≤ ‖P.kernel t y - P.kernel t' y‖ + ‖P.kernel t' y - P.kernel t' y'‖ := norm_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2

/-- **Continuity of the Green kernel** on `[L, ∞)²`. -/
theorem continuousOn_kernel :
    ContinuousOn (fun p : ℝ × ℝ => P.kernel p.1 p.2) (Ici P.S.L ×ˢ Ici P.S.L) := by
  intro p hp
  obtain ⟨hp1, hp2⟩ := hp
  set T := max p.1 p.2 + 1
  set K := (1 + √(T - P.S.L)) / P.cmin
  have hK : 0 ≤ K := div_nonneg (by positivity) P.cmin_pos.le
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- choose `δ` with `2√δ K < ε`
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, 2 * √δ * K < ε := by
    have hc : ContinuousAt (fun δ : ℝ => 2 * √δ * K) 0 := by fun_prop
    have := (Metric.continuousAt_iff.mp hc) ε hε
    obtain ⟨η, hη, hηε⟩ := this
    refine ⟨η / 2, by positivity, ?_⟩
    have h := hηε (x := η / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    simp only [Real.sqrt_zero, mul_zero, zero_mul, Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  refine ⟨min δ 1, lt_min hδ0 one_pos, fun q hq hqd => ?_⟩
  obtain ⟨hq1, hq2⟩ := hq
  have hqd' : max (dist q.1 p.1) (dist q.2 p.2) < min δ 1 := by rw [← Prod.dist_eq]; exact hqd
  have hd1 : |q.1 - p.1| < min δ 1 := by
    rw [← Real.dist_eq]; exact lt_of_le_of_lt (le_max_left _ _) hqd'
  have hd2 : |q.2 - p.2| < min δ 1 := by
    rw [← Real.dist_eq]; exact lt_of_le_of_lt (le_max_right _ _) hqd'
  have hm1 : p.1 ≤ max p.1 p.2 := le_max_left _ _
  have hm2 : p.2 ≤ max p.1 p.2 := le_max_right _ _
  have hq1T : q.1 ∈ Icc P.S.L T := ⟨hq1, by
    have := (abs_lt.mp (lt_of_lt_of_le hd1 (min_le_right _ _))).2; linarith⟩
  have hq2T : q.2 ∈ Icc P.S.L T := ⟨hq2, by
    have := (abs_lt.mp (lt_of_lt_of_le hd2 (min_le_right _ _))).2; linarith⟩
  have hp1T : p.1 ∈ Icc P.S.L T := ⟨hp1, by linarith⟩
  have hp2T : p.2 ∈ Icc P.S.L T := ⟨hp2, by linarith⟩
  have h := P.kernel_holder hq1T hp1T hq2T hp2T
  rw [dist_eq_norm]
  refine lt_of_le_of_lt h ?_
  have s1 : √|q.1 - p.1| ≤ √δ := Real.sqrt_le_sqrt (lt_of_lt_of_le hd1 (min_le_left _ _)).le
  have s2 : √|q.2 - p.2| ≤ √δ := Real.sqrt_le_sqrt (lt_of_lt_of_le hd2 (min_le_left _ _)).le
  calc (√|q.1 - p.1| + √|q.2 - p.2|) * K ≤ (√δ + √δ) * K :=
        mul_le_mul_of_nonneg_right (add_le_add s1 s2) hK
    _ = 2 * √δ * K := by ring
    _ < ε := hδ

end Problem

end ThermoBlowup.SectorGreen
