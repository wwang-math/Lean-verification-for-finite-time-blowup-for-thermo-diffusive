/-
# Theorem `fuelv4:theorem`, Step 4: equality of the spectra on `X_ν` and `X`

The common space `X = L²((0, ∞), e^{-ax²/2})` is contained in the natural space
`X_ν = L²((0, ∞), e^{-ax²/(2ν)})` (`m_ν ≤ m`). For the Hermite realizations `T_m` on `X` and `T_ν`
on `X_ν` of `T = ν∂² - ax∂ + V`:
* **domain inclusion**: `w ∈ D(T_m)` implies `w ∈ D(T_ν)` and `T_νw = T_mw`. The paper uses the
  maximal-domain characterization; here the pairing `⟨w, T_νhₙ⟩_{X_ν} = ⟨T_mw, hₙ⟩_{X_ν}` against the
  natural Hermite functions (symmetric integration by parts in the natural weight, moved to `X` by
  `g ↦ gm_ν/m`) and the self-adjointness of `T_ν` (`1 - T_ν` is onto) give the same conclusion;
* every common eigenvalue is a natural eigenvalue, and conversely (Step 3, `FuelTail.lean`);
* every common eigenvalue is geometrically and algebraically simple (no Jordan chains);
* by compactness of the resolvents and the Fredholm alternative, `z - T` is bijective on either
  space exactly when `z` is not an eigenvalue: the two spectra coincide.
-/
import ThermoBlowup.FuelTail

open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ThermoBlowup

/-! ### The inclusion `X ⊂ X_ν` -/

section Incl

variable {a b : ℝ}

lemma ouMeasure_anti (hab : a ≤ b) : ouMeasure b ≤ ouMeasure a := by
  unfold ouMeasure
  refine withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
  unfold ouW
  exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hab (sq_nonneg x)])

lemma memLp_incl (hab : a ≤ b) (w : Lp ℂ 2 (ouMeasure a)) :
    MemLp (w : ℝ → ℂ) 2 (ouMeasure b) := (Lp.memLp w).mono_measure (ouMeasure_anti hab)

/-- **The inclusion `X ⊂ X_ν`** (`m_ν ≤ m`). -/
noncomputable def incl (hab : a ≤ b) (w : Lp ℂ 2 (ouMeasure a)) : Lp ℂ 2 (ouMeasure b) :=
  (memLp_incl hab w).toLp _

lemma incl_ae (hab : a ≤ b) (w : Lp ℂ 2 (ouMeasure a)) :
    (incl hab w : ℝ → ℂ) =ᵐ[ouMeasure b] (w : ℝ → ℂ) := (memLp_incl hab w).coeFn_toLp

lemma ac_of_le (hab : a ≤ b) : ouMeasure b ≪ ouMeasure a :=
  Measure.absolutelyContinuous_of_le (ouMeasure_anti hab)

lemma incl_add (hab : a ≤ b) (w v : Lp ℂ 2 (ouMeasure a)) :
    incl hab (w + v) = incl hab w + incl hab v := by
  apply Lp.ext
  filter_upwards [incl_ae hab (w + v), Lp.coeFn_add (incl hab w) (incl hab v), incl_ae hab w,
    incl_ae hab v, (ac_of_le hab).ae_le (Lp.coeFn_add w v)] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]

lemma incl_smul (hab : a ≤ b) (c : ℂ) (w : Lp ℂ 2 (ouMeasure a)) :
    incl hab (c • w) = c • incl hab w := by
  apply Lp.ext
  filter_upwards [incl_ae hab (c • w), Lp.coeFn_smul c (incl hab w), incl_ae hab w,
    (ac_of_le hab).ae_le (Lp.coeFn_smul c w)] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]

lemma incl_sub (hab : a ≤ b) (w v : Lp ℂ 2 (ouMeasure a)) :
    incl hab (w - v) = incl hab w - incl hab v := by
  rw [sub_eq_add_neg, incl_add, ← neg_one_smul ℂ v, incl_smul, neg_one_smul, ← sub_eq_add_neg]

/-- **The inclusion is injective**. -/
lemma incl_eq_zero (hab : a ≤ b) {w : Lp ℂ 2 (ouMeasure a)} (h : incl hab w = 0) : w = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero] at h ⊢
  have h1 : (w : ℝ → ℂ) =ᵐ[ouMeasure b] 0 := (incl_ae hab w).symm.trans h
  exact (ouMeasure_ac' a).ae_le ((ouMeasure_ac b).ae_le h1)

lemma incl_injective (hab : a ≤ b) {w v : Lp ℂ 2 (ouMeasure a)} (h : incl hab w = incl hab v) :
    w = v := by
  rw [← sub_eq_zero]
  exact incl_eq_zero hab (by rw [incl_sub, h, sub_self])

end Incl

/-! ### Change of weight in the inner product -/

section Weight

variable {a ν : ℝ}

/-- **`⟨f, g⟩_{X_ν} = ⟨f, gm_ν/m⟩_X`** for `f ∈ X` and a real `g`. -/
lemma inner_incl_toLp (hν : 0 < ν) (hab : a ≤ a / ν) (f : Lp ℂ 2 (ouMeasure a)) {g : ℝ → ℝ}
    (hg : MemLp g 2 (ouMeasure (a / ν))) (hg' : MemLp (nullFun a ν g) 2 (ouMeasure a)) :
    inner ℂ (incl hab f) ((memLp_complex hg).toLp _ : Lp ℂ 2 (ouMeasure (a / ν))) =
      inner ℂ f ((memLp_complex hg').toLp _ : Lp ℂ 2 (ouMeasure a)) := by
  rw [L2.inner_def, L2.inner_def, integral_ouMeasure, integral_ouMeasure]
  refine integral_congr_ae ?_
  filter_upwards [(ouMeasure_ac (a / ν)).ae_le (incl_ae hab f),
    (ouMeasure_ac (a / ν)).ae_le (memLp_complex hg).coeFn_toLp,
    (ouMeasure_ac a).ae_le (memLp_complex hg').coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply, Complex.real_smul, Complex.real_smul]
  have e := ouW_mul_nullFun (a := a) (f := g) hν x
  have e' : ((ouW (a / ν) x : ℝ) : ℂ) * (g x : ℂ) = (ouW a x : ℂ) * (nullFun a ν g x : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, e, mul_comm]
  calc ((ouW (a / ν) x : ℝ) : ℂ) * ((g x : ℂ) * (starRingEnd ℂ) ((f : ℝ → ℂ) x)) =
        (((ouW (a / ν) x : ℝ) : ℂ) * (g x : ℂ)) * (starRingEnd ℂ) ((f : ℝ → ℂ) x) := by ring
    _ = ((ouW a x : ℂ) * (nullFun a ν g x : ℂ)) * (starRingEnd ℂ) ((f : ℝ → ℂ) x) := by rw [e']
    _ = (ouW a x : ℂ) * ((nullFun a ν g x : ℂ) * (starRingEnd ℂ) ((f : ℝ → ℂ) x)) := by ring

end Weight

/-! ### The pairing with the natural Hermite functions -/

section Pairing

variable {a : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ}
  (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

/-- `T_νhₙ = (V - 2νbn)hₙ` for the natural Hermite function `hₙ` (`b = a/ν`). -/
noncomputable def natImg (a ν : ℝ) (V : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (V x - 2 * ν * (a / ν) * n) * hermFun (a / ν) n x

include hV hK in
lemma memLp_natImg (hb : 0 < a / ν) (n : ℕ) : MemLp (natImg a ν V n) 2 (ouMeasure (a / ν)) := by
  refine MemLp.of_le_mul (memLp_hermFun_real hb n)
    ((hV.sub measurable_const).mul (continuous_hermFun _ n).measurable).aestronglyMeasurable
    (c := K + |2 * ν * (a / ν) * n|) (ae_of_all _ fun x => ?_)
  rw [natImg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hK x])) (abs_nonneg _)

include ha in
/-- `gm_ν/m ∈ X` for a measurable `g` of polynomial growth. -/
lemma memLp_nullFun_of_growth (hν : 0 < ν) (hν1' : ν ≤ 1) {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} {k : ℕ} (hC : ∀ x, 0 < x → |f x| ≤ C * (1 + x) ^ k) :
    MemLp (nullFun a ν f) 2 (ouMeasure a) := by
  have hm : Measurable (nullFun a ν f) := by
    unfold nullFun
    exact (hf.mul (by fun_prop)).div (by fun_prop)
  exact memLp_of_poly_growth ha hm.aestronglyMeasurable
    (fun x hx => (abs_nullFun_le ha.le hν hν1' x).trans (hC x hx))

include ha hν1 hν2 hV hK in
lemma memLp_nullFun_natImg (hb : 0 < a / ν) (n : ℕ) :
    MemLp (nullFun a ν (natImg a ν V n)) 2 (ouMeasure a) := by
  obtain ⟨C, k, hC⟩ := (hermClassical hb n).growth
  refine memLp_nullFun_of_growth ha (by linarith) hν2
    ((hV.sub measurable_const).mul (continuous_hermFun _ n).measurable)
    (C := (K + |2 * ν * (a / ν) * n|) * C) (k := k) fun x hx => ?_
  have hK' : 0 ≤ K + |2 * ν * (a / ν) * n| := by
    have := abs_nonneg (V 0); linarith [hK 0, abs_nonneg (2 * ν * (a / ν) * n)]
  rw [natImg, abs_mul]
  calc |V x - 2 * ν * (a / ν) * n| * |hermFun (a / ν) n x| ≤
        (K + |2 * ν * (a / ν) * n|) * (C * (1 + x) ^ k) :=
        mul_le_mul ((abs_sub _ _).trans (by linarith [hK x])) (hC x hx).1 (abs_nonneg _) hK'
    _ = (K + |2 * ν * (a / ν) * n|) * C * (1 + x) ^ k := by ring

/-- The element `(T_νhₙ)m_ν/m` of `X`. -/
noncomputable def natImgH (hb : 0 < a / ν) (n : ℕ) : Lp ℂ 2 (ouMeasure a) :=
  (memLp_complex (memLp_nullFun_natImg ha hν1 hν2 hV hK hb n)).toLp _

/-- **The basis identity** `⟨hₙm_ν/m, T_mh_k^{(a)}⟩_X = ⟨(T_νhₙ)m_ν/m, h_k^{(a)}⟩_X`: symmetric
integration by parts in the natural weight. -/
theorem inner_nullFun_commonOp_basis (hb : 0 < a / ν) (n k : ℕ) :
    inner ℂ (nullH ha hν1 hν2 (hermClassical hb n))
        (commonOp ha hν1 hν2 V hV hK0 hK ⟨_, hermiteBasis_mem_ouDomain ha k⟩) =
      inner ℂ (natImgH ha hν1 hν2 hV hK hb n) (hermiteBasis ha k : Lp ℂ 2 (ouMeasure a)) := by
  have hν0 : 0 < ν := by linarith
  have hcn := hermClassical ha k
  have hcb := hermClassical hb n
  have hsub : (⟨hermiteBasis ha k, hermiteBasis_mem_ouDomain ha k⟩ : ouDomain ha) =
      ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ := Subtype.ext (hermClassical_toH ha k).symm
  rw [hsub, commonOp_classical_toLp, nullH,
    inner_toLp_real (memLp_nullFun ha hν0 hν2 hcb) (hcn.memLpT ha hV hK ν)]
  rw [← hermClassical_toH ha k, ClassicalNeumann.toH, natImgH,
    inner_toLp_real (memLp_nullFun_natImg ha hν1 hν2 hV hK hb n) (hcn.memLp0 ha)]
  congr 1
  have e1 : ∀ x, ouW a x * (nullFun a ν (hermFun (a / ν) n) x * (ν * hermDeriv2 a k x -
      a * x * hermDeriv a k x + V x * hermFun a k x)) =
      ν * (ouW (a / ν) x * ((hermDeriv2 a k x - a / ν * x * hermDeriv a k x) *
        hermFun (a / ν) n x)) + ouW (a / ν) x * ((V x * hermFun (a / ν) n x) * hermFun a k x) := by
    intro x
    rw [← mul_assoc, ouW_mul_nullFun hν0]
    field_simp
  have e2 : ∀ x, ouW a x * (nullFun a ν (natImg a ν V n) x * hermFun a k x) =
      ν * (ouW (a / ν) x * (hermFun a k x * (hermDeriv2 (a / ν) n x -
        a / ν * x * hermDeriv (a / ν) n x))) +
        ouW (a / ν) x * ((V x * hermFun (a / ν) n x) * hermFun a k x) := by
    intro x
    rw [← mul_assoc, ouW_mul_nullFun hν0, natImg, hermFun_ou hb.le n x]
    field_simp
    ring
  simp_rw [e1, e2]
  have i1 := integrableOn_ouW_mul_of_memLp hb (hcn.memLpOU hb) (hcb.memLp0 hb)
  have i2 := integrableOn_ouW_mul_of_memLp hb (hcb.memLpV hb hV hK) (hcn.memLp0 hb)
  have i3 := integrableOn_ouW_mul_of_memLp hb (hcn.memLp0 hb) (hcb.memLpOU hb)
  rw [integral_add (i1.const_mul ν) i2, integral_add (i3.const_mul ν) i2, integral_const_mul,
    integral_const_mul, hcn.ibp_symm hb hcb]

/-- **The pairing on the whole common domain**: `⟨hₙm_ν/m, T_mw⟩_X = ⟨(T_νhₙ)m_ν/m, w⟩_X`. -/
theorem inner_nullFun_commonOp (hb : 0 < a / ν) (n : ℕ) (w : ouDomain ha) :
    inner ℂ (nullH ha hν1 hν2 (hermClassical hb n)) (commonOp ha hν1 hν2 V hV hK0 hK w) =
      inner ℂ (natImgH ha hν1 hν2 hV hK hb n) (w : Lp ℂ 2 (ouMeasure a)) := by
  have h1 := hasSum_inner_commonOp ha hν1 hν2 V hV hK0 hK (nullH ha hν1 hν2 (hermClassical hb n)) w
  have h2 := ((hermiteBasis ha).hasSum_repr (w : Lp ℂ 2 (ouMeasure a))).mapL
    (innerSL ℂ (natImgH ha hν1 hν2 hV hK hb n))
  simp only [innerSL_apply_apply, inner_smul_right] at h2
  simp_rw [inner_nullFun_commonOp_basis ha hν1 hν2 hV hK0 hK hb n] at h1
  exact h1.unique h2

/-- `T_νhₙ` as a real function. -/
lemma fuelOp_hermite (hb : 0 < a / ν) (n : ℕ) :
    fuelOp hb ν V hV hK0 hK ⟨_, hermiteBasis_mem_ouDomain hb n⟩ =
      (memLp_complex (memLp_natImg hV hK hb n)).toLp _ := by
  rw [fuelOp, ouGen_hermite, smul_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (((ν : ℂ) * -(2 * ((a / ν : ℝ) : ℂ) * (n : ℂ))) • hermiteBasis hb n)
      (mulOp V hV hK0 hK (hermiteBasis hb n)),
    Lp.coeFn_smul ((ν : ℂ) * -(2 * ((a / ν : ℝ) : ℂ) * (n : ℂ)))
      (hermiteBasis hb n : Lp ℂ 2 (ouMeasure (a / ν))),
    mulOp_ae V hV hK0 hK (hermiteBasis hb n : Lp ℂ 2 (ouMeasure (a / ν))),
    hermiteBasis_apply hb n, (memLp_complex (memLp_natImg hV hK hb n)).coeFn_toLp]
    with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, natImg, smul_eq_mul]
  push_cast; ring

end Pairing

/-! ### The domain inclusion `D(T_m) ⊂ D(T_ν)` -/

section Inclusion

variable {a : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ}
  (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

/-- **The natural pairing on the Hermite functions**:
`⟨w, T_νhₙ⟩_{X_ν} = ⟨T_mw, hₙ⟩_{X_ν}` for `w ∈ D(T_m)`. -/
theorem inner_incl_fuelOp_basis (hb : 0 < a / ν) (hab : a ≤ a / ν) (w : ouDomain ha) (n : ℕ) :
    inner ℂ (incl hab (w : Lp ℂ 2 (ouMeasure a)))
        (fuelOp hb ν V hV hK0 hK ⟨_, hermiteBasis_mem_ouDomain hb n⟩) =
      inner ℂ (incl hab (commonOp ha hν1 hν2 V hV hK0 hK w))
        (hermiteBasis hb n : Lp ℂ 2 (ouMeasure (a / ν))) := by
  have hν0 : 0 < ν := by linarith
  have hcb := hermClassical hb n
  rw [fuelOp_hermite, inner_incl_toLp hν0 hab _ (memLp_natImg hV hK hb n)
    (memLp_nullFun_natImg ha hν1 hν2 hV hK hb n)]
  rw [← hermClassical_toH hb n, ClassicalNeumann.toH,
    inner_incl_toLp hν0 hab _ (hcb.memLp0 hb) (memLp_nullFun ha hν0 hν2 hcb)]
  rw [← inner_conj_symm (commonOp ha hν1 hν2 V hV hK0 hK w)]
  have h := inner_nullFun_commonOp ha hν1 hν2 hV hK0 hK hb n w
  rw [nullH] at h
  rw [h, inner_conj_symm]
  rfl

omit ha hν1 hν2 in
/-- `⟨x, T_νv⟩ = ∑ₙ cₙ⟨x, T_νhₙ⟩` on the natural Hermite domain. -/
theorem hasSum_inner_fuelOp {b : ℝ} (hb : 0 < b) (x : Lp ℂ 2 (ouMeasure b)) (v : ouDomain hb) :
    HasSum (fun n => ((hermiteBasis hb).repr (v : Lp ℂ 2 (ouMeasure b)) : ℕ → ℂ) n *
      inner ℂ x (fuelOp hb ν V hV hK0 hK ⟨_, hermiteBasis_mem_ouDomain hb n⟩))
      (inner ℂ x (fuelOp hb ν V hV hK0 hK v)) := by
  have h1 := ((hermiteBasis hb).hasSum_repr (ouGen hb v)).mapL (innerSL ℂ x)
  have h2 := ((hermiteBasis hb).hasSum_repr (v : Lp ℂ 2 (ouMeasure b))).mapL
    ((innerSL ℂ x).comp (mulOp V hV hK0 hK))
  have h3 := (h1.mul_left (ν : ℂ)).add h2
  have e : inner ℂ x (fuelOp hb ν V hV hK0 hK v) = (ν : ℂ) * (innerSL ℂ x) (ouGen hb v) +
      ((innerSL ℂ x).comp (mulOp V hV hK0 hK)) (v : Lp ℂ 2 (ouMeasure b)) := by
    simp only [fuelOp, inner_add_right, inner_smul_right, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
  rw [e]
  convert h3 using 1
  funext n
  simp only [fuelOp, ouGen_hermite, map_smul, inner_add_right, inner_smul_right,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, repr_ouGen, smul_eq_mul]
  ring

/-- **The adjoint identity** `⟨w, T_νv⟩_{X_ν} = ⟨T_mw, v⟩_{X_ν}` for `w ∈ D(T_m)`, `v ∈ D(T_ν)`. -/
theorem adjoint_identity (hb : 0 < a / ν) (hab : a ≤ a / ν) (w : ouDomain ha) (v : ouDomain hb) :
    inner ℂ (incl hab (w : Lp ℂ 2 (ouMeasure a))) (fuelOp hb ν V hV hK0 hK v) =
      inner ℂ (incl hab (commonOp ha hν1 hν2 V hV hK0 hK w)) (v : Lp ℂ 2 (ouMeasure (a / ν))) := by
  have h1 := hasSum_inner_fuelOp hV hK0 hK hb (incl hab (w : Lp ℂ 2 (ouMeasure a))) v (ν := ν)
  have h2 := ((hermiteBasis hb).hasSum_repr (v : Lp ℂ 2 (ouMeasure (a / ν)))).mapL
    (innerSL ℂ (incl hab (commonOp ha hν1 hν2 V hV hK0 hK w)))
  simp only [innerSL_apply_apply, inner_smul_right] at h2
  simp_rw [inner_incl_fuelOp_basis ha hν1 hν2 hV hK0 hK hb hab w] at h1
  exact h1.unique h2

omit ha hν1 hν2 in
/-- **Self-adjointness of `T_ν`**: if `⟨x, T_νv⟩ = ⟨y, v⟩` for every `v ∈ D(T_ν)`, then
`x ∈ D(T_ν)` and `T_νx = y` (since `1 - T_ν` is onto and `T_ν` is symmetric). -/
theorem FuelHyp.mem_of_adjoint {b : ℝ} {hb : 0 < b} {μ : ℝ} {F : ouDomain hb}
    (H : FuelHyp hb ν V hV hK0 hK μ F) {x y : Lp ℂ 2 (ouMeasure b)}
    (h : ∀ v : ouDomain hb, inner ℂ x (fuelOp hb ν V hV hK0 hK v) = inner ℂ y (v : Lp ℂ 2 (ouMeasure b))) :
    ∃ v₀ : ouDomain hb, (v₀ : Lp ℂ 2 (ouMeasure b)) = x ∧ fuelOp hb ν V hV hK0 hK v₀ = y := by
  have hκ : 0 < (1 : ℂ).re + 2 * ν * b - μ := by
    simp only [Complex.one_re]; linarith [H.hgap, H.hμ0]
  obtain ⟨x', hx'⟩ := H.shift_surjective 1 one_ne_zero hκ (x - y)
  rw [fuelShift_apply, one_smul] at hx'
  have key : ∀ v : ouDomain hb, inner ℂ (x - (x' : Lp ℂ 2 (ouMeasure b)))
      ((v : Lp ℂ 2 (ouMeasure b)) - fuelOp hb ν V hV hK0 hK v) = 0 := by
    intro v
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h v, inner_fuelOp hb ν V hV hK0 hK x' v,
      ← inner_sub_left, ← inner_sub_left, ← inner_sub_left, hx']
    simp
  obtain ⟨v, hv⟩ := H.shift_surjective 1 one_ne_zero hκ (x - x')
  rw [fuelShift_apply, one_smul] at hv
  have h0 := key v
  rw [hv, inner_self_eq_zero, sub_eq_zero] at h0
  refine ⟨x', h0.symm, ?_⟩
  rw [h0] at hx'
  linear_combination (norm := module) -hx'

/-- **`D(T_m) ⊂ D(T_ν)` and `T_ν = T_m` there** (Step 4 of the proof of Theorem
`fuelv4:theorem`). -/
theorem common_domain_incl (hb : 0 < a / ν) (hab : a ≤ a / ν) {μ : ℝ} {F : ouDomain hb}
    (H : FuelHyp hb ν V hV hK0 hK μ F) (w : ouDomain ha) :
    ∃ v : ouDomain hb, (v : Lp ℂ 2 (ouMeasure (a / ν))) = incl hab (w : Lp ℂ 2 (ouMeasure a)) ∧
      fuelOp hb ν V hV hK0 hK v = incl hab (commonOp ha hν1 hν2 V hV hK0 hK w) :=
  H.mem_of_adjoint hV hK0 hK (adjoint_identity ha hν1 hν2 hV hK0 hK hb hab w)

end Inclusion

/-! ### The Fredholm alternative for an operator with compact resolvent -/

section Fredholm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {D : Submodule ℂ E}

/-- **Compact resolvent and the Fredholm alternative**: if `R` is compact with `Rg ∈ D` and
`z₀Rg - T(Rg) = g` for every `g`, and `z ≠ z₀` is not an eigenvalue of `T`, then `z - T` maps `D`
onto `E`. -/
theorem surj_of_compact_resolvent (T : D → E) (R : E →L[ℂ] E) (hR : IsCompactOperator R) (z₀ : ℂ)
    (hRmem : ∀ g, R g ∈ D) (hRinv : ∀ g, z₀ • R g - T ⟨R g, hRmem g⟩ = g) (z : ℂ) (hz : z ≠ z₀)
    (hnot : ∀ u : D, T u = z • (u : E) → (u : E) = 0) :
    ∀ g, ∃ u : D, z • (u : E) - T u = g := by
  have hz' : z₀ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  set μ' : ℂ := (z₀ - z)⁻¹ with hμ'
  have hμ'0 : μ' ≠ 0 := inv_ne_zero hz'
  have hnoteig : ¬ Module.End.HasEigenvalue (R : Module.End ℂ E) μ' := by
    intro hev
    obtain ⟨g, hg⟩ := hev.exists_hasEigenvector
    have hRg : R g = μ' • g := hg.apply_eq_smul
    have hg' : g = (z₀ - z) • R g := by
      rw [hRg, smul_smul, hμ', mul_inv_cancel₀ hz', one_smul]
    have hT : T ⟨R g, hRmem g⟩ = z • R g := by
      have h1 := hRinv g
      calc T ⟨R g, hRmem g⟩ = z₀ • R g - g := by linear_combination (norm := module) (-1 : ℂ) • h1
        _ = z₀ • R g - (z₀ - z) • R g := by rw [← hg']
        _ = z • R g := by rw [sub_smul]; abel
    have h0 := hnot ⟨R g, hRmem g⟩ hT
    rw [show ((⟨R g, hRmem g⟩ : D) : E) = R g from rfl, hRg] at h0
    exact hg.2 ((smul_eq_zero.mp h0).resolve_left hμ'0)
  have hres := (IsCompactOperator.hasEigenvalue_or_mem_resolventSet hR hμ'0).resolve_left hnoteig
  rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at hres
  intro g
  obtain ⟨k, hk⟩ := hres.2 (-((z - z₀)⁻¹ • g))
  simp only [ContinuousLinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply] at hk
  refine ⟨⟨R k, hRmem k⟩, ?_⟩
  show z • R k - T ⟨R k, hRmem k⟩ = g
  have hTk : T ⟨R k, hRmem k⟩ = z₀ • R k - k := by
    linear_combination (norm := module) (-1 : ℂ) • hRinv k
  have hRk : R k = μ' • k + (z - z₀)⁻¹ • g := by
    linear_combination (norm := module) (-1 : ℂ) • hk
  rw [hTk, hRk]
  have e1 : (z - z₀) * μ' = -1 := by
    rw [hμ']; field_simp; ring
  have e2 : (z - z₀) * (z - z₀)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hz)
  calc z • (μ' • k + (z - z₀)⁻¹ • g) - (z₀ • (μ' • k + (z - z₀)⁻¹ • g) - k)
      = (z - z₀) • (μ' • k + (z - z₀)⁻¹ • g) + k := by rw [sub_smul]; abel
    _ = ((z - z₀) * μ') • k + ((z - z₀) * (z - z₀)⁻¹) • g + k := by
        rw [smul_add, smul_smul, smul_smul]
    _ = g := by rw [e1, e2, neg_one_smul, one_smul]; abel

end Fredholm

/-! ### A compact right inverse of `s - T_m` for large `s` -/

section LargeShift

local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

variable {a : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ}
  (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

/-- **A right inverse of `s - T_m` for large `s`** as a continuous linear map (the Neumann-series
construction of `commonOp_large_surj`: `Γ_s` composed with the inverses of `I + K_s` and
`I - M_VR₀`). -/
theorem commonOp_large_rightInv {s : ℝ} (hs : 0 < s) (hsK : 8 * K < s) :
    ∃ R : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a), ∃ hmem : ∀ g, R g ∈ ouDomain ha,
      ‖R‖ ≤ 8 / s ∧
      ∀ g, (s : ℂ) • R g - commonOp ha hν1 hν2 V hV hK0 hK ⟨R g, hmem g⟩ = g := by
  have hre : -(a / 8) ≤ ((s : ℂ)).re := by simp; linarith [ha]
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set Ks := kShift ha hν2 hs.le with hKs
  have hKn : ‖Ks‖ ≤ 1 / 2 := (norm_kShift_le ha hν2 hs.le).trans (by linarith)
  have hK1 : ‖-Ks‖ < 1 := by rw [norm_neg]; linarith
  set U := Units.oneSub (-Ks) hK1 with hU
  set Ui : ℓ² →L[ℂ] ℓ² := ((U⁻¹ : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hUi
  have hUUi : (1 + Ks) * Ui = 1 := by
    have := Units.mul_inv U
    rw [hU, Units.val_oneSub, sub_neg_eq_add] at this
    exact this
  set R0 : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
    (freeResolvent ha hre hs0).comp (hermOp ha Ui) with hR0
  have hR0n : ‖R0‖ ≤ 4 / s := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have h1 := norm_freeResolvent_le ha hre hs0
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at h1
    have h2 : ‖hermOp ha Ui y‖ ≤ 2 * ‖y‖ := by
      rw [hermOp_apply, LinearIsometryEquiv.norm_map]
      have := norm_unit_inv_apply_le Ks hKn hK1 ((hermiteBasis ha).repr y)
      rwa [LinearIsometryEquiv.norm_map] at this
    calc ‖R0 y‖ ≤ ‖freeResolvent ha hre hs0‖ * ‖hermOp ha Ui y‖ := by
          rw [hR0, ContinuousLinearMap.comp_apply]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 / s) * (2 * ‖y‖) := by
          apply mul_le_mul _ h2 (norm_nonneg _) (by positivity)
          rw [le_div_iff₀ hs]; linarith
      _ = 4 / s * ‖y‖ := by ring
  set M := mulOp V hV hK0 hK (μ := ouMeasure a) with hM
  have hMR : ‖M.comp R0‖ < 1 := by
    calc ‖M.comp R0‖ ≤ ‖M‖ * ‖R0‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * (4 / s) := mul_le_mul (norm_mulOp_le V hV hK0 hK) hR0n (norm_nonneg _) hK0
      _ < 1 := by rw [mul_div_assoc', div_lt_one hs]; linarith
  set W := Units.oneSub (M.comp R0) hMR with hW
  set Wi : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
    ((W⁻¹ : (Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))ˣ) :
      Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) with hWi
  have hMRh : ‖M.comp R0‖ ≤ 1 / 2 := by
    calc ‖M.comp R0‖ ≤ ‖M‖ * ‖R0‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * (4 / s) := mul_le_mul (norm_mulOp_le V hV hK0 hK) hR0n (norm_nonneg _) hK0
      _ ≤ 1 / 2 := by rw [mul_div_assoc', div_le_iff₀ hs]; linarith
  have hWi : ‖Wi‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
    have hy : Wi y - (M.comp R0) (Wi y) = y := by
      have h := congrArg (fun A : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) => A y)
        (Units.mul_inv W)
      simp only [hW, Units.val_oneSub, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at h
      exact h
    have h2 : ‖(M.comp R0) (Wi y)‖ ≤ 1 / 2 * ‖Wi y‖ :=
      ((M.comp R0).le_opNorm _).trans (mul_le_mul_of_nonneg_right hMRh (norm_nonneg _))
    have h3 : ‖Wi y‖ ≤ ‖y‖ + ‖(M.comp R0) (Wi y)‖ := by
      calc ‖Wi y‖ = ‖(Wi y - (M.comp R0) (Wi y)) + (M.comp R0) (Wi y)‖ := by
            rw [sub_add_cancel]
        _ ≤ _ := by rw [hy]; exact norm_add_le _ _
    linarith
  refine ⟨R0.comp Wi, fun g => freeResolvent_mem_ouDomain ha hre hs0 (hermOp ha Ui (Wi g)),
    ?_, fun g => ?_⟩
  · calc ‖R0.comp Wi‖ ≤ ‖R0‖ * ‖Wi‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (4 / s) * 2 := mul_le_mul hR0n hWi (norm_nonneg _) (by positivity)
      _ = 8 / s := by ring
  have hWw : Wi g - M (R0 (Wi g)) = g := by
    have h := congrArg (fun A : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) => A g)
      (Units.mul_inv W)
    simp only [hW, Units.val_oneSub, ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply] at h
    exact h
  have hid := shift_free_identity (ha := ha) (hν1 := hν1) (hν2 := hν2) hs hre hs0
    (hermOp ha Ui (Wi g))
  have hcomp : hermOp ha (1 + Ks) (hermOp ha Ui (Wi g)) = Wi g := by
    rw [hermOp_hermOp, hUUi, hermOp_one]
  show (s : ℂ) • freeResolvent ha hre hs0 (hermOp ha Ui (Wi g)) -
      commonOp ha hν1 hν2 V hV hK0 hK ⟨freeResolvent ha hre hs0 (hermOp ha Ui (Wi g)),
        freeResolvent_mem_ouDomain ha hre hs0 (hermOp ha Ui (Wi g))⟩ = g
  rw [commonOp]
  simp only []
  rw [show ∀ A B C : Lp ℂ 2 (ouMeasure a), A - (B + C) = (A - B) - C from fun A B C => by abel,
    hid, hcomp]
  exact hWw

/-- **The right inverse is compact** (it maps into the Hermite domain with `𝒜₁R` bounded). -/
theorem commonOp_compact_rightInv {s : ℝ} (hs : 0 < s) (hsK : 8 * K < s) :
    ∃ R : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a), ∃ hmem : ∀ g, R g ∈ ouDomain ha,
      IsCompactOperator R ∧ ‖R‖ ≤ 8 / s ∧
        ∀ g, (s : ℂ) • R g - commonOp ha hν1 hν2 V hV hK0 hK ⟨R g, hmem g⟩ = g := by
  obtain ⟨R, hmem, hRn, hR⟩ := commonOp_large_rightInv ha hν1 hν2 hV hK0 hK hs hsK
  refine ⟨R, hmem, ?_, hRn, hR⟩
  set Λ : ℓ² →L[ℂ] ℓ² := ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hΛ
  set Λi : ℓ² →L[ℂ] ℓ² := (((lamUnit hν1 hν2)⁻¹ : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hΛi
  refine isCompactOperator_of_domain ha R
    ((hermOp ha Λi).comp ((s : ℂ) • R - ContinuousLinearMap.id ℂ _ -
      (mulOp V hV hK0 hK).comp R)) hmem (fun g => ?_)
  have h1 := hR g
  rw [commonOp] at h1
  have hBA : ∀ x, hermOp ha Λi (hermOp ha Λ x) = x := by
    intro x
    rw [hermOp_hermOp, hΛi, hΛ, Units.inv_mul, hermOp_one]
  rw [solve_op (A := hermOp ha Λ) (B := hermOp ha Λi) hBA h1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  congr 1
  abel

end LargeShift

/-! ### Bijectivity of `z - T` off the eigenvalues -/

section Bijective

variable {a : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ}
  (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) {μ : ℝ}

/-- **The common realization**: `z - T_m` is a bijection `D(T_m) → X` exactly when `z` is not an
eigenvalue of `T_m` (compact resolvent and the Fredholm alternative). -/
theorem commonOp_bijective_iff (z : ℂ) :
    Function.Bijective (fun u : ouDomain ha =>
        z • (u : Lp ℂ 2 (ouMeasure a)) - commonOp ha hν1 hν2 V hV hK0 hK u) ↔
      ∀ u : ouDomain ha, commonOp ha hν1 hν2 V hV hK0 hK u = z • (u : Lp ℂ 2 (ouMeasure a)) →
        (u : Lp ℂ 2 (ouMeasure a)) = 0 := by
  constructor
  · intro hbij u hu
    have h1 : z • (u : Lp ℂ 2 (ouMeasure a)) - commonOp ha hν1 hν2 V hV hK0 hK u =
        z • ((0 : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) - commonOp ha hν1 hν2 V hV hK0 hK 0 := by
      rw [hu, sub_self, Submodule.coe_zero, smul_zero, show (0 : ouDomain ha) = (0 : ℂ) • 0 from
        (zero_smul ℂ _).symm, commonOp_smul, zero_smul, sub_zero]
    have := hbij.1 h1
    rw [this, Submodule.coe_zero]
  · intro hnot
    refine ⟨fun u v huv => ?_, fun g => ?_⟩
    · have h1 : commonOp ha hν1 hν2 V hV hK0 hK (u - v) = z • ((u - v : ouDomain ha) :
          Lp ℂ 2 (ouMeasure a)) := by
        have hs := commonOp_add ha hν1 hν2 V hV hK0 hK (u - v) v
        rw [sub_add_cancel] at hs
        have e : commonOp ha hν1 hν2 V hV hK0 hK (u - v) =
            commonOp ha hν1 hν2 V hV hK0 hK u - commonOp ha hν1 hν2 V hV hK0 hK v := by
          rw [hs]; abel
        rw [e, Submodule.coe_sub]
        simp only at huv
        linear_combination (norm := module) (-1 : ℂ) • huv
      have := hnot _ h1
      rw [Submodule.coe_sub, sub_eq_zero] at this
      exact Subtype.ext this
    · obtain ⟨R, hmem, hRc, -, hR⟩ := commonOp_compact_rightInv ha hν1 hν2 hV hK0 hK
        (s := 8 * K + 1) (by linarith) (by linarith)
      by_cases hz : z = ((8 * K + 1 : ℝ) : ℂ)
      · exact ⟨⟨R g, hmem g⟩, by rw [hz]; exact hR g⟩
      · exact surj_of_compact_resolvent (commonOp ha hν1 hν2 V hV hK0 hK) R hRc _ hmem hR z hz
          hnot g

omit ha hν1 hν2 in
/-- **The natural realization**: `z - T_ν` is a bijection `D(T_ν) → X_ν` exactly when `z` is not an
eigenvalue of `T_ν`. -/
theorem FuelHyp.bijective_iff {b : ℝ} {hb : 0 < b} {F : ouDomain hb}
    (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) :
    Function.Bijective (fun u : ouDomain hb =>
        z • (u : Lp ℂ 2 (ouMeasure b)) - fuelOp hb ν V hV hK0 hK u) ↔
      ∀ u : ouDomain hb, fuelOp hb ν V hV hK0 hK u = z • (u : Lp ℂ 2 (ouMeasure b)) →
        (u : Lp ℂ 2 (ouMeasure b)) = 0 := by
  constructor
  · intro hbij u hu
    have h1 : z • (u : Lp ℂ 2 (ouMeasure b)) - fuelOp hb ν V hV hK0 hK u =
        z • ((0 : ouDomain hb) : Lp ℂ 2 (ouMeasure b)) - fuelOp hb ν V hV hK0 hK 0 := by
      rw [hu, sub_self, Submodule.coe_zero, smul_zero, show (0 : ouDomain hb) = (0 : ℂ) • 0 from
        (zero_smul ℂ _).symm, fuelOp_smul, zero_smul, sub_zero]
    have := hbij.1 h1
    rw [this, Submodule.coe_zero]
  · intro hnot
    refine ⟨fun u v huv => ?_, fun g => ?_⟩
    · have h1 : fuelOp hb ν V hV hK0 hK (u - v) = z • ((u - v : ouDomain hb) :
          Lp ℂ 2 (ouMeasure b)) := by
        have hs := fuelOp_add hb ν V hV hK0 hK (u - v) v
        rw [sub_add_cancel] at hs
        have e : fuelOp hb ν V hV hK0 hK (u - v) =
            fuelOp hb ν V hV hK0 hK u - fuelOp hb ν V hV hK0 hK v := by
          rw [hs]; abel
        rw [e, Submodule.coe_sub]
        simp only at huv
        linear_combination (norm := module) (-1 : ℂ) • huv
      have := hnot _ h1
      rw [Submodule.coe_sub, sub_eq_zero] at this
      exact Subtype.ext this
    · have hκ : 0 < (1 : ℂ).re + 2 * ν * b - μ := by
        simp only [Complex.one_re]; linarith [H.hgap, H.hμ0]
      by_cases hz : z = 1
      · refine ⟨⟨_, H.resolvent_mem 1 one_ne_zero hκ g⟩, ?_⟩
        have := H.shift_resolvent 1 one_ne_zero hκ g
        rw [fuelShift_apply] at this
        rw [hz]; exact this
      · have hRinv : ∀ g, (1 : ℂ) • H.resolvent 1 one_ne_zero hκ g -
            fuelOp hb ν V hV hK0 hK ⟨_, H.resolvent_mem 1 one_ne_zero hκ g⟩ = g := fun g => by
          have := H.shift_resolvent 1 one_ne_zero hκ g
          rwa [fuelShift_apply] at this
        exact surj_of_compact_resolvent (fuelOp hb ν V hV hK0 hK) (H.resolvent 1 one_ne_zero hκ)
          (H.isCompactOperator_resolvent 1 one_ne_zero hκ) 1 (H.resolvent_mem 1 one_ne_zero hκ)
          hRinv z hz hnot g

end Bijective

/-! ### Equality of the spectra and simplicity in the common weight -/

section Spectra

variable {a : ℝ} {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ}
  {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}
  {hb : 0 < a / ν} {Fn : ouDomain hb}

lemma a_le_div (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) : a ≤ a / ν := by
  rw [le_div_iff₀ (by linarith)]; nlinarith

/-- **Every common eigenvector is a natural eigenvector** (the domain inclusion). -/
theorem common_eigen_natural (Hn : FuelHyp hb ν V hV hK0 hK μ Fn) (l : ℂ) (w : ouDomain ha)
    (hw : commonOp ha hν1 hν2 V hV hK0 hK w = l • (w : Lp ℂ 2 (ouMeasure a))) :
    ∃ v : ouDomain hb, (v : Lp ℂ 2 (ouMeasure (a / ν))) =
        incl (a_le_div ha hν1 hν2) (w : Lp ℂ 2 (ouMeasure a)) ∧
      fuelOp hb ν V hV hK0 hK v = l • (v : Lp ℂ 2 (ouMeasure (a / ν))) := by
  obtain ⟨v, hv, hTv⟩ := common_domain_incl ha hν1 hν2 hV hK0 hK hb (a_le_div ha hν1 hν2) Hn w
  refine ⟨v, hv, ?_⟩
  rw [hTv, hw, incl_smul, hv]

/-- **Every natural eigenvalue is a common eigenvalue** (Step 3, `natural_eigen_common`). -/
theorem natural_eigen_to_common (Hn : FuelHyp hb ν V hV hK0 hK μ Fn) (hVc : Continuous V) (l : ℂ)
    (u : ouDomain hb) (hu0 : (u : Lp ℂ 2 (ouMeasure (a / ν))) ≠ 0)
    (hu : fuelOp hb ν V hV hK0 hK u = l • (u : Lp ℂ 2 (ouMeasure (a / ν)))) :
    ∃ w : ouDomain ha, (w : Lp ℂ 2 (ouMeasure a)) ≠ 0 ∧
      commonOp ha hν1 hν2 V hV hK0 hK w = l • (w : Lp ℂ 2 (ouMeasure a)) := by
  have hν : 0 < ν := by linarith
  obtain ⟨him, -, -⟩ := Hn.eigen_real_simple l u hu0 hu
  have hlr : l = (l.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [hlr] at hu ⊢
  have hab : ν * (a / ν) = a := by field_simp
  obtain ⟨w, hw, -, hne⟩ := natural_eigen_common ha hν1 hν2 hab hVc l.re u hu
  exact ⟨w, hne hu0, hw⟩

/-- **The eigenvalues of `T_ν` on `X_ν` and of `T_m` on `X` coincide**. -/
theorem eigen_iff (Hn : FuelHyp hb ν V hV hK0 hK μ Fn) (hVc : Continuous V) (l : ℂ) :
    (∃ u : ouDomain hb, (u : Lp ℂ 2 (ouMeasure (a / ν))) ≠ 0 ∧
        fuelOp hb ν V hV hK0 hK u = l • (u : Lp ℂ 2 (ouMeasure (a / ν)))) ↔
      ∃ w : ouDomain ha, (w : Lp ℂ 2 (ouMeasure a)) ≠ 0 ∧
        commonOp ha hν1 hν2 V hV hK0 hK w = l • (w : Lp ℂ 2 (ouMeasure a)) := by
  constructor
  · rintro ⟨u, hu0, hu⟩
    exact natural_eigen_to_common (hν1 := hν1) (hν2 := hν2) (ha := ha) Hn hVc l u hu0 hu
  · rintro ⟨w, hw0, hw⟩
    obtain ⟨v, hv, hTv⟩ := common_eigen_natural Hn l w hw
    exact ⟨v, fun h => hw0 (incl_eq_zero _ (by rw [← hv]; exact h)), hTv⟩

/-- **Every common eigenvalue is geometrically simple**. -/
theorem common_eigen_simple (Hn : FuelHyp hb ν V hV hK0 hK μ Fn) (l : ℂ) (w₁ w₂ : ouDomain ha)
    (h1 : commonOp ha hν1 hν2 V hV hK0 hK w₁ = l • (w₁ : Lp ℂ 2 (ouMeasure a)))
    (h2 : commonOp ha hν1 hν2 V hV hK0 hK w₂ = l • (w₂ : Lp ℂ 2 (ouMeasure a)))
    (hne : (w₁ : Lp ℂ 2 (ouMeasure a)) ≠ 0) :
    ∃ c : ℂ, (w₂ : Lp ℂ 2 (ouMeasure a)) = c • (w₁ : Lp ℂ 2 (ouMeasure a)) := by
  obtain ⟨v₁, hv₁, hT₁⟩ := common_eigen_natural Hn l w₁ h1
  obtain ⟨v₂, hv₂, hT₂⟩ := common_eigen_natural Hn l w₂ h2
  have hv₁0 : (v₁ : Lp ℂ 2 (ouMeasure (a / ν))) ≠ 0 :=
    fun h => hne (incl_eq_zero _ (by rw [← hv₁]; exact h))
  obtain ⟨-, hsimp, -⟩ := Hn.eigen_real_simple l v₁ hv₁0 hT₁
  obtain ⟨c, hc⟩ := hsimp v₂ hT₂
  refine ⟨c, incl_injective (a_le_div ha hν1 hν2) ?_⟩
  rw [incl_smul, ← hv₁, ← hv₂, hc]

/-- **No Jordan chains in the common weight** (algebraic simplicity): if `T_mu = λu` and
`(T_m - λ)w = u`, then `u = 0`. -/
theorem common_no_jordan (Hn : FuelHyp hb ν V hV hK0 hK μ Fn) (l : ℂ) (u w : ouDomain ha)
    (hu : commonOp ha hν1 hν2 V hV hK0 hK u = l • (u : Lp ℂ 2 (ouMeasure a)))
    (hw : commonOp ha hν1 hν2 V hV hK0 hK w - l • (w : Lp ℂ 2 (ouMeasure a)) =
      (u : Lp ℂ 2 (ouMeasure a))) :
    (u : Lp ℂ 2 (ouMeasure a)) = 0 := by
  obtain ⟨vu, hvu, hTu⟩ := common_eigen_natural Hn l u hu
  obtain ⟨vw, hvw, hTw⟩ :=
    common_domain_incl ha hν1 hν2 hV hK0 hK hb (a_le_div ha hν1 hν2) Hn w
  by_contra hne
  have hvu0 : (vu : Lp ℂ 2 (ouMeasure (a / ν))) ≠ 0 :=
    fun h => hne (incl_eq_zero _ (by rw [← hvu]; exact h))
  obtain ⟨-, -, hnoj⟩ := Hn.eigen_real_simple l vu hvu0 hTu
  apply hnoj vw
  rw [hTw, hvw, hvu, ← incl_smul, ← incl_sub, hw]

/-- **The spectra of `T_ν` on `X_ν` and `T_m` on `X` coincide**: `z - T_m` is a bijection
`D(T_m) → X` if and only if `z - T_ν` is a bijection `D(T_ν) → X_ν`. -/
theorem spectrum_eq (Hn : FuelHyp hb ν V hV hK0 hK μ Fn) (hVc : Continuous V) (z : ℂ) :
    Function.Bijective (fun u : ouDomain ha =>
        z • (u : Lp ℂ 2 (ouMeasure a)) - commonOp ha hν1 hν2 V hV hK0 hK u) ↔
      Function.Bijective (fun u : ouDomain hb =>
        z • (u : Lp ℂ 2 (ouMeasure (a / ν))) - fuelOp hb ν V hV hK0 hK u) := by
  rw [commonOp_bijective_iff ha hν1 hν2 hV hK0 hK, Hn.bijective_iff]
  constructor
  · intro h u hu
    by_contra hne
    obtain ⟨w, hw0, hw⟩ := natural_eigen_to_common (hν1 := hν1) (hν2 := hν2) (ha := ha) Hn hVc z u
      hne hu
    exact hw0 (h w hw)
  · intro h w hw
    by_contra hne
    obtain ⟨v, hv, hTv⟩ := common_eigen_natural Hn z w hw
    have := h v hTv
    rw [hv] at this
    exact hne (incl_eq_zero _ this)

/-- **No scalar fuel pole other than zero in `|z| < 2a - μ`, in the common weight**. -/
theorem common_no_pole (Hn : FuelHyp hb ν V hV hK0 hK μ Fn) (hVc : Continuous V) (z : ℂ)
    (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * a - μ) :
    Function.Bijective (fun u : ouDomain ha =>
        z • (u : Lp ℂ 2 (ouMeasure a)) - commonOp ha hν1 hν2 V hV hK0 hK u) := by
  rw [spectrum_eq Hn hVc, Hn.bijective_iff]
  intro u hu
  by_contra hne
  have h := (fuelOp_eigen (hb := hb) (hV := hV) (hK0 := hK0) (hK := hK) Hn.hν.le Hn.hVμ Hn.hgap Fn
    Hn.hF Hn.hF0 u hne z hu).2.2 hz0
  have hν : 0 < ν := Hn.hν
  have e : 2 * ν * (a / ν) = 2 * a := by field_simp
  rw [e] at h
  have := Complex.abs_re_le_norm z
  rw [abs_le] at this
  linarith [this.1]

end Spectra

/-! ### Theorem `fuelv4:theorem`: the spectra on `X_ν` and `X` (packaged) -/

section Package

/-- **The conclusions of Theorem `fuelv4:theorem` on the two realizations** (Steps 3–4): the
eigenvalues of `T_ν` on `X_ν` and `T_m` on `X` coincide; `z - T_m` is bijective exactly when
`z - T_ν` is (equality of the spectra); every common eigenvalue is geometrically simple and has
no Jordan chain (algebraic multiplicity one); and `z - T_m` is bijective for `0 < |z| < 2a - μ`
(no scalar fuel pole other than zero in the common weight). -/
def SpectraConclusions {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hb : 0 < a / ν)
    (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (μ : ℝ) : Prop :=
  (∀ l : ℂ, (∃ u : ouDomain hb, (u : Lp ℂ 2 (ouMeasure (a / ν))) ≠ 0 ∧
      fuelOp hb ν V hV hK0 hK u = l • (u : Lp ℂ 2 (ouMeasure (a / ν)))) ↔
    ∃ w : ouDomain ha, (w : Lp ℂ 2 (ouMeasure a)) ≠ 0 ∧
      commonOp ha hν1 hν2 V hV hK0 hK w = l • (w : Lp ℂ 2 (ouMeasure a))) ∧
  (∀ z : ℂ, Function.Bijective (fun u : ouDomain ha =>
      z • (u : Lp ℂ 2 (ouMeasure a)) - commonOp ha hν1 hν2 V hV hK0 hK u) ↔
    Function.Bijective (fun u : ouDomain hb =>
      z • (u : Lp ℂ 2 (ouMeasure (a / ν))) - fuelOp hb ν V hV hK0 hK u)) ∧
  (∀ (l : ℂ) (w₁ w₂ : ouDomain ha),
    commonOp ha hν1 hν2 V hV hK0 hK w₁ = l • (w₁ : Lp ℂ 2 (ouMeasure a)) →
    commonOp ha hν1 hν2 V hV hK0 hK w₂ = l • (w₂ : Lp ℂ 2 (ouMeasure a)) →
    (w₁ : Lp ℂ 2 (ouMeasure a)) ≠ 0 →
      ∃ c : ℂ, (w₂ : Lp ℂ 2 (ouMeasure a)) = c • (w₁ : Lp ℂ 2 (ouMeasure a))) ∧
  (∀ (l : ℂ) (u w : ouDomain ha),
    commonOp ha hν1 hν2 V hV hK0 hK u = l • (u : Lp ℂ 2 (ouMeasure a)) →
    commonOp ha hν1 hν2 V hV hK0 hK w - l • (w : Lp ℂ 2 (ouMeasure a)) =
      (u : Lp ℂ 2 (ouMeasure a)) → (u : Lp ℂ 2 (ouMeasure a)) = 0) ∧
  (∀ z : ℂ, z ≠ 0 → ‖z‖ < 2 * a - μ → Function.Bijective (fun u : ouDomain ha =>
      z • (u : Lp ℂ 2 (ouMeasure a)) - commonOp ha hν1 hν2 V hV hK0 hK u))

/-- **Theorem `fuelv4:theorem`, Steps 3–4**, under the standing hypotheses of the natural space
and a continuous multiplier. -/
theorem FuelHyp.spectraConclusions {a ν : ℝ} {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1}
    {hb : 0 < a / ν} {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K}
    {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {Fn : ouDomain hb} (Hn : FuelHyp hb ν V hV hK0 hK μ Fn)
    (hVc : Continuous V) : SpectraConclusions ha hν1 hν2 hb V hV hK0 hK μ :=
  ⟨fun l => eigen_iff Hn hVc l, fun z => spectrum_eq Hn hVc z,
    fun l w₁ w₂ h1 h2 hne => common_eigen_simple Hn l w₁ w₂ h1 h2 hne,
    fun l u w hu hw => common_no_jordan Hn l u w hu hw,
    fun z hz0 hz => common_no_pole Hn hVc z hz0 hz⟩

variable {a ν μ KE : ℝ} {E f f₁ f₂ : ℝ → ℝ}

/-- **Theorem `fuelv4:theorem`, Steps 3–4, for a profile**: for a positive classical Neumann
solution `f` of `νf'' - axf' + (μ - E)f = 0` (`ν ∈ [1/2, 1]`, `0 ≤ μ < 2a`, `E` continuous with
`0 ≤ E ≤ K_E`), the realizations `T_ν` on `X_ν` and `T_m` on `X` of `ν∂² - ax∂ + μ - E` have the
same eigenvalues and the same spectrum, every common eigenvalue is algebraically simple, and
there is no pole of `(z - T_m)⁻¹` in `0 < |z| < 2a - μ`. -/
theorem fuelv4_spectra (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ : μ < 2 * a)
    (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x) (hEK : ∀ x, E x ≤ KE)
    (h : ClassicalNeumann f f₁ f₂)
    (hode : ∀ x, 0 < x → ν * f₂ x - a * x * f₁ x + (μ - E x) * f x = 0)
    (hpos : ∀ x, 0 < x → 0 < f x) :
    SpectraConclusions ha hν1 hν2 (div_pos ha (by linarith)) (fun x => μ - E x)
      (measurable_const.sub hEc.measurable) (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK) μ :=
  (fuelHyp_of_profile ha (by linarith) hμ0 hμ hEc.measurable hE0 hEK h hode hpos).spectraConclusions
    (continuous_const.sub hEc)

end Package

/-! ### The constructed family -/

section Family

variable {K K' : ℝ → ℝ → ℝ}

/-- **Theorem `fuelv4:theorem`, Steps 3–4, for the constructed family**: for every sufficiently
large `β`, uniformly in `ν ∈ [1/2, 1]`, the realizations of `ν∂² - ax∂ + μ - e^w` at the matching
zero on `X_ν` and on `X` have the same eigenvalues and the same spectrum, every common eigenvalue
is algebraically simple, and `(z - T_m)⁻¹` has no pole in `0 < |z| < 2a - μ`. -/
theorem fuelv4_spectra_family (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1)
        (hEc : Continuous (profE K K' β ν (mZero K K' β ν)))
        (KE : ℝ) (hEK : ∀ x, profE K K' β ν (mZero K K' β ν) x ≤ KE),
        SpectraConclusions ha hν.1 hν.2 (div_pos ha (by linarith [hν.1]))
          (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
            profE K K' β ν (mZero K K' β ν) x)
          (measurable_const.sub hEc.measurable) (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
          (fuel_V_bound (profE_nonneg K K' β ν _) hEK)
          (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨Cf, -, βF, hFa⟩ := Fa_family hF
  obtain ⟨βe, -, henv⟩ := core_envelope_family hF
  obtain ⟨βr, hr⟩ := react_sup_family hF
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βN, hN⟩ := mZero_neumann hF
  refine ⟨max (max (max βZ βA) (max βF βe)) (max (max βr βI) (max βN 16400)), ?_⟩
  intro β hβ ν hν
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβZ, hβA⟩, hβF, hβe⟩, ⟨hβr, hβI⟩, hβN, hβ16⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨ha, hEc, KE, hEK, hcn, hode, hpos, hμ0, hμ20⟩ :=
    profile_data_at hν (hA β hβA ν hν _ hy hy0) (hI β hβI ν hν) hy hβ16
      (fun x hx => ((henv β hβe ν hν).2 x hx).2) (fun x hx => ((hFa β hβF ν hν).1 x hx).1)
      (hr β hβr ν hν) (hN β hβN ν hν).1
  exact ⟨ha, hEc, KE, hEK, fuelv4_spectra ha hν.1 hν.2 hμ0.le (by linarith) hEc
    (profE_nonneg K K' β ν _) hEK hcn hode (fun x hx => hpos x hx.le)⟩

end Family

end ThermoBlowup
