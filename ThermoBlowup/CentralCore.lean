/-
Copyright (c) 2026. All rights reserved.

# The pinned central columns of the constructed family: pointwise bounds

* `l1_cold`, `temp_flux`: the exact thermal flux `m|v'| ≤ (|λ| + 4ε)T` on the cold side;
* `hot_Fa_values`: `|F_{a,u}| ≤ 5P^{1−B}(1 + x)^{1/4}`, `|F_{a,v}| ≤ 5` beyond a hot cut;
* `CentralBounds`, **`central_core_family`**: for the central columns `φ_s`, `φ_amp` (normalized by
  `‖φ_s‖ = 1`, `φ_{amp,u}(0) = 1`), `c = ℓφ` and `χ = φ − cF_a`: `|λ|, |c| ≤ N(a)/P`,
  `|φ|, |χ| ≤ N(a)(1 + x)^{1/2}`, `|χ| ≤ N(a)/P`, `|χ'| ≤ N(a)` on the strip, `m_ν|χ_u'| ≤ N(a)μ`,
  `m|χ_v'| ≤ N(a)/P` on the cold side, and the hot bounds (the pointwise part of
  `centralpinv4:theorem` and of `filteredprepv6:pinned`).
-/
import ThermoBlowup.CentralRaw
import ThermoBlowup.FrameRemainder

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.CentralCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol

/-! ### The thermal flux on the cold side -/

/-- `∫₀ˣ m|w| ≤ T` for `x ≤ 1` when `‖w‖ ≤ T`, `T ≥ 1`. -/
lemma l1_cold {a T x : ℝ} (ha : 0 < a) {w : Lp ℂ 2 (ouMeasure a)} (hw : w ∈ formDomain ha)
    (hT : 1 ≤ T) (hwT : ‖w‖ ≤ T) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ t in (0 : ℝ)..x, ouW a t * ‖ouRep ha w t‖ ≤ T := by
  obtain ⟨r, hr⟩ : ∃ r, r = ouRep ha w := ⟨_, rfl⟩
  have hrc : ContinuousOn r (Ici 0) := by rw [hr]; exact (ouRep_spec ha hw).1
  have hvL : MemLp r 2 (ouMeasure a) := by
    refine (Lp.memLp w).ae_eq ?_
    rw [hr]; exact (ouRep_spec ha hw).2.1
  have hi : IntegrableOn (fun x => ouW a x * ‖r x‖ ^ 2) (Ioi 0) :=
    integrableOn_ouW_mul (g := fun x => ‖r x‖ ^ 2) ha
      ((memLp_two_iff_integrable_sq_norm hvL.aestronglyMeasurable).mp hvL)
  have hn : ∫ x in Ioi 0, ouW a x * ‖r x‖ ^ 2 ≤ T ^ 2 := by
    have h1 := rep_norm_sq ha hw
    rw [← hr, integral_ouMeasure_real] at h1
    rw [← h1]
    exact pow_le_pow_left₀ (norm_nonneg _) hwT 2
  have hsub : Icc 0 x ⊆ Ici 0 := Icc_subset_Ici_self
  have c1 : IntervalIntegrable (fun t => ouW a t * ‖r t‖) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx0]
    exact (continuous_ouW a).continuousOn.mul (hrc.mono hsub).norm
  have c2 : IntervalIntegrable (fun t => ouW a t * ‖r t‖ ^ 2) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx0]
    exact (continuous_ouW a).continuousOn.mul ((hrc.mono hsub).norm.pow 2)
  have c3 : IntervalIntegrable (fun _ : ℝ => T / 2) volume 0 x := intervalIntegrable_const
  rw [← hr]
  have h1 : ∫ t in (0 : ℝ)..x, ouW a t * ‖r t‖ ≤
      ∫ t in (0 : ℝ)..x, (T / 2 + 1 / (2 * T) * (ouW a t * ‖r t‖ ^ 2)) := by
    refine intervalIntegral.integral_mono_on hx0 c1 (c3.add (c2.const_mul _)) fun t _ => ?_
    have hw0 := (ouW_pos a t).le
    have hw1 := ouW_le_one' (b := a) (x := t) ha.le
    have hT0 : 0 < T := by linarith
    have h2 : ‖r t‖ ≤ T / 2 + 1 / (2 * T) * ‖r t‖ ^ 2 := by
      have h3 := sq_nonneg (‖r t‖ - T)
      have h4 : T / 2 + 1 / (2 * T) * ‖r t‖ ^ 2 = (T ^ 2 + ‖r t‖ ^ 2) / (2 * T) := by
        field_simp
      rw [h4, le_div_iff₀ (by positivity)]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hw0
    have h4 : ouW a t * (T / 2) ≤ 1 * (T / 2) := mul_le_mul_of_nonneg_right hw1 (by positivity)
    linarith
  have h2 : ∫ t in (0 : ℝ)..x, ouW a t * ‖r t‖ ^ 2 ≤ T ^ 2 := by
    rw [intervalIntegral.integral_of_le hx0]
    refine le_trans ?_ hn
    exact setIntegral_mono_set hi (Eventually.of_forall fun x =>
      mul_nonneg (ouW_pos _ _).le (sq_nonneg _)) (Eventually.of_forall Ioc_subset_Ioi_self)
  rw [intervalIntegral.integral_add c3 (c2.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at h1
  have hT0 : 0 < T := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (2 * T))
  have h4 : 1 / (2 * T) * T ^ 2 = T / 2 := by field_simp
  have h5 : x * (T / 2) ≤ 1 * (T / 2) := mul_le_mul_of_nonneg_right hx1 (by positivity)
  linarith

/-- **The exact thermal flux on the cold side**: if `0 ≤ E, F ≤ ε` and `∫₀ˣ m|u|, ∫₀ˣ m|v| ≤ T` on
`[0, x_c]`, then `m|v'| ≤ (|λ| + 4ε)T` there. -/
lemma temp_flux {a ν lam ε T xc : ℝ} {E F : ℝ → ℝ} {u v v' : ℝ → ℂ} (hν : 1 / 2 ≤ ν)
    (hε : 0 ≤ ε)
    (hEc : ContinuousOn E (Icc 0 xc)) (hFc : ContinuousOn F (Icc 0 xc))
    (cu : ContinuousOn u (Icc 0 xc)) (cv : ContinuousOn v (Icc 0 xc))
    (cv' : ContinuousOn v' (Icc 0 xc)) (h0 : v' 0 = 0)
    (dv' : ∀ x ∈ Ioc 0 xc, HasDerivAt v' ((a : ℂ) * x * v' x + (lam : ℂ) * v x -
      (ν⁻¹ : ℂ) * E x * u x - (ν⁻¹ : ℂ) * F x * v x) x)
    (hE : ∀ x ∈ Icc 0 xc, 0 ≤ E x ∧ E x ≤ ε) (hF : ∀ x ∈ Icc 0 xc, 0 ≤ F x ∧ F x ≤ ε)
    (hu : ∀ x ∈ Icc 0 xc, ∫ t in (0 : ℝ)..x, ouW a t * ‖u t‖ ≤ T)
    (hv : ∀ x ∈ Icc 0 xc, ∫ t in (0 : ℝ)..x, ouW a t * ‖v t‖ ≤ T) :
    ∀ x ∈ Icc 0 xc, ouW a x * ‖v' x‖ ≤ (|lam| + 4 * ε) * T := by
  intro x hx
  have hν0 : 0 < ν := by linarith
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hsub : Icc 0 x ⊆ Icc 0 xc := Icc_subset_Icc_right hx.2
  have hCo : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 xc) →
      ContinuousOn (fun t => ((g t : ℝ) : ℂ)) (Icc 0 xc) := fun hg =>
    Complex.continuous_ofReal.comp_continuousOn hg
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun t => (ouW a t : ℂ) * ((lam : ℂ) * v t -
      (ν⁻¹ : ℂ) * E t * u t - (ν⁻¹ : ℂ) * F t * v t) := ⟨_, rfl⟩
  have hgc : ContinuousOn g (Icc 0 xc) := by
    rw [hg]
    exact (hCo (continuous_ouW a).continuousOn).mul (((continuousOn_const.mul cv).sub
      ((continuousOn_const.mul (hCo hEc)).mul cu)).sub ((continuousOn_const.mul (hCo hFc)).mul cv))
  have hftc : ∫ t in (0 : ℝ)..x, g t = (ouW a x : ℂ) * v' x - (ouW a 0 : ℂ) * v' 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (f := fun t => (ouW a t : ℂ) * v' t) ?_ (fun t ht => ?_) ?_
    · exact ((hCo (continuous_ouW a).continuousOn).mul cv').mono hsub
    · have ht' : t ∈ Ioc 0 xc := ⟨ht.1, ht.2.le.trans hx.2⟩
      have h1 := ((hasDerivAt_ouW a t).ofReal_comp).mul (dv' t ht')
      refine h1.congr_deriv ?_
      rw [hg]; push_cast; ring
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hx.1]; exact hgc.mono hsub
  rw [h0, mul_zero, sub_zero] at hftc
  have hn : ouW a x * ‖v' x‖ = ‖∫ t in (0 : ℝ)..x, g t‖ := by
    rw [hftc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos _ _)]
  rw [hn]
  have hci : ∀ {y : ℝ → ℂ}, ContinuousOn y (Icc 0 xc) →
      IntervalIntegrable (fun t => ouW a t * ‖y t‖) volume 0 x := by
    intro y hy
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx.1]
    exact ((continuous_ouW a).continuousOn.mul hy.norm).mono hsub
  have h1 : ‖∫ t in (0 : ℝ)..x, g t‖ ≤ ∫ t in (0 : ℝ)..x, ((|lam| + 2 * ε) * (ouW a t * ‖v t‖) +
      2 * ε * (ouW a t * ‖u t‖)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hx.1 ?_
      (((hci cv).const_mul _).add ((hci cu).const_mul _))
    refine Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Icc 0 xc := ⟨ht.1.le, ht.2.trans hx.2⟩
    obtain ⟨e1, e2⟩ := hE t ht'
    obtain ⟨f1, f2⟩ := hF t ht'
    have hr : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ)‖ = r := fun r hr => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    have hiν : ‖(ν⁻¹ : ℂ)‖ ≤ 2 := by
      rw [← Complex.ofReal_inv, hr _ hL0.le]; exact hL2
    have k1 : ‖(ν⁻¹ : ℂ) * E t * u t‖ ≤ 2 * ε * ‖u t‖ := by
      rw [norm_mul, norm_mul, hr _ e1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hiν e2 e1 (by norm_num)) (norm_nonneg _)
    have k2 : ‖(ν⁻¹ : ℂ) * F t * v t‖ ≤ 2 * ε * ‖v t‖ := by
      rw [norm_mul, norm_mul, hr _ f1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hiν f2 f1 (by norm_num)) (norm_nonneg _)
    have k3 : ‖(lam : ℂ) * v t‖ = |lam| * ‖v t‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hg]
    beta_reduce
    rw [norm_mul, hr _ (ouW_pos _ _).le]
    have k4 := (norm_sub_le ((lam : ℂ) * v t - (ν⁻¹ : ℂ) * E t * u t) ((ν⁻¹ : ℂ) * F t * v t)).trans
      (add_le_add_left (norm_sub_le ((lam : ℂ) * v t) ((ν⁻¹ : ℂ) * E t * u t)) _)
    have k5 := mul_le_mul_of_nonneg_left (k4.trans (add_le_add (add_le_add k3.le k1) k2))
      (ouW_pos a t).le
    linarith
  refine h1.trans ?_
  rw [intervalIntegral.integral_add ((hci cv).const_mul _) ((hci cu).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h2 := mul_le_mul_of_nonneg_left (hv x hx)
    (by linarith [abs_nonneg lam] : 0 ≤ |lam| + 2 * ε)
  have h3 := mul_le_mul_of_nonneg_left (hu x hx) (by linarith : 0 ≤ 2 * ε)
  linarith

/-- Values from a derivative bound. -/
lemma value_of_deriv {w w' : ℝ → ℂ} {r₁ r₂ D : ℝ} (h : ∀ t ∈ Icc r₁ r₂, HasDerivAt w (w' t) t)
    (hD : ∀ t ∈ Icc r₁ r₂, ‖w' t‖ ≤ D) {x y : ℝ} (hx : x ∈ Icc r₁ r₂) (hy : y ∈ Icc r₁ r₂) :
    ‖w x‖ ≤ ‖w y‖ + D * |x - y| := by
  have h1 := (convex_Icc r₁ r₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (h t ht).hasDerivWithinAt) hD hy hx
  have h2 := norm_add_le (w y) (w x - w y)
  rw [add_sub_cancel] at h2
  rw [Real.norm_eq_abs] at h1
  linarith

/-- Values on `[0, r]` from a derivative bound on `(0, r]`. -/
lemma value_cold {w w' : ℝ → ℂ} {r D : ℝ} (hr : 0 < r) (hD0 : 0 ≤ D) (hc : ContinuousOn w (Icc 0 r))
    (h : ∀ t ∈ Ioc 0 r, HasDerivAt w (w' t) t) (hD : ∀ t ∈ Ioc 0 r, ‖w' t‖ ≤ D) :
    ∀ x ∈ Icc 0 r, ‖w x‖ ≤ ‖w r‖ + D * (r - x) := by
  have key : ∀ x ∈ Ioc 0 r, ‖w x‖ ≤ ‖w r‖ + D * (r - x) := by
    intro x hx
    have hsub : Icc x r ⊆ Ioc 0 r := fun t ht => ⟨lt_of_lt_of_le hx.1 ht.1, ht.2⟩
    have h1 := value_of_deriv (fun t ht => h t (hsub ht)) (fun t ht => hD t (hsub ht))
      (⟨le_rfl, hx.2⟩ : x ∈ Icc x r) (⟨hx.2, le_rfl⟩ : r ∈ Icc x r)
    rwa [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])] at h1
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0
    have hne : (𝓝[Ioc 0 r] (0 : ℝ)).NeBot := left_nhdsWithin_Ioc_neBot hr
    have ht : Tendsto (fun x => ‖w x‖) (𝓝[Ioc 0 r] 0) (𝓝 ‖w 0‖) :=
      ((hc 0 ⟨le_rfl, hr.le⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)).norm
    refine le_of_tendsto ht (eventually_nhdsWithin_of_forall fun t ht => (key t ht).trans ?_)
    have := mul_le_mul_of_nonneg_left (by linarith [ht.1] : r - t ≤ r - 0) hD0
    linarith
  · exact key x ⟨h0, hx.2⟩

/-! ### The scaling column on the hot side -/

/-- **The scaling column beyond `x(K)`**: `|F_{a,u}| ≤ 5P^{1−B}(1 + x)^{1/4}`, `|F_{a,v}| ≤ 5`, for
`K ≥ 20B + 6`. -/
lemma hot_Fa_values {B K : ℝ} (hB : 0 < B) (hK : 20 * B + 6 ≤ K) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 → ∀ x, cutPoint K (Dyn.refP ν β) ≤ x →
      |refFaU ν β x| ≤ 5 * Dyn.refP ν β * Dyn.refP ν β ^ (-B) * (1 + x) ^ (1 / 4 : ℝ) ∧
        |refFaV ν β x| ≤ 5 := by
  obtain ⟨β₁, h1⟩ := hot_profile_family canonColdFamily hB
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max (max β₁ βZ) (max βA βC), fun β hβ ν hν1 hν2 x hx => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨hy, hy0⟩ := hZ β b2 ν hνI
  have Fa := hA β b3 ν hνI _ hy hy0
  have F0 := hC β b4 ν hνI
  obtain ⟨hα, hhot⟩ := h1 β b1 ν hνI
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  have hPst : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := by rw [hP]; rfl
  have hPβ : β ≤ P := by rw [hP]; exact F0.hPβ
  have hβ1 : 1 < β := F0.hβ
  have hP0 : 0 < P := by linarith
  have hηR := Fa.hηR
  rw [hPst] at hηR hhot
  rw [← hP] at hx ⊢
  have hL : Real.log β ≤ Real.log P := Real.log_le_log (by linarith) hPβ
  have hL0 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hxR : aR β (mZero canonK canonK' β ν) + 20 * B * Real.log P / P ≤ x := by
    refine le_trans ?_ hx
    have e1 : aR β (mZero canonK canonK' β ν) = 1 + (6 * Real.log β - innerC0) / P := by
      unfold cutZ at hηR
      field_simp; linarith
    rw [e1]
    unfold cutPoint
    have e2 : (6 * Real.log β - innerC0) / P + 20 * B * Real.log P / P =
        (6 * Real.log β + 20 * B * Real.log P - innerC0) / P := by ring
    have e3 : (6 * Real.log β + 20 * B * Real.log P - innerC0) / P ≤
        (K * Real.log P - innerC0) / P := by
      refine div_le_div_of_nonneg_right ?_ hP0.le
      have := mul_le_mul_of_nonneg_right hK hL0
      linarith
    linarith
  have hR1 : 1 ≤ aR β (mZero canonK canonK' β ν) := Fa.hR1
  have hx0 : 0 ≤ x := by
    have : 0 ≤ 20 * B * Real.log P / P := by positivity
    linarith
  obtain ⟨k1, k2, k3, -⟩ := hhot x hxR
  constructor
  · rw [refFaU_eq hx0, abs_neg]
    refine k2.trans ?_
    have h2 : (1 + x) ^ (mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1
        (mZero canonK canonK' β ν).2.2.1 / (mZero canonK canonK' β ν).2.2.2.1) ≤
        (1 + x) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hα
    have h3 := mul_le_mul_of_nonneg_left (k1.trans (mul_le_mul_of_nonneg_left h2
      (Real.rpow_nonneg hP0.le _))) (by positivity : 0 ≤ 5 * P)
    linarith
  · rw [refFaV_eq hx0, abs_le]
    obtain ⟨h2, h3⟩ := abs_le.mp k3
    constructor <;> linarith

/-- **The pointwise bounds of a pinned central column**: `φ = (u, v)`, `c = ℓφ`,
`χ = φ − cF_a = (χ_u, χ_v)`, with one polynomial amplitude `T`. -/
structure CentralBounds (H K T a P ν μ lam xc xh : ℝ) (c : ℂ)
    (u u' v χu χu' χv χv' : ℝ → ℂ) : Prop where
  hT : 1 ≤ T
  lamb : |lam| ≤ T / P
  hc : ‖c‖ ≤ T / P
  val : ∀ x, 0 ≤ x → ‖u x‖ ≤ T * (1 + x) ^ (1 / 2 : ℝ) ∧ ‖v x‖ ≤ T * (1 + x) ^ (1 / 2 : ℝ)
  chiV : ∀ x, 0 ≤ x → ‖χu x‖ ≤ T * (1 + x) ^ (1 / 2 : ℝ) ∧ ‖χv x‖ ≤ T * (1 + x) ^ (1 / 2 : ℝ)
  strip : ∀ x ∈ Icc xc xh, (‖χu x‖ ≤ T / P ∧ ‖χv x‖ ≤ T / P) ∧ ‖χu' x‖ ≤ T ∧ ‖χv' x‖ ≤ T
  cold : ∀ x ∈ Icc 0 (cutPoint (-K) P),
    (ouW (a / ν) x * ‖χu' x‖ ≤ T * μ ∧ ouW a x * ‖χv' x‖ ≤ T / P) ∧ ‖χu' x‖ ≤ T ∧ ‖χv' x‖ ≤ T
  hotu : ∀ x, cutPoint K P ≤ x → ‖u x‖ ≤ T * P ^ (-(H + 2)) * (1 + x) ^ (1 / 2 : ℝ) ∧
    ‖u' x‖ ≤ T * P ^ (-(H + 2))
  hot : ∀ x, cutPoint K P ≤ x →
    (‖χu x‖ ≤ T * P ^ (-(H + 2)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖χu' x‖ ≤ T * P ^ (-(H + 2)) * (1 + x) ^ 2) ∧
    ‖χv x‖ ≤ T / P * (1 + x) ∧ ‖χv' x‖ ≤ T / P

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- **The pointwise bounds of the pinned central columns of the constructed family.** For every fixed
`ν ∈ [½, 1)` with central eigenvalues `λ_s, λ_amp`, every pin weight `ω` and every `H ≥ 0` there is
`K₀` such that for every cut `K ≥ K₀` there are `C, n` such that for all large `β` and every
realization of `𝓛_β`: every eigenvector `φ` for `λ_s` with `‖φ‖ = 1`, and every eigenvector for
`λ_amp` with `φ_u(0) = 1`, satisfies `CentralBounds` with `T = Ca^n`. -/
theorem central_core_family {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {lamS lamA : ℝ → ℝ}
    (h : CentralEigenvalues ν lamS lamA) {ω : ℝ → ℝ} (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K₀ : ℝ, 190 * H + 3000 ≤ K₀ ∧ ∀ K ≥ K₀, ∃ (KZ Cr C : ℝ) (n : ℕ),
      1 ≤ KZ ∧ 1 ≤ Cr ∧ 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ xc s xh Z : ℝ, FrameData H K KZ Cr ω ν β (refA ν β) (Dyn.refP ν β)
        (ThermoBlowup.refP canonK canonK' ν β) (refMu ν β) xc s xh Z ∧
      ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)),
        D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) →
        (l = lamS β ∧ ‖(φ : H2Space (refA ν β))‖ = 1 ∨
          l = lamA β ∧ ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1) →
        ∀ c : ℂ, c = R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (φ : H2Space (refA ν β)) →
        (∀ x, 0 < x → HasDerivAt (fun x => ouRep D.ha (φ : H2Space (refA ν β)).1 x -
            c * (refFaU ν β x : ℂ)) (ouRepD D.ha (φ : H2Space (refA ν β)).1 x -
            c * (refFaU1 ν β x : ℂ)) x ∧
          HasDerivAt (fun x => ouRep D.ha (φ : H2Space (refA ν β)).2 x -
            c * (refFaV ν β x : ℂ)) (ouRepD D.ha (φ : H2Space (refA ν β)).2 x -
            c * (refFaV1 ν β x : ℂ)) x) ∧
        ContinuousOn (fun x => ouRepD D.ha (φ : H2Space (refA ν β)).1 x -
          c * (refFaU1 ν β x : ℂ)) (Ici 0) ∧
        ContinuousOn (fun x => ouRepD D.ha (φ : H2Space (refA ν β)).2 x -
          c * (refFaV1 ν β x : ℂ)) (Ici 0) ∧
        CentralBounds H K (C * refA ν β ^ n) (refA ν β) (Dyn.refP ν β) ν (refMu ν β) l xc xh c
          (ouRep D.ha (φ : H2Space (refA ν β)).1) (ouRepD D.ha (φ : H2Space (refA ν β)).1)
          (ouRep D.ha (φ : H2Space (refA ν β)).2)
          (fun x => ouRep D.ha (φ : H2Space (refA ν β)).1 x - c * (refFaU ν β x : ℂ))
          (fun x => ouRepD D.ha (φ : H2Space (refA ν β)).1 x - c * (refFaU1 ν β x : ℂ))
          (fun x => ouRep D.ha (φ : H2Space (refA ν β)).2 x - c * (refFaV ν β x : ℂ))
          (fun x => ouRepD D.ha (φ : H2Space (refA ν β)).2 x - c * (refFaV1 ν β x : ℂ)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨κ₀, N₁, -, hN₁, β₁, hraw1⟩ :=
    central_raw_family hν1 hν2 h (H₁ := H + 6) (K₁ := 101) (by linarith) le_rfl
  refine ⟨max (190 * H + 3000) κ₀, le_max_left _ _, fun K hK => ?_⟩
  obtain ⟨hKg, hKκ⟩ := max_le_iff.mp hK
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨KZ, Cr, hKZ, hCr, β₂, hD⟩ := frameData_family hω hωs hd₀ hH (by linarith : 190 * H + 2500 ≤ K)
  obtain ⟨Ns, hNs, hstrip⟩ := frame_strip hω hωs (H := H) (K := K) hH hKZ hCr
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 13 * KZ + 101 := ⟨_, rfl⟩
  obtain ⟨κ₂, N₂, -, hN₂, β₃, hraw2⟩ :=
    central_raw_family hν1 hν2 h (H₁ := H + 6) (K₁ := K₁) (by linarith) (by rw [hK₁]; linarith)
  obtain ⟨β₄, hFR⟩ := faRegional_at (H := H) (K := K) hH (by linarith)
  obtain ⟨β₅, hFR2⟩ := faRegional_at (H := H + 2) (K := K) (by linarith) (by linarith)
  obtain ⟨β₆, hFh⟩ := hot_Fa_values (B := H + 5) (K := K) (by linarith) (by linarith)
  obtain ⟨β₇, hf0⟩ := F0_pointwise_bounds canonColdFamily
  obtain ⟨β₈, hHy⟩ := fuelHyp_family
  obtain ⟨β₉, hRc⟩ := refColAt_facts hω hωs hd₀
  obtain ⟨β₁₀, hMu⟩ := assembled_mu canonColdFamily
  obtain ⟨β₁₁, hZ0⟩ := mZero_spec canonColdFamily
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, h₀ = -fundY1 0 := ⟨_, rfl⟩
  have hh : 0 < h₀ := by rw [hh₀]; exact edge_pos
  have hhi : 0 < 1 / h₀ := by positivity
  obtain ⟨g, hg⟩ : ∃ g, g = 1 / h₀ + Ns := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by rw [hg]; linarith
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = N₁ + N₂ := ⟨_, rfl⟩
  have hN₀1 : 1 ≤ N₀ := by rw [hN₀]; linarith
  obtain ⟨P₁, -, hP₁⟩ := exists_log_pow_le (N₀ * 3 ^ 35) 35
  obtain ⟨P₂, -, hP₂⟩ := exists_log_pow_le (Ns * 3 ^ 9) 9
  obtain ⟨P₃, -, hP₃⟩ := exists_log_pow_le (13 * KZ + 103) 1
  refine ⟨KZ, Cr, 10 ^ 7 * g * N₀ ^ 3, 105, hKZ, hCr, ?_,
    max (max (max β₁ β₂) (max β₃ β₄)) (max (max (max β₅ β₆) (max β₇ β₈))
      (max (max β₉ β₁₀) (max (max β₁₁ βC) (max P₁ (max P₂ P₃))))), fun β hβ => ?_⟩
  · have h1 : 1 ≤ g * N₀ ^ 3 := one_le_mul_of_one_le_of_one_le hg1 (one_le_pow₀ hN₀1)
    linarith
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨b5, b6⟩, b7, b8⟩, ⟨b9, b10⟩, ⟨b11, bC⟩, bP1, bP2, bP3⟩ := hβ
  obtain ⟨xc, s, xh, Z, F⟩ := hD β b2 ν hν1 hν2
  refine ⟨xc, s, xh, Z, F, fun D l φ hφ hor c hc => ?_⟩
  obtain ⟨hn1, R1⟩ := (hraw1 β b1 D).2 l φ hφ hor
  obtain ⟨-, R2⟩ := (hraw2 β b3 D).2 l φ hφ hor
  have FR := hFR β b4 ν hν1 hν2
  have FR2 := hFR2 β b5 ν hν1 hν2
  have FH := hFh β b6 ν hν1 hν2
  obtain ⟨-, hfb⟩ := hf0 β b7 ν hνI
  obtain ⟨hEc, hFc, -⟩ := hHy β b8 ν hνI D
  obtain ⟨hdom, hrep, -⟩ := hRc β b9 ν hνI D.ha
  obtain ⟨hy, -⟩ := hZ0 β b11 ν hνI
  have hmu : |refMu ν β - refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))| ≤
      5 / refA ν β * (refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))) :=
    hMu β b10 ν hνI _ hy
  have hPβ : β ≤ Dyn.refP ν β := (hC β bC ν hνI).hPβ
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  obtain ⟨Ps, hPs⟩ : ∃ Ps, Ps = ThermoBlowup.refP canonK canonK' ν β := ⟨_, rfl⟩
  rw [← hP] at R1 R2 FR FR2 FH hPβ hc
  rw [← hP, ← hPs] at F
  rw [← hP]
  have ha := F.ha
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP12 := F.hP12
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hPs0 : 0 < Ps := by linarith [F.hPs12]
  have hμ0 := F.hμ0
  have hμ1 := F.hμ1
  have halog := F.halog
  have hL1 : 1 ≤ Real.log P := by linarith
  -- the amplitude `T₀`
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = N₀ * refA ν β ^ 35 := ⟨_, rfl⟩
  have ha35 : 1 ≤ refA ν β ^ 35 := one_le_pow₀ ha1
  have hpw : ∀ {k : ℕ}, k ≤ 35 → refA ν β ^ k ≤ T₀ := by
    intro k hk
    rw [hT₀]
    exact (pow_le_pow_right₀ ha1 hk).trans (le_mul_of_one_le_left (by positivity) hN₀1)
  have hT₀a : 50000 ≤ T₀ := by
    have := hpw (by norm_num : 1 ≤ 35)
    rw [pow_one] at this; linarith
  have hT₀0 : 0 < T₀ := by linarith
  have hT₀1 : 1 ≤ T₀ := by linarith
  have hN1T : N₁ * refA ν β ^ 35 ≤ T₀ := by
    rw [hT₀, hN₀]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hN2T : N₂ * refA ν β ^ 35 ≤ T₀ := by
    rw [hT₀, hN₀]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hT₀P : T₀ ≤ P := by
    have h1 := hP₁ P (bP1.trans hPβ)
    have h2 : refA ν β ^ 35 ≤ (3 * Real.log P) ^ 35 := pow_le_pow_left₀ ha0.le halog 35
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ N₀)
    have h4 : N₀ * (3 * Real.log P) ^ 35 = N₀ * 3 ^ 35 * Real.log P ^ 35 := by rw [mul_pow]; ring
    rw [hT₀]; linarith
  have hNsP : Ns * refA ν β ^ 9 ≤ P := by
    have h1 := hP₂ P (bP2.trans hPβ)
    have h2 : refA ν β ^ 9 ≤ (3 * Real.log P) ^ 9 := pow_le_pow_left₀ ha0.le halog 9
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ Ns)
    have h4 : Ns * (3 * Real.log P) ^ 9 = Ns * 3 ^ 9 * Real.log P ^ 9 := by rw [mul_pow]; ring
    linarith
  -- the final amplitude
  obtain ⟨G, hG⟩ : ∃ G, G = g * T₀ ^ 2 := ⟨_, rfl⟩
  have hT2 : T₀ ≤ T₀ ^ 2 := le_self_pow₀ hT₀1 (by norm_num)
  have hT2G : T₀ ^ 2 ≤ G := by rw [hG]; exact le_mul_of_one_le_left (by positivity) hg1
  have hhG : 1 / h₀ * T₀ ^ 2 ≤ G := by
    rw [hG]; exact mul_le_mul_of_nonneg_right (by rw [hg]; linarith) (by positivity)
  have hNsG : Ns * T₀ ^ 2 ≤ G := by
    rw [hG]; exact mul_le_mul_of_nonneg_right (by rw [hg]; linarith) (by positivity)
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hT2G
  obtain ⟨T, hT⟩ : ∃ T, T = 10 ^ 7 * (T₀ * G) := ⟨_, rfl⟩
  have hTe : 10 ^ 7 * g * N₀ ^ 3 * refA ν β ^ 105 = T := by
    rw [hT, hG, hT₀]; ring
  rw [hTe]
  have hTb : ∀ {t : ℝ} {k : ℕ}, 0 ≤ t → t ≤ 10 ^ 7 → k ≤ 35 → t * (refA ν β ^ k * G) ≤ T := by
    intro t k ht0 ht hk
    rw [hT]
    exact mul_le_mul ht (mul_le_mul_of_nonneg_right (hpw hk) hG0.le) (by positivity) (by norm_num)
  have hTG : ∀ {t : ℝ}, 0 ≤ t → t ≤ 10 ^ 7 → t * G ≤ T := by
    intro t ht0 ht
    have := hTb (k := 0) ht0 ht (by norm_num)
    rwa [pow_zero, one_mul] at this
  have hT₀G : T₀ ≤ G := hT2.trans hT2G
  have hT0 : 0 < T := by rw [hT]; positivity
  have hT1 : 1 ≤ T := by
    have := hTG (t := 1) (by norm_num) (by norm_num)
    linarith
  -- the column
  obtain ⟨u, hu⟩ : ∃ u, u = ouRep D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ouRep D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = ouRepD D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  rw [← hu, ← hu', ← hv, ← hv'] at R1 R2 ⊢
  have hform : R10.pairFormDomain D.ha (φ : H2Space (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain φ.2
  have cu : ContinuousOn u (Ici 0) := by rw [hu]; exact (ouRep_spec D.ha hform.1).1
  have cv : ContinuousOn v (Ici 0) := by rw [hv]; exact (ouRep_spec D.ha hform.2).1
  have cu' : ContinuousOn u' (Ici 0) := by
    rw [hu']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).1⟩).1
  have cv' : ContinuousOn v' (Ici 0) := by
    rw [hv']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).2⟩).1
  have v'0 : v' 0 = 0 := by
    rw [hv']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).2⟩).2.1
  -- the classical equations
  have hμq := D.hμ_eq
  have hU : coupledOp D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) φ =
      (l : ℂ) • (φ : H2Space (refA ν β)) := hφ
  have hU0 : (l : ℂ) • (φ : H2Space (refA ν β)) -
      coupledOp D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) φ = 0 := by
    rw [hU, sub_self]
  have hode : ∀ x : ℝ, 0 < x → (HasDerivAt u (u' x) x ∧ HasDerivAt u' ((ν⁻¹ : ℂ) *
        ((refA ν β : ℂ) * x * u' x + ((l - refMu ν β + D.prof.E x : ℝ) : ℂ) * u x +
          (D.prof.F x : ℂ) * v x)) x) ∧
      (HasDerivAt v (v' x) x ∧ HasDerivAt v' ((refA ν β : ℂ) * x * v' x + (l : ℂ) * v x -
        (ν⁻¹ : ℂ) * D.prof.E x * u x - (ν⁻¹ : ℂ) * D.prof.F x * v x) x) := by
    intro x hx
    have h1 := coupled_res_classical D.prof D.ha hν1 hν2 hν0 hEc hFc φ hU0
      (gu := fun _ => 0) (gv := fun _ => 0) continuousOn_const continuousOn_const
      (Lp.coeFn_zero _ _ _) (Lp.coeFn_zero _ _ _)
    dsimp only at h1
    rw [← hu, ← hu', ← hv, ← hv'] at h1
    obtain ⟨d1, d2, d3, d4⟩ := h1
    refine ⟨⟨d1 x hx, (d3 x hx).congr_deriv ?_⟩, d2 x hx, (d4 x hx).congr_deriv ?_⟩
    · rw [hμq]; push_cast; ring
    · push_cast; ring
  -- the geometry of the cuts
  have hxc0 := F.hxc1
  have hxcK := F.hxcK
  have hC1 := F.hK1
  have hxc1 : xc ≤ 1 := hxcK.trans hC1
  have hZ1 : 1 ≤ cutPoint K P := F.hs1.trans F.hsK
  have hZh := F.hxhK
  have hxh2 := F.hxh2
  have hch : xc ≤ xh := by linarith
  have hKKm : cutPoint (-K) P ≤ cutPoint (-101) P := cutPoint_mono hP1 (by linarith)
  have hκK : cutPoint κ₀ P ≤ cutPoint K P := cutPoint_mono hP1 hKκ
  obtain ⟨c1, c2⟩ := innerC0_bounds
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = cutPoint (-K₁) P := ⟨_, rfl⟩
  have hx₁0 : 0 < x₁ := by
    have e1 := hP₃ P (bP3.trans hPβ)
    rw [pow_one] at e1
    rw [hx₁, hK₁]; unfold cutPoint
    have e2 : -1 < (-(13 * KZ + 101) * Real.log P - innerC0) / P := by
      rw [lt_div_iff₀ hP0]; linarith
    linarith
  have hx₁c : x₁ ≤ xc := by
    rw [hx₁, hK₁, F.hxc]; unfold cutPoint xof
    have e1 : Z + innerC0 ≤ 12 * KZ * Real.log P + 1 := by
      have := mul_le_mul_of_nonneg_left halog (by linarith : 0 ≤ 4 * KZ)
      linarith [F.hZa]
    have e2 : (Z + innerC0) / Ps ≤ ((13 * KZ + 101) * Real.log P + innerC0) / P := by
      refine (div_le_div_of_nonneg_right e1 hPs0.le).trans ?_
      rw [div_le_div_iff₀ hPs0 hP0]
      have e3 : 0 ≤ KZ * Real.log P := by positivity
      have e4 : (12 * KZ * Real.log P + 1) * P ≤
          ((13 * KZ + 101) * Real.log P + innerC0) * (99 / 100) * P :=
        mul_le_mul_of_nonneg_right (by linarith) hP0.le
      have e5 := mul_le_mul_of_nonneg_left F.hPs1
        (by linarith : 0 ≤ (13 * KZ + 101) * Real.log P + innerC0)
      linarith
    have e3 : (-(13 * KZ + 101) * Real.log P - innerC0) / P =
        -(((13 * KZ + 101) * Real.log P + innerC0) / P) := by ring
    have e4 : (-Z - innerC0) / Ps = -((Z + innerC0) / Ps) := by ring
    linarith
  have hx₁1 : x₁ ≤ 1 := hx₁c.trans hxc1
  have hx₁101 : x₁ ≤ cutPoint (-101) P := by
    rw [hx₁]; exact cutPoint_mono hP1 (by rw [hK₁]; linarith)
  -- square roots
  have hr1 : ∀ {x : ℝ}, 0 ≤ x → 1 ≤ (1 + x) ^ (1 / 2 : ℝ) := fun h =>
    Real.one_le_rpow (by linarith) (by norm_num)
  have hr2 : ∀ {x : ℝ}, 0 ≤ x → x ≤ 3 → (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
    intro x h h'
    calc (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  -- the lower bounds of the weights
  obtain ⟨-, m2⟩ := EdgeFam.mu_compare ha hν1 hν2.le hmu
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.exp (-(refA ν β / (2 * ν))) := ⟨_, rfl⟩
  rw [← hQ] at m2
  have hQ0 : 0 < Q := by rw [hQ]; exact Real.exp_pos _
  have hQw : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → Q ≤ ouW (refA ν β / ν) x := by
    intro x hx0 hx1
    rw [hQ]; unfold ouW
    refine Real.exp_le_exp.mpr ?_
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
    have q3 := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ refA ν β / (2 * ν))
    have e3 : refA ν β / ν * x ^ 2 / 2 = refA ν β / (2 * ν) * x ^ 2 := by field_simp
    rw [e3]; linarith
  have hPw : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → 1 / P ≤ ouW (refA ν β) x := by
    intro x hx0 hx1
    have q3 : Real.exp (-(refA ν β / 2)) ≤ ouW (refA ν β) x := by
      unfold ouW
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1 : x ^ 2 ≤ 1) ha0.le
      linarith
    refine le_trans ?_ q3
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) F.hexpP
  -- division by the weights
  have hdν : ∀ {x t A : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ t → 0 ≤ A → ouW (refA ν β / ν) x * t ≤ A * refMu ν β →
      t ≤ 2 * refA ν β ^ 2 * A := by
    intro x t A hx0 hx1 ht hA h1
    have h2 := (mul_le_mul_of_nonneg_right (hQw hx0 hx1) ht).trans h1
    have h3 := mul_le_mul_of_nonneg_left m2 hA
    refine le_of_mul_le_mul_left (?_ : Q * t ≤ Q * (2 * refA ν β ^ 2 * A)) hQ0
    linarith
  have hd1 : ∀ {x t A : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ t → ouW (refA ν β) x * t ≤ A / P → t ≤ A := by
    intro x t A hx0 hx1 ht h1
    have h2 := (mul_le_mul_of_nonneg_right (hPw hx0 hx1) ht).trans h1
    rwa [one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right hP0] at h2
  -- the raw bounds
  have r1cold : ∀ x ∈ Icc 0 (cutPoint (-101) P), ouW (refA ν β / ν) x * ‖u' x‖ ≤ T₀ * refMu ν β :=
    fun x hx => (R1.cold x hx).trans (mul_le_mul_of_nonneg_right hN1T hμ0.le)
  have hlP : |l| ≤ T₀ / P := R1.lamb.trans (div_le_div_of_nonneg_right hN1T hP0.le)
  have hl1 : |l| ≤ 1 := hlP.trans ((div_le_one hP0).mpr hT₀P)
  have hl3 : |l| ≤ 3 * refA ν β := by linarith
  have r2out : ∀ x, x₁ ≤ x → ‖u x‖ ≤ T₀ * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖v x‖ ≤ T₀ * (1 + x) ^ (1 / 2 : ℝ) := by
    intro x hx
    rw [hx₁] at hx
    obtain ⟨⟨k1, k2⟩, -⟩ := R2.out x hx
    have hr := Real.rpow_nonneg (by linarith : 0 ≤ 1 + x) (1 / 2 : ℝ)
    exact ⟨k1.trans (mul_le_mul_of_nonneg_right hN2T hr),
      k2.trans (mul_le_mul_of_nonneg_right hN2T hr)⟩
  obtain ⟨q, hq⟩ : ∃ q, q = P ^ (-(H + 6)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos hP0 _
  have hq6 : q ≤ 1 / P ^ 6 := by
    have h1 : q ≤ P ^ (-(6 : ℝ)) := by
      rw [hq]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    have h2 : P ^ (-(6 : ℝ)) = 1 / P ^ 6 := by
      rw [Real.rpow_neg hP0.le, one_div]
      congr 1
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [h2] at h1
  have r1hot : ∀ x, cutPoint K P ≤ x → ‖u x‖ ≤ T₀ * q * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖u' x‖ ≤ T₀ * q ∧ ‖v' x‖ ≤ T₀ / P := by
    intro x hx
    obtain ⟨k1, k2, k3⟩ := R1.hot x (hκK.trans hx)
    rw [← hq] at k1 k2
    have hx0 : 0 ≤ x := by linarith
    have hr := Real.rpow_nonneg (by linarith : 0 ≤ 1 + x) (1 / 2 : ℝ)
    have hr' : (1 + x) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hN1q := mul_le_mul_of_nonneg_right hN1T hq0.le
    refine ⟨k1.trans (mul_le_mul_of_nonneg_right hN1q hr), ?_, ?_⟩
    · refine k2.trans ((mul_le_of_le_one_right (by positivity) hr').trans hN1q)
    · refine k3.trans ((mul_le_of_le_one_right (by positivity) hr').trans ?_)
      exact div_le_div_of_nonneg_right hN1T hP0.le
  -- the thermal flux on `[0, x_c]`
  have hε : P ^ (-(H + 12)) ≤ 1 / P := by
    have h1 : P ^ (-(H + 12)) ≤ P ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    rwa [Real.rpow_neg hP0.le (1 : ℝ), Real.rpow_one, ← one_div] at h1
  have hε0 : 0 ≤ P ^ (-(H + 12)) := Real.rpow_nonneg hP0.le _
  have hn : ‖(φ : H2Space (refA ν β))‖ ≤ T₀ := hn1.trans hN1T
  have hflux : ∀ x ∈ Icc 0 xc, ouW (refA ν β) x * ‖v' x‖ ≤ 5 * T₀ ^ 2 / P := by
    intro x hx
    have hsub : Icc 0 xc ⊆ Ici 0 := Icc_subset_Ici_self
    have h1 := temp_flux (a := refA ν β) (ν := ν) (lam := l) (ε := P ^ (-(H + 12))) (T := T₀)
      (xc := xc) (E := D.prof.E) (F := D.prof.F) (u := u) (v := v) (v' := v') hν1 hε0
      hEc.continuousOn hFc.continuousOn (cu.mono hsub) (cv.mono hsub) (cv'.mono hsub) v'0
      (fun t ht => (hode t ht.1).2.2)
      (fun t ht => ⟨D.prof.hE0 t, by rw [D.hE_eq]; exact (F.hcold t ht).1⟩)
      (fun t ht => ⟨by rw [D.hF_eq]; exact (F.hF t ht.1).1, by rw [D.hF_eq]; exact (F.hcold t ht).2⟩)
      (fun t ht => by
        rw [hu]
        exact l1_cold D.ha hform.1 hT₀1 ((norm_fst_le _).trans hn) ht.1 (ht.2.trans hxc1))
      (fun t ht => by
        rw [hv]
        exact l1_cold D.ha hform.2 hT₀1 ((norm_snd_le _).trans hn) ht.1 (ht.2.trans hxc1)) x hx
    refine h1.trans ?_
    have h2 : |l| + 4 * P ^ (-(H + 12)) ≤ 5 * T₀ / P := by
      have e : 5 * T₀ / P = T₀ / P + 4 * (T₀ / P) := by ring
      have e2 : 1 / P ≤ T₀ / P := div_le_div_of_nonneg_right hT₀1 hP0.le
      rw [e]; linarith
    refine (mul_le_mul_of_nonneg_right h2 hT₀0.le).trans (le_of_eq ?_)
    ring
  -- the values on `[0, x₁]`
  have hcu1 : ∀ t ∈ Ioc 0 x₁, ‖u' t‖ ≤ 2 * refA ν β ^ 2 * T₀ := fun t ht =>
    hdν ht.1.le (ht.2.trans hx₁1) (norm_nonneg _) hT₀0.le
      (r1cold t ⟨ht.1.le, ht.2.trans hx₁101⟩)
  have hcv1 : ∀ t ∈ Ioc 0 x₁, ‖v' t‖ ≤ 5 * T₀ ^ 2 := fun t ht =>
    hd1 ht.1.le (ht.2.trans hx₁1) (norm_nonneg _) (hflux t ⟨ht.1.le, ht.2.trans hx₁c⟩)
  have ha2T : refA ν β ^ 2 * T₀ ≤ T₀ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (hpw (by norm_num : 2 ≤ 35)) hT₀0.le
    have e : T₀ ^ 2 = T₀ * T₀ := by ring
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = 11 * T₀ ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have hTB : T₀ ≤ B := by rw [hB]; linarith
  have hBG : B ≤ 11 * G := by rw [hB]; linarith
  have hval : ∀ x, 0 ≤ x → ‖u x‖ ≤ B * (1 + x) ^ (1 / 2 : ℝ) ∧ ‖v x‖ ≤ B * (1 + x) ^ (1 / 2 : ℝ) := by
    intro x hx
    rcases le_total x₁ x with h1 | h1
    · obtain ⟨k1, k2⟩ := r2out x h1
      have hr : 0 ≤ (1 + x) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
      exact ⟨k1.trans (mul_le_mul_of_nonneg_right hTB hr),
        k2.trans (mul_le_mul_of_nonneg_right hTB hr)⟩
    · have hsub : Icc 0 x₁ ⊆ Ici 0 := Icc_subset_Ici_self
      have k1 := value_cold hx₁0 (by positivity) (cu.mono hsub) (fun t ht => (hode t ht.1).1.1) hcu1
        x ⟨hx, h1⟩
      have k2 := value_cold hx₁0 (by positivity) (cv.mono hsub) (fun t ht => (hode t ht.1).2.1) hcv1
        x ⟨hx, h1⟩
      obtain ⟨k3, k4⟩ := r2out x₁ le_rfl
      have k5 : T₀ * (1 + x₁) ^ (1 / 2 : ℝ) ≤ T₀ * 2 :=
        mul_le_mul_of_nonneg_left (hr2 hx₁0.le (by linarith)) hT₀0.le
      have k6 : 2 * refA ν β ^ 2 * T₀ * (x₁ - x) ≤ 2 * refA ν β ^ 2 * T₀ :=
        mul_le_of_le_one_right (by positivity) (by linarith)
      have k7 : 5 * T₀ ^ 2 * (x₁ - x) ≤ 5 * T₀ ^ 2 :=
        mul_le_of_le_one_right (by positivity) (by linarith)
      have k8 : B ≤ B * (1 + x) ^ (1 / 2 : ℝ) := le_mul_of_one_le_right hB0.le (hr1 hx)
      rw [hB] at k8 ⊢
      exact ⟨by linarith, by linarith⟩
  -- the strip
  have h4a : 1 / (4 * refA ν β) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h4a0 : 0 < 1 / (4 * refA ν β) := by positivity
  have hP4 : (100 : ℝ) ≤ P ^ 2 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 12) hP12 2
    exact le_trans (by norm_num) h1
  have hPs4 : Ps ^ 4 ≤ 2 * P ^ 4 := by
    have h1 := pow_le_pow_left₀ hPs0.le F.hPs2 4
    have h2 : (101 / 100 * P) ^ 4 = 104060401 / 100000000 * P ^ 4 := by ring
    have h3 : 0 ≤ P ^ 4 := by positivity
    linarith
  have hqPs : 2 * q * Ps ^ 4 ≤ 1 := by
    have h1 : q * Ps ^ 4 ≤ 1 / P ^ 6 * (2 * P ^ 4) := mul_le_mul hq6 hPs4 (by positivity) (by positivity)
    have h2 : 1 / P ^ 6 * (2 * P ^ 4) = 2 / P ^ 2 := by field_simp
    have h3 : 2 / P ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hhot4 : ∀ x ∈ Icc xh (xh + 1 / (4 * refA ν β)), ‖u x‖ ≤ B * Ps ^ (-(4 : ℝ)) := by
    intro x hx
    obtain ⟨k1, -⟩ := r1hot x (hZh.trans hx.1)
    have h1 : Ps ^ (-(4 : ℝ)) = 1 / Ps ^ 4 := by
      rw [Real.rpow_neg hPs0.le, one_div]
      congr 1
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, mul_one_div, le_div_iff₀ (by positivity)]
    have h2 : T₀ * q * (1 + x) ^ (1 / 2 : ℝ) ≤ T₀ * q * 2 :=
      mul_le_mul_of_nonneg_left (hr2 (by linarith [hx.1]) (by linarith [hx.2])) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right (k1.trans h2) (by positivity : 0 ≤ Ps ^ 4)
    have h4 := mul_le_mul_of_nonneg_left hqPs hT₀0.le
    linarith
  have htr : ‖u xh‖ ≤ B / Ps ^ 2 ∧ Ps⁻¹ * ‖u' xh‖ ≤ B / Ps ^ 2 := by
    obtain ⟨k1, k2, -⟩ := r1hot xh hZh
    have hPs1 : 1 ≤ Ps := by linarith [F.hPs12]
    have hPs24 : Ps ^ 2 ≤ Ps ^ 4 := pow_le_pow_right₀ hPs1 (by norm_num)
    have h2 : T₀ * q * (1 + xh) ^ (1 / 2 : ℝ) ≤ T₀ * q * 2 :=
      mul_le_mul_of_nonneg_left (hr2 (by linarith) (by linarith)) (by positivity)
    have h5 : 2 * q * Ps ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hPs24 (by positivity)).trans hqPs
    have h4 := mul_le_mul_of_nonneg_left h5 hT₀0.le
    constructor
    · rw [le_div_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_right (k1.trans h2) (by positivity : 0 ≤ Ps ^ 2)
      linarith
    · have h6 : Ps⁻¹ * ‖u' xh‖ ≤ ‖u' xh‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hPs1)
      rw [le_div_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_right (h6.trans k2) (by positivity : 0 ≤ Ps ^ 2)
      have h7 : 0 ≤ T₀ * q * Ps ^ 2 := by positivity
      linarith
  have hχ := hstrip hν1 hν2 F D hEc hFc (by rw [hμq]; exact hμ1) (by rw [hμq]; exact hμ0.le) hdom
    hrep φ l hφ hl3 B u u' v c hB0.le hu hu' hv hc
    (fun x hx => by
      obtain ⟨k1, k2⟩ := hval x (by linarith [hx.1])
      have h1 : B * (1 + x) ^ (1 / 2 : ℝ) ≤ B * 2 :=
        mul_le_mul_of_nonneg_left (hr2 (by linarith [hx.1]) (by linarith [hx.2])) hB0.le
      exact ⟨by linarith, by linarith⟩) hhot4 htr
  -- the pin coefficient
  have hcF : ∀ {y : ℂ} {r A : ℝ}, ‖y‖ ≤ A → ‖y - c * (r : ℂ)‖ ≤ A + ‖c‖ * |r| := by
    intro y r A h
    refine (norm_sub_le _ _).trans (add_le_add h (le_of_eq ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcG : ‖c‖ ≤ 66 * G / P := by
    obtain ⟨-, k2⟩ := hχ xc ⟨le_rfl, hch⟩
    have h1 : Ns * refA ν β ^ 9 * B / P ≤ B := by
      rw [div_le_iff₀ hP0]
      have := mul_le_mul_of_nonneg_right hNsP hB0.le
      linarith
    have h2 : ‖c * (refFaV ν β xc : ℂ)‖ ≤ ‖v xc‖ + ‖v xc - c * (refFaV ν β xc : ℂ)‖ := by
      have := norm_sub_le (v xc) (v xc - c * (refFaV ν β xc : ℂ))
      rwa [sub_sub_cancel] at this
    have h3 : ‖v xc‖ ≤ 2 * B := by
      refine (hval xc (by linarith)).2.trans ?_
      have := mul_le_mul_of_nonneg_left (hr2 (by linarith : 0 ≤ xc) (by linarith)) hB0.le
      linarith
    have h4 : h₀ / 2 * P ≤ |refFaV ν β xc| := by
      rw [refFaV_eq (by linarith : 0 ≤ xc), show -(xc * asmW' canonK canonK' β ν
        (mZero canonK canonK' β ν) xc) - 2 = -(xc * asmW' canonK canonK' β ν
        (mZero canonK canonK' β ν) xc + 2) by ring, abs_neg, hh₀]
      exact F.hedge
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
    have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg c)
    have h6 : ‖c‖ * (h₀ / 2 * P) ≤ 3 * B := by linarith
    rw [le_div_iff₀ hP0]
    have h7 : ‖c‖ * P ≤ 6 * (1 / h₀ * B) := by
      have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * (1 / h₀))
      have e : 2 * (1 / h₀) * (‖c‖ * (h₀ / 2 * P)) = ‖c‖ * P := by field_simp
      linarith
    have h8 : 1 / h₀ * B = 11 * (1 / h₀ * T₀ ^ 2) := by rw [hB]; ring
    linarith
  -- the pinned remainder on the strip
  have ha9 : 1 ≤ refA ν β ^ 9 := one_le_pow₀ ha1
  obtain ⟨X, hX⟩ : ∃ X, X = 66 * refA ν β ^ 9 * G / P := ⟨_, rfl⟩
  have hcX : ‖c‖ ≤ X := by
    refine hcG.trans ?_
    rw [hX]
    refine div_le_div_of_nonneg_right ?_ hP0.le
    have := mul_le_mul_of_nonneg_right ha9 hG0.le
    linarith
  have hχX : ∀ x ∈ Icc xc xh, ‖u x - c * (refFaU ν β x : ℂ)‖ ≤ X ∧
      ‖v x - c * (refFaV ν β x : ℂ)‖ ≤ X := by
    have h1 : Ns * refA ν β ^ 9 * B / P ≤ X := by
      rw [hX]
      refine div_le_div_of_nonneg_right ?_ hP0.le
      have h2 := mul_le_mul_of_nonneg_left hNsG (by positivity : 0 ≤ 11 * refA ν β ^ 9)
      have h3 : 0 ≤ refA ν β ^ 9 * G := by positivity
      rw [hB]; linarith
    intro x hx
    obtain ⟨k1, k2⟩ := hχ x hx
    exact ⟨k1.trans h1, k2.trans h1⟩
  have hfP : ∀ x, 0 ≤ x → 0 < asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ∧
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 4 * P * (1 + x) ^ 2 := by
    intro x hx
    obtain ⟨k1, k2, -⟩ := hfb x hx
    rw [hP]; exact ⟨k1, k2⟩
  have hsd := chi_strip_deriv hν1 hν2 hK1 F FR hfP D hEc hFc hl3 hode hcX hχX
  have hPX : 500 * (P * X) = 33000 * (refA ν β ^ 9 * G) := by rw [hX]; field_simp; ring
  rw [hPX] at hsd
  -- the derivatives of `F_a`
  obtain ⟨dF, cF1, cF2, -, -⟩ := refFa_deriv FR
  have e1 : ∀ x, ‖(refFaU1 ν β x : ℂ)‖ = |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x +
      x * f2 (refA ν β) (refMu ν β) ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) x| := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs]; unfold refFaU1; rw [abs_neg]
  have e2 : ∀ x, ‖(refFaV1 ν β x : ℂ)‖ = |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x +
      x * w2 (refA ν β) ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x| := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs]; unfold refFaV1; rw [abs_neg]
  have hsub1 : ∀ {y : ℂ} {r A M : ℝ}, ‖y‖ ≤ A → ‖(r : ℂ)‖ ≤ M → ‖y - c * (r : ℂ)‖ ≤ A + ‖c‖ * M := by
    intro y r A M h h'
    refine (norm_sub_le _ _).trans (add_le_add h ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h' (norm_nonneg _)
  have hwedge : ∀ x, xc ≤ x → ouW (refA ν β) x ≤ 100 * refA ν β ^ 2 / P := by
    intro x hx
    have h11 := edge_weights (a := refA ν β) (P := P) (μ := refMu ν β) (ν := ν) (δ := 1 - xc) ha hν1
      hν2.le (by
        have q1 := mul_le_mul_of_nonneg_left (by linarith : 1 - xc ≤ xh - xc) ha0.le
        have q2 : 0 ≤ refA ν β * (xh - xc) := mul_nonneg ha0.le (by linarith)
        linarith [F.hlen]) hP0 F.hPa hmu
    rw [sub_sub_cancel] at h11
    refine le_trans ?_ h11.2
    unfold ouW
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ xc) hx 2) ha0.le
    linarith
  -- assembling
  have hTX : X ≤ T / P := by
    rw [hX]
    refine div_le_div_of_nonneg_right ?_ hP0.le
    have := hTb (t := 66) (k := 9) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hTD : 33000 * (refA ν β ^ 9 * G) ≤ T := hTb (by norm_num) (by norm_num) (by norm_num)
  have hcGP : ∀ {M : ℝ}, 0 ≤ M → ‖c‖ * (M * P) ≤ 66 * G * M := by
    intro M hM
    have := mul_le_mul_of_nonneg_right hcG (by positivity : 0 ≤ M * P)
    refine this.trans (le_of_eq ?_)
    field_simp
  obtain ⟨p, hp⟩ : ∃ p, p = P ^ (-(H + 2)) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact Real.rpow_pos_of_pos hP0 _
  have hqp : q ≤ p := by
    rw [hq, hp]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hBp : P ^ (-(H + 5)) ≤ p := by
    rw [hp]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hhot' : ∀ x, cutPoint K P ≤ x → ‖v' x - c * (refFaV1 ν β x : ℂ)‖ ≤ 397 * G / P := by
    intro x hx
    obtain ⟨-, -, k3⟩ := r1hot x hx
    obtain ⟨r1, -⟩ := FR2.hot x hx
    rw [← e2] at r1
    refine (hsub1 k3 r1).trans ?_
    have h1 : ‖c‖ * 6 ≤ 396 * G / P := by
      have := mul_le_mul_of_nonneg_right hcG (by norm_num : (0 : ℝ) ≤ 6)
      refine this.trans (le_of_eq ?_); ring
    have h2 : T₀ / P ≤ G / P := div_le_div_of_nonneg_right hT₀G hP0.le
    have e : 397 * G / P = G / P + 396 * G / P := by ring
    linarith
  have hdχ : ∀ x, 0 < x → HasDerivAt (fun x => u x - c * (refFaU ν β x : ℂ))
      (u' x - c * (refFaU1 ν β x : ℂ)) x ∧
      HasDerivAt (fun x => v x - c * (refFaV ν β x : ℂ)) (v' x - c * (refFaV1 ν β x : ℂ)) x :=
    fun x hx => ⟨(hode x hx).1.1.sub (((dF x hx).1.ofReal_comp).const_mul c),
      (hode x hx).2.1.sub (((dF x hx).2.ofReal_comp).const_mul c)⟩
  have hchu : ∀ x, cutPoint K P ≤ x →
      ‖u x - c * (refFaU ν β x : ℂ)‖ ≤ T * p * (1 + x) ^ (1 / 2 : ℝ) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    obtain ⟨k1, -⟩ := r1hot x hx
    obtain ⟨f1, -⟩ := FH x hx
    have hr : 0 ≤ (1 + x) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hr4 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h1 : 5 * P * P ^ (-(H + 5)) * (1 + x) ^ (1 / 4 : ℝ) ≤
        5 * (p * (1 + x) ^ (1 / 2 : ℝ)) * P := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul hBp hr4 (Real.rpow_nonneg (by linarith) _) hp0.le)
        (by positivity : 0 ≤ 5 * P)
      linarith
    have h2 := hcF (r := refFaU ν β x) k1
    have h3 := mul_le_mul_of_nonneg_left (f1.trans h1) (norm_nonneg c)
    have h4 := hcGP (M := 5 * (p * (1 + x) ^ (1 / 2 : ℝ))) (by positivity)
    have h5 : T₀ * q * (1 + x) ^ (1 / 2 : ℝ) ≤ G * p * (1 + x) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hT₀G hqp hq0.le hG0.le) hr
    have h6 := mul_le_mul_of_nonneg_right (hTG (t := 331) (by norm_num) (by norm_num))
      (by positivity : 0 ≤ p * (1 + x) ^ (1 / 2 : ℝ))
    linarith
  refine ⟨hdχ, cu'.sub (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn cF1)),
    cv'.sub (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn cF2)),
    { hT := hT1
      lamb := hlP.trans (div_le_div_of_nonneg_right (by
        have := hTG (t := 1) (by norm_num) (by norm_num); linarith) hP0.le)
      hc := hcG.trans (div_le_div_of_nonneg_right (hTG (by norm_num) (by norm_num)) hP0.le)
      val := fun x hx => ?_
      chiV := fun x hx => ?_
      strip := fun x hx => ?_
      cold := fun x hx => ?_
      hotu := fun x hx => ?_
      hot := fun x hx => ?_ }⟩
  · obtain ⟨k1, k2⟩ := hval x hx
    have hr : 0 ≤ (1 + x) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : B ≤ T := hBG.trans (hTG (by norm_num) (by norm_num))
    exact ⟨k1.trans (mul_le_mul_of_nonneg_right h1 hr), k2.trans (mul_le_mul_of_nonneg_right h1 hr)⟩
  · obtain ⟨k1, k2⟩ := hval x hx
    have hr : 0 ≤ (1 + x) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hr1' := hr1 hx
    rcases le_total x (cutPoint K P) with h1 | h1
    · obtain ⟨f1, f2⟩ := FR.val x hx
      have h2 : 30 * P * (1 + x) ≤ 90 * (1 + x) ^ (1 / 2 : ℝ) * P := by
        have h3 : 1 + x ≤ 3 * (1 + x) ^ (1 / 2 : ℝ) := by linarith
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 30 * P)
        linarith
      have f1' : |refFaU ν β x| ≤ 90 * (1 + x) ^ (1 / 2 : ℝ) * P := by
        rw [refFaU_eq hx, abs_neg]; exact f1.trans h2
      have f2' : |refFaV ν β x| ≤ 90 * (1 + x) ^ (1 / 2 : ℝ) * P := by
        rw [refFaV_eq hx, show -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
            -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) by ring, abs_neg]
        exact f2.trans h2
      have h3 := hcGP (M := 90 * (1 + x) ^ (1 / 2 : ℝ)) (by positivity)
      have h4 := mul_le_mul_of_nonneg_right (hTG (t := 5951) (by norm_num) (by norm_num)) hr
      have h5 := mul_le_mul_of_nonneg_right hBG hr
      constructor
      · have := hcF (r := refFaU ν β x) k1
        have h6 := mul_le_mul_of_nonneg_left f1' (norm_nonneg c)
        linarith
      · have := hcF (r := refFaV ν β x) k2
        have h6 := mul_le_mul_of_nonneg_left f2' (norm_nonneg c)
        linarith
    · constructor
      · refine (hchu x h1).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hT0.le ?_) hr)
        rw [hp]; exact Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
      · obtain ⟨-, f2⟩ := FH x h1
        have h2 := hcF (r := refFaV ν β x) k2
        have h3 := mul_le_mul_of_nonneg_left f2 (norm_nonneg c)
        have h4 : ‖c‖ ≤ 66 * G := hcG.trans (div_le_self (by positivity) hP1)
        have h5 := mul_le_mul_of_nonneg_right (hTG (t := 341) (by norm_num) (by norm_num)) hr
        have h6 := mul_le_mul_of_nonneg_right hBG hr
        have h7 : G * 1 ≤ G * (1 + x) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hr1' hG0.le
        linarith
  · obtain ⟨k1, k2⟩ := hχX x hx
    obtain ⟨k3, k4⟩ := hsd x hx
    exact ⟨⟨k1.trans hTX, k2.trans hTX⟩, k3.trans hTD, k4.trans hTD⟩
  · -- the cold side
    have hx1 : x ≤ 1 := hx.2.trans hC1
    obtain ⟨-, r2, r3⟩ := FR.cold x hx
    rw [← e1] at r2
    rw [← e2] at r3
    have m0 := (ouW_pos (refA ν β / ν) x).le
    have m1 := (ouW_pos (refA ν β) x).le
    have kU : ouW (refA ν β / ν) x * ‖u' x - c * (refFaU1 ν β x : ℂ)‖ ≤
        4753 * (refA ν β * G) * refMu ν β := by
      have h1 := mul_le_mul_of_nonneg_left (hsub1 (le_refl ‖u' x‖) (le_refl ‖(refFaU1 ν β x : ℂ)‖)) m0
      have h2 := r1cold x ⟨hx.1, hx.2.trans hKKm⟩
      have h3 := mul_le_mul_of_nonneg_left r2 (norm_nonneg c)
      have h4 := hcGP (M := 72 * refA ν β * refMu ν β) (by positivity)
      have h5 : T₀ * refMu ν β ≤ refA ν β * G * refMu ν β :=
        mul_le_mul_of_nonneg_right (hT₀G.trans (le_mul_of_one_le_left hG0.le ha1)) hμ0.le
      linarith
    have hUT : 4753 * (refA ν β * G) ≤ T := by
      have := hTb (t := 4753) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      rwa [pow_one] at this
    have kU' : ‖u' x - c * (refFaU1 ν β x : ℂ)‖ ≤ T := by
      refine (hdν hx.1 hx1 (norm_nonneg _) (by positivity) kU).trans ?_
      have := hTb (t := 9506) (k := 3) (by norm_num) (by norm_num) (by norm_num)
      have e : 2 * refA ν β ^ 2 * (4753 * (refA ν β * G)) = 9506 * (refA ν β ^ 3 * G) := by ring
      rw [e]; exact this
    have kV : ouW (refA ν β) x * ‖v' x - c * (refFaV1 ν β x : ℂ)‖ ≤ T / P := by
      rcases le_total x xc with h1 | h1
      · have h2 := mul_le_mul_of_nonneg_left (hsub1 (le_refl ‖v' x‖) (le_refl ‖(refFaV1 ν β x : ℂ)‖)) m1
        have h3 := hflux x ⟨hx.1, h1⟩
        have h4 := mul_le_mul hcG r3 (mul_nonneg m1 (norm_nonneg _)) (by positivity)
        have h5 : 5 * T₀ ^ 2 / P + 66 * G / P * (14 * refA ν β ^ 2) ≤ T / P := by
          have e : 5 * T₀ ^ 2 / P + 66 * G / P * (14 * refA ν β ^ 2) =
              (5 * T₀ ^ 2 + 924 * (refA ν β ^ 2 * G)) / P := by field_simp; ring
          rw [e]
          refine div_le_div_of_nonneg_right ?_ hP0.le
          have h6 := hTb (t := 929) (k := 2) (by norm_num) (by norm_num) (by norm_num)
          have h7 : T₀ ^ 2 ≤ refA ν β ^ 2 * G :=
            hT2G.trans (le_mul_of_one_le_left hG0.le (one_le_pow₀ ha1))
          linarith
        linarith
      · have h2 := mul_le_mul (hwedge x h1) (hsd x ⟨h1, by linarith⟩).2 (norm_nonneg _)
          (by positivity)
        refine h2.trans ?_
        have e : 100 * refA ν β ^ 2 / P * (33000 * (refA ν β ^ 9 * G)) =
            3300000 * (refA ν β ^ 11 * G) / P := by field_simp; ring
        rw [e]
        exact div_le_div_of_nonneg_right (hTb (by norm_num) (by norm_num) (by norm_num)) hP0.le
    exact ⟨⟨kU.trans (mul_le_mul_of_nonneg_right hUT hμ0.le), kV⟩, kU',
      hd1 hx.1 hx1 (norm_nonneg _) kV⟩
  · obtain ⟨k1, k2, -⟩ := r1hot x hx
    have hr : 0 ≤ (1 + x) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : T₀ * q ≤ T * p := mul_le_mul (hT₀G.trans (by
      have := hTG (t := 1) (by norm_num) (by norm_num); linarith)) hqp hq0.le hT0.le
    rw [← hp]
    exact ⟨k1.trans (mul_le_mul_of_nonneg_right h1 hr), k2.trans h1⟩
  · have hx0 : 0 ≤ x := by linarith
    obtain ⟨k1, k2, k3⟩ := r1hot x hx
    obtain ⟨r1, r2⟩ := FR2.hot x hx
    rw [← e1, ← hp] at r2
    rw [← hp]
    refine ⟨⟨hchu x hx, ?_⟩, ?_, (hhot' x hx).trans (div_le_div_of_nonneg_right
      (hTG (by norm_num) (by norm_num)) hP0.le)⟩
    · have h1 : ‖(refFaU1 ν β x : ℂ)‖ ≤ p * (1 + x) ^ 2 := by
        linarith [abs_nonneg (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x)]
      refine (hsub1 k2 h1).trans ?_
      have h2 : ‖c‖ ≤ 66 * G := hcG.trans (div_le_self (by positivity) hP1)
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ p * (1 + x) ^ 2)
      have h4 : T₀ * q ≤ G * p := mul_le_mul hT₀G hqp hq0.le hG0.le
      have h5 : G * p * 1 ≤ G * p * (1 + x) ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
      have h6 := mul_le_mul_of_nonneg_right (hTG (t := 67) (by norm_num) (by norm_num))
        (by positivity : 0 ≤ p * (1 + x) ^ 2)
      linarith
    · have hxK0 : 0 < cutPoint K P := by linarith
      have h1 := value_of_deriv (w := fun x => v x - c * (refFaV ν β x : ℂ))
        (w' := fun x => v' x - c * (refFaV1 ν β x : ℂ)) (r₁ := cutPoint K P) (r₂ := x)
        (D := 397 * G / P) (fun t ht => (hdχ t (by linarith [ht.1])).2)
        (fun t ht => hhot' t ht.1) (x := x) (y := cutPoint K P) ⟨hx, le_rfl⟩ ⟨le_rfl, hx⟩
      have h2 := (hχX (cutPoint K P) ⟨by linarith, hZh⟩).2
      rw [abs_of_nonneg (by linarith : 0 ≤ x - cutPoint K P)] at h1
      refine h1.trans ?_
      have h3 : 397 * G / P * (x - cutPoint K P) ≤ 397 * G / P * (1 + x) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : X ≤ X * (1 + x) := le_mul_of_one_le_right ((norm_nonneg _).trans hcX) (by linarith)
      have h5 : X + 397 * G / P ≤ T / P := by
        have e : X + 397 * G / P = (66 * (refA ν β ^ 9 * G) + 397 * G) / P := by rw [hX]; ring
        rw [e]
        refine div_le_div_of_nonneg_right ?_ hP0.le
        have h6 := hTb (t := 463) (k := 9) (by norm_num) (by norm_num) (by norm_num)
        have h7 : G ≤ refA ν β ^ 9 * G := le_mul_of_one_le_left hG0.le ha9
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ 1 + x)
      linarith

end ThermoBlowup.CentralCol
