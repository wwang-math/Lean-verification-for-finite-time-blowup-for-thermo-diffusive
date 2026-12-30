/-
Copyright (c) 2026. All rights reserved.

# Lemmas `filteredprepv6:pinned`, `filteredprepv6:columns` and Theorem `centralpinv4:theorem`

for the two pinned central columns `χ_i = φ_i − (ℓφ_i)F_a`, `i ∈ {s, amp}`, of the constructed family:

* `zone_integral`, `zone_norm`: Gaussian integrals of functions bounded in three zones;
* `CentralBounds.dil_pointwise`, `.dil_norm`, `.dil_natural`: the pointwise bounds and the weighted
  Gaussian and natural norms of `Dχ_i = −xχ_i'`;
* `CentralBounds.wide_norm`, `.y0_norm`: the norms in `X̃ = L²(e^{−ax²/4}dx)` and in `Y₀`;
* `central_pinned_core`: the bounds for `χ_i ∈ D(𝓛)` as an element of the space;
* **`filteredprepv6_pinned_family`** (paper lines 24435–24565), **`filteredprepv6_columns_family`**
  (paper lines 24566–24640, and Theorem `centralpinv4:theorem`, lines 17357–17528).
-/
import ThermoBlowup.CentralCore

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.CentralCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol

/-! ### Gaussian integrals of functions bounded in three zones -/

/-- The moment constant `3⌈2J⌉!e²`. -/
noncomputable def momC (J : ℝ) : ℝ := 3 * ((Nat.ceil (2 * J)).factorial : ℝ) * Real.exp 2

lemma momC_nonneg (J : ℝ) : 0 ≤ momC J := by unfold momC; positivity

/-- `∫₀^∞ m_b f` for `0 ≤ f` with `m_bf ≤ A₁` on `(0, r₁]`, `m_bf ≤ A₂` on `(r₁, r₂]` and
`f ≤ A₃(1 + x)^{2J}` beyond `r₂`. -/
lemma zone_integral {b r₁ r₂ A₁ A₂ A₃ J : ℝ} (hb : 1 ≤ b) (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hJ : 0 ≤ J) {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hA₃0 : 0 ≤ A₃) (hA₁ : ∀ x ∈ Ioc 0 r₁, ouW b x * f x ≤ A₁)
    (hA₂ : ∀ x ∈ Ioc r₁ r₂, ouW b x * f x ≤ A₂)
    (hA₃ : ∀ x, r₂ < x → f x ≤ A₃ * (1 + x) ^ (2 * J)) :
    IntegrableOn (fun x => ouW b x * f x) (Ioi 0) ∧
      ∫ x in Ioi 0, ouW b x * f x ≤ A₁ * r₁ + A₂ * (r₂ - r₁) + A₃ * momC J := by
  have hr20 : 0 ≤ r₂ := h0.trans h12
  obtain ⟨i3, m3⟩ := tail_moment (a := b) (r := r₂) (J := J) hb hr20 hJ
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => ouW b x * f x := ⟨_, rfl⟩
  have hFx : ∀ x, F x = ouW b x * f x := fun x => by rw [hF]
  have hFc : ContinuousOn F (Ici 0) := by
    rw [hF]; exact (continuous_ouW b).continuousOn.mul hc
  have hF0 : ∀ x, 0 ≤ x → 0 ≤ F x := fun x hx => by
    rw [hF]; exact mul_nonneg (ouW_pos _ _).le (hf0 x hx)
  have c1 : IntegrableOn F (Ioc 0 r₁) :=
    ((hFc.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have c2 : IntegrableOn F (Ioc r₁ r₂) :=
    ((hFc.mono fun x (hx : x ∈ Icc r₁ r₂) => h0.trans hx.1).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hpt : ∀ x ∈ Ioi r₂, F x ≤ A₃ * (ouW b x * (1 + x) ^ (2 * J)) := by
    intro x hx
    rw [hFx]
    have := mul_le_mul_of_nonneg_left (hA₃ x hx) (ouW_pos b x).le
    linarith
  have c3 : IntegrableOn F (Ioi r₂) := by
    refine Integrable.mono' (i3.const_mul A₃) ?_ ?_
    · exact (hFc.mono fun x hx => hr20.trans (le_of_lt hx)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (hF0 x (hr20.trans (le_of_lt hx)))]
      exact hpt x hx
  have u1 : Ioc 0 r₁ ∪ Ioc r₁ r₂ = Ioc 0 r₂ := Ioc_union_Ioc_eq_Ioc h0 h12
  have u2 : Ioc 0 r₂ ∪ Ioi r₂ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hr20
  have c12 : IntegrableOn F (Ioc 0 r₂) := by rw [← u1]; exact c1.union c2
  have c : IntegrableOn F (Ioi 0) := by rw [← u2]; exact c12.union c3
  rw [← hF]
  refine ⟨c, ?_⟩
  have s1 : ∫ x in Ioi 0, F x = (∫ x in Ioc 0 r₁, F x) + (∫ x in Ioc r₁ r₂, F x) +
      ∫ x in Ioi r₂, F x := by
    rw [← u2, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi c12 c3, ← u1,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc c1 c2]
  rw [s1]
  have b1 : ∫ x in Ioc 0 r₁, F x ≤ A₁ * r₁ := by
    have h1 := setIntegral_mono_on c1 (integrableOn_const (C := A₁) (by simp))
      measurableSet_Ioc fun x hx => by rw [hFx]; exact hA₁ x hx
    refine h1.trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h0, sub_zero, mul_comm]
  have b2 : ∫ x in Ioc r₁ r₂, F x ≤ A₂ * (r₂ - r₁) := by
    have h1 := setIntegral_mono_on c2 (integrableOn_const (C := A₂) (by simp))
      measurableSet_Ioc fun x hx => by rw [hFx]; exact hA₂ x hx
    refine h1.trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h12, mul_comm]
  have b3 : ∫ x in Ioi r₂, F x ≤ A₃ * momC J := by
    have h1 : ∫ x in Ioi r₂, F x ≤ ∫ x in Ioi r₂, A₃ * (ouW b x * (1 + x) ^ (2 * J)) :=
      setIntegral_mono_on c3 (i3.const_mul A₃) measurableSet_Ioi hpt
    rw [integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (m3.trans ?_) hA₃0)
    refine mul_le_of_le_one_left (momC_nonneg J) ?_
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (b - 1) * r₂ ^ 2 / 2 := by
      have : 0 ≤ b - 1 := by linarith
      positivity
    linarith
  linarith

/-- The `L²(m_b)` norm of a function bounded in three zones. -/
lemma zone_norm {b r₁ r₂ A₁ A₂ A₃ J N : ℝ} (hb : 1 ≤ b) (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hJ : 0 ≤ J) {w : ℝ → ℂ} (hc : ContinuousOn w (Ici 0)) (hA₃0 : 0 ≤ A₃)
    (hA₁ : ∀ x ∈ Ioc 0 r₁, ouW b x * ‖w x‖ ^ 2 ≤ A₁)
    (hA₂ : ∀ x ∈ Ioc r₁ r₂, ouW b x * ‖w x‖ ^ 2 ≤ A₂)
    (hA₃ : ∀ x, r₂ < x → ‖w x‖ ^ 2 ≤ A₃ * (1 + x) ^ (2 * J)) (hN0 : 0 ≤ N)
    (hN : A₁ * r₁ + A₂ * (r₂ - r₁) + A₃ * momC J ≤ N ^ 2) :
    MemLp w 2 (ouMeasure b) ∧ ‖R10.toLpOU b w‖ ≤ N := by
  obtain ⟨c, h2⟩ := zone_integral (f := fun x => ‖w x‖ ^ 2) hb h0 h12 hJ (hc.norm.pow 2)
    (fun x _ => sq_nonneg _) hA₃0 hA₁ hA₂ hA₃
  have hmeas : AEStronglyMeasurable w (ouMeasure b) :=
    ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_ac (ouMeasure_ac' b)
  have h1 : MemLp w 2 (ouMeasure b) :=
    (memLp_two_iff_integrable_sq_norm hmeas).mpr (integrable_ouMeasure_of_integrableOn c)
  refine ⟨h1, le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hN0 ?_⟩
  rw [norm_toLpOU_sq h1, integral_ouMeasure_real]
  exact h2.trans hN

/-! ### The dilation of the pinned columns -/

section

variable {H K KZ Cr T : ℝ} {ω : ℝ → ℝ} {ν β P Ps μ lam xc s xh Z : ℝ} {c : ℂ}
  {u u' v χu χu' χv χv' : ℝ → ℂ}

/-- The pointwise bounds of `Dχ = −xχ'`. -/
lemma CentralBounds.dil_pointwise
    (B : CentralBounds H K T (refA ν β) P ν μ lam xc xh c u u' v χu χu' χv χv')
    (F : FrameData H K KZ Cr ω ν β (refA ν β) P Ps μ xc s xh Z) (hH : 0 ≤ H) :
    (∀ x ∈ Icc (0 : ℝ) 3, x * ‖χu' x‖ ≤ 48 * T ∧ x * ‖χv' x‖ ≤ 48 * T) ∧
    (∀ x, 0 ≤ x → x * ‖χu' x‖ ≤ 2 * T * (1 + x) ^ 3 ∧ x * ‖χv' x‖ ≤ 2 * T * (1 + x) ^ 3) ∧
    ∀ x, cutPoint K P ≤ x → x * ‖χu' x‖ ≤ T * P ^ (-(H + 2)) * (1 + x) ^ 3 ∧
      x * ‖χv' x‖ ≤ T / P * (1 + x) := by
  have hP0 : 0 < P := by linarith [F.hP12]
  have hP1 : 1 ≤ P := by linarith [F.hP12]
  have hT0 : 0 < T := by linarith [B.hT]
  have hp1 : P ^ (-(H + 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
  have hp0 : 0 < P ^ (-(H + 2)) := Real.rpow_pos_of_pos hP0 _
  have hZ1 : 1 ≤ cutPoint K P := F.hs1.trans F.hsK
  have hhot : ∀ x, cutPoint K P ≤ x → x * ‖χu' x‖ ≤ T * P ^ (-(H + 2)) * (1 + x) ^ 3 ∧
      x * ‖χv' x‖ ≤ T / P * (1 + x) := by
    intro x hx
    obtain ⟨⟨-, k2⟩, -, k4⟩ := B.hot x hx
    have hx0 : 0 ≤ x := by linarith
    constructor
    · have h1 := mul_le_mul (by linarith : x ≤ 1 + x) k2 (norm_nonneg _) (by linarith)
      have e : (1 + x) * (T * P ^ (-(H + 2)) * (1 + x) ^ 2) = T * P ^ (-(H + 2)) * (1 + x) ^ 3 := by
        ring
      linarith
    · have h1 := mul_le_mul (by linarith : x ≤ 1 + x) k4 (norm_nonneg _) (by linarith)
      linarith
  have hnear : ∀ x, 0 ≤ x → x ≤ cutPoint K P → ‖χu' x‖ ≤ T ∧ ‖χv' x‖ ≤ T := by
    intro x h0 h1
    rcases le_total x (cutPoint (-K) P) with h2 | h2
    · exact (B.cold x ⟨h0, h2⟩).2
    · exact (B.strip x ⟨F.hxcK.trans h2, h1.trans F.hxhK⟩).2
  have henv : ∀ x, 0 ≤ x → x * ‖χu' x‖ ≤ 2 * T * (1 + x) ^ 3 ∧
      x * ‖χv' x‖ ≤ 2 * T * (1 + x) ^ 3 := by
    intro x hx
    have h1x : 1 ≤ 1 + x := by linarith
    have e1 : 1 + x ≤ (1 + x) ^ 3 := le_self_pow₀ h1x (by norm_num)
    have e0 : 0 ≤ T * (1 + x) ^ 3 := by positivity
    rcases le_total x (cutPoint K P) with h | h
    · obtain ⟨k1, k2⟩ := hnear x hx h
      have h2 : ∀ {t : ℝ}, 0 ≤ t → t ≤ T → x * t ≤ 2 * T * (1 + x) ^ 3 := by
        intro t ht0 ht
        have h3 := mul_le_mul (by linarith : x ≤ 1 + x) ht ht0 (by linarith)
        have h4 := mul_le_mul_of_nonneg_right e1 hT0.le
        linarith
      exact ⟨h2 (norm_nonneg _) k1, h2 (norm_nonneg _) k2⟩
    · obtain ⟨k1, k2⟩ := hhot x h
      constructor
      · have h2 : T * P ^ (-(H + 2)) * (1 + x) ^ 3 ≤ T * (1 + x) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hT0.le hp1) (by positivity)
        linarith
      · have h2 : T / P * (1 + x) ≤ T * (1 + x) ^ 3 :=
          mul_le_mul (div_le_self hT0.le hP1) e1 (by linarith) hT0.le
        linarith
  refine ⟨fun x hx => ?_, henv, hhot⟩
  have hx64 : 2 * T * (1 + x) ^ 3 ≤ 128 * T := by
    have h1 := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2] : 1 + x ≤ 4) 3
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * T)
    linarith
  rcases le_total x (cutPoint K P) with h | h
  · obtain ⟨k1, k2⟩ := hnear x hx.1 h
    have h2 : ∀ {t : ℝ}, 0 ≤ t → t ≤ T → x * t ≤ 48 * T := by
      intro t ht0 ht
      have := mul_le_mul hx.2 ht ht0 (by norm_num)
      linarith
    exact ⟨h2 (norm_nonneg _) k1, h2 (norm_nonneg _) k2⟩
  · obtain ⟨⟨-, k2⟩, -, k4⟩ := B.hot x h
    constructor
    · have h1 : ‖χu' x‖ ≤ 16 * T := by
        have h2 := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2] : 1 + x ≤ 4) 2
        have h3 := mul_le_mul (mul_le_of_le_one_right hT0.le hp1 : T * P ^ (-(H + 2)) ≤ T) h2
          (by positivity) hT0.le
        linarith
      have := mul_le_mul hx.2 h1 (norm_nonneg _) (by norm_num)
      linarith
    · have h1 : ‖χv' x‖ ≤ T := k4.trans (div_le_self hT0.le hP1)
      have := mul_le_mul hx.2 h1 (norm_nonneg _) (by norm_num)
      linarith

/-- The Gaussian weight beyond `x_c`. -/
lemma strip_mass (F : FrameData H K KZ Cr ω ν β (refA ν β) P Ps μ xc s xh Z) {x : ℝ} (hx : xc ≤ x) :
    ouW (refA ν β) x ≤ 50 * refA ν β ^ 2 / P := by
  obtain ⟨-, ha1, hx0, -, -, -, -, -, hmass⟩ := F.zones
  refine le_trans ?_ hmass
  unfold ouW
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx 2) (by linarith : 0 ≤ refA ν β)
  linarith

set_option maxHeartbeats 1000000 in
/-- **The weighted Gaussian norms of `Dχ`**: `‖(1 + x)^qDχ‖_{X²} ≤ N_qa²T/√P`. -/
lemma CentralBounds.dil_norm {q : ℝ}
    (B : CentralBounds H K T (refA ν β) P ν μ lam xc xh c u u' v χu χu' χv χv')
    (F : FrameData H K KZ Cr ω ν β (refA ν β) P Ps μ xc s xh Z) (hH : 0 ≤ H) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hq : 0 ≤ q)
    (hmu : μ ≤ 2 * refA ν β ^ 2 * Real.exp (-(refA ν β / (2 * ν))))
    (cu : ContinuousOn χu' (Ici 0)) (cv : ContinuousOn χv' (Ici 0)) {Du Dv : ℝ → ℂ}
    (hDu : Du = fun x : ℝ => -((x : ℂ) * χu' x)) (hDv : Dv = fun x : ℝ => -((x : ℂ) * χv' x)) :
    (MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Du x) 2 (ouMeasure (refA ν β)) ∧
      ‖R10.toLpOU (refA ν β) (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Du x)‖ ≤
        √(93 * 3 ^ (2 * q) + momC (q + 3)) * refA ν β ^ 2 * T / √P) ∧
    (MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Dv x) 2 (ouMeasure (refA ν β)) ∧
      ‖R10.toLpOU (refA ν β) (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Dv x)‖ ≤
        √(93 * 3 ^ (2 * q) + momC (q + 3)) * refA ν β ^ 2 * T / √P) := by
  obtain ⟨hP0, ha1, hx0, hx1, hcZ, hZ1, hZ2, -, -⟩ := F.zones
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have hP1 : 1 ≤ P := by linarith [F.hP12]
  have hT0 : 0 < T := by linarith [B.hT]
  have hKc := F.hxcK
  have hC1 := F.hK1
  have hC0 : 0 ≤ cutPoint (-K) P := hx0.trans hKc
  have hCZ : cutPoint (-K) P ≤ cutPoint K P := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 3 ^ (2 * q) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_rpow (by norm_num) (by linarith)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 93 * E + momC (q + 3) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; have := momC_nonneg (q + 3); linarith
  rw [← hE, ← hM]
  have hp : P ^ (-(H + 2)) ≤ 1 / P := by
    have h1 : P ^ (-(H + 2)) ≤ P ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    rwa [Real.rpow_neg hP0.le (1 : ℝ), Real.rpow_one, ← one_div] at h1
  have hp0 : 0 < P ^ (-(H + 2)) := Real.rpow_pos_of_pos hP0 _
  have hTP0 : 0 ≤ T ^ 2 / P := by positivity
  have ha2 : 1 ≤ refA ν β ^ 2 := one_le_pow₀ ha1
  have ha4 : refA ν β ^ 2 ≤ refA ν β ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
  -- the general statement
  have key : ∀ (y D : ℝ → ℂ), ContinuousOn y (Ici 0) → D = (fun x : ℝ => -((x : ℂ) * y x)) →
      (∀ x ∈ Icc 0 (cutPoint (-K) P), ouW (refA ν β) x * ‖y x‖ ^ 2 ≤
        32 * refA ν β ^ 4 * (T ^ 2 / P)) →
      (∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), ‖y x‖ ≤ T) →
      (∀ x, cutPoint K P ≤ x → x * ‖y x‖ ≤ T / P * (1 + x) ^ 3) →
      MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * D x) 2 (ouMeasure (refA ν β)) ∧
      ‖R10.toLpOU (refA ν β) (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * D x)‖ ≤
        √M * refA ν β ^ 2 * T / √P := by
    intro y D hy hD h1 h2 h3
    have hDc : ContinuousOn D (Ici 0) := by
      rw [hD]; exact (Complex.continuous_ofReal.continuousOn.mul hy).neg
    have hqc : ContinuousOn (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ)) (Ici 0) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact (continuousOn_const.add continuousOn_id).rpow_const fun x _ => Or.inr hq
    have hn : ∀ x : ℝ, 0 ≤ x → ‖(((1 + x) ^ q : ℝ) : ℂ) * D x‖ ^ 2 =
        (1 + x) ^ (2 * q) * (x * ‖y x‖) ^ 2 := by
      intro x hx
      have e1 : ‖D x‖ = x * ‖y x‖ := by
        rw [hD]; beta_reduce
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      have e2 : ((1 + x) ^ q) ^ 2 = (1 + x) ^ (2 * q) := by
        rw [← Real.rpow_natCast ((1 + x) ^ q) 2, ← Real.rpow_mul (by linarith)]
        congr 1; push_cast; ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _), e1, mul_pow, e2]
    have hq3 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → (1 + x) ^ (2 * q) ≤ E := by
      intro x hx hx2
      rw [hE]; exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hsP : √P * √P = P := Real.mul_self_sqrt hP0.le
    have hsP0 : 0 < √P := Real.sqrt_pos.mpr hP0
    refine zone_norm (b := refA ν β) (r₁ := cutPoint (-K) P) (r₂ := cutPoint K P)
      (A₁ := 32 * E * refA ν β ^ 4 * (T ^ 2 / P)) (A₂ := 61 * E * refA ν β ^ 4 * (T ^ 2 / P))
      (A₃ := (T / P) ^ 2) (J := q + 3) ha1 hC0 hCZ (by linarith) (hqc.mul hDc) (sq_nonneg _)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (by positivity) ?_
    · rw [hn x hx.1.le]
      have q1 := h1 x ⟨hx.1.le, hx.2⟩
      have q2 := hq3 x hx.1.le (by linarith [hx.2])
      have q3 : (x * ‖y x‖) ^ 2 ≤ ‖y x‖ ^ 2 := by
        refine pow_le_pow_left₀ (mul_nonneg hx.1.le (norm_nonneg _)) ?_ 2
        exact mul_le_of_le_one_left (norm_nonneg _) (hx.2.trans hC1)
      have q4 := mul_le_mul q2 q3 (sq_nonneg _) (by linarith)
      have q5 := mul_le_mul_of_nonneg_left q4 (ouW_pos (refA ν β) x).le
      have q6 := mul_le_mul_of_nonneg_left q1 (by linarith : 0 ≤ E)
      linarith
    · have hx0' : 0 ≤ x := hC0.trans hx.1.le
      rw [hn x hx0']
      have q2 := hq3 x hx0' (by linarith [hx.2])
      have q3 : (x * ‖y x‖) ^ 2 ≤ 121 / 100 * T ^ 2 := by
        have := pow_le_pow_left₀ (mul_nonneg hx0' (norm_nonneg _))
          (mul_le_mul (hx.2.trans hZ2) (h2 x ⟨hx.1.le, hx.2⟩) (norm_nonneg _) (by norm_num)) 2
        have e : (11 / 10 * T) ^ 2 = 121 / 100 * T ^ 2 := by ring
        linarith
      have q4 := mul_le_mul q2 q3 (sq_nonneg _) (by linarith)
      have q5 := mul_le_mul (strip_mass F (hKc.trans hx.1.le)) q4 (mul_nonneg
        (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)) (by positivity)
      have e : 50 * refA ν β ^ 2 / P * (E * (121 / 100 * T ^ 2)) =
          121 / 2 * E * refA ν β ^ 2 * (T ^ 2 / P) := by ring
      have q6 := mul_le_mul_of_nonneg_left ha4 (by positivity : 0 ≤ 121 / 2 * E * (T ^ 2 / P))
      have q7 : 0 ≤ E * refA ν β ^ 4 * (T ^ 2 / P) := by positivity
      linarith
    · have hx0' : 0 ≤ x := by linarith
      rw [hn x hx0']
      have q3 := pow_le_pow_left₀ (mul_nonneg hx0' (norm_nonneg _)) (h3 x hx.le) 2
      have q4 := mul_le_mul_of_nonneg_left q3 (Real.rpow_nonneg (by linarith : 0 ≤ 1 + x) (2 * q))
      refine q4.trans (le_of_eq ?_)
      have e : (1 + x) ^ (2 * (q + 3)) = (1 + x) ^ (2 * q) * (1 + x) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast (1 + x) 6, ← Real.rpow_add (by linarith)]
        congr 1; push_cast; ring
      rw [e]; ring
    · have e : (√M * refA ν β ^ 2 * T / √P) ^ 2 = M * refA ν β ^ 4 * (T ^ 2 / P) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hM0, Real.sq_sqrt hP0.le]; ring
      rw [e]
      have t1 : 32 * E * refA ν β ^ 4 * (T ^ 2 / P) * cutPoint (-K) P ≤
          32 * E * refA ν β ^ 4 * (T ^ 2 / P) := mul_le_of_le_one_right (by positivity) hC1
      have t2 : 61 * E * refA ν β ^ 4 * (T ^ 2 / P) * (cutPoint K P - cutPoint (-K) P) ≤
          61 * E * refA ν β ^ 4 * (T ^ 2 / P) :=
        mul_le_of_le_one_right (by positivity) (by linarith [F.hxc1])
      have t3 : (T / P) ^ 2 * momC (q + 3) ≤ momC (q + 3) * refA ν β ^ 4 * (T ^ 2 / P) := by
        have r1 : (T / P) ^ 2 ≤ T ^ 2 / P := by
          rw [div_pow]
          exact div_le_div_of_nonneg_left (by positivity) hP0 (le_self_pow₀ hP1 (by norm_num))
        have r2 : T ^ 2 / P ≤ refA ν β ^ 4 * (T ^ 2 / P) :=
          le_mul_of_one_le_left hTP0 (one_le_pow₀ ha1)
        have := mul_le_mul_of_nonneg_left (r1.trans r2) (momC_nonneg (q + 3))
        linarith
      have t4 : M * refA ν β ^ 4 * (T ^ 2 / P) = 32 * E * refA ν β ^ 4 * (T ^ 2 / P) +
          61 * E * refA ν β ^ 4 * (T ^ 2 / P) + momC (q + 3) * refA ν β ^ 4 * (T ^ 2 / P) := by
        rw [hM]; ring
      linarith
  obtain ⟨-, -, hhot⟩ := B.dil_pointwise F hH
  constructor
  · refine key χu' Du cu hDu (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨⟨k1, -⟩, k2, -⟩ := B.cold x hx
      have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 (hx.2.trans hC1)
      -- `m = m_ν·e^{a(1/ν − 1)x²/2}`
      have r1 : ouW (refA ν β) x ≤ ouW (refA ν β / ν) x *
          Real.exp (refA ν β / (2 * ν) - refA ν β / 2) := by
        unfold ouW
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : 0 ≤ refA ν β / (2 * ν) - refA ν β / 2 := by
          have h2 : refA ν β / 2 ≤ refA ν β / (2 * ν) :=
            div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith)
          linarith
        have h2 := mul_le_mul_of_nonneg_left hx2 h1
        have e : refA ν β / ν * x ^ 2 / 2 = refA ν β / (2 * ν) * x ^ 2 := by field_simp
        rw [e]; linarith
      have r2 : μ * Real.exp (refA ν β / (2 * ν) - refA ν β / 2) ≤ 32 * refA ν β ^ 4 / P := by
        have h1 := mul_le_mul_of_nonneg_right hmu
          (Real.exp_pos (refA ν β / (2 * ν) - refA ν β / 2)).le
        have e : 2 * refA ν β ^ 2 * Real.exp (-(refA ν β / (2 * ν))) *
            Real.exp (refA ν β / (2 * ν) - refA ν β / 2) =
            2 * refA ν β ^ 2 * Real.exp (-(refA ν β / 2)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [e] at h1
        refine h1.trans ?_
        rw [le_div_iff₀ hP0]
        have h2 := mul_le_mul_of_nonneg_left (scale_exp ha1 F.hPa)
          (by positivity : 0 ≤ 2 * refA ν β ^ 2)
        have e2 : 2 * refA ν β ^ 2 * (16 * refA ν β ^ 2) = 32 * refA ν β ^ 4 := by ring
        linarith
      have r3 := mul_le_mul_of_nonneg_right r1 (sq_nonneg ‖χu' x‖)
      have r4 := mul_le_mul k1 k2 (norm_nonneg _) (mul_nonneg hT0.le F.hμ0.le)
      have r5 := mul_le_mul_of_nonneg_right r4
        (Real.exp_pos (refA ν β / (2 * ν) - refA ν β / 2)).le
      have r6 := mul_le_mul_of_nonneg_left r2 (by positivity : 0 ≤ T ^ 2)
      have e : T ^ 2 * (32 * refA ν β ^ 4 / P) = 32 * refA ν β ^ 4 * (T ^ 2 / P) := by ring
      have e2 : ouW (refA ν β / ν) x * Real.exp (refA ν β / (2 * ν) - refA ν β / 2) *
          ‖χu' x‖ ^ 2 = ouW (refA ν β / ν) x * ‖χu' x‖ * ‖χu' x‖ *
            Real.exp (refA ν β / (2 * ν) - refA ν β / 2) := by ring
      linarith
    · exact (B.strip x ⟨hKc.trans hx.1, hx.2.trans F.hxhK⟩).2.1
    · have hx0' : 0 ≤ x := by linarith
      refine (hhot x hx).1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have := mul_le_mul_of_nonneg_left hp hT0.le
      rwa [mul_one_div] at this
  · refine key χv' Dv cv hDv (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨⟨-, k1⟩, -, k2⟩ := B.cold x hx
      have r4 := mul_le_mul k1 k2 (norm_nonneg _) (by positivity)
      have e : T / P * T = T ^ 2 / P := by ring
      have r5 : T ^ 2 / P ≤ refA ν β ^ 4 * (T ^ 2 / P) :=
        le_mul_of_one_le_left hTP0 (one_le_pow₀ ha1)
      have e2 : ouW (refA ν β) x * ‖χv' x‖ ^ 2 = ouW (refA ν β) x * ‖χv' x‖ * ‖χv' x‖ := by ring
      linarith
    · exact (B.strip x ⟨hKc.trans hx.1, hx.2.trans F.hxhK⟩).2.2
    · have hx0' : 0 ≤ x := by linarith
      refine (hhot x hx).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact le_self_pow₀ (by linarith) (by norm_num)

end

section

variable {H K KZ Cr T : ℝ} {ω : ℝ → ℝ} {ν β P Ps μ lam xc s xh Z : ℝ} {c : ℂ}
  {u u' v χu χu' χv χv' : ℝ → ℂ}

set_option maxHeartbeats 1000000 in
/-- **The natural fuel norms of `Dχ`**: `∫ m_ν|(Dχ)_u| ≤ CTμ`, `‖(Dχ)_u‖_{L²(m_ν)} ≤ CT√μ`. -/
lemma CentralBounds.dil_natural
    (B : CentralBounds H K T (refA ν β) P ν μ lam xc xh c u u' v χu χu' χv χv')
    (F : FrameData H K KZ Cr ω ν β (refA ν β) P Ps μ xc s xh Z) (hH : 1 ≤ H) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hwν : ouW (refA ν β / ν) (cutPoint (-K) P) ≤ μ) (hμl : P ^ (-3 : ℝ) ≤ μ)
    (cu : ContinuousOn χu' (Ici 0)) {Du : ℝ → ℂ} (hDu : Du = fun x : ℝ => -((x : ℂ) * χu' x)) :
    (IntegrableOn (fun x => ouW (refA ν β / ν) x * ‖Du x‖) (Ioi 0) ∧
      ∫ x in Ioi 0, ouW (refA ν β / ν) x * ‖Du x‖ ≤ (3 + momC (3 / 2)) * T * μ) ∧
    (MemLp Du 2 (ouMeasure (refA ν β / ν)) ∧
      ‖R10.toLpOU (refA ν β / ν) Du‖ ≤ √(3 + momC 3) * T * √μ) := by
  obtain ⟨hP0, ha1, hx0, hx1, hcZ, hZ1, hZ2, -, -⟩ := F.zones
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have hb1 : 1 ≤ refA ν β / ν := by
    rw [le_div_iff₀ hν0]; linarith
  have hP1 : 1 ≤ P := by linarith [F.hP12]
  have hT0 : 0 < T := by linarith [B.hT]
  have hKc := F.hxcK
  have hC1 := F.hK1
  have hC0 : 0 ≤ cutPoint (-K) P := hx0.trans hKc
  have hCZ : cutPoint (-K) P ≤ cutPoint K P := by linarith
  have hμ0 := F.hμ0
  have hμ1 := F.hμ1
  have hp0 : 0 < P ^ (-(H + 2)) := Real.rpow_pos_of_pos hP0 _
  have hpμ : P ^ (-(H + 2)) ≤ μ :=
    (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)).trans hμl
  have hp1 : P ^ (-(H + 2)) ≤ 1 := hpμ.trans hμ1
  obtain ⟨-, -, hhot⟩ := B.dil_pointwise F (by linarith)
  have hDc : ContinuousOn Du (Ici 0) := by
    rw [hDu]; exact (Complex.continuous_ofReal.continuousOn.mul cu).neg
  have hn : ∀ x : ℝ, 0 ≤ x → ‖Du x‖ = x * ‖χu' x‖ := by
    intro x hx
    rw [hDu]; beta_reduce
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  have hstrip : ∀ x ∈ Ioc (cutPoint (-K) P) (cutPoint K P), ouW (refA ν β / ν) x ≤ μ ∧
      ‖Du x‖ ≤ 11 / 10 * T := by
    intro x hx
    have hx0' : 0 ≤ x := hC0.trans hx.1.le
    constructor
    · refine le_trans ?_ hwν
      unfold ouW
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC0 hx.1.le 2)
        (by linarith : 0 ≤ refA ν β / ν)
      linarith
    · rw [hn x hx0']
      exact mul_le_mul (hx.2.trans hZ2) (B.strip x ⟨hKc.trans hx.1.le, hx.2.trans F.hxhK⟩).2.1
        (norm_nonneg _) (by norm_num)
  have hTμ : 0 ≤ T * μ := by positivity
  constructor
  · have h1 := zone_integral (b := refA ν β / ν) (r₁ := cutPoint (-K) P) (r₂ := cutPoint K P)
      (A₁ := T * μ) (A₂ := 11 / 10 * T * μ) (A₃ := T * μ) (J := 3 / 2) hb1 hC0 hCZ (by norm_num)
      (f := fun x => ‖Du x‖) hDc.norm (fun x _ => norm_nonneg _) hTμ
      (fun x hx => by
        rw [hn x hx.1.le]
        obtain ⟨⟨k1, -⟩, -⟩ := B.cold x ⟨hx.1.le, hx.2⟩
        have h2 := mul_le_mul_of_nonneg_left (hx.2.trans hC1)
          (mul_nonneg (ouW_pos (refA ν β / ν) x).le (norm_nonneg (χu' x)))
        linarith)
      (fun x hx => by
        obtain ⟨k1, k2⟩ := hstrip x hx
        have := mul_le_mul k1 k2 (norm_nonneg _) hμ0.le
        linarith)
      (fun x hx => by
        have hx0' : 0 ≤ x := by linarith
        rw [hn x hx0']
        refine (hhot x hx.le).1.trans ?_
        have e : (1 + x) ^ (2 * (3 / 2 : ℝ)) = (1 + x) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast]; norm_num
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpμ hT0.le) (by positivity))
    refine ⟨h1.1, h1.2.trans ?_⟩
    have t1 : T * μ * cutPoint (-K) P ≤ T * μ := mul_le_of_le_one_right hTμ hC1
    have t2 : 11 / 10 * T * μ * (cutPoint K P - cutPoint (-K) P) ≤ 11 / 10 * T * μ :=
      mul_le_of_le_one_right (by positivity) (by linarith [F.hxc1])
    linarith
  · refine zone_norm (b := refA ν β / ν) (r₁ := cutPoint (-K) P) (r₂ := cutPoint K P)
      (A₁ := T ^ 2 * μ) (A₂ := 121 / 100 * T ^ 2 * μ) (A₃ := T ^ 2 * μ) (J := 3) hb1 hC0 hCZ
      (by norm_num) hDc (by positivity) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      (by have := momC_nonneg 3; positivity) ?_
    · rw [hn x hx.1.le]
      obtain ⟨⟨k1, -⟩, k2, -⟩ := B.cold x ⟨hx.1.le, hx.2⟩
      have q3 : (x * ‖χu' x‖) ^ 2 ≤ ‖χu' x‖ ^ 2 := by
        refine pow_le_pow_left₀ (mul_nonneg hx.1.le (norm_nonneg _)) ?_ 2
        exact mul_le_of_le_one_left (norm_nonneg _) (hx.2.trans hC1)
      have q4 := mul_le_mul_of_nonneg_left q3 (ouW_pos (refA ν β / ν) x).le
      have q5 := mul_le_mul k1 k2 (norm_nonneg _) hTμ
      have e2 : ouW (refA ν β / ν) x * ‖χu' x‖ ^ 2 = ouW (refA ν β / ν) x * ‖χu' x‖ * ‖χu' x‖ := by
        ring
      linarith
    · obtain ⟨k1, k2⟩ := hstrip x hx
      have k3 := pow_le_pow_left₀ (norm_nonneg _) k2 2
      have := mul_le_mul k1 k3 (sq_nonneg _) hμ0.le
      linarith
    · have hx0' : 0 ≤ x := by linarith
      rw [hn x hx0']
      have k1 := pow_le_pow_left₀ (mul_nonneg hx0' (norm_nonneg _)) (hhot x hx.le).1 2
      have e : (1 + x) ^ (2 * (3 : ℝ)) = (1 + x) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
      rw [e]
      refine k1.trans ?_
      have k2 : (P ^ (-(H + 2))) ^ 2 ≤ μ := by
        have h3 : (P ^ (-(H + 2))) ^ 2 ≤ P ^ (-(H + 2)) := by
          have := mul_le_mul_of_nonneg_left hp1 hp0.le
          have e2 : (P ^ (-(H + 2))) ^ 2 = P ^ (-(H + 2)) * P ^ (-(H + 2)) := by ring
          linarith
        exact h3.trans hpμ
      have k3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k2 (sq_nonneg T))
        (by positivity : 0 ≤ (1 + x) ^ 6)
      refine le_trans (le_of_eq ?_) k3
      ring
    · have hm := momC_nonneg 3
      have e : (√(3 + momC 3) * T * √μ) ^ 2 = (3 + momC 3) * T ^ 2 * μ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hμ0.le]
      rw [e]
      have t1 : T ^ 2 * μ * cutPoint (-K) P ≤ T ^ 2 * μ := mul_le_of_le_one_right (by positivity) hC1
      have t2 : 121 / 100 * T ^ 2 * μ * (cutPoint K P - cutPoint (-K) P) ≤ 121 / 100 * T ^ 2 * μ :=
        mul_le_of_le_one_right (by positivity) (by linarith [F.hxc1])
      have t3 : 0 ≤ T ^ 2 * μ := by positivity
      linarith

/-- The norms in the wider Gaussian space `X̃ = L²(e^{−ax²/4}dx)`. -/
lemma CentralBounds.wide_norm
    (B : CentralBounds H K T (refA ν β) P ν μ lam xc xh c u u' v χu χu' χv χv')
    (ha : 2 ≤ refA ν β) (cu : ContinuousOn χu (Ici 0)) (cv : ContinuousOn χv (Ici 0)) :
    (MemLp χu 2 (ouMeasure (refA ν β / 2)) ∧ MemLp χv 2 (ouMeasure (refA ν β / 2))) ∧
      ‖R10.toLpOU (refA ν β / 2) χu‖ ≤ √(momC (1 / 2)) * T ∧
      ‖R10.toLpOU (refA ν β / 2) χv‖ ≤ √(momC (1 / 2)) * T := by
  have hT0 : 0 < T := by linarith [B.hT]
  have key : ∀ y : ℝ → ℂ, ContinuousOn y (Ici 0) →
      (∀ x, 0 ≤ x → ‖y x‖ ≤ T * (1 + x) ^ (1 / 2 : ℝ)) →
      MemLp y 2 (ouMeasure (refA ν β / 2)) ∧ ‖R10.toLpOU (refA ν β / 2) y‖ ≤ √(momC (1 / 2)) * T := by
    intro y hy h
    refine zone_norm (b := refA ν β / 2) (r₁ := 0) (r₂ := 0) (A₁ := 0) (A₂ := 0) (A₃ := T ^ 2)
      (J := 1 / 2) (by linarith) le_rfl le_rfl (by norm_num) hy (sq_nonneg _)
      (fun x hx => absurd hx.1 (not_lt.mpr hx.2)) (fun x hx => absurd hx.1 (not_lt.mpr hx.2))
      (fun x hx => ?_) (by positivity) ?_
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (h x hx.le) 2
      refine h1.trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast ((1 + x) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
      congr 2; push_cast; ring
    · rw [mul_pow, Real.sq_sqrt (momC_nonneg _)]
      linarith
  obtain ⟨m1, m2⟩ := key χu cu fun x hx => (B.chiV x hx).1
  obtain ⟨m3, m4⟩ := key χv cv fun x hx => (B.chiV x hx).2
  exact ⟨⟨m1, m3⟩, m2, m4⟩

set_option maxHeartbeats 1000000 in
/-- **The observation norm of the pinned central column**: `‖χ‖_{Y₀} ≤ 201K_Za²T/P`. -/
lemma CentralBounds.y0_norm {Mo : ℝ} {W : H2Space (refA ν β)}
    (B : CentralBounds H K T (refA ν β) P ν μ lam xc xh c u u' v χu χu' χv χv')
    (F : FrameData H K KZ Cr ω ν β (refA ν β) P Ps μ xc s xh Z) (hH : 0 ≤ H) (hKZ : 1 ≤ KZ)
    (hMo : Mo ≤ K) (D : ProfileCoupledData ν β (refA ν β)) (hEc : Continuous D.prof.E)
    (hW : R10.pairFormDomain D.ha W)
    (h1 : ∀ x, 0 ≤ x → ouRep D.ha W.1 x = χu x) (h2 : ∀ x, 0 ≤ x → ouRep D.ha W.2 x = χv x) :
    R10.y0Norm D.ha D.prof P Mo W ≤ 201 * KZ * refA ν β ^ 2 * T / P := by
  obtain ⟨hP0, ha1, hx0, hx1, hcZ, hZ1, hZ2, -, -⟩ := F.zones
  have ha0 : 0 < refA ν β := by linarith
  have hP1 : 1 ≤ P := by linarith [F.hP12]
  have hT0 : 0 < T := by linarith [B.hT]
  have hKZ0 : 0 < KZ := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = P ^ (-(H + 2)) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact Real.rpow_pos_of_pos hP0 _
  have hpow2 : ∀ {t : ℝ}, t ≤ -2 → P ^ t ≤ 1 / P ^ 2 := by
    intro t ht
    have q1 := Real.rpow_le_rpow_of_exponent_le hP1 ht
    have q2 : P ^ (-2 : ℝ) = 1 / P ^ 2 := by
      rw [Real.rpow_neg hP0.le, one_div]
      congr 1
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [q2] at q1
  have hp2 : p ≤ 1 / P ^ 2 := by rw [hp]; exact hpow2 (by linarith)
  have hstripsub : ∀ x ∈ R10.obsStrip P Mo, x ∈ Icc xc xh ∧ 0 ≤ x := by
    intro x hx
    obtain ⟨hx0', hx2⟩ := hx
    have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP1
    have h3 := abs_le.mp (hx2.trans (mul_le_mul_of_nonneg_right hMo hlogP))
    have h4 : x ≤ cutPoint K P := by
      unfold cutPoint
      have : x - 1 ≤ (K * Real.log P - innerC0) / P := by
        rw [le_div_iff₀ hP0]; linarith [h3.2]
      linarith
    have h5 : cutPoint (-K) P ≤ x := by
      unfold cutPoint
      have : (-K * Real.log P - innerC0) / P ≤ x - 1 := by
        rw [div_le_iff₀ hP0]; linarith [h3.1]
      linarith
    exact ⟨⟨F.hxcK.trans h5, h4.trans F.hxhK⟩, hx0.trans (F.hxcK.trans h5)⟩
  have hr2 : ∀ {x : ℝ}, 0 ≤ x → x ≤ 3 → (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
    intro x h h'
    calc (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hw := weighted_fuel F D hEc hW.1 (G₁ := 2 * T) (G₂ := T / P) (G₃ := T * p)
    (fun x hx => by
      rw [h1 x hx.1]
      refine (B.chiV x hx.1).1.trans ?_
      have := mul_le_mul_of_nonneg_left (hr2 hx.1 (by linarith [hx.2])) hT0.le
      linarith)
    (fun x hx => by
      rw [h1 x (hx0.trans hx.1)]
      exact (B.strip x ⟨hx.1, hx.2.trans F.hxhK⟩).1.1)
    (fun x hx => by
      have hx0' : 0 ≤ x := by linarith
      rw [h1 x hx0']
      have k1 := (B.hot x hx).1.1
      rw [← hp] at k1
      refine k1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [show (1 + x) ^ 2 = (1 + x) ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hSE : ‖(D.prof.SE.op : Lp ℂ 2 (ouMeasure (refA ν β)) →L[ℂ]
      Lp ℂ 2 (ouMeasure (refA ν β))) W.1‖ ≤ 200 * KZ * refA ν β ^ 2 * T / P := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (hw.trans ?_)
    obtain ⟨S, hS⟩ : ∃ S, S = T ^ 2 / P ^ 2 := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by rw [hS]; positivity
    have t1 : P ^ (-(H + 12)) * (2 * T) ^ 2 ≤ 4 * S := by
      have := mul_le_mul_of_nonneg_right (hpow2 (by linarith : -(H + 12) ≤ -2))
        (sq_nonneg (2 * T))
      refine this.trans (le_of_eq ?_)
      rw [hS]; ring
    have t2 : 900 * KZ * refA ν β ^ 3 * (T / P) ^ 2 = 900 * KZ * refA ν β ^ 3 * S := by
      rw [hS, div_pow]
    have t3 : 30000 * refA ν β ^ 2 * P * (T * p) ^ 2 ≤ 30000 * refA ν β ^ 2 * S := by
      have q1 : P * p ^ 2 ≤ 1 / P ^ 2 := by
        have q2 := pow_le_pow_left₀ hp0.le hp2 2
        have q3 := mul_le_mul_of_nonneg_left q2 hP0.le
        refine q3.trans ?_
        have e : P * (1 / P ^ 2) ^ 2 = 1 / P ^ 3 := by field_simp
        rw [e]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hP1 (by norm_num))
      have q4 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ 30000 * refA ν β ^ 2 * T ^ 2)
      rw [hS]
      have e : 30000 * refA ν β ^ 2 * T ^ 2 * (1 / P ^ 2) =
          30000 * refA ν β ^ 2 * (T ^ 2 / P ^ 2) := by ring
      linarith
    have e : (200 * KZ * refA ν β ^ 2 * T / P) ^ 2 = 40000 * KZ ^ 2 * refA ν β ^ 4 * S := by
      rw [hS]; ring
    rw [e, t2]
    have hKK : KZ ≤ KZ ^ 2 := le_self_pow₀ hKZ (by norm_num)
    have hK2 : 1 ≤ KZ ^ 2 := one_le_pow₀ hKZ
    have g1 : KZ * refA ν β ^ 3 ≤ KZ ^ 2 * refA ν β ^ 4 :=
      mul_le_mul hKK (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity) (by positivity)
    have g2 : refA ν β ^ 2 ≤ KZ ^ 2 * refA ν β ^ 4 :=
      (pow_le_pow_right₀ ha1 (by norm_num)).trans (le_mul_of_one_le_left (by positivity) hK2)
    have g3 : 1 ≤ KZ ^ 2 * refA ν β ^ 4 := one_le_mul_of_one_le_of_one_le hK2 (one_le_pow₀ ha1)
    have k1 := mul_le_mul_of_nonneg_right g1 hS0
    have k2 := mul_le_mul_of_nonneg_right g2 hS0
    have k3 := mul_le_mul_of_nonneg_right g3 hS0
    linarith
  have hst : R10.stripSup D.ha P Mo W ≤ T / P := by
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    obtain ⟨hxI, hx0'⟩ := hstripsub x hx
    rw [h1 x hx0', h2 x hx0']
    exact (B.strip x hxI).1
  unfold R10.y0Norm
  have hquarter : refA ν β ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
  have h4 := mul_le_mul hquarter hSE (norm_nonneg _) zero_le_one
  have h5 : T / P ≤ KZ * refA ν β ^ 2 * T / P := by
    refine div_le_div_of_nonneg_right ?_ hP0.le
    exact le_mul_of_one_le_left hT0.le (one_le_mul_of_one_le_of_one_le hKZ (one_le_pow₀ ha1))
  have e : 201 * KZ * refA ν β ^ 2 * T / P = KZ * refA ν β ^ 2 * T / P +
      200 * KZ * refA ν β ^ 2 * T / P := by ring
  rw [e]
  linarith

end

/-! ### The actual pinned columns -/

/-- The bounds only see `[0, ∞)`. -/
lemma CentralBounds.congr {H K KZ Cr T : ℝ} {ω : ℝ → ℝ} {ν β P Ps μ lam xc s xh Z : ℝ} {c : ℂ}
    {u u' v χu χu' χv χv' wu wu' wv wv' : ℝ → ℂ}
    (B : CentralBounds H K T (refA ν β) P ν μ lam xc xh c u u' v χu χu' χv χv')
    (F : FrameData H K KZ Cr ω ν β (refA ν β) P Ps μ xc s xh Z)
    (e : ∀ x, 0 ≤ x → (wu x = χu x ∧ wu' x = χu' x) ∧ wv x = χv x ∧ wv' x = χv' x) :
    CentralBounds H K T (refA ν β) P ν μ lam xc xh c u u' v wu wu' wv wv' := by
  obtain ⟨-, -, hx0, -, -, hZ1, -, -, -⟩ := F.zones
  refine
    { hT := B.hT
      lamb := B.lamb
      hc := B.hc
      val := B.val
      chiV := fun x hx => by obtain ⟨⟨e1, -⟩, e3, -⟩ := e x hx; rw [e1, e3]; exact B.chiV x hx
      strip := fun x hx => by
        obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e x (hx0.trans hx.1); rw [e1, e2, e3, e4]; exact B.strip x hx
      cold := fun x hx => by
        obtain ⟨⟨-, e2⟩, -, e4⟩ := e x hx.1; rw [e2, e4]; exact B.cold x hx
      hotu := B.hotu
      hot := fun x hx => by
        obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e x (by linarith); rw [e1, e2, e3, e4]; exact B.hot x hx }

set_option maxHeartbeats 1000000 in
/-- **The pinned central columns as elements of `X²`**: `χ = φ − cF_a` lies in `D(𝓛)` and satisfies
`CentralBounds` with its representatives and their derivatives. -/
theorem central_pinned_core {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {lamS lamA : ℝ → ℝ}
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
        ∀ (c : ℂ) (χ : H2Space (refA ν β)),
        c = R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (φ : H2Space (refA ν β)) →
        χ = (φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β) →
        χ ∈ (ouDomain D.ha).prod (ouDomain D.ha) ∧
        CentralBounds H K (C * refA ν β ^ n) (refA ν β) (Dyn.refP ν β) ν (refMu ν β) l xc xh c
          (ouRep D.ha (φ : H2Space (refA ν β)).1) (ouRepD D.ha (φ : H2Space (refA ν β)).1)
          (ouRep D.ha (φ : H2Space (refA ν β)).2)
          (ouRep D.ha χ.1) (ouRepD D.ha χ.1) (ouRep D.ha χ.2) (ouRepD D.ha χ.2) := by
  obtain ⟨K₀, hK₀, hcore⟩ := central_core_family hν1 hν2 h hω hωs hd₀ hH
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  obtain ⟨KZ, Cr, C, n, hKZ, hCr, hC, β₁, h1⟩ := hcore K hK
  obtain ⟨β₂, hRc⟩ := refColAt_facts hω hωs hd₀
  obtain ⟨β₃, hFR⟩ := faRegional_at (H := H) (K := K) hH (by linarith)
  refine ⟨KZ, Cr, C, n, hKZ, hCr, hC, max β₁ (max β₂ β₃), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨b1, b2, b3⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨xc, s, xh, Z, F, hc⟩ := h1 β b1
  refine ⟨xc, s, xh, Z, F, fun D l φ hφ hor c χ hcd hχ => ?_⟩
  obtain ⟨hd, -, -, B⟩ := hc D l φ hφ hor c hcd
  obtain ⟨hdom, hrep, -⟩ := hRc β b2 ν hνI D.ha
  obtain ⟨dF, -, -, zF1, zF2⟩ := refFa_deriv (hFR β b3 ν hν1 hν2)
  have hχd : χ ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
    rw [hχ]; exact Submodule.sub_mem _ φ.2 (Submodule.smul_mem _ c hdom)
  refine ⟨hχd, B.congr F fun x hx => ?_⟩
  have hform : R10.pairFormDomain D.ha (φ : H2Space (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain φ.2
  have hFform : R10.pairFormDomain D.ha (refColAt ν β (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain hdom
  have hcF := hFform.smul c
  have v1 : ∀ x, 0 ≤ x → ouRep D.ha χ.1 x =
      ouRep D.ha (φ : H2Space (refA ν β)).1 x - c * (refFaU ν β x : ℂ) := by
    intro x hx
    have hcF1 : c • (refColAt ν β (refA ν β)).1 ∈ formDomain D.ha := hcF.1
    rw [hχ, Prod.fst_sub, Prod.smul_fst, ouRep_sub_of_mem' D.ha hform.1 hcF1
      (sub_mem_formDomain' D.ha hform.1 hcF1) hx, ouRep_smul_of_mem D.ha c hFform.1 hcF1 hx,
      (hrep x hx).1]
  have v2 : ∀ x, 0 ≤ x → ouRep D.ha χ.2 x =
      ouRep D.ha (φ : H2Space (refA ν β)).2 x - c * (refFaV ν β x : ℂ) := by
    intro x hx
    have hcF2 : c • (refColAt ν β (refA ν β)).2 ∈ formDomain D.ha := hcF.2
    rw [hχ, Prod.snd_sub, Prod.smul_snd, ouRep_sub_of_mem' D.ha hform.2 hcF2
      (sub_mem_formDomain' D.ha hform.2 hcF2) hx, ouRep_smul_of_mem D.ha c hFform.2 hcF2 hx,
      (hrep x hx).2]
  obtain ⟨m1, m2⟩ := Submodule.mem_prod.mp hχd
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp φ.2
  have o1 := ouRep_domain D.ha ⟨_, m1⟩
  have o2 := ouRep_domain D.ha ⟨_, m2⟩
  have o3 := ouRep_domain D.ha ⟨_, p1⟩
  have o4 := ouRep_domain D.ha ⟨_, p2⟩
  refine ⟨⟨v1 x hx, ?_⟩, v2 x hx, ?_⟩
  · rcases eq_or_lt_of_le hx with h0 | h0
    · subst h0
      have q1 : ouRepD D.ha χ.1 0 = 0 := o1.2.1
      have q2 : ouRepD D.ha (φ : H2Space (refA ν β)).1 0 = 0 := o3.2.1
      rw [q1, q2, zF1]; simp
    · have q1 : HasDerivAt (ouRep D.ha χ.1) (ouRepD D.ha χ.1 x) x := o1.2.2.1 x h0
      refine q1.unique ((hd x h0).1.congr_of_eventuallyEq ?_)
      filter_upwards [eventually_gt_nhds h0] with t ht using v1 t ht.le
  · rcases eq_or_lt_of_le hx with h0 | h0
    · subst h0
      have q1 : ouRepD D.ha χ.2 0 = 0 := o2.2.1
      have q2 : ouRepD D.ha (φ : H2Space (refA ν β)).2 0 = 0 := o4.2.1
      rw [q1, q2, zF2]; simp
    · have q1 : HasDerivAt (ouRep D.ha χ.2) (ouRepD D.ha χ.2 x) x := o2.2.2.1 x h0
      refine q1.unique ((hd x h0).2.congr_of_eventuallyEq ?_)
      filter_upwards [eventually_gt_nhds h0] with t ht using v2 t ht.le

/-! ### The lemmas of the paper -/

set_option maxHeartbeats 2000000 in
/-- **Lemma `filteredprepv6:pinned` (Prepared spatial derivatives of the actual pinned columns)** for
the constructed family. For every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*` let `λ_s, λ_amp` be the central
eigenvalues. For every pin weight `ω`, all `H ≥ 1`, `J ≥ 3` and every sufficiently wide hot cut `K`
there are `C`, `C_q`, `n` such that for all large `β` and every realization of `𝓛_β`: for every
eigenvector `φ_s` with `‖φ_s‖ = 1` and every eigenvector `φ_amp` with `φ_{amp,u}(0) = 1`, the pinned
column `χ_i = φ_i − (ℓφ_i)F_a` and `Dχ_i = −xχ_i'` satisfy, with `N = Ca^n`, `P = P_b`:
`‖Dχ_i‖_{𝒢^{H,J,K}} ≤ N`; `‖(1 + x)^qDχ_i‖_{X²} ≤ C_qa^n/√P` for every `q ≥ 0`;
`|Dχ_i(x)| ≤ N(1 + x)³`, `sup_{[0,3]}|Dχ_i| ≤ N`; `|(Dχ_i)_u| ≤ NP^{−H}(1 + x)³` beyond `x(K)`; and
`∫₀^∞ m_ν|(Dχ_i)_u| ≤ Nμ`, `‖(Dχ_i)_u‖_{L²(m_ν)} ≤ N√μ`. -/
theorem filteredprepv6_pinned_of {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {lamS lamA : ℝ → ℝ}
    (hlam : CentralEigenvalues ν lamS lamA) {ω : ℝ → ℝ} (hω : IsPinWeight ω) (H J : ℝ) (hH : 1 ≤ H)
    (hJ : 3 ≤ J) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∃ (C : ℝ) (Cq : ℝ → ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ D : ProfileCoupledData ν β (refA ν β),
    ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)),
      D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) →
      (l = lamS β ∧ ‖(φ : H2Space (refA ν β))‖ = 1 ∨
        l = lamA β ∧ ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1) →
      ∀ (P N : ℝ) (c : ℂ) (χ : H2Space (refA ν β)) (Du Dv : ℝ → ℂ),
        P = Dyn.refP ν β → N = C * refA ν β ^ n →
        c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) →
        χ = (φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β) →
        Du = (fun x : ℝ => -((x : ℂ) * ouRepD D.ha χ.1 x)) →
        Dv = (fun x : ℝ => -((x : ℂ) * ouRepD D.ha χ.2 x)) →
        χ ∈ (ouDomain D.ha).prod (ouDomain D.ha) ∧
        (MemLp Du 2 (ouMeasure (refA ν β)) ∧ MemLp Dv 2 (ouMeasure (refA ν β))) ∧
        R10.PreparedLow P H J K N (R10.toLpOU (refA ν β) Du, R10.toLpOU (refA ν β) Dv) ∧
        (∀ q : ℝ, 0 ≤ q →
          (MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Du x) 2 (ouMeasure (refA ν β)) ∧
            ‖R10.toLpOU (refA ν β) (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Du x)‖ ≤
              Cq q * refA ν β ^ n / √P) ∧
          (MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Dv x) 2 (ouMeasure (refA ν β)) ∧
            ‖R10.toLpOU (refA ν β) (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Dv x)‖ ≤
              Cq q * refA ν β ^ n / √P)) ∧
        (∀ x, 0 ≤ x → ‖Du x‖ ≤ N * (1 + x) ^ 3 ∧ ‖Dv x‖ ≤ N * (1 + x) ^ 3) ∧
        (∀ x ∈ Icc (0 : ℝ) 3, ‖Du x‖ ≤ N ∧ ‖Dv x‖ ≤ N) ∧
        (∀ x, cutPoint K P ≤ x → ‖Du x‖ ≤ N * P ^ (-H) * (1 + x) ^ 3) ∧
        (IntegrableOn (fun x => gwNu (refA ν β) ν x * ‖Du x‖) (Ioi 0) ∧
          ∫ x in Ioi 0, gwNu (refA ν β) ν x * ‖Du x‖ ≤ N * refMu ν β) ∧
        MemLp Du 2 (ouMeasure (refA ν β / ν)) ∧
          ‖R10.toLpOU (refA ν β / ν) Du‖ ≤ N * √(refMu ν β) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨K₀, hK₀, hcore⟩ := central_pinned_core hν1 hν2 hlam hω.1.continuous hω.2.1 hω.2.2
    (by linarith : 0 ≤ H)
  refine ⟨K₀, by linarith, fun K hK => ?_⟩
  obtain ⟨KZ, Cr, C, n, hKZ, hCr, hC, β₁, h1⟩ := hcore K hK
  obtain ⟨β₂, h2⟩ := faRegional_at (H := H) (K := K) (by linarith) (by linarith)
  obtain ⟨β₃, h3⟩ := assembled_mu canonColdFamily
  obtain ⟨β₄, h4⟩ := mZero_spec canonColdFamily
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, M = fun q => √(93 * 3 ^ (2 * q) + momC (q + 3)) := ⟨_, rfl⟩
  have hM0 : ∀ q, 0 ≤ M q := fun q => by rw [hM]; exact Real.sqrt_nonneg _
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = momC (3 / 2) := ⟨_, rfl⟩
  have hm₁0 : 0 ≤ m₁ := by rw [hm₁]; exact momC_nonneg _
  obtain ⟨m₂, hm₂⟩ : ∃ m₂, m₂ = √(3 + momC 3) := ⟨_, rfl⟩
  have hm₂0 : 0 ≤ m₂ := by rw [hm₂]; exact Real.sqrt_nonneg _
  obtain ⟨E, hE⟩ : ∃ E, E = 51 + M 0 + m₁ + m₂ := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; linarith [hM0 0]
  refine ⟨E * C, fun q => M q * C, n + 2, one_le_mul_of_one_le_of_one_le hE1 hC,
    max (max β₁ β₂) (max β₃ β₄), fun β hβ D l φ hφ hor P N c χ Du Dv hP hN hc hχ hDu hDv => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hβ
  obtain ⟨xc, s, xh, Z, F, hcol⟩ := h1 β b1
  have FR := h2 β b2 ν hν1 hν2
  obtain ⟨hy, -⟩ := h4 β b4 ν hνI
  have hmu : |refMu ν β - refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))| ≤
      5 / refA ν β * (refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))) :=
    h3 β b3 ν hνI _ hy
  rw [← hP] at F FR hcol
  obtain ⟨hχd, B⟩ := hcol D l φ hφ hor c χ hc hχ
  have ha := F.ha
  have ha1 : 1 ≤ refA ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < P := by linarith [F.hP12]
  have hP1 : 1 ≤ P := by linarith [F.hP12]
  have hsP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  obtain ⟨-, m2⟩ := EdgeFam.mu_compare ha hν1 hν2.le hmu
  obtain ⟨T, hT⟩ : ∃ T, T = C * refA ν β ^ n := ⟨_, rfl⟩
  rw [← hT] at B
  have hT0 : 0 < T := by rw [hT]; positivity
  have hwν : ouW (refA ν β / ν) (cutPoint (-K) P) ≤ refMu ν β := FR.wν
  obtain ⟨m3, m4⟩ := Submodule.mem_prod.mp hχd
  have cu : ContinuousOn (ouRepD D.ha χ.1) (Ici 0) := (ouRep_domain D.ha ⟨_, m3⟩).1
  have cv : ContinuousOn (ouRepD D.ha χ.2) (Ici 0) := (ouRep_domain D.ha ⟨_, m4⟩).1
  obtain ⟨p1, p2, p3⟩ := B.dil_pointwise F (by linarith)
  obtain ⟨n1, n2⟩ := B.dil_natural F hH hν1 hν2 hwν FR.hμ cu hDu
  have hnq := fun (q : ℝ) (hq : 0 ≤ q) =>
    B.dil_norm (q := q) F (by linarith) hν1 hν2 hq m2 cu cv hDu hDv
  -- the amplitude
  have ha2 : 1 ≤ refA ν β ^ 2 := one_le_pow₀ ha1
  have hNe : N = E * (refA ν β ^ 2 * T) := by rw [hN, hT, pow_add]; ring
  have hTa : T ≤ refA ν β ^ 2 * T := le_mul_of_one_le_left hT0.le ha2
  have hNt : ∀ {t : ℝ}, 0 ≤ t → t ≤ E → t * T ≤ N := by
    intro t ht0 ht
    rw [hNe]; exact mul_le_mul ht hTa hT0.le (by linarith)
  have hN0 : 0 ≤ N := by rw [hNe]; positivity
  have hE48 : 48 ≤ E := by rw [hE]; linarith [hM0 0]
  have hDn : ∀ (y : ℝ → ℂ) (x : ℝ), 0 ≤ x → ‖-((x : ℂ) * y x)‖ = x * ‖y x‖ := by
    intro y x hx
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  have hDu' : ∀ x, 0 ≤ x → ‖Du x‖ = x * ‖ouRepD D.ha χ.1 x‖ := fun x hx => by
    rw [hDu]; exact hDn _ x hx
  have hDv' : ∀ x, 0 ≤ x → ‖Dv x‖ = x * ‖ouRepD D.ha χ.2 x‖ := fun x hx => by
    rw [hDv]; exact hDn _ x hx
  have hsup : ∀ x ∈ Icc (0 : ℝ) 3, ‖Du x‖ ≤ N ∧ ‖Dv x‖ ≤ N := by
    intro x hx
    obtain ⟨k1, k2⟩ := p1 x hx
    rw [hDu' x hx.1, hDv' x hx.1]
    have := hNt (t := 48) (by norm_num) hE48
    exact ⟨k1.trans this, k2.trans this⟩
  have hPH : P ^ (-(H + 2)) ≤ P ^ (-H) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hPH0 : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
  have htail : ∀ x, cutPoint K P ≤ x → ‖Du x‖ ≤ N * P ^ (-H) * (1 + x) ^ 3 := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [F.hs1.trans F.hsK]
    rw [hDu' x hx0]
    refine (p3 x hx).1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h5 := hNt (t := 1) (by norm_num) (by linarith)
    rw [one_mul] at h5
    exact mul_le_mul h5 hPH (Real.rpow_nonneg hP0.le _) hN0
  have hq0f : ∀ y : ℝ → ℂ, (fun x : ℝ => (((1 + x) ^ (0 : ℝ) : ℝ) : ℂ) * y x) = y := by
    intro y; funext x; rw [Real.rpow_zero, Complex.ofReal_one, one_mul]
  obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hnq 0 le_rfl
  rw [hq0f] at z1 z2 z3 z4
  have hM0' : M 0 * refA ν β ^ 2 * T / √P ≤ N / √P := by
    refine div_le_div_of_nonneg_right ?_ hsP0.le
    rw [hNe]
    have := mul_le_mul_of_nonneg_right (by rw [hE]; linarith : M 0 ≤ E)
      (by positivity : 0 ≤ refA ν β ^ 2 * T)
    linarith
  have hMe : ∀ q, √(93 * 3 ^ (2 * q) + momC (q + 3)) = M q := fun q => by rw [hM]
  rw [hMe] at z2 z4
  have cDu : ContinuousOn Du (Ici 0) := by
    rw [hDu]; exact (Complex.continuous_ofReal.continuousOn.mul cu).neg
  have cDv : ContinuousOn Dv (Ici 0) := by
    rw [hDv]; exact (Complex.continuous_ofReal.continuousOn.mul cv).neg
  have hgν : ∀ x, gwNu (refA ν β) ν x = ouW (refA ν β / ν) x := fun x => by
    unfold gwNu ouW; congr 1; ring
  refine ⟨hχd, ⟨z1, z3⟩, ⟨⟨Du, Dv, cDu, cDv, R10.toLpOU_coeFn_of_memLp z1,
      R10.toLpOU_coeFn_of_memLp z3, hsup, fun x hx0 hx => ?_⟩, z2.trans hM0', z4.trans hM0'⟩,
    fun q hq => ?_, fun x hx => ?_, hsup, htail, ?_, n2.1, ?_⟩
  · refine (htail x hx).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc (1 + x) ^ 3 = (1 + x) ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ (1 + x) ^ J := Real.rpow_le_rpow_of_exponent_le (by linarith) hJ
  · obtain ⟨⟨y1, y2⟩, y3, y4⟩ := hnq q hq
    rw [hMe] at y2 y4
    have e : M q * refA ν β ^ 2 * T / √P = M q * C * refA ν β ^ (n + 2) / √P := by
      rw [hT, pow_add]; ring
    rw [e] at y2 y4
    exact ⟨⟨y1, y2⟩, y3, y4⟩
  · obtain ⟨k1, k2⟩ := p2 x hx
    rw [hDu' x hx, hDv' x hx]
    have h5 := mul_le_mul_of_nonneg_right (hNt (t := 2) (by norm_num) (by linarith))
      (by positivity : 0 ≤ (1 + x) ^ 3)
    exact ⟨k1.trans h5, k2.trans h5⟩
  · simp only [hgν]
    refine ⟨n1.1, n1.2.trans (mul_le_mul_of_nonneg_right ?_ F.hμ0.le)⟩
    rw [← hm₁]
    exact hNt (by linarith) (by rw [hE]; linarith [hM0 0])
  · refine n2.2.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rw [← hm₂]
    exact hNt hm₂0 (by rw [hE]; linarith [hM0 0])

/-- Lemma `filteredprepv6:pinned` for the constructed family with its central eigenvalues; see
`filteredprepv6_pinned_of`. -/
theorem filteredprepv6_pinned_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∃ lamS lamA : ℝ → ℝ, CentralEigenvalues ν lamS lamA ∧
        ∀ {ω : ℝ → ℝ}, IsPinWeight ω → ∀ H J : ℝ, 1 ≤ H → 3 ≤ J →
        ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∃ (C : ℝ) (Cq : ℝ → ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∀ D : ProfileCoupledData ν β (refA ν β),
        ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)),
          D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) →
          (l = lamS β ∧ ‖(φ : H2Space (refA ν β))‖ = 1 ∨
            l = lamA β ∧ ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1) →
          ∀ (P N : ℝ) (c : ℂ) (χ : H2Space (refA ν β)) (Du Dv : ℝ → ℂ),
            P = Dyn.refP ν β → N = C * refA ν β ^ n →
            c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) →
            χ = (φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β) →
            Du = (fun x : ℝ => -((x : ℂ) * ouRepD D.ha χ.1 x)) →
            Dv = (fun x : ℝ => -((x : ℂ) * ouRepD D.ha χ.2 x)) →
            χ ∈ (ouDomain D.ha).prod (ouDomain D.ha) ∧
            (MemLp Du 2 (ouMeasure (refA ν β)) ∧ MemLp Dv 2 (ouMeasure (refA ν β))) ∧
            R10.PreparedLow P H J K N (R10.toLpOU (refA ν β) Du, R10.toLpOU (refA ν β) Dv) ∧
            (∀ q : ℝ, 0 ≤ q →
              (MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Du x) 2 (ouMeasure (refA ν β)) ∧
                ‖R10.toLpOU (refA ν β) (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Du x)‖ ≤
                  Cq q * refA ν β ^ n / √P) ∧
              (MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Dv x) 2 (ouMeasure (refA ν β)) ∧
                ‖R10.toLpOU (refA ν β) (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Dv x)‖ ≤
                  Cq q * refA ν β ^ n / √P)) ∧
            (∀ x, 0 ≤ x → ‖Du x‖ ≤ N * (1 + x) ^ 3 ∧ ‖Dv x‖ ≤ N * (1 + x) ^ 3) ∧
            (∀ x ∈ Icc (0 : ℝ) 3, ‖Du x‖ ≤ N ∧ ‖Dv x‖ ≤ N) ∧
            (∀ x, cutPoint K P ≤ x → ‖Du x‖ ≤ N * P ^ (-H) * (1 + x) ^ 3) ∧
            (IntegrableOn (fun x => gwNu (refA ν β) ν x * ‖Du x‖) (Ioi 0) ∧
              ∫ x in Ioi 0, gwNu (refA ν β) ν x * ‖Du x‖ ≤ N * refMu ν β) ∧
            MemLp Du 2 (ouMeasure (refA ν β / ν)) ∧
              ‖R10.toLpOU (refA ν β / ν) Du‖ ≤ N * √(refMu ν β) := by
  obtain ⟨ε_star, hε, hF⟩ := central_eigenvalues_family
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, lamS, lamA, hlam⟩ := hF hL1 hL2
  exact ⟨lamS, lamA, hlam, fun {ω} hω H J hH hJ =>
    filteredprepv6_pinned_of hν.1 hν.2 hlam hω H J hH hJ⟩

set_option maxHeartbeats 2000000 in
/-- **Lemma `filteredprepv6:columns` (Physical envelopes of the pinned and geometric columns) and
Theorem `centralpinv4:theorem` (A static pinned central gain)** for the constructed family. For every
fixed `ν` with `1 < ν⁻¹ < 1 + ε_*`, every pin weight `ω` and every observation width `M` there are
`C, n` such that for all large `β` and every realization of `𝓛_β`, with `N = Ca^n`, `P = P_b`:
`|F_a(x)| ≤ NP(1 + x)`, `‖F_a‖_{X̃²} ≤ NP`, `‖F_a‖_{Y₀} ≤ NP`, `ℓF_a = 1`, and for the normalized
central eigenvectors `φ_s`, `φ_amp`: `|ℓφ_i| ≤ N/P`, `|χ_i(x)| ≤ N(1 + x)^{1/2}`,
`‖χ_i‖_{X̃²} ≤ N`, `‖χ_i‖_{Y₀} ≤ N/P`, where `χ_i = φ_i − (ℓφ_i)F_a` and `X̃ = L²(e^{−ax²/4}dx)`. -/
theorem filteredprepv6_columns_of {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {lamS lamA : ℝ → ℝ}
    (hlam : CentralEigenvalues ν lamS lamA) {ω : ℝ → ℝ} (hω : IsPinWeight ω) (M : ℝ) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ D : ProfileCoupledData ν β (refA ν β), ∀ P N : ℝ,
      P = Dyn.refP ν β → N = C * refA ν β ^ n →
      -- the scaling column
      ((refColAt ν β (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha) ∧
          ∀ x, 0 ≤ x → ouRep D.ha (refColAt ν β (refA ν β)).1 x = (refFaU ν β x : ℂ) ∧
            ouRep D.ha (refColAt ν β (refA ν β)).2 x = (refFaV ν β x : ℂ)) ∧
        R10.pinX D.ha ω P (profW' ν β) (refColAt ν β (refA ν β)) = 1 ∧
        (∀ x, 0 ≤ x → |refFaU ν β x| ≤ N * P * (1 + x) ∧ |refFaV ν β x| ≤ N * P * (1 + x)) ∧
        ((MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure (refA ν β / 2)) ∧
            MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure (refA ν β / 2))) ∧
          ‖R10.toLpOU (refA ν β / 2) (fun x => (refFaU ν β x : ℂ))‖ ≤ N * P ∧
          ‖R10.toLpOU (refA ν β / 2) (fun x => (refFaV ν β x : ℂ))‖ ≤ N * P) ∧
        R10.y0Norm D.ha D.prof P M (refColAt ν β (refA ν β)) ≤ N * P) ∧
      -- the pinned central columns
      ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)),
        D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) →
        (l = lamS β ∧ ‖(φ : H2Space (refA ν β))‖ = 1 ∨
          l = lamA β ∧ ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1) →
        ∀ (c : ℂ) (χ : H2Space (refA ν β)),
          c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) →
          χ = (φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β) →
          ‖c‖ ≤ N / P ∧
          (∀ x, 0 ≤ x → ‖ouRep D.ha χ.1 x‖ ≤ N * (1 + x) ^ (1 / 2 : ℝ) ∧
            ‖ouRep D.ha χ.2 x‖ ≤ N * (1 + x) ^ (1 / 2 : ℝ)) ∧
          ((MemLp (ouRep D.ha χ.1) 2 (ouMeasure (refA ν β / 2)) ∧
              MemLp (ouRep D.ha χ.2) 2 (ouMeasure (refA ν β / 2))) ∧
            ‖R10.toLpOU (refA ν β / 2) (ouRep D.ha χ.1)‖ ≤ N ∧
            ‖R10.toLpOU (refA ν β / 2) (ouRep D.ha χ.2)‖ ≤ N) ∧
          R10.y0Norm D.ha D.prof P M χ ≤ N / P := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨K₀, hK₀, hcore⟩ := central_pinned_core hν1 hν2 hlam hω.1.continuous hω.2.1 hω.2.2
    (le_refl (0 : ℝ))
  obtain ⟨K, hK⟩ : ∃ K, K = max K₀ M := ⟨_, rfl⟩
  have hKK : K₀ ≤ K := by rw [hK]; exact le_max_left _ _
  have hKM : M ≤ K := by rw [hK]; exact le_max_right _ _
  obtain ⟨KZ, Cr, C, n, hKZ, hCr, hC, β₁, h1⟩ := hcore K hKK
  obtain ⟨β₂, h2⟩ := faRegional_at (H := 0) (K := K) le_rfl (by linarith)
  obtain ⟨N₁, hN₁, β₃, h3⟩ := frame_norms_family hω.1.continuous hω.2.1 hω.2.2 (H := 0) (J := 1)
    (Mo := M) (K := K) le_rfl le_rfl (by linarith) hKM
  obtain ⟨β₄, h4⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨β₅, h5⟩ := fuelHyp_family
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = √(momC (1 / 2)) := ⟨_, rfl⟩
  have hm₁0 : 0 ≤ m₁ := by rw [hm₁]; exact Real.sqrt_nonneg _
  obtain ⟨m₂, hm₂⟩ : ∃ m₂, m₂ = √(momC 1) := ⟨_, rfl⟩
  have hm₂0 : 0 ≤ m₂ := by rw [hm₂]; exact Real.sqrt_nonneg _
  obtain ⟨E, hE⟩ : ∃ E, E = 201 * KZ + m₁ + 30 * m₂ + 30 + N₁ := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; linarith
  refine ⟨E * C, n + 11, one_le_mul_of_one_le_of_one_le hE1 hC,
    max (max β₁ β₂) (max β₃ (max β₄ β₅)), fun β hβ D P N hP hN => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβ
  obtain ⟨xc, s, xh, Z, F, hcol⟩ := h1 β b1
  have FR := h2 β b2 ν hν1 hν2
  obtain ⟨hdom, hrep, hpin⟩ := h4 β b4 ν hνI D.ha
  obtain ⟨hEc, -, -⟩ := h5 β b5 ν hνI D
  obtain ⟨hFN, -⟩ := h3 β b3 ν hν1 hν2 D
  rw [← hP] at F FR hcol hpin hFN
  have ha := F.ha
  have ha1 : 1 ≤ refA ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < P := by linarith [F.hP12]
  obtain ⟨T, hT⟩ : ∃ T, T = C * refA ν β ^ n := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT]; exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ha1)
  have hT0 : 0 < T := by linarith
  have hNe : N = E * (refA ν β ^ 11 * T) := by rw [hN, hT, pow_add]; ring
  have hNt : ∀ {t : ℝ} {k : ℕ}, 0 ≤ t → t ≤ E → k ≤ 11 → t * (refA ν β ^ k * T) ≤ N := by
    intro t k ht0 ht hk
    rw [hNe]
    exact mul_le_mul ht (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha1 hk) hT0.le)
      (by positivity) (by linarith)
  have hNt0 : ∀ {t : ℝ}, 0 ≤ t → t ≤ E → t * T ≤ N := by
    intro t ht0 ht
    have := hNt (k := 0) ht0 ht (by norm_num)
    rwa [pow_zero, one_mul] at this
  have hNt1 : ∀ {t : ℝ} {k : ℕ}, 0 ≤ t → t ≤ E → k ≤ 11 → t * refA ν β ^ k ≤ N := by
    intro t k ht0 ht hk
    refine le_trans ?_ (hNt ht0 ht hk)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hT1) ht0
  have hN30 : 30 ≤ N := by
    have := hNt1 (t := 30) (k := 0) (by norm_num) (by rw [hE]; linarith) (by norm_num)
    rwa [pow_zero, mul_one] at this
  have hform : ∀ {W : H2Space (refA ν β)}, W ∈ (ouDomain D.ha).prod (ouDomain D.ha) →
      R10.pairFormDomain D.ha W := fun h => R10.pairFormDomain.of_ouDomain h
  constructor
  · -- the scaling column
    have hFv : ∀ x, 0 ≤ x → |refFaU ν β x| ≤ 30 * P * (1 + x) ∧ |refFaV ν β x| ≤ 30 * P * (1 + x) := by
      intro x hx
      obtain ⟨f1, f2⟩ := FR.val x hx
      constructor
      · rw [refFaU_eq hx, abs_neg]; exact f1
      · rw [refFaV_eq hx, show -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
            -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) by ring, abs_neg]
        exact f2
    obtain ⟨dF, -, -, -, -⟩ := refFa_deriv FR
    have hFform := hform hdom
    have cF : ContinuousOn (fun x => (refFaU ν β x : ℂ)) (Ici 0) ∧
        ContinuousOn (fun x => (refFaV ν β x : ℂ)) (Ici 0) :=
      ⟨(ouRep_spec D.ha hFform.1).1.congr fun x hx => ((hrep x hx).1).symm,
        (ouRep_spec D.ha hFform.2).1.congr fun x hx => ((hrep x hx).2).symm⟩
    have hwide : ∀ f : ℝ → ℝ, ContinuousOn (fun x => (f x : ℂ)) (Ici 0) →
        (∀ x, 0 ≤ x → |f x| ≤ 30 * P * (1 + x)) →
        MemLp (fun x => (f x : ℂ)) 2 (ouMeasure (refA ν β / 2)) ∧
          ‖R10.toLpOU (refA ν β / 2) (fun x => (f x : ℂ))‖ ≤ N * P := by
      intro f hf hb
      have h6 := zone_norm (b := refA ν β / 2) (r₁ := 0) (r₂ := 0) (A₁ := 0) (A₂ := 0)
        (A₃ := (30 * P) ^ 2) (J := 1) (N := 30 * m₂ * P) (by linarith) le_rfl le_rfl (by norm_num)
        hf (sq_nonneg _)
        (fun x hx => absurd hx.1 (not_lt.mpr hx.2)) (fun x hx => absurd hx.1 (not_lt.mpr hx.2))
        (fun x hx => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have h7 := pow_le_pow_left₀ (abs_nonneg _) (hb x hx.le) 2
          refine h7.trans (le_of_eq ?_)
          rw [mul_pow, show (2 * (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
        (by positivity) (by
          rw [mul_pow, mul_pow, mul_pow, hm₂, Real.sq_sqrt (momC_nonneg _)]
          linarith)
      refine ⟨h6.1, h6.2.trans (mul_le_mul_of_nonneg_right ?_ hP0.le)⟩
      have := hNt1 (t := 30 * m₂) (k := 0) (by positivity) (by rw [hE]; linarith) (by norm_num)
      rwa [pow_zero, mul_one] at this
    obtain ⟨w1, w2⟩ := hwide _ cF.1 fun x hx => (hFv x hx).1
    obtain ⟨w3, w4⟩ := hwide _ cF.2 fun x hx => (hFv x hx).2
    refine ⟨⟨hdom, hrep⟩, ?_, fun x hx => ?_, ⟨⟨w1, w3⟩, w2, w4⟩, ?_⟩
    · rw [R10.pinX_eq_pinCLM hP0 hω.1.continuous hω.2.1 hFform.2]
      exact hpin hP0
    · obtain ⟨f1, f2⟩ := hFv x hx
      have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN30 hP0.le)
        (by linarith : 0 ≤ 1 + x)
      exact ⟨f1.trans h6, f2.trans h6⟩
    · exact hFN.trans (mul_le_mul_of_nonneg_right
        (hNt1 (by linarith) (by rw [hE]; linarith) le_rfl) hP0.le)
  · -- the pinned central columns
    intro l φ hφ hor c χ hc hχ
    obtain ⟨hχd, B⟩ := hcol D l φ hφ hor c χ hc hχ
    rw [← hT] at B
    have hχf := hform hχd
    have hTN : T ≤ N := by
      have := hNt0 (t := 1) (by norm_num) hE1; rwa [one_mul] at this
    obtain ⟨w1, w2, w3⟩ := B.wide_norm (by linarith) (ouRep_spec D.ha hχf.1).1
      (ouRep_spec D.ha hχf.2).1
    rw [← hm₁] at w2 w3
    have h6 := hNt0 hm₁0 (by rw [hE]; linarith : m₁ ≤ E)
    have h7 := B.y0_norm (Mo := M) F le_rfl hKZ hKM D hEc hχf (fun x _ => rfl) (fun x _ => rfl)
    refine ⟨B.hc.trans (div_le_div_of_nonneg_right hTN hP0.le), fun x hx => ?_,
      ⟨w1, w2.trans h6, w3.trans h6⟩, h7.trans (div_le_div_of_nonneg_right ?_ hP0.le)⟩
    · obtain ⟨k1, k2⟩ := B.chiV x hx
      have h8 := mul_le_mul_of_nonneg_right hTN
        (Real.rpow_nonneg (by linarith : 0 ≤ 1 + x) (1 / 2 : ℝ))
      exact ⟨k1.trans h8, k2.trans h8⟩
    · have := hNt (t := 201 * KZ) (k := 2) (by linarith) (by rw [hE]; linarith) (by norm_num)
      linarith

/-- Lemma `filteredprepv6:columns` and Theorem `centralpinv4:theorem` for the constructed family with
its central eigenvalues; see `filteredprepv6_columns_of`. -/
theorem filteredprepv6_columns_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∃ lamS lamA : ℝ → ℝ, CentralEigenvalues ν lamS lamA ∧
        ∀ {ω : ℝ → ℝ}, IsPinWeight ω → ∀ M : ℝ,
        ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∀ D : ProfileCoupledData ν β (refA ν β), ∀ P N : ℝ,
          P = Dyn.refP ν β → N = C * refA ν β ^ n →
          -- the scaling column
          ((refColAt ν β (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha) ∧
              ∀ x, 0 ≤ x → ouRep D.ha (refColAt ν β (refA ν β)).1 x = (refFaU ν β x : ℂ) ∧
                ouRep D.ha (refColAt ν β (refA ν β)).2 x = (refFaV ν β x : ℂ)) ∧
            R10.pinX D.ha ω P (profW' ν β) (refColAt ν β (refA ν β)) = 1 ∧
            (∀ x, 0 ≤ x → |refFaU ν β x| ≤ N * P * (1 + x) ∧ |refFaV ν β x| ≤ N * P * (1 + x)) ∧
            ((MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure (refA ν β / 2)) ∧
                MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure (refA ν β / 2))) ∧
              ‖R10.toLpOU (refA ν β / 2) (fun x => (refFaU ν β x : ℂ))‖ ≤ N * P ∧
              ‖R10.toLpOU (refA ν β / 2) (fun x => (refFaV ν β x : ℂ))‖ ≤ N * P) ∧
            R10.y0Norm D.ha D.prof P M (refColAt ν β (refA ν β)) ≤ N * P) ∧
          -- the pinned central columns
          ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)),
            D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) →
            (l = lamS β ∧ ‖(φ : H2Space (refA ν β))‖ = 1 ∨
              l = lamA β ∧ ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1) →
            ∀ (c : ℂ) (χ : H2Space (refA ν β)),
              c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) →
              χ = (φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β) →
              ‖c‖ ≤ N / P ∧
              (∀ x, 0 ≤ x → ‖ouRep D.ha χ.1 x‖ ≤ N * (1 + x) ^ (1 / 2 : ℝ) ∧
                ‖ouRep D.ha χ.2 x‖ ≤ N * (1 + x) ^ (1 / 2 : ℝ)) ∧
              ((MemLp (ouRep D.ha χ.1) 2 (ouMeasure (refA ν β / 2)) ∧
                  MemLp (ouRep D.ha χ.2) 2 (ouMeasure (refA ν β / 2))) ∧
                ‖R10.toLpOU (refA ν β / 2) (ouRep D.ha χ.1)‖ ≤ N ∧
                ‖R10.toLpOU (refA ν β / 2) (ouRep D.ha χ.2)‖ ≤ N) ∧
              R10.y0Norm D.ha D.prof P M χ ≤ N / P := by
  obtain ⟨ε_star, hε, hF⟩ := central_eigenvalues_family
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, lamS, lamA, hlam⟩ := hF hL1 hL2
  exact ⟨lamS, lamA, hlam, fun {ω} hω M => filteredprepv6_columns_of hν.1 hν.2 hlam hω M⟩

end ThermoBlowup.CentralCol
