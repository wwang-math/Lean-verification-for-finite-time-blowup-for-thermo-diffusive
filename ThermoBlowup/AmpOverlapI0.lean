/-
Copyright (c) 2026. All rights reserved.

Lemma `ampoverlapv4:lemma`, the first half of equation `ampoverlapv4:overlap` for the constructed
family: `I₀ = ∫_0^∞ m_νU₀² = √(πν/(2a))(1 + o(1))`, from the Gaussian closeness
`‖U₀ - 1‖_X ≤ Ca⁸P^{-1/2}` (Lemma `centralprojv4:profile`) and `m_ν ≤ m`, `m_ν²/m ≤ m_ν` (`ν ≤ 1`);
and `‖H₀‖_X² ≤ I₀` for `H₀ = ((m_ν/m)U₀, 0)`.
-/
import ThermoBlowup.GaussCloseFamily
import ThermoBlowup.AmpFamily
import ThermoBlowup.AmpGamma

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `m_ν ≤ m` for `ν ≤ 1`. -/
lemma gauss_nu_le {a ν x : ℝ} (ha : 0 ≤ a) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    Real.exp (-(a / (2 * ν)) * x ^ 2) ≤ gw a x := by
  unfold gw
  apply Real.exp_le_exp.mpr
  have h1 : a / 2 ≤ a / (2 * ν) := by
    apply div_le_div_of_nonneg_left ha (by positivity); linarith
  have hx : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith

/-- `m_ν²/m ≤ m_ν` for `ν ≤ 1`, i.e. `m_ν² ≤ m_νm`. -/
lemma gauss_nu_sq_le {a ν x : ℝ} (ha : 0 ≤ a) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    Real.exp (-(a / (2 * ν)) * x ^ 2) ^ 2 ≤ Real.exp (-(a / (2 * ν)) * x ^ 2) * gw a x := by
  rw [sq]
  exact mul_le_mul_of_nonneg_left (gauss_nu_le ha hν0 hν1) (Real.exp_pos _).le

/-- **The abstract overlap estimate**: if `∫m D² ≤ Q`, `m_ν ≤ m`, then
`|∫m_ν(1 + D)² - ∫m_ν| ≤ (S + PQ)/√P + Q` with `S = ∫m_ν`, for any `P ≥ 1`. -/
lemma overlap_abstract {mν m D : ℝ → ℝ} {S Q P : ℝ} (hP : 1 ≤ P)
    (hmν0 : ∀ x, 0 ≤ mν x) (hle : ∀ x, mν x ≤ m x)
    (hSi : IntegrableOn mν (Ioi 0)) (hS : ∫ x in Ioi 0, mν x = S)
    (hQi : IntegrableOn (fun x => D x ^ 2 * m x) (Ioi 0))
    (hQ : ∫ x in Ioi 0, D x ^ 2 * m x ≤ Q)
    (hDm : AEStronglyMeasurable D (volume.restrict (Ioi 0))) :
    IntegrableOn (fun x => mν x * (1 + D x) ^ 2) (Ioi 0) ∧
      |(∫ x in Ioi 0, mν x * (1 + D x) ^ 2) - S| ≤ (S + P * Q) / √P + Q := by
  have hsP : 0 < √P := Real.sqrt_pos.mpr (by linarith)
  have hmD2 : IntegrableOn (fun x => mν x * D x ^ 2) (Ioi 0) := by
    refine hQi.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (hSi.aestronglyMeasurable.mul (hDm.pow 2))
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hmν0 x) (sq_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_left (hle x) (sq_nonneg _)
  have hmD : IntegrableOn (fun x => mν x * D x) (Ioi 0) := by
    refine (hSi.add hmD2).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact hSi.aestronglyMeasurable.mul hDm
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hmν0 x)]
      have hab : |D x| ≤ 1 + D x ^ 2 := by
        have h1 : 0 ≤ (|D x| - 1) ^ 2 := sq_nonneg _
        have h2 : |D x| ^ 2 = D x ^ 2 := sq_abs _
        nlinarith [abs_nonneg (D x)]
      have := mul_le_mul_of_nonneg_left hab (hmν0 x)
      simp only [Pi.add_apply]
      nlinarith
  have hexp : ∀ x, mν x * (1 + D x) ^ 2 = mν x + 2 * (mν x * D x) + mν x * D x ^ 2 := by
    intro x; ring
  have hint : IntegrableOn (fun x => mν x * (1 + D x) ^ 2) (Ioi 0) := by
    have := (hSi.add (hmD.const_mul 2)).add hmD2
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; rw [hexp]
  refine ⟨hint, ?_⟩
  have e : ∫ x in Ioi 0, mν x * (1 + D x) ^ 2 =
      S + 2 * (∫ x in Ioi 0, mν x * D x) + (∫ x in Ioi 0, mν x * D x ^ 2) := by
    have i0 : ∫ x in Ioi 0, mν x * (1 + D x) ^ 2 =
        ∫ x in Ioi 0, ((mν x + 2 * (mν x * D x)) + mν x * D x ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => hexp x
    have i1 : ∫ x in Ioi 0, ((mν x + 2 * (mν x * D x)) + mν x * D x ^ 2) =
        (∫ x in Ioi 0, (mν x + 2 * (mν x * D x))) + ∫ x in Ioi 0, mν x * D x ^ 2 :=
      integral_add (hSi.add (hmD.const_mul 2)) hmD2
    have i2 : ∫ x in Ioi 0, (mν x + 2 * (mν x * D x)) =
        (∫ x in Ioi 0, mν x) + ∫ x in Ioi 0, 2 * (mν x * D x) :=
      integral_add hSi (hmD.const_mul 2)
    rw [i0, i1, i2, integral_const_mul, hS]
  rw [e]
  -- the two error terms
  have h2 : ∫ x in Ioi 0, mν x * D x ^ 2 ≤ Q := by
    refine le_trans (setIntegral_mono_on hmD2 hQi measurableSet_Ioi fun x _ => ?_) hQ
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hle x) (sq_nonneg _)
  have h2' : 0 ≤ ∫ x in Ioi 0, mν x * D x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (hmν0 x) (sq_nonneg _)
  have h1 : |∫ x in Ioi 0, mν x * D x| ≤ (S + P * Q) / (2 * √P) := by
    have hb : ∫ x in Ioi 0, |mν x * D x| ≤
        ∫ x in Ioi 0, (1 / (2 * √P) * mν x + √P / 2 * (mν x * D x ^ 2)) := by
      refine setIntegral_mono_on hmD.abs ((hSi.const_mul _).add (hmD2.const_mul _))
        measurableSet_Ioi fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (hmν0 x)]
      have hab : |D x| ≤ 1 / (2 * √P) + √P / 2 * D x ^ 2 := by
        have h1 : 0 ≤ (√P * |D x| - 1) ^ 2 := sq_nonneg _
        have h2 : |D x| ^ 2 = D x ^ 2 := sq_abs _
        have e1 : 1 / (2 * √P) + √P / 2 * D x ^ 2 = (1 + P * D x ^ 2) / (2 * √P) := by
          have := Real.sq_sqrt (show (0 : ℝ) ≤ P by linarith)
          field_simp
          nlinarith
        rw [e1, le_div_iff₀ (by positivity)]
        have hPs := Real.sq_sqrt (show (0 : ℝ) ≤ P by linarith)
        nlinarith [abs_nonneg (D x)]
      have := mul_le_mul_of_nonneg_left hab (hmν0 x)
      nlinarith
    rw [integral_add (hSi.const_mul _) (hmD2.const_mul _), integral_const_mul,
      integral_const_mul, hS] at hb
    have hc : |∫ x in Ioi 0, mν x * D x| ≤ ∫ x in Ioi 0, |mν x * D x| :=
      abs_integral_le_integral_abs
    have hQ' : √P / 2 * ∫ x in Ioi 0, mν x * D x ^ 2 ≤ √P / 2 * Q :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e2 : (S + P * Q) / (2 * √P) = 1 / (2 * √P) * S + √P / 2 * Q := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ P by linarith)
      field_simp
      nlinarith
    linarith
  have habs : |S + 2 * (∫ x in Ioi 0, mν x * D x) + (∫ x in Ioi 0, mν x * D x ^ 2) - S| ≤
      2 * |∫ x in Ioi 0, mν x * D x| + (∫ x in Ioi 0, mν x * D x ^ 2) := by
    have e : S + 2 * (∫ x in Ioi 0, mν x * D x) + (∫ x in Ioi 0, mν x * D x ^ 2) - S =
        2 * (∫ x in Ioi 0, mν x * D x) + (∫ x in Ioi 0, mν x * D x ^ 2) := by ring
    rw [e]
    calc _ ≤ |2 * (∫ x in Ioi 0, mν x * D x)| + |∫ x in Ioi 0, mν x * D x ^ 2| :=
          abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_two, abs_of_nonneg h2']
  have e4 : 2 * ((S + P * Q) / (2 * √P)) = (S + P * Q) / √P := by
    field_simp
  linarith

set_option maxHeartbeats 2000000 in
/-- **Equation `ampoverlapv4:overlap`, the Gaussian overlap `I₀` for the constructed family**:
`|I₀ - √(πν/(2a))| ≤ (√(πν/(2a)) + 2C²a¹⁶)/√P_*` with `I₀ = ∫_0^∞ m_νU₀²`, `U₀ = f/(βν)`. -/
theorem overlap_I0_family (hF : ColdFamily K K') {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁,
      IntegrableOn (fun x => Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
        (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2) (Ioi 0) ∧
      |(∫ x in Ioi 0, Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
        (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2) -
          √(π * ν / (2 * (mZero K K' β ν).2.2.2.1))| ≤
        (√(π * ν / (2 * (mZero K K' β ν).2.2.2.1)) +
          2 * C ^ 2 * (mZero K K' β ν).2.2.2.1 ^ 16) / √(Pstar (mZero K K' β ν).2.2.2.1) := by
  obtain ⟨C, hC, βg, -, hg⟩ := gauss_close_family hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hAf⟩ := asm_facts hF
  refine ⟨C, hC, max βg (max βZ βA), fun β hβ => ?_⟩
  have hβg : βg ≤ β := le_trans (le_max_left _ _) hβ
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hI1, -, hsum⟩ := hg β hβg ν hν
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have FA := hAf β hβA ν hν _ hy hy0
  obtain ⟨a, hadef⟩ : ∃ a, a = (mZero K K' β ν).2.2.2.1 := ⟨_, rfl⟩
  rw [← hadef] at hI1 hsum ⊢
  have ha : 50000 ≤ a := by rw [hadef]; exact FA.ha
  have hPb : 10 ^ 8 ≤ Pstar a := by rw [hadef]; exact FA.hPb
  have hν0 : 0 < ν := by linarith [hν.1]
  have hP1 : 1 ≤ Pstar a := by linarith
  have hsP : 0 < √(Pstar a) := Real.sqrt_pos.mpr (by linarith)
  -- the deviation `D = U₀ - 1`
  have hDc : ContinuousOn (fun x => asmF K K' β ν (mZero K K' β ν) x / (β * ν) - 1) (Ici 0) := by
    have hfc : ContinuousOn (asmF K K' β ν (mZero K K' β ν)) (Ici 0) := fun x hx =>
      (FA.ode x hx).1.continuousAt.continuousWithinAt
    exact (hfc.div_const _).sub continuousOn_const
  have hDm : AEStronglyMeasurable (fun x => asmF K K' β ν (mZero K K' β ν) x / (β * ν) - 1)
      (volume.restrict (Ioi 0)) :=
    (hDc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hb : 0 < a / (2 * ν) := by positivity
  have hSi : IntegrableOn (fun x => Real.exp (-(a / (2 * ν)) * x ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have hS := gaussian_core_integral (by linarith : 0 < a) hν0
  -- `∫ D²m ≤ (Ca⁸/√P)²`
  have hQ : ∫ x in Ioi 0, (asmF K K' β ν (mZero K K' β ν) x / (β * ν) - 1) ^ 2 * gw a x ≤
      (C * a ^ 8 / √(Pstar a)) ^ 2 := by
    have h0 : 0 ≤ ∫ x in Ioi 0, (asmF K K' β ν (mZero K K' β ν) x / (β * ν) - 1) ^ 2 * gw a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
    have hs := Real.sqrt_nonneg (∫ x in Ioi 0, (asmF' K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 *
      gw a x)
    have h1 : √(∫ x in Ioi 0, (asmF K K' β ν (mZero K K' β ν) x / (β * ν) - 1) ^ 2 * gw a x) ≤
        C * a ^ 8 / √(Pstar a) := by linarith
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt h0] at h2
  obtain ⟨hint, hbd⟩ := overlap_abstract (mν := fun x => Real.exp (-(a / (2 * ν)) * x ^ 2))
    (m := gw a) (D := fun x => asmF K K' β ν (mZero K K' β ν) x / (β * ν) - 1) hP1
    (fun x => (Real.exp_pos _).le) (fun x => gauss_nu_le (by linarith) hν0 hν.2) hSi hS hI1 hQ hDm
  have hcongr : ∀ x, Real.exp (-(a / (2 * ν)) * x ^ 2) *
      (1 + (asmF K K' β ν (mZero K K' β ν) x / (β * ν) - 1)) ^ 2 =
      Real.exp (-(a / (2 * ν)) * x ^ 2) * (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 := by
    intro x; ring
  have hneg : ∀ x : ℝ, -(a / (2 * ν)) * x ^ 2 = -(a / (2 * ν)) * x ^ 2 := fun _ => rfl
  simp only [hcongr] at hint hbd
  refine ⟨hint, hbd.trans ?_⟩
  -- the arithmetic
  have hPQ : Pstar a * (C * a ^ 8 / √(Pstar a)) ^ 2 = C ^ 2 * a ^ 16 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]
    field_simp
  have hQle : (C * a ^ 8 / √(Pstar a)) ^ 2 ≤ C ^ 2 * a ^ 16 / √(Pstar a) := by
    rw [div_pow, Real.sq_sqrt (by linarith)]
    have h1 : √(Pstar a) ≤ Pstar a := by
      have := Real.sqrt_le_sqrt (show Pstar a ≤ Pstar a ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have h2 : 0 ≤ C ^ 2 * a ^ 16 := by positivity
    rw [mul_pow, ← pow_mul]
    exact div_le_div_of_nonneg_left h2 hsP h1
  rw [hPQ]
  have e : (√(π * ν / (2 * a)) + 2 * C ^ 2 * a ^ 16) / √(Pstar a) =
      (√(π * ν / (2 * a)) + C ^ 2 * a ^ 16) / √(Pstar a) + C ^ 2 * a ^ 16 / √(Pstar a) := by
    field_simp; ring
  rw [e]
  linarith

/-- `(1 + Ka¹⁷)e^{-a/4} → 0`. -/
lemma poly_exp_quarter_tendsto (K : ℝ) :
    Tendsto (fun a : ℝ => (1 + K * a ^ 17) * Real.exp (-(a / 4))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun a : ℝ => Real.exp (-(a / 4))) atTop (𝓝 0) := by
    have : Tendsto (fun a : ℝ => -(a / 4)) atTop atBot := by
      have := (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
      exact tendsto_neg_atTop_atBot.comp this
    exact Real.tendsto_exp_atBot.comp this
  have h2 : Tendsto (fun a : ℝ => a ^ 17 * Real.exp (-(a / 4))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 17).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
    have h' := h.const_mul ((4 : ℝ) ^ 17)
    rw [mul_zero] at h'
    refine h'.congr fun a => ?_
    simp only [Function.comp, id]
    rw [div_pow]; field_simp
  have := h1.add (h2.const_mul K)
  rw [mul_zero, add_zero] at this
  exact this.congr fun a => by ring

set_option maxHeartbeats 2000000 in
/-- **`I₀ = √(πν/(2a))(1 + o(1))`** along the constructed family. -/
theorem overlap_I0_tendsto (hF : ColdFamily K K') {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun β => (∫ x in Ioi 0, Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
        (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2) /
          √(π * ν / (2 * (mZero K K' β ν).2.2.2.1))) atTop (𝓝 1) := by
  obtain ⟨C, hC, β₁, h⟩ := overlap_I0_family hF hν
  have hν0 : 0 < ν := by linarith [hν.1]
  have hA := famA_tendsto_atTop hF hν
  have hg := (poly_exp_quarter_tendsto (3 * C ^ 2)).comp hA
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [eventually_ge_atTop β₁, hA.eventually (eventually_ge_atTop 400)] with β hβ ha
  obtain ⟨-, hb⟩ := h β hβ
  simp only [Function.comp]
  change 400 ≤ (mZero K K' β ν).2.2.2.1 at ha
  obtain ⟨a, hadef⟩ : ∃ a, a = (mZero K K' β ν).2.2.2.1 := ⟨_, rfl⟩
  have hfa : famA K K' ν β = a := hadef.symm
  rw [hfa]
  rw [← hadef] at hb ha ⊢
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x in Ioi 0, Real.exp (-(a / (2 * ν)) * x ^ 2) *
      (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 := ⟨_, rfl⟩
  rw [← hI] at hb ⊢
  have ha0 : 0 < a := by linarith
  obtain ⟨-, -, hPa⟩ := Pstar_large ha
  have hP0 : 0 < Pstar a := Pstar_pos ha0
  -- `√P ≥ e^{a/4}`
  have hea : Real.exp (a / 2) ≤ Pstar a := by
    have e : Real.exp a = Real.exp (a / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e] at hPa
    nlinarith [Real.exp_pos (a / 2)]
  have hsP : Real.exp (a / 4) ≤ √(Pstar a) := by
    rw [Real.le_sqrt (Real.exp_pos _).le]
    have e : Real.exp (a / 4) ^ 2 = Real.exp (a / 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]; exact hea
    exact hP0.le
  -- `S = √(πν/(2a)) ≥ 1/a`
  obtain ⟨S, hSdef⟩ : ∃ S, S = √(π * ν / (2 * a)) := ⟨_, rfl⟩
  rw [← hSdef] at hb ⊢
  have hS0 : 0 < S := by rw [hSdef]; apply Real.sqrt_pos.mpr; positivity
  have haS : 1 ≤ a * S := by
    have h1 : 1 / a ≤ S := by
      rw [hSdef, Real.le_sqrt (by positivity)]
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hπ := Real.pi_gt_three
      have hν' : 1 / 2 ≤ ν := hν.1
      have h1 : 3 / 2 ≤ π * ν := by nlinarith
      have h2 : 3 / 2 * a ^ 2 ≤ π * ν * a ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg a)
      nlinarith
      positivity
    rw [div_le_iff₀ ha0] at h1
    linarith
  rw [Real.norm_eq_abs, div_sub_one hS0.ne', abs_div, abs_of_pos hS0, div_le_iff₀ hS0]
  have hsP0 : 0 < √(Pstar a) := Real.sqrt_pos.mpr hP0
  have hE : (S + 2 * C ^ 2 * a ^ 16) / √(Pstar a) ≤ (1 + 3 * C ^ 2 * a ^ 17) *
      Real.exp (-(a / 4)) * S := by
    rw [div_le_iff₀ hsP0, Real.exp_neg]
    have he : 0 < Real.exp (a / 4) := Real.exp_pos _
    have k1 : (1 + 3 * C ^ 2 * a ^ 17) * (Real.exp (a / 4))⁻¹ * S * √(Pstar a) ≥
        (1 + 3 * C ^ 2 * a ^ 17) * S := by
      have : (Real.exp (a / 4))⁻¹ * √(Pstar a) ≥ 1 := by
        rw [ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ he, one_mul]; exact hsP
      have hpos : 0 ≤ (1 + 3 * C ^ 2 * a ^ 17) * S := by positivity
      nlinarith
    have k2 : S + 2 * C ^ 2 * a ^ 16 ≤ (1 + 3 * C ^ 2 * a ^ 17) * S := by
      have h1 : 2 * C ^ 2 * a ^ 16 ≤ 3 * C ^ 2 * a ^ 17 * S := by
        have h3 : 0 ≤ C ^ 2 * a ^ 16 := by positivity
        have e : 3 * C ^ 2 * a ^ 17 * S = 3 * (C ^ 2 * a ^ 16) * (a * S) := by ring
        rw [e]
        nlinarith
      nlinarith
    linarith
  linarith

end ThermoBlowup
