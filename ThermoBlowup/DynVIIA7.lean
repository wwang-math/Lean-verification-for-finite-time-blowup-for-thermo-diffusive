/-
Copyright (c) 2026. All rights reserved.

# Track EVIIA (Part 7): `#31 fimiv7:pair` and `#34 fimiv7:cutprepared`

Delivers:
- **#31 Lemma `fimiv7:pair`** (`fimiv7_pair_statement''`, `fimiv7_pair_of`): proves the repaired
  statement adding `ContinuousOn y.k (Icc s₀ S)` (eliminating the Vitali non-measurable `y.k`
  counterexample to `IntegrableOn` in `fimiv7_pair_statement'`), chaining
  `filteredprepv6_columns_statement'` (Track EVI), `fimiv7_pinderivative_proved` (`DynVIIA2`),
  `chart_speed_two_sided_of_gauge` (`DynVIIA5`), `gamma_exp_moment` (`DynVIIA5`),
  `Wave2.pinparamv4_row_C1_family`, `ProfileC1.refProfile_Icc_contDiffAt`, and
  `Need.mode_classical_C1` (`DynVIIA2`), with **ZERO new `Need.*`** predicates.
- **#34 Lemma `fimiv7:cutprepared`** (`fimiv7_cutprepared_of`): proves `fimiv7_cutprepared_statement'`
  verbatim from `cutresv6_small_statement'` (Track EVI), `HotProfileFamily.hot_profile_family`,
  `HotProfileFamily.hot_fdot_family`, `BoundChains.cutprepared_assembly`, and `PreparedFamily.prepNorm_le`,
  with **ZERO `Need.*`** predicates.
-/
import ThermoBlowup.DynVIIA6
import ThermoBlowup.HotProfileFamily
import ThermoBlowup.PreparedFamily

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace ThermoBlowup.Dyn.VIIA

/-! ### 1. Helpers for `#31 fimiv7:pair` -/

/-- The repaired statement of **#31 Lemma `fimiv7:pair`** (paper line 26249), adding
`ContinuousOn y.k (Icc s₀ S)` (which holds automatically under `ExactGaugeH3`) so that
`pairDefectE` is measurable/integrable on `[s₀, s]` (ruling out Vitali non-measurable `y.k`
with `derivWithin y.k = 0`). -/
def fimiv7_pair_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (θ : ℕ) (M₀ Ng : PosPoly) (tp : CoarseTubeParams) (J' : ℝ),
    (θ = 0 ∨ θ = 1) → 0 ≤ J' →
    ∃ (N : PosPoly) (σ βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      -- Weighted total variation moments of `d𝖪_pair` (paper L26259)
      (∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ β (hβ : βmin ≤ β), βstar ≤ β →
          let a := refA ν β
          let P := refP ν β
          let S := PF.five β hβ
          let Fa := refColAt ν β a
          (∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (σ * a * t) * Real.exp (-(P * t)) *
            (S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖)) + (if q = 0 then 1 else 0) ≤
            Nq.eval a / a ^ q) ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContinuousOn y.k (Icc s₀ S) →
        βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ _hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let es := ys.speedE ν ρ
          let εs := ys.eps ν ρ
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Est := fun t =>
            if ht : βmin ≤ y.β t then pairDefectE PF ρ χ F T y s₀ s t ht else 0
          let kpair := ∫ r in Icc s₀ s, Real.exp (-(Ps * (s - r))) * Est r
          let WpairU := fun x => -(refFaU ν (y.β s) x * kpair)
          let WpairV := fun x => -(refFaV ν (y.β s) x * kpair)
          let kpair' := Est s - Ps * kpair
          IntegrableOn (fun r => Real.exp (-(Ps * (s - r))) * Est r) (Icc s₀ s) ∧
          Est s = -(εs * (y.k s / y.factorJ ν ρ s₀ s)) ∧
          (∀ t ∈ Icc s₀ S, |refA ν (y.β t) - as| ≤ 1 →
            |Est t| ≤ N.eval as * Ps ^ θ * es * |t - s| * tp.CZ.eval as * Δs +
              (y.state t).eps ν ρ * tp.K.eval (refA ν (y.β t)) *
                deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ∧
          y0FnNorm as Ps C.M (profEvalE ν (y.β s)) WpairU WpairV + |kpair| + |kpair'| ≤
            N.eval as * (es * Ps ^ ((θ : ℝ) - 1) * tp.CZ.eval as + εs * tp.K.eval as) * Δs +
              N.eval as * Ps ^ (-J') * Δs

/-- Scaling of `y0FnNorm` under `-(u x * c), -(v x * c)` when `(u, v)` is bounded on `stripSet P M`. -/
private lemma y0FnNorm_neg_mul_le {a P M c : ℝ} {E u v : ℝ → ℝ}
    (ha : 0 < a)
    (hstrip_ne : (stripSet P M).Nonempty)
    (hbdd : BddAbove ((fun x => max |u x| |v x|) '' stripSet P M)) :
    y0FnNorm a P M E (fun x => -(u x * c)) (fun x => -(v x * c)) ≤
      |c| * y0FnNorm a P M E u v := by
  unfold y0FnNorm
  have h1 : stripSupFn P M (fun x => -(u x * c)) (fun x => -(v x * c)) ≤
      |c| * stripSupFn P M u v := by
    unfold stripSupFn
    refine csSup_le (hstrip_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [abs_neg, abs_neg, abs_mul, abs_mul, mul_comm |u x| |c|, mul_comm |v x| |c|,
      ← mul_max_of_nonneg _ _ (abs_nonneg c)]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) (abs_nonneg c)
  have h2 : xNorm a (fun x => √(E x) * -(u x * c)) = |c| * xNorm a (fun x => √(E x) * u x) := by
    unfold xNorm
    have hfun : (fun x => (√(E x) * -(u x * c)) ^ 2 * gw a x) =
        fun x => c ^ 2 * ((√(E x) * u x) ^ 2 * gw a x) := by funext x; ring
    rw [hfun, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rw [h2]
  have ha0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
  nlinarith only [h1, ha0]

/-- For large `P`, `1 - innerC0 / P` lies in `stripSet P M` and `stripSet P M ⊆ Icc 0 2`. -/
lemma stripSet_nonempty_and_sub_Icc_two {P M : ℝ} (hM : 0 < M)
    (hP : 4 * (1 + |innerC0| + M * Real.log P) < P) (hP1 : 1 < P) :
    (stripSet P M).Nonempty ∧ stripSet P M ⊆ Icc (0 : ℝ) 2 := by
  have hP0 : 0 < P := lt_trans zero_lt_one hP1
  have hlog_pos : 0 < Real.log P := Real.log_pos hP1
  refine ⟨⟨1 - innerC0 / P, ?_, ?_⟩, ?_⟩
  · have h1 : |innerC0 / P| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hP0, div_le_div_iff₀ hP0 two_pos]
      nlinarith only [hP, hM, hlog_pos, abs_nonneg innerC0]
    linarith only [(abs_le.mp h1).2]
  · have heta : etaCoord P (1 - innerC0 / P) = 0 := by
      unfold etaCoord; field_simp [hP0.ne']; ring
    rw [heta, abs_zero]
    exact mul_nonneg hM.le hlog_pos.le
  · intro x ⟨hx0, hη⟩
    refine ⟨hx0, ?_⟩
    have hPx : P * (x - 1) ≤ M * Real.log P + |innerC0| := by
      have h1 := (abs_le.mp hη).2
      unfold etaCoord at h1
      linarith only [h1, neg_abs_le innerC0]
    have hxm1 : x - 1 ≤ 1 := by
      rw [← mul_le_mul_iff_right₀ hP0, mul_one]
      nlinarith only [hPx, hP, hM, hlog_pos, abs_nonneg innerC0]
    linarith only [hxm1]

set_option maxHeartbeats 1200000 in
/-- For any `Uv` continuous on `Icc (1/4) 2`, the scaled pin `β' ↦ refP ν β' * pinFnAt wPin ν β' Uu Uv`
is differentiable at every large `β`, directly from `Wave2.pinparamv4_row_C1_family`. -/
lemma pinFnAt_differentiableAt_and_bound {ν : ℝ} {wPin : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hw : IsPinWeight wPin) :
    ∃ (Cpin β₁ : ℝ), 0 < Cpin ∧ 4 < β₁ ∧
      (∀ β ≥ β₁,
        1 / 2 ≤ R10.pinNormDenom wPin (refP ν β) (profW' ν β) ∧
        ContinuousAt (fun β' => R10.pinNormDenom wPin (refP ν β') (profW' ν β')) β ∧
        (∀ x ≥ (0 : ℝ), |etaCoord (refP ν β) x| ≤ 1 → x ∈ Icc (1 / 4 : ℝ) 2) ∧
        (∀ (Uu Uv : ℝ → ℝ) (Ssup : ℝ),
          ContinuousOn Uv (Icc (1 / 4 : ℝ) 2) →
          (∀ x ∈ Icc (1 / 4 : ℝ) 2, |Uv x| ≤ Ssup) →
          DifferentiableAt ℝ (fun β' => refP ν β' * pinFnAt wPin ν β' Uu Uv) β ∧
          |refP ν β * pinFnAt wPin ν β Uu Uv| ≤ Cpin * Ssup)) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω : Continuous wPin := hw.1.continuous
  have hω' : Continuous (deriv wPin) := (contDiff_infty_deriv hw.1).continuous
  have hωd : ∀ η, HasDerivAt wPin (deriv wPin η) η := fun η => (hw.1.differentiable (by simp) η).hasDerivAt
  have hωs : ∀ η, 1 ≤ |η| → wPin η = 0 := hw.2.1
  have hd₀ : ∫ η, wPin η * deriv innerTheta η ≠ 0 := hw.2.2
  obtain ⟨Cw, hCw0, βW, hW⟩ := Wave2.pinparamv4_row_C1_family canonColdFamily hω hω' hωd hωs hd₀
  obtain ⟨βF, hβF1, hF⟩ := refA_facts_eventually
  obtain ⟨_, M₀, _, _, hM₀_nn, _, _, hM₀_le, _, _⟩ := isPinWeight_quad_bound hw
  set d₀ : ℝ := ∫ η, wPin η * deriv innerTheta η
  set Cpin : ℝ := 4 * |d₀|⁻¹ * (M₀ + 1) * (1 + |innerC0|) + 1
  have hCpin_pos : 0 < Cpin := by dsimp only [Cpin]; positivity
  set β₁ : ℝ := max (max (βW + 1) (βF + 1)) (max (4 * (1 + |innerC0|) + 4) 10)
  have hβ₁4 : 4 < β₁ := lt_of_lt_of_le (by norm_num : (4 : ℝ) < 10)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Cpin, β₁, hCpin_pos, hβ₁4, fun β hβ => ?_⟩
  have hβW : βW ≤ β := by
    have : βW + 1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
    linarith only [this]
  have hβF_sub : ∀ β' ∈ ball β (1 / 4), βF ≤ β' ∧ 4 * (1 + |innerC0|) + 3 ≤ β' := fun β' hβ' => by
    have hdist : |β' - β| < 1 / 4 := by simpa [Real.dist_eq] using mem_ball.mp hβ'
    have hF1 : βF + 1 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
    have hc1 : 4 * (1 + |innerC0|) + 4 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
    exact ⟨by linarith only [(abs_lt.mp hdist).1, hF1], by linarith only [(abs_lt.mp hdist).1, hc1]⟩
  have hWβ := hW β hβW ν hν
  dsimp only at hWβ
  set a₀ : ℝ := (mZero canonK canonK' β ν).2.2.2.1
  obtain ⟨ha₀, ℓ_raw, ℓ, ℓ_raw', ℓ', j', hball, _, hℓd, hjd_asm, _, _, hj_lo, _, _, _, _, _, _⟩ := hWβ
  have hj_eq : (fun β' => R10.pinNormDenom wPin (refP ν β') (profW' ν β')) =
      (fun β' => R10.pinNormDenom wPin (Pstar (mZero canonK canonK' β' ν).2.2.2.1)
        (asmW' canonK canonK' β' ν (mZero canonK canonK' β' ν))) := by
    funext β'
    unfold R10.pinNormDenom pinRaw refP refA famA
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp [profW', (mem_Ioi.mp hx).le]
  have hj_lo' : 1 / 2 ≤ R10.pinNormDenom wPin (refP ν β) (profW' ν β) := by
    rw [congrFun hj_eq β]; exact hj_lo
  have hj_cont : ContinuousAt (fun β' => R10.pinNormDenom wPin (refP ν β') (profW' ν β')) β := by
    rw [hj_eq]; exact hjd_asm.continuousAt
  have hsupp_sub : ∀ β' ∈ ball β (1 / 4), ∀ x ≥ (0 : ℝ),
      |etaCoord (refP ν β') x| ≤ 1 → x ∈ Icc (1 / 4 : ℝ) 2 := by
    intro β' hβ' x _ hη
    have hF' := hF β' (hβF_sub β' hβ').1 ν hν
    have hP'_big : 4 * (1 + |innerC0|) + 3 ≤ refP ν β' :=
      le_trans (hβF_sub β' hβ').2 hF'.2.2.2.2.1
    have hP'_pos : 0 < refP ν β' := by linarith only [hP'_big, abs_nonneg innerC0]
    have h1 : refP ν β' * |x - 1| ≤ 1 + |innerC0| := by
      have heq : refP ν β' * (x - 1) = etaCoord (refP ν β') x - innerC0 := by unfold etaCoord; ring
      rw [← abs_of_pos hP'_pos, ← abs_mul, heq]
      exact (abs_sub _ _).trans (by linarith only [hη])
    have hxm1 : |x - 1| ≤ 1 / 4 := by
      rw [← mul_le_mul_iff_right₀ hP'_pos]
      nlinarith only [h1, hP'_big, abs_nonneg innerC0]
    exact ⟨by linarith only [(abs_le.mp hxm1).1], by linarith only [(abs_le.mp hxm1).2]⟩
  refine ⟨hj_lo', hj_cont, hsupp_sub β (mem_ball_self (by norm_num)), fun Uu Uv Ssup hcont hbd => ?_⟩
  let v_cut : ℝ → ℂ := fun x => if x ∈ Icc (1 / 4 : ℝ) 2 then (Uv x : ℂ) else 0
  have hv_meas : Measurable (fun x => if x ∈ Icc (1 / 4 : ℝ) 2 then Uv x else 0) :=
    hcont.measurable_piecewise continuousOn_const measurableSet_Icc
  have hSsup_nn : 0 ≤ Ssup := le_trans (abs_nonneg _) (hbd 1 ⟨by norm_num, by norm_num⟩)
  have hv_eq : v_cut = fun x => ((if x ∈ Icc (1 / 4 : ℝ) 2 then Uv x else 0 : ℝ) : ℂ) := by
    funext x; dsimp only [v_cut]; split_ifs <;> simp
  have hv_mem : MemLp v_cut 2 (ouMeasure a₀) := by
    rw [hv_eq]
    exact memLp_ouMeasure_of_poly_bound (a := a₀) (M := Ssup) ha₀ 0 hv_meas fun x _ => by
      split_ifs with h
      · rw [pow_zero, mul_one]; exact hbd x h
      · rw [abs_zero, pow_zero, mul_one]; exact hSsup_nn
  let V : H2Space a₀ := (0, R10.toLpOU a₀ v_cut)
  have hV_ae : ((V.2 : HSpace a₀) : ℝ → ℂ) =ᵐ[ouMeasure a₀] v_cut := by
    change (R10.toLpOU a₀ v_cut : ℝ → ℂ) =ᵐ[ouMeasure a₀] v_cut
    rw [R10.toLpOU_eq_of_memLp hv_mem]; exact hv_mem.coeFn_toLp
  have hpin_eq_ball : ∀ β' ∈ ball β (1 / 4), pinFnAt wPin ν β' Uu Uv = (ℓ β' V).re := by
    intro β' hβ'
    obtain ⟨hP', _, hℓ_eq, _, _⟩ := hball β' hβ'
    rw [hℓ_eq]
    unfold R10.pinCLM R10.pinRawCLM
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    have hsnd : ContinuousLinearMap.snd ℂ (HSpace a₀) (HSpace a₀) V = V.2 := rfl
    rw [hsnd]
    have hPeq : Pstar (mZero canonK canonK' β' ν).2.2.2.1 = refP ν β' := by
      unfold refP refA famA; rfl
    rw [L2.inner_def]
    have h1 : (fun x => inner ℂ (((R10.memLp_pinWeight a₀ hP' hω hωs).toLp
        (R10.pinWeight a₀ wPin (Pstar (mZero canonK canonK' β' ν).2.2.2.1)) : HSpace a₀) x)
        ((V.2 : HSpace a₀) x)) =ᵐ[ouMeasure a₀]
        fun x => starRingEnd ℂ (R10.pinWeight a₀ wPin (Pstar (mZero canonK canonK' β' ν).2.2.2.1) x) * v_cut x := by
      filter_upwards [(R10.memLp_pinWeight a₀ hP' hω hωs).coeFn_toLp, hV_ae] with x hw1 hv1
      rw [hw1, hv1, RCLike.inner_apply']
    rw [integral_congr_ae h1, integral_ouMeasure a₀]
    simp_rw [hPeq]
    have hint_eq : (∫ x in Ioi (0 : ℝ), ouW a₀ x • (starRingEnd ℂ (R10.pinWeight a₀ wPin (refP ν β') x) * v_cut x)) =
        ((∫ x in Ioi (0 : ℝ), wPin (etaCoord (refP ν β') x) * Uv x : ℝ) : ℂ) := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_).trans integral_ofReal
      simp only [R10.pinWeight, Complex.conj_ofReal, Complex.real_smul]
      have hne : (ouW a₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a₀ x).ne'
      have hcancel : (ouW a₀ x : ℂ) * ((wPin (innerC0 + refP ν β' * (x - 1)) / ouW a₀ x : ℝ) : ℂ) =
          (wPin (etaCoord (refP ν β') x) : ℂ) := by
        unfold etaCoord; push_cast; field_simp [hne]
      rw [← mul_assoc, hcancel]
      by_cases hη : |etaCoord (refP ν β') x| ≤ 1
      · have hxIcc : x ∈ Icc (1 / 4 : ℝ) 2 := hsupp_sub β' hβ' x (mem_Ioi.mp hx).le hη
        simp only [v_cut, hxIcc, ↓reduceIte, ← Complex.ofReal_mul]; rfl
      · rw [hωs _ (le_of_not_ge hη), zero_mul, Complex.ofReal_zero, zero_mul]; simp
    rw [hint_eq]
    have hden_eq : R10.pinNormDenom wPin (Pstar (mZero canonK canonK' β' ν).2.2.2.1)
        (asmW' canonK canonK' β' ν (mZero canonK canonK' β' ν)) =
        R10.pinNormDenom wPin (refP ν β') (profW' ν β') := (congrFun hj_eq β').symm
    rw [hPeq] at hden_eq
    rw [hden_eq]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    unfold pinFnAt pinRaw etaCoord
    ring
  have hdiff_pin : DifferentiableAt ℝ (fun β' => pinFnAt wPin ν β' Uu Uv) β := by
    have hre : DifferentiableAt ℝ (fun β' => (ℓ β' V).re) β :=
      Complex.reCLM.differentiableAt.comp β
        (((ContinuousLinearMap.apply ℂ ℂ V).restrictScalars ℝ).differentiableAt.comp β hℓd.differentiableAt)
    refine hre.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with β' hβ'
    exact hpin_eq_ball β' hβ'
  have hFβ := hF β (hβF_sub β (mem_ball_self (by norm_num))).1 ν hν
  obtain ⟨P', hPd, _⟩ := hFβ.2.2.2.2.2.2.2.2.2.2
  have hdiff : DifferentiableAt ℝ (fun β' => refP ν β' * pinFnAt wPin ν β' Uu Uv) β :=
    hPd.differentiableAt.mul hdiff_pin
  have hPβ_pos : 0 < refP ν β := by linarith only [hFβ.2.2.2.1]
  set xL : ℝ := 1 + (-1 - innerC0) / refP ν β
  set xR : ℝ := 1 + (1 - innerC0) / refP ν β
  have hxLR : xL ≤ xR := by dsimp only [xL, xR]; gcongr; norm_num
  have hval_bd : |refP ν β * pinFnAt wPin ν β Uu Uv| ≤ Cpin * Ssup := by
    have hbig : 4 * (1 + |innerC0|) + 3 ≤ refP ν β :=
      le_trans (hβF_sub β (mem_ball_self (by norm_num))).2 hFβ.2.2.2.2.1
    have hIcc_sub : Icc xL xR ⊆ Icc (1 / 4 : ℝ) 2 := fun x hx => by
      have hη : |etaCoord (refP ν β) x| ≤ 1 := by
        rw [abs_le]; unfold etaCoord
        have h1 := (div_le_iff₀' hPβ_pos).mp (show (-1 - innerC0) / refP ν β ≤ x - 1 by linarith only [hx.1])
        have h2 := (le_div_iff₀' hPβ_pos).mp (show x - 1 ≤ (1 - innerC0) / refP ν β by linarith only [hx.2])
        exact ⟨by linarith only [h1], by linarith only [h2]⟩
      have hx0 : 0 ≤ x := by
        have h1 := (div_le_iff₀' hPβ_pos).mp (show (-1 - innerC0) / refP ν β ≤ x - 1 by linarith only [hx.1])
        nlinarith only [h1, hbig, neg_abs_le innerC0, le_abs_self innerC0]
      exact hsupp_sub β (mem_ball_self (by norm_num)) x hx0 hη
    have hint_eq : (∫ x in Ioi (0 : ℝ), wPin (etaCoord (refP ν β) x) * Uv x) =
        ∫ x in Icc xL xR, wPin (etaCoord (refP ν β) x) * Uv x := by
      have hsub : Icc xL xR ⊆ Ioi (0 : ℝ) := fun x hx => by
        have h14 := (hIcc_sub hx).1; show (0 : ℝ) < x; linarith only [h14]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet hsub
        (Eventually.of_forall fun x hx => ?_)
      have hnot : ¬ |etaCoord (refP ν β) x| ≤ 1 := by
        intro hη; apply hx.2; unfold etaCoord at hη
        have h1 := (abs_le.mp hη).1; have h2 := (abs_le.mp hη).2
        refine ⟨?_, ?_⟩
        · have := (div_le_iff₀' hPβ_pos).mpr (show -1 - innerC0 ≤ refP ν β * (x - 1) by linarith only [h1])
          dsimp only [xL]; linarith only [this]
        · have := (le_div_iff₀' hPβ_pos).mpr (show refP ν β * (x - 1) ≤ 1 - innerC0 by linarith only [h2])
          dsimp only [xR]; linarith only [this]
      rw [hωs _ (le_of_not_ge hnot), zero_mul]
    have hint_bd : |∫ x in Icc xL xR, wPin (etaCoord (refP ν β) x) * Uv x| ≤ (2 / refP ν β) * (M₀ * Ssup) := by
      have h1 : |∫ x in Icc xL xR, wPin (etaCoord (refP ν β) x) * Uv x| ≤
          ∫ _ in Icc xL xR, M₀ * Ssup := by
        have hint_lhs : IntegrableOn (fun x => |wPin (etaCoord (refP ν β) x) * Uv x|) (Icc xL xR) :=
          ((hω.comp (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn.mul
            (hcont.mono hIcc_sub)).abs.integrableOn_Icc
        calc |∫ x in Icc xL xR, wPin (etaCoord (refP ν β) x) * Uv x|
            ≤ ∫ x in Icc xL xR, |wPin (etaCoord (refP ν β) x) * Uv x| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (f := fun x => wPin (etaCoord (refP ν β) x) * Uv x)
          _ ≤ ∫ _ in Icc xL xR, M₀ * Ssup :=
              setIntegral_mono_on hint_lhs (integrableOn_const (hs := measure_Icc_lt_top.ne))
                measurableSet_Icc fun x hx => by
                  rw [abs_mul]
                  exact mul_le_mul (hM₀_le _) (hbd x (hIcc_sub hx)) (abs_nonneg _) hM₀_nn
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hxLR] at h1
      have hlen : xR - xL = 2 / refP ν β := by dsimp only [xL, xR]; field_simp [hPβ_pos.ne']; ring
      rwa [hlen] at h1
    unfold pinFnAt pinRaw
    rw [show (∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν β * (x - 1)) * Uv x) =
        ∫ x in Icc xL xR, wPin (etaCoord (refP ν β) x) * Uv x from hint_eq]
    rw [abs_mul, abs_div, abs_mul, abs_inv, abs_of_pos hPβ_pos,
      abs_of_pos (by linarith only [hj_lo'] : 0 < R10.pinNormDenom wPin (refP ν β) (profW' ν β))]
    have hj_inv : (R10.pinNormDenom wPin (refP ν β) (profW' ν β))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith only [hj_lo']) two_pos]; linarith only [hj_lo']
    have hbd1 : refP ν β * (|d₀|⁻¹ * |∫ x in Icc xL xR, wPin (etaCoord (refP ν β) x) * Uv x| /
        R10.pinNormDenom wPin (refP ν β) (profW' ν β)) ≤ 4 * |d₀|⁻¹ * M₀ * Ssup := by
      rw [div_eq_mul_inv]
      calc refP ν β * (|d₀|⁻¹ * |∫ x in Icc xL xR, wPin (etaCoord (refP ν β) x) * Uv x| *
              (R10.pinNormDenom wPin (refP ν β) (profW' ν β))⁻¹)
          ≤ refP ν β * (|d₀|⁻¹ * ((2 / refP ν β) * (M₀ * Ssup)) * 2) := by gcongr
        _ = 4 * |d₀|⁻¹ * M₀ * Ssup := by field_simp [hPβ_pos.ne']; ring
    have hC_ge : 4 * |d₀|⁻¹ * M₀ ≤ Cpin := by
      dsimp only [Cpin]
      have h1 : 1 ≤ 1 + |innerC0| := by linarith only [abs_nonneg innerC0]
      have h2 : M₀ ≤ (M₀ + 1) * (1 + |innerC0|) := by nlinarith only [h1, hM₀_nn]
      nlinarith only [h2, inv_nonneg.mpr (abs_nonneg d₀)]
    exact hbd1.trans (mul_le_mul_of_nonneg_right hC_ge hSsup_nn)
  exact ⟨hdiff, hval_bd⟩

/-- Spatial continuity of `x ↦ (y.state t).filtWv PF ρ χ F T ht x` on `Icc 0 3` at every `t ∈ Icc s₀ S`. -/
lemma filtWv_continuousOn_x {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) :
    ∃ β₁ : ℝ, βmin ≤ β₁ ∧
      ∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ}
        {y : ChartTraj} {s₀ S : ℝ},
        IsPhysCutoff R χ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ∀ t ∈ Icc s₀ S, ∀ ht : βmin ≤ y.β t, β₁ ≤ y.β t →
          ContinuousOn ((y.state t).filtWv PF ρ χ F T ht) (Icc (0 : ℝ) 3) := by
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  refine ⟨max βmin βst, le_max_left _ _, fun {ρ R χ F₀ T₀ F T τmax y s₀ S} hχ hctx t ht hβt hβ1 => ?_⟩
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hSt := hst (y.β t) (le_trans (le_max_right _ _) hβ1) ν hν
  have hν_pos : 0 < ν := by linarith only [PF.hν1]
  have hcont_T : Continuous (fun x => T (y.τ t) ((y.state t).lam ρ * x)) := by
    have hτ : y.τ t ∈ Ico 0 τmax := hctx.τ_mem t ht
    have h1 : ContinuousOn (Function.uncurry T) (Ico 0 τmax ×ˢ univ) := hctx.sol.cont_T
    have h2 : Continuous (fun x : ℝ => (y.τ t, (y.state t).lam ρ * x)) :=
      continuous_const.prodMk (continuous_const.mul continuous_id)
    exact continuousOn_univ.mp (h1.comp h2.continuousOn fun x _ => ⟨hτ, mem_univ _⟩)
  have hcont_W : Continuous (profW ν (y.β t)) :=
    continuous_iff_continuousAt.mpr fun z => (steady_even hSt hν_pos z).2.2.1.continuousAt
  have hcont_W' : Continuous (profW' ν (y.β t)) :=
    continuous_iff_continuousAt.mpr fun z => (steady_even hSt hν_pos z).2.2.2.1.continuousAt
  have hcont_FaV : Continuous (refFaV ν (y.β t)) := by
    unfold refFaV; exact (continuous_id.mul hcont_W').neg.sub continuous_const
  have hcont_Vv : Continuous ((y.state t).cutVv ν ρ χ T) := by
    unfold ChartState.cutVv ChartState.rawZv
    exact (hχ.1.continuous.comp (continuous_const.mul continuous_id)).mul
      (((continuous_const.mul (hcont_T.sub continuous_const)).sub hcont_W).add continuous_const)
  have hcont_phiV : ∀ i : ModeIdx, Continuous ((PF.five (y.β t) hβt).phiV i) := fun i => by
    unfold FiveModeData.phiV
    have h1 := (ouRep_spec (PF.coupled (y.β t) hβt).ha
      (R10.pairFormDomain.of_ouDomain ((PF.five (y.β t) hβt).phi i).2).2).1
    have h2 : Continuous (fun x : ℝ => ouRep (PF.coupled (y.β t) hβt).ha
        ((PF.five (y.β t) hβt).phi i : H2Space (refA ν (y.β t))).2 |x|) :=
      continuousOn_univ.mp (h1.comp continuous_abs.continuousOn fun x _ => abs_nonneg x)
    exact Complex.continuous_re.comp h2
  have hcont_all : Continuous ((y.state t).filtWv PF ρ χ F T hβt) := by
    unfold ChartState.filtWv ChartState.remRv ChartState.augUv
    exact (((hcont_Vv.add (continuous_const.mul hcont_FaV)).sub
      (continuous_const.mul (hcont_phiV .weak))).sub
      (continuous_const.mul (hcont_phiV .amp))).sub
      (continuous_const.mul hcont_FaV)
  exact hcont_all.continuousOn

set_option maxHeartbeats 1200000 in
/-- Continuity of `pairDefectE` on `Ioo s₀ S` under `ChartCtx`, `ContinuousOn y.k`, `CoarseTube'`,
and `Need.mode_classical_C1`. -/
private lemma pairDefectE_continuousOn_Ioo {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (hC1 : Need.mode_classical_C1 PF) :
    ∃ β₁ : ℝ, βmin ≤ β₁ ∧
      ∀ {ρ : ℕ} {C : CutsData} {χ F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ}
        {y : ChartTraj} {s₀ S : ℝ} {M₀ : PosPoly} {tp : CoarseTubeParams},
        IsPhysCutoff C.R χ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContinuousOn y.k (Icc s₀ S) →
        (∀ t ∈ Icc s₀ S, β₁ ≤ y.β t) →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S,
          ContinuousOn (fun t =>
            if ht : βmin ≤ y.β t then pairDefectE PF ρ χ F T y s₀ s t ht else 0) (Ioo s₀ S) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨βm, hβm_ge, hm⟩ := hC1
  obtain ⟨_, βpin, _, hβpin4, hpin⟩ := pinFnAt_differentiableAt_and_bound PF.hν1 PF.hν2 PF.hwPin
  obtain ⟨βp1, hp1⟩ := ProfileC1.refProfile_Icc_contDiffAt canonColdFamily
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βfw, _, hfw⟩ := filtWv_continuousOn_x PF
  set β₁ : ℝ := max (max (max βmin βm) (max βpin βp1)) (max (max βC βF) βfw)
  have hβmin_le : βmin ≤ β₁ :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hβm_le : βm ≤ β₁ :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hβpin_le : βpin ≤ β₁ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hβp1_le : βp1 ≤ β₁ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hβC_le : βC ≤ β₁ :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hβF_le : βF ≤ β₁ :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hβfw_le : βfw ≤ β₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨β₁, hβmin_le, fun {ρ C χ F₀ T₀ F T τmax y s₀ S M₀ tp} hχ hctx hk_cont hβ1 hT s hs => ?_⟩
  have hρ : 2 ≤ ρ := chartCtx_two_le_rho hctx
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβmin_le.trans (hβ1 t ht)
  have hC_cont : ∀ β ≥ βC, ContinuousAt (refA ν) β ∧ ContinuousAt (refMu ν) β := fun β hβ' => by
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) :=
    chartPathCtx_continuousOn_eps hctx.toChartPathCtx hC_cont fun t ht => hβC_le.trans (hβ1 t ht)
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht =>
    (hC_cont (y.β t) (hβC_le.trans (hβ1 t ht))).1.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨P', hPd, _⟩ := (hF (y.β t) (hβF_le.trans (hβ1 t ht)) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcj : ContinuousOn (fun t => R10.pinNormDenom wPin (refP ν (y.β t)) (profW' ν (y.β t))) (Icc s₀ S) :=
    fun t ht => (hpin (y.β t) (hβpin_le.trans (hβ1 t ht))).2.1.comp_continuousWithinAt (hctx.cont_β t ht)
  have hJ_pos : ∀ t ∈ Icc s₀ S, 0 < y.factorJ ν ρ s₀ t := fun _ _ => Real.exp_pos _
  have hcont_env : ContinuousOn (fun t =>
      tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
        deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * 9 / y.factorJ ν ρ s₀ t) (Icc s₀ S) := by
    have hΔ : ContinuousOn (fun t => deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) (Icc s₀ S) := by
      unfold deltaScale
      exact (M₀.continuous_eval.comp_continuousOn hca).mul
        (hctx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne')
    exact ((((tp.CP.continuous_eval.comp_continuousOn hca).mul hcP).mul hΔ).mul continuousOn_const).div
      hcJ fun t ht => (hJ_pos t ht).ne'
  obtain ⟨M_env, hM_env⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_env
  obtain ⟨_, Mω, _, _, hMω_nn, _, _, hMω_le, _, _⟩ := isPinWeight_quad_bound PF.hwPin
  set M_bar : ℝ := max 0 M_env
  have hbarWv_bd : ∀ t ∈ Icc s₀ S, ∀ x ∈ Icc (1 / 4 : ℝ) 2,
      |(if ht : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0)| ≤
        M_bar := fun t ht x hx => by
    have hβt := hβ_min t ht
    simp only [hβt, ↓reduceDIte, abs_div, abs_of_pos (hJ_pos t ht)]
    have hT3 : |(y.state t).filtWu PF ρ χ F T hβt x| + |(y.state t).filtWv PF ρ χ F T hβt x| +
        |(y.state t).remRu PF ρ χ F T hβt x| + |(y.state t).remRv PF ρ χ F T hβt x| ≤
        tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
          deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 :=
      (hT t ht hβt).2.2.2.1 x (by linarith only [hx.1])
    have h1x : (1 + x) ^ 2 ≤ 9 := by nlinarith only [hx.1, hx.2]
    have hWv : |(y.state t).filtWv PF ρ χ F T hβt x| ≤
        tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
          deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * 9 := by
      have ha_nn : 0 ≤ refA ν (y.β t) := by
        have := (hF (y.β t) (hβF_le.trans (hβ1 t ht)) ν hν).1; linarith only [this]
      have hP_nn : 0 ≤ refP ν (y.β t) := by
        have := (hF (y.β t) (hβF_le.trans (hβ1 t ht)) ν hν).2.2.2.1; linarith only [this]
      have hΔ_nn : 0 ≤ deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
        unfold deltaScale
        exact mul_nonneg (M₀.eval_nonneg ha_nn) (Real.rpow_nonneg (lt_trans zero_lt_one (hctx.β_gt_one t ht)).le _)
      have hCP_nn := tp.CP.eval_nonneg ha_nn
      have h0 : |(y.state t).filtWv PF ρ χ F T hβt x| ≤
          tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
            deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 := by
        linarith only [hT3, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x),
          abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x),
          abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
      exact h0.trans (mul_le_mul_of_nonneg_left h1x (by positivity))
    have hdiv := div_le_div_of_nonneg_right hWv (hJ_pos t ht).le
    have hme := hM_env t ht
    rw [Real.norm_eq_abs] at hme
    exact hdiv.trans ((le_abs_self _).trans (hme.trans (le_max_right _ _)))
  have hbarWv_cont_t : ∀ x ∈ Icc (1 / 4 : ℝ) 2,
      ContinuousOn (fun t => if ht : βmin ≤ y.β t then
        (y.state t).filtWv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0) (Ioo s₀ S) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hx.1]
    have hx2 : x ≤ 2 := hx.2
    have hc_cutVv : ContinuousOn (fun t => (y.state t).cutVv ν ρ χ T x) (Icc s₀ S) := by
      have hc_lam : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ S) := by
        unfold ChartState.lam
        have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
        have hcB : ContinuousOn (fun t => chartB ρ (y.β t) (y.K t)) (Icc s₀ S) := fun t ht => by
          unfold chartB
          have hq : 0 < y.β t / ((ρ : ℝ) * y.K t) :=
            div_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht)) (mul_pos hρ0 (hctx.K_pos t ht))
          exact ((hctx.cont_β t ht).div (continuousWithinAt_const.mul (hctx.cont_K t ht))
            (mul_pos hρ0 (hctx.K_pos t ht)).ne').rpow continuousWithinAt_const (Or.inl hq.ne')
        have hcW : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ S) := fun t ht => by
          have hβ1' := hctx.β_gt_one t ht
          have hlog : ContinuousWithinAt (fun r => Real.log (y.β r)) (Icc s₀ S) t :=
            (Real.continuousAt_log (by linarith only [hβ1'])).comp_continuousWithinAt (hctx.cont_β t ht)
          unfold calW
          exact (continuousWithinAt_const.mul hlog).add
            (continuousWithinAt_const.mul (ContinuousAt.comp_continuousWithinAt (g := Real.log)
              (f := fun r => Real.log (y.β r)) (Real.continuousAt_log (Real.log_pos hβ1').ne') hlog))
        exact Real.continuous_exp.comp_continuousOn (((hcW.sub hcB).div_const 2).add hctx.cont_h)
      have hc_T : ContinuousOn (fun t => T (y.τ t) ((y.state t).lam ρ * x)) (Icc s₀ S) := by
        have hmap : ContinuousOn (fun t => (y.τ t, (y.state t).lam ρ * x)) (Icc s₀ S) :=
          hctx.cont_τ.prodMk (hc_lam.mul continuousOn_const)
        exact hctx.sol.cont_T.comp hmap fun t ht => ⟨hctx.τ_mem t ht, mem_univ _⟩
      have hc_q : ContinuousOn (fun t => (y.state t).q) (Icc s₀ S) := by
        unfold ChartState.q
        exact hctx.cont_β.div hctx.cont_K fun t ht => (hctx.K_pos t ht).ne'
      have hc_Th : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ S) := by
        unfold ChartState.Theta
        have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
        intro t ht
        have hq : 0 < y.β t / ((ρ : ℝ) * y.K t) :=
          div_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht)) (mul_pos hρ0 (hctx.K_pos t ht))
        exact ((hctx.cont_β t ht).div (continuousWithinAt_const.mul (hctx.cont_K t ht))
          (mul_pos hρ0 (hctx.K_pos t ht)).ne').rpow continuousWithinAt_const (Or.inl hq.ne')
      have hc_W : ContinuousOn (fun t => profW ν (y.β t) x) (Icc s₀ S) := fun t ht => by
        have hc1 := ((hp1 (y.β t) (hβp1_le.trans (hβ1 t ht)) ν hν 2 (by norm_num)).2.2.2.2 x ⟨hx0, hx2⟩).2.2.1.continuousAt
        have hcomp := hc1.comp_continuousWithinAt (hctx.cont_β t ht)
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_) ?_
        · exact Dyn.V.profW_eq_pc1 hx0
        · exact Dyn.V.profW_eq_pc1 hx0
      have hc_Wh : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ S) := fun t ht => by
        have hβ1' := hctx.β_gt_one t ht
        have hlog : ContinuousWithinAt (fun r => Real.log (y.β r)) (Icc s₀ S) t :=
          (Real.continuousAt_log (by linarith only [hβ1'])).comp_continuousWithinAt (hctx.cont_β t ht)
        unfold ChartState.Wh calW
        exact ((continuousWithinAt_const.mul hlog).add
          (continuousWithinAt_const.mul (ContinuousAt.comp_continuousWithinAt (g := Real.log)
            (f := fun r => Real.log (y.β r)) (Real.continuousAt_log (Real.log_pos hβ1').ne') hlog))).add
          (continuousWithinAt_const.mul (hctx.cont_h t ht))
      unfold ChartState.cutVv ChartState.rawZv
      exact (hχ.1.continuous.comp_continuousOn (hc_lam.mul continuousOn_const)).mul
        (((hc_q.mul (hc_T.sub hc_Th)).sub hc_W).add hc_Wh)
    have hc_FaV : ContinuousOn (fun t => refFaV ν (y.β t) x) (Icc s₀ S) := fun t ht => by
      have hc1 := ((hp1 (y.β t) (hβp1_le.trans (hβ1 t ht)) ν hν 2 (by norm_num)).2.2.2.2 x ⟨hx0, hx2⟩).2.2.2.continuousAt
      have hc_W' : ContinuousWithinAt (fun r => profW' ν (y.β r) x) (Icc s₀ S) t := by
        have hcomp := hc1.comp_continuousWithinAt (hctx.cont_β t ht)
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_) ?_
        · unfold profW' ProfileC1.refW'; simp [hx0]
        · unfold profW' ProfileC1.refW'; simp [hx0]
      unfold refFaV
      exact ((continuousWithinAt_const.mul hc_W').neg).sub continuousWithinAt_const
    have hc_b : ContinuousOn (fun t => (y.state t).b) (Icc s₀ S) := by
      unfold ChartState.b
      exact ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hctx.cont_h)).sub
        continuousOn_const).div_const 2
    have hc_modeQ : ∀ i ∈ centralModes,
        ContinuousOn (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0) (Ioo s₀ S) := by
      intro i hi t ht
      have hcc := Ioo_subset_Icc_self ht
      have hβm' : βm ≤ y.β t := hβm_le.trans (hβ1 t hcc)
      have h3 := (hm (y.β t) (hβ_min t hcc) hβm').2.2 hρ C.hR_pos hχ hctx
        (fun r hr => hβm_le.trans (hβ1 r hr)) ht rfl
      exact (h3.2.2.2.2.1 i hi).continuousAt.continuousWithinAt
    have hc_phiV : ∀ i ∈ centralModes,
        ContinuousOn (fun t => if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV i x else 0) (Ioo s₀ S) := by
      intro i _ t ht
      have hcc := Ioo_subset_Icc_self ht
      have hβm' : βm ≤ y.β t := hβm_le.trans (hβ1 t hcc)
      have h1 := ((hm (y.β t) (hβ_min t hcc) hβm').1 i).1 x
      exact h1.2.2.2.2.2.2.2.continuousAt.comp_continuousWithinAt ((hctx.cont_β.mono Ioo_subset_Icc_self) t ht)
    have hnum_cont : ContinuousOn (fun t =>
        (((y.state t).cutVv ν ρ χ T x + (y.state t).b * refFaV ν (y.β t) x) -
          (if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0) *
            (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV .weak x else 0) -
          (if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0) *
            (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV .amp x else 0)) -
          y.k t * refFaV ν (y.β t) x) (Ioo s₀ S) :=
      ((((hc_cutVv.mono Ioo_subset_Icc_self).add ((hc_b.mul hc_FaV).mono Ioo_subset_Icc_self)).sub
        ((hc_modeQ .weak (by simp [centralModes])).mul (hc_phiV .weak (by simp [centralModes])))).sub
        ((hc_modeQ .amp (by simp [centralModes])).mul (hc_phiV .amp (by simp [centralModes])))).sub
        ((hk_cont.mul hc_FaV).mono Ioo_subset_Icc_self)
    refine (hnum_cont.div (hcJ.mono Ioo_subset_Icc_self) fun t ht =>
      (hJ_pos t (Ioo_subset_Icc_self ht)).ne').congr fun t ht => ?_
    have hβt : βmin ≤ y.β t := hβ_min t (Ioo_subset_Icc_self ht)
    simp only [Pi.div_apply, hβt, ↓reduceDIte, ChartState.filtWv, ChartState.remRv, ChartState.augUv]; rfl
  have hpin_int_cont : ∀ (Pfn : ℝ → ℝ), ContinuousOn Pfn (Ioo s₀ S) →
      (∀ t ∈ Ioo s₀ S, ∀ x ≥ (0 : ℝ), |etaCoord (Pfn t) x| ≤ 1 → x ∈ Icc (1 / 4 : ℝ) 2) →
      ContinuousOn (fun t => ∫ x in Ioi (0 : ℝ), wPin (etaCoord (Pfn t) x) *
        (if ht : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0))
        (Ioo s₀ S) := by
    intro Pfn hPfn_cont hPfn_supp
    have hIcc_cont : ContinuousOn (fun t => ∫ x in Icc (1 / 4 : ℝ) 2, wPin (etaCoord (Pfn t) x) *
        (if ht : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0))
        (Ioo s₀ S) := by
      refine continuousOn_of_dominated (bound := fun _ => Mω * M_bar) ?_ ?_
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
      · intro t ht
        have hcc := Ioo_subset_Icc_self ht
        have hβt := hβ_min t hcc
        have hcont_x : ContinuousOn (fun x =>
            (if h : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T h x / y.factorJ ν ρ s₀ t else 0))
            (Icc (1 / 4 : ℝ) 2) := by
          have h1 := ((hfw hχ hctx t hcc hβt (hβfw_le.trans (hβ1 t hcc))).mono
            (fun x (hx : x ∈ Icc (1 / 4 : ℝ) 2) => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)).div_const
            (y.factorJ ν ρ s₀ t)
          refine h1.congr fun x _ => ?_
          simp only [hβt, ↓reduceDIte]
        exact ((PF.hwPin.1.continuous.comp (continuous_const.add
          (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn.mul
          hcont_x).aestronglyMeasurable measurableSet_Icc
      · intro t ht
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMω_le _) (hbarWv_bd t (Ioo_subset_Icc_self ht) x hx) (abs_nonneg _) hMω_nn
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        have h1 : ContinuousOn (fun t => wPin (etaCoord (Pfn t) x)) (Ioo s₀ S) := by
          unfold etaCoord
          exact PF.hwPin.1.continuous.comp_continuousOn
            (continuousOn_const.add (hPfn_cont.mul continuousOn_const))
        exact h1.mul (hbarWv_cont_t x hx)
    refine hIcc_cont.congr fun t ht => ?_
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (fun x hx => by show (0 : ℝ) < x; linarith only [hx.1]) (Eventually.of_forall fun x hx => ?_)
    have hnot : ¬ |etaCoord (Pfn t) x| ≤ 1 := fun hη => hx.2 (hPfn_supp t ht x (mem_Ioi.mp hx.1).le hη)
    rw [PF.hwPin.2.1 _ (le_of_not_ge hnot), zero_mul]
  have hint_t := hpin_int_cont (fun t => refP ν (y.β t)) (hcP.mono Ioo_subset_Icc_self) fun t ht =>
    (hpin (y.β t) (hβpin_le.trans (hβ1 t (Ioo_subset_Icc_self ht)))).2.2.1
  have hint_s := hpin_int_cont (fun _ => refP ν (y.β s)) continuousOn_const fun _ _ =>
    (hpin (y.β s) (hβpin_le.trans (hβ1 s hs))).2.2.1
  set d₀ : ℝ := ∫ η, wPin η * deriv innerTheta η
  have hterm1 : ContinuousOn (fun t => refP ν (y.β t) * ((d₀⁻¹ *
      ∫ x in Ioi (0 : ℝ), wPin (etaCoord (refP ν (y.β t)) x) *
        (if ht : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0)) /
      R10.pinNormDenom wPin (refP ν (y.β t)) (profW' ν (y.β t)))) (Ioo s₀ S) :=
    (hcP.mono Ioo_subset_Icc_self).mul
      ((continuousOn_const.mul hint_t).div (hcj.mono Ioo_subset_Icc_self) fun t ht => by
        have := (hpin (y.β t) (hβpin_le.trans (hβ1 t (Ioo_subset_Icc_self ht)))).1; linarith only [this])
  have hterm2 : ContinuousOn (fun t => refP ν (y.β s) * ((d₀⁻¹ *
      ∫ x in Ioi (0 : ℝ), wPin (etaCoord (refP ν (y.β s)) x) *
        (if ht : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0)) /
      R10.pinNormDenom wPin (refP ν (y.β s)) (profW' ν (y.β s)))) (Ioo s₀ S) :=
    continuousOn_const.mul ((continuousOn_const.mul hint_s).div_const _)
  have hterm3 : ContinuousOn (fun t => (y.state t).eps ν ρ * (y.k t / y.factorJ ν ρ s₀ t)) (Ioo s₀ S) :=
    (hceps.mono Ioo_subset_Icc_self).mul
      ((hk_cont.mono Ioo_subset_Icc_self).div (hcJ.mono Ioo_subset_Icc_self) fun t ht =>
        (hJ_pos t (Ioo_subset_Icc_self ht)).ne')
  refine ((hterm1.sub hterm2).sub hterm3).congr fun t ht => ?_
  have hβt := hβ_min t (Ioo_subset_Icc_self ht)
  simp only [Pi.sub_apply, hβt, ↓reduceDIte, pairDefectE, pinFnAt, pinRaw, etaCoord, ChartState.P, d₀]; rfl

/-! ### 2. #31 Lemma `fimiv7:pair` (`fimiv7_pair_of`) -/

set_option maxHeartbeats 2500000 in
/-- **#31 Lemma `fimiv7:pair` (paper line 26249).**
Proves `fimiv7_pair_statement'' PF ρ C χ` from `filteredprepv6_columns_statement' PF C` (Track EVI)
and `Need.mode_classical_C1 PF` (`DynVIIA2`), with **ZERO new `Need.*`** predicates. -/
theorem fimiv7_pair_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hcol : filteredprepv6_columns_statement' PF C)
    (hC1 : Need.mode_classical_C1 PF) :
    fimiv7_pair_statement'' PF ρ C χ := by
  have hν1 : 1 / 2 ≤ ν := PF.hν1
  have hν2 : ν < 1 := PF.hν2
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  intro hχ θ M₀ Ng tp J' hθ hJ'
  obtain ⟨Ncol, βcol, hβcol_min, hcol_bd⟩ := hcol
  obtain ⟨βFa_rep, _, hFa_rep_all⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨βFa_m, _, hFa_meas⟩ := refFa_measurable_eventually hν1 hν2
  obtain ⟨βF, hβF1, hF⟩ := refA_facts_eventually
  obtain ⟨βμ, hβμ1, hμ_as⟩ := refMu_asymp_canon hν1 hν2
  obtain ⟨Npin, βpinD, hβpinD1, hpinD⟩ := (fimiv7_pinderivative_proved ν wPin hν1 hν2 PF.hwPin).2
  obtain ⟨Cpin, βpin, hCpin_pos, hβpin4, hpin⟩ := pinFnAt_differentiableAt_and_bound hν1 hν2 PF.hwPin
  obtain ⟨βfw, hβfw_min, hfw⟩ := filtWv_continuousOn_x PF
  obtain ⟨βcontE, hβcontE_min, hcontE⟩ := pairDefectE_continuousOn_Ioo PF hC1
  obtain ⟨Cnear, Cv, βsp, hCnear1, hCv_pos, hβsp1, hsp⟩ :=
    chart_speed_two_sided_of_gauge (ρ := ρ) hν1 hν2 C.hKminus_pos C.hKmp M₀ Ng
  -- Auxiliary `PosPoly`s and constants
  set c_near_A : ℝ := (2 : ℝ) ^ Npin.deg * (2 : ℝ) ^ tp.CZ.deg * Cnear ^ 2
  have hc_near_A_pos : 0 < c_near_A := by dsimp only [c_near_A]; positivity
  let N_nearA : PosPoly := (PosPoly.const c_near_A hc_near_A_pos).mul Npin
  set c_near_B : ℝ := (Cnear + 192) * (2 : ℝ) ^ tp.K.deg * Cnear
  have hc_near_B_pos : 0 < c_near_B := by dsimp only [c_near_B]; positivity
  -- Thresholds for strip size `4 * (1 + |innerC0| + C.M * log P) < P` and `C.M * log P ≥ 9 * |innerC0| + 8`
  have hlogP_lim : Tendsto (fun β => (1 + |innerC0| + C.M * (3 * refA ν β)) / refP ν β) atTop (𝓝 0) := by
    have h1 := posPoly_refA_mul_exp_neg_tendsto_zero
      (PosPoly.linear (1 + |innerC0| + 1) (3 * C.M) (by positivity) (by linarith only [C.hM_pos]))
      hν (show (0 : ℝ) < 1 / 2 by norm_num)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
      have ha_pos : 0 < refA ν β := by linarith only [hFb.1]
      have hP_pos : 0 < refP ν β := by linarith only [hFb.2.2.2.1]
      have := C.hM_pos; positivity
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
      have ha_pos : 0 < refA ν β := by linarith only [hFb.1]
      have hP_ge : Real.exp (refA ν β / 2) ≤ refP ν β := hFb.2.2.2.2.2.2.1
      rw [div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hP_ge)]
      let L_st : PosPoly := PosPoly.linear (1 + |innerC0| + 1) (3 * C.M) (by positivity) (by linarith only [C.hM_pos])
      have hlin : 1 + |innerC0| + C.M * (3 * refA ν β) ≤ L_st.eval (refA ν β) := by
        dsimp only [L_st]; simp [PosPoly.linear, PosPoly.eval, Finset.sum_range_succ]; linarith only []
      have hexp : Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc 1 + |innerC0| + C.M * (3 * refA ν β)
          ≤ L_st.eval (refA ν β) * 1 := by rw [mul_one]; exact hlin
        _ = L_st.eval (refA ν β) * (Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2)) := by rw [hexp]
        _ = (L_st.eval (refA ν β) * Real.exp (-(1 / 2 * refA ν β))) * Real.exp (refA ν β / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hP_ge (mul_nonneg (L_st.eval_nonneg ha_pos.le) (Real.exp_pos _).le)
  obtain ⟨βstrip, hβstrip⟩ := eventually_atTop.mp (hlogP_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  set βlogM : ℝ := Real.exp ((9 * |innerC0| + 8) / C.M) + 2
  -- Far decay threshold (only needed when `2 ≤ ρ`; for `ρ < 2`, `ChartCtx` is vacuous!)
  set βfar : ℝ :=
    if hρ : 2 ≤ ρ then
      let α : ℝ := pExp ρ - 1
      let Pfar : PosPoly :=
        (PosPoly.const (36 * Cpin + 20) (by positivity)).mul
          ((PosPoly.linear 1 1 one_pos zero_le_one).pow 2 |>.mul
            ((tp.CP.add tp.K).mul (Ng.add (PosPoly.const 1 one_pos))))
      let K_exp : ℕ := Nat.ceil (J' + 10) + Pfar.deg + 4
      let P_cv : PosPoly := (PosPoly.const (2 * Cv + 1) (by positivity)).mul
        ((PosPoly.linear 1 1 one_pos zero_le_one).pow (Ng.deg + 2))
      max (Classical.choose (eventually_atTop.mp
            ((posPoly_refA_mul_exp_neg_tendsto_zero P_cv hν (half_pos (Dyn.V.one_lt_pExp_of_ge_two hρ |> sub_pos.mpr))).eventually
              (gt_mem_nhds one_pos))))
        (max (Real.exp (2 * ((K_exp.factorial : ℝ) + 1) * (Pfar.eval 1 + 1)) + 2)
          (Classical.choose (eventually_atTop.mp
            ((posPoly_refA_mul_exp_neg_tendsto_zero (Ng.mul M₀) hν
              (show (0 : ℝ) < (pExp ρ - 1) / 3 by
                have := Dyn.V.one_lt_pExp_of_ge_two hρ; linarith only [this])).eventually
              (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))))
    else 2
  -- Final `N` and `βstar`
  let N_final : PosPoly :=
    (PosPoly.const (10 * (c_near_B + 2)) (by positivity)).mul
      ((Ncol.add (PosPoly.const 4 (by norm_num))).mul (N_nearA.add (PosPoly.const 2 two_pos)))
  set βstar : ℝ := max (max (max (max βmin βcol) (max βFa_rep βFa_m))
    (max (max βF βμ) (max βpinD βpin)))
    (max (max (max βfw βcontE) (max βsp βstrip)) (max βlogM βfar))
  have hβmin_le : βmin ≤ βstar :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hβcol_le : βcol ≤ βstar :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hβFa_rep_le : βFa_rep ≤ βstar :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hβFa_m_le : βFa_m ≤ βstar :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hβF_le : βF ≤ βstar :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hβμ_le : βμ ≤ βstar :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hβpinD_le : βpinD ≤ βstar :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hβpin_le : βpin ≤ βstar :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hβfw_le : βfw ≤ βstar :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hβcontE_le : βcontE ≤ βstar :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hβsp_le : βsp ≤ βstar :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hβstrip_le : βstrip ≤ βstar :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hβlogM_le : βlogM ≤ βstar :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hβfar_le : βfar ≤ βstar :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨N_final, 1 / 2, βstar, by norm_num, hβmin_le, ?_, ?_⟩
  · -- **Part 1: Weighted total variation moments of `d𝖪_pair`**
    intro q
    let Nq : PosPoly :=
      (PosPoly.const (2 * (q.factorial : ℝ) * 2 ^ (q + 1) + 2) (by positivity)).mul
        (Ncol.add (PosPoly.const 2 two_pos))
    refine ⟨Nq, fun β hβ hβs => ?_⟩
    dsimp only
    set a := refA ν β
    set P := refP ν β
    set S := PF.five β hβ
    set D := PF.coupled β hβ
    set Fa := refColAt ν β a
    have hFb := hF β (hβF_le.trans hβs) ν hν
    have ha5 : 50000 ≤ a := hFb.1
    have ha_pos : 0 < a := by linarith only [ha5]
    have hP8 : (10 : ℝ) ^ 8 ≤ P := hFb.2.2.2.1
    have hP_pos : 0 < P := by linarith only [hP8]
    have ha_le_P : a ≤ P := lt_of_lt_of_le (lt_exp_half_of_ge (by linarith only [ha5])) hFb.2.2.2.2.2.2.1 |>.le
    obtain ⟨_, hFa_pt, hFa_xt, hFa_y0fn⟩ := hcol_bd β hβ (hβcol_le.trans hβs)
    have hFa_rep := (hFa_rep_all S (hβFa_rep_le.trans hβs)).1
    have hFa_y0 : R10.y0Norm D.ha D.prof P C.M Fa ≤ Ncol.eval a * P :=
      refColAt_y0Norm_le_of S C hFa_y0fn hFa_rep
    have hFa_neg_y0 : R10.y0Norm D.ha D.prof P C.M (-Fa) ≤ Ncol.eval a * P := by
      have hsm := R10.y0Norm_smul_le (ha := D.ha) (Pr := D.prof) (P := P) (M := C.M) hP_pos (-1 : ℂ)
        (R10.pairFormDomain.of_ouDomain S.hFa_dom)
      rw [neg_one_smul, norm_neg, norm_one, one_mul] at hsm
      exact hsm.trans hFa_y0
    have hFa_X2 : ‖Fa‖ ≤ Ncol.eval a * P := by
      have hmu_Fa := hFa_meas β (hβFa_m_le.trans hβs)
      have hmem1 : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure a) :=
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval a * P) ha_pos 1 hmu_Fa.1 fun x hx => by
          have := hFa_pt x hx; rw [pow_one]; linarith only [this, abs_nonneg (refFaV ν β x)]
      have hmem2 : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a) :=
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval a * P) ha_pos 1 hmu_Fa.2 fun x hx => by
          have := hFa_pt x hx; rw [pow_one]; linarith only [this, abs_nonneg (refFaU ν β x)]
      have hmem1_h : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure (a / 2)) :=
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval a * P) (half_pos ha_pos) 1 hmu_Fa.1 fun x hx => by
          have := hFa_pt x hx; rw [pow_one]; linarith only [this, abs_nonneg (refFaV ν β x)]
      have hmem2_h : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure (a / 2)) :=
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval a * P) (half_pos ha_pos) 1 hmu_Fa.2 fun x hx => by
          have := hFa_pt x hx; rw [pow_one]; linarith only [this, abs_nonneg (refFaU ν β x)]
      have hle_x2 : ‖Fa‖ ≤ x2Norm a (refFaU ν β) (refFaV ν β) := by
        rw [Prod.norm_def, max_le_iff]
        have hsq : ∀ (f : ℝ → ℝ) (hm : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a)),
            ‖R10.toLpOU a (fun x => (f x : ℂ))‖ ^ 2 = ∫ x in Ioi (0 : ℝ), f x ^ 2 * gw a x := fun f hm => by
          rw [norm_sq_eq_integral, integral_ouMeasure a]
          have hae : (R10.toLpOU a (fun x => (f x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (f x : ℂ)) := by
            rw [R10.toLpOU_eq_of_memLp hm]; exact hm.coeFn_toLp
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac a hae)] with x hx hxi
          have hgw : ouW a x = gw a x := by unfold ouW gw; ring_nf
          rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
        have h1_int := integrableOn_sq_mul_gw_of_memLp hmem1
        have h2_int := integrableOn_sq_mul_gw_of_memLp hmem2
        unfold x2Norm
        refine ⟨?_, ?_⟩
        · change ‖R10.toLpOU a (fun x => (refFaU ν β x : ℂ))‖ ≤ _
          rw [← Real.sqrt_sq (norm_nonneg _), hsq _ hmem1]
          exact Real.sqrt_le_sqrt (setIntegral_mono_on h1_int (by
            have hadd : (fun x => (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw a x) =
                fun x => refFaU ν β x ^ 2 * gw a x + refFaV ν β x ^ 2 * gw a x := by funext x; ring
            rw [hadd]; exact h1_int.add h2_int) measurableSet_Ioi fun x _ => by
              have := gw_pos a x; nlinarith only [sq_nonneg (refFaV ν β x), this])
        · change ‖R10.toLpOU a (fun x => (refFaV ν β x : ℂ))‖ ≤ _
          rw [← Real.sqrt_sq (norm_nonneg _), hsq _ hmem2]
          exact Real.sqrt_le_sqrt (setIntegral_mono_on h2_int (by
            have hadd : (fun x => (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw a x) =
                fun x => refFaU ν β x ^ 2 * gw a x + refFaV ν β x ^ 2 * gw a x := by funext x; ring
            rw [hadd]; exact h1_int.add h2_int) measurableSet_Ioi fun x _ => by
              have := gw_pos a x; nlinarith only [sq_nonneg (refFaU ν β x), this])
      exact hle_x2.trans ((x2Norm_le_xTildeNorm_pair ha_pos (integrableOn_sq_mul_gwHalf_of_memLp hmem1_h)
        (integrableOn_sq_mul_gwHalf_of_memLp hmem2_h)).trans hFa_xt)
    have hC_val : S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖ ≤ (2 * Ncol.eval a + 2) * P := by
      unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
      simp only [norm_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP_pos]
      have h1P : (1 : ℝ) ≤ P := by linarith only [hP8]
      linarith only [hFa_neg_y0, hFa_X2, h1P]
    set α : ℝ := P - (1 / 2 : ℝ) * a
    have hα_ge : P / 2 ≤ α := by dsimp only [α]; linarith only [ha_le_P]
    have hα_pos : 0 < α := by linarith only [hα_ge, hP_pos]
    have hint_eq : (∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (1 / 2 * a * t) * Real.exp (-(P * t)) *
        (S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖)) =
        (S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖) *
          ((q.factorial : ℝ) / α ^ (q + 1)) := by
      have hfun : (fun t : ℝ => t ^ q * Real.exp (1 / 2 * a * t) * Real.exp (-(P * t)) *
          (S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖)) =
          fun t => (S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖) *
            (t ^ q * Real.exp (-(α * t))) := by
        funext t; dsimp only [α]
        rw [mul_comm _ (S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖), mul_assoc (t ^ q), ← Real.exp_add]
        congr 3; ring
      rw [hfun, integral_const_mul, (gamma_exp_moment q hα_pos).2]
    change (∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (1 / 2 * a * t) * Real.exp (-(P * t)) *
        (S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖)) + (if q = 0 then 1 else 0) ≤
        Nq.eval a / a ^ q
    rw [hint_eq]
    have hα_pow : (P / 2) ^ (q + 1) ≤ α ^ (q + 1) := pow_le_pow_left₀ (by positivity) hα_ge (q + 1)
    have hdiv_le : (q.factorial : ℝ) / α ^ (q + 1) ≤ (q.factorial : ℝ) * 2 ^ (q + 1) / P ^ (q + 1) := by
      calc (q.factorial : ℝ) / α ^ (q + 1)
          ≤ (q.factorial : ℝ) / (P / 2) ^ (q + 1) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hα_pow
        _ = (q.factorial : ℝ) * 2 ^ (q + 1) / P ^ (q + 1) := by
            rw [div_pow, div_div_eq_mul_div]
    have hC_nn : 0 ≤ S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖ := by
      unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
      linarith only [R10.y0Norm_nonneg D.ha D.prof P C.M (-Fa), norm_nonneg (1 : ℂ),
        norm_nonneg (-(P : ℂ)), norm_nonneg Fa]
    have hmain : (S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖) *
        ((q.factorial : ℝ) / α ^ (q + 1)) ≤
        (2 * Ncol.eval a + 2) * ((q.factorial : ℝ) * 2 ^ (q + 1)) / a ^ q := by
      calc (S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖) * ((q.factorial : ℝ) / α ^ (q + 1))
          ≤ ((2 * Ncol.eval a + 2) * P) * ((q.factorial : ℝ) * 2 ^ (q + 1) / P ^ (q + 1)) :=
            mul_le_mul hC_val hdiv_le (by positivity) (by have := Ncol.eval_nonneg ha_pos.le; positivity)
        _ = (2 * Ncol.eval a + 2) * ((q.factorial : ℝ) * 2 ^ (q + 1)) / P ^ q := by
            field_simp [hP_pos.ne']; rw [pow_succ]; ring
        _ ≤ (2 * Ncol.eval a + 2) * ((q.factorial : ℝ) * 2 ^ (q + 1)) / a ^ q :=
            div_le_div_of_nonneg_left (by have := Ncol.eval_nonneg ha_pos.le; positivity)
              (pow_pos ha_pos q) (pow_le_pow_left₀ ha_pos.le ha_le_P q)
    have hdelta : (if q = 0 then (1 : ℝ) else 0) ≤ 1 / a ^ q := by
      split_ifs with hq
      · subst hq; simp
      · positivity
    have hNq_eval : Nq.eval a = (2 * (q.factorial : ℝ) * 2 ^ (q + 1) + 2) * (Ncol.eval a + 2) := by
      dsimp only [Nq]; simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_add]
    have hnum_le : (2 * Ncol.eval a + 2) * ((q.factorial : ℝ) * 2 ^ (q + 1)) + 1 ≤ Nq.eval a := by
      rw [hNq_eval]
      have h1 : 0 ≤ Ncol.eval a := Ncol.eval_nonneg ha_pos.le
      have h2 : 0 ≤ (q.factorial : ℝ) * 2 ^ (q + 1) := by positivity
      nlinarith only [h1, h2]
    calc (S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖) * ((q.factorial : ℝ) / α ^ (q + 1)) +
            (if q = 0 then (1 : ℝ) else 0)
        ≤ (2 * Ncol.eval a + 2) * ((q.factorial : ℝ) * 2 ^ (q + 1)) / a ^ q + 1 / a ^ q :=
          add_le_add hmain hdelta
      _ = ((2 * Ncol.eval a + 2) * ((q.factorial : ℝ) * 2 ^ (q + 1)) + 1) / a ^ q := (add_div _ _ _).symm
      _ ≤ Nq.eval a / a ^ q := div_le_div_of_nonneg_right hnum_le (pow_nonneg ha_pos.le q)
  · -- **Parts 2–4: Dynamic pair defect and causal response**
    intro F₀ T₀ F T τmax y s₀ S hctx hk_cont hβ₀ hβ_min hH1 hT s hs hβs
    have hρ : 2 ≤ ρ := chartCtx_two_le_rho hctx
    have hpath := hctx.toChartPathCtx
    have hsp_all := hsp y s₀ S hpath (hβsp_le.trans hβ₀) hH1
    have hβ_mono : MonotoneOn y.β (Icc s₀ S) := chartPathCtx_monotoneOn_beta hpath hH1
    have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
      le_trans hβ₀ (hβ_mono ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ ht ht.1)
    have ha_mono_ref : MonotoneOn (refA ν) (Ici βF) := monotoneOn_refA_of_deriv fun β hβ => by
      obtain ⟨a', ha', ha1, _⟩ := (hF β hβ ν hν).2.2.2.2.2.2.2.2.2.1
      have hβ0 : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hβF1 hβ)
      exact ⟨a', ha', (pos_of_mul_pos_right (by linarith only [ha1] : 0 < β * a') hβ0.le).le⟩
    have ha_mono_y : MonotoneOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t₁ ht₁ t₂ ht₂ hle =>
      ha_mono_ref (hβF_le.trans (hβ_ge t₁ ht₁)) (hβF_le.trans (hβ_ge t₂ ht₂)) (hβ_mono ht₁ ht₂ hle)
    -- `ε ≥ 0` and `J ≥ 1` on `Icc s₀ S`
    have hε_nn : ∀ t ∈ Icc s₀ S, 0 ≤ (y.state t).eps ν ρ := fun t ht => by
      unfold ChartState.eps ChartState.A
      have he := (hH1 t ht).2.2.1
      have hμ : 0 < (y.state t).mu ν := (hF (y.β t) (hβF_le.trans (hβ_ge t ht)) ν hν).2.2.2.2.2.2.2.1
      have : 0 ≤ Real.exp (2 * (y.state t).h) * (y.state t).mu ν := mul_nonneg (Real.exp_pos _).le hμ.le
      linarith only [he, this]
    have hJ_ge1 : ∀ t ∈ Icc s₀ S, 1 ≤ y.factorJ ν ρ s₀ t := fun t ht => by
      unfold ChartTraj.factorJ
      exact Real.one_le_exp (intervalIntegral.integral_nonneg ht.1 fun r hr =>
        hε_nn r ⟨hr.1, hr.2.trans ht.2⟩)
    -- Basic parameters at `s`
    set ys := y.state s
    set as := refA ν (y.β s)
    set Ps := refP ν (y.β s)
    set es := ys.speedE ν ρ
    set εs := ys.eps ν ρ
    set Δs := deltaScale M₀ ρ as (y.β s)
    let Est : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then pairDefectE PF ρ χ F T y s₀ s t ht else 0
    set kpair : ℝ := ∫ r in Icc s₀ s, Real.exp (-(Ps * (s - r))) * Est r
    let WpairU : ℝ → ℝ := fun x => -(refFaU ν (y.β s) x * kpair)
    let WpairV : ℝ → ℝ := fun x => -(refFaV ν (y.β s) x * kpair)
    set kpair' : ℝ := Est s - Ps * kpair
    have hFs := hF (y.β s) (hβF_le.trans (hβ_ge s hs)) ν hν
    have has5 : 50000 ≤ as := hFs.1
    have has_pos : 0 < as := by linarith only [has5]
    have has1 : 1 ≤ as := by linarith only [has5]
    have hPs8 : (10 : ℝ) ^ 8 ≤ Ps := hFs.2.2.2.1
    have hPs_pos : 0 < Ps := by linarith only [hPs8]
    have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
    have hβs_pos : 0 < y.β s := lt_trans zero_lt_one (hctx.β_gt_one s hs)
    have hΔs_pos : 0 < Δs := mul_pos (M₀.eval_pos has_pos.le) (Real.rpow_pos_of_pos hβs_pos _)
    have hes_nn : 0 ≤ es := (hH1 s hs).2.2.1
    have hεs_nn : 0 ≤ εs := hε_nn s hs
    -- **Direct term at `t = s`**
    have hEst_s : Est s = -(εs * (y.k s / y.factorJ ν ρ s₀ s)) := by
      dsimp only [Est]; simp only [hβs, ↓reduceDIte]; unfold pairDefectE; dsimp only; ring
    -- **Helper: `log(P(β₁)) - log(P(β₂))` bounded by `(5/3) |a(β₁) - a(β₂)|` for `β₁, β₂ ≥ βF`**
    have hlogP_lip : ∀ β₁ β₂ : ℝ, βF ≤ β₁ → βF ≤ β₂ →
        |Real.log (refP ν β₁) - Real.log (refP ν β₂)| ≤ 2 * |refA ν β₁ - refA ν β₂| := by
      intro β₁ β₂ h1 h2
      have hβ1_pos : 0 < β₁ := lt_trans zero_lt_one (lt_of_lt_of_le hβF1 h1)
      have hβ2_pos : 0 < β₂ := lt_trans zero_lt_one (lt_of_lt_of_le hβF1 h2)
      -- First prove `|log (refP ν (exp u₁)) - log (refP ν (exp u₂))| ≤ 3 * |u₁ - u₂|`
      -- and `(9/5) * |u₁ - u₂| ≤ |refA ν (exp u₁) - refA ν (exp u₂)|`
      set u₁ := Real.log β₁; set u₂ := Real.log β₂
      set uL := min u₁ u₂; set uR := max u₁ u₂
      have hu_ge : ∀ u ∈ Icc uL uR, βF ≤ Real.exp u := fun u hu => by
        have hmin : min β₁ β₂ ≤ Real.exp u := by
          have : Real.exp uL ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
          rwa [show Real.exp uL = min β₁ β₂ by
            dsimp only [uL, u₁, u₂]; rw [Monotone.map_min Real.exp_monotone, Real.exp_log hβ1_pos, Real.exp_log hβ2_pos]] at this
        exact le_trans (le_min h1 h2) hmin
      have hP_mvt : |Real.log (refP ν (Real.exp u₁)) - Real.log (refP ν (Real.exp u₂))| ≤ 3 * |u₁ - u₂| := by
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun u => Real.log (refP ν (Real.exp u)))
          (f' := fun u => Real.exp u * deriv (refP ν) (Real.exp u) / refP ν (Real.exp u))
          (s := Icc uL uR) (C := 3)
          (fun u hu => by
            have hFu := hF (Real.exp u) (hu_ge u hu) ν hν
            obtain ⟨P', hPd, _⟩ := hFu.2.2.2.2.2.2.2.2.2.2
            have hPpos : 0 < refP ν (Real.exp u) := by linarith only [hFu.2.2.2.1]
            have hc := (hPd.comp u (Real.hasDerivAt_exp u)).log hPpos.ne'
            rw [hPd.deriv]
            exact (hc.congr_deriv (by dsimp only [Function.comp_apply]; ring)).hasDerivWithinAt)
          (fun u hu => by
            have hFu := hF (Real.exp u) (hu_ge u hu) ν hν
            obtain ⟨P', hPd, hPbd⟩ := hFu.2.2.2.2.2.2.2.2.2.2
            have hPpos : 0 < refP ν (Real.exp u) := by linarith only [hFu.2.2.2.1]
            rw [hPd.deriv, Real.norm_eq_abs, abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos]
            exact hPbd)
          (convex_Icc uL uR) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
        simpa only [Real.norm_eq_abs] using h
      have ha_lo : (9 / 5 : ℝ) * |u₁ - u₂| ≤ |refA ν (Real.exp u₁) - refA ν (Real.exp u₂)| := by
        -- Apply MVT to `u ↦ refA ν (exp u) - (9/5) u`, which has derivative `≥ 0`
        have hmono : MonotoneOn (fun u => refA ν (Real.exp u) - (9 / 5 : ℝ) * u) (Icc uL uR) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc uL uR) ?_ ?_ ?_
          · intro u hu
            obtain ⟨a', ha', _, _⟩ := (hF (Real.exp u) (hu_ge u hu) ν hν).2.2.2.2.2.2.2.2.2.1
            exact ((ha'.comp u (Real.hasDerivAt_exp u)).sub ((hasDerivAt_id u).const_mul _)).continuousAt.continuousWithinAt
          · intro u hu
            obtain ⟨a', ha', _, _⟩ := (hF (Real.exp u) (hu_ge u (interior_subset hu)) ν hν).2.2.2.2.2.2.2.2.2.1
            exact ((ha'.comp u (Real.hasDerivAt_exp u)).sub ((hasDerivAt_id u).const_mul _)).differentiableAt.differentiableWithinAt
          · intro u hu
            obtain ⟨a', ha', ha_lo', _⟩ := (hF (Real.exp u) (hu_ge u (interior_subset hu)) ν hν).2.2.2.2.2.2.2.2.2.1
            have hd : HasDerivAt (fun v => refA ν (Real.exp v) - (9 / 5 : ℝ) * v) (a' * Real.exp u - 9 / 5) u := by
              have h1 : HasDerivAt (fun v => refA ν (Real.exp v)) (a' * Real.exp u) u := ha'.comp u (Real.hasDerivAt_exp u)
              have h2 : HasDerivAt (fun v : ℝ => (9 / 5 : ℝ) * v) (9 / 5) u := by
                simpa using (hasDerivAt_id u).const_mul (9 / 5 : ℝ)
              exact h1.sub h2
            rw [hd.deriv, mul_comm a']; linarith only [ha_lo']
        rcases le_total u₁ u₂ with hle | hle
        · have hdiff := hmono ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hle
          rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_sub_comm,
            abs_of_nonneg (by linarith only [hdiff, hle] : 0 ≤ refA ν (Real.exp u₂) - refA ν (Real.exp u₁))]
          linarith only [hdiff]
        · have hdiff := hmono ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩ hle
          rw [abs_of_nonneg (sub_nonneg.mpr hle),
            abs_of_nonneg (by linarith only [hdiff, hle] : 0 ≤ refA ν (Real.exp u₁) - refA ν (Real.exp u₂))]
          linarith only [hdiff]
      rw [Real.exp_log hβ1_pos, Real.exp_log hβ2_pos] at hP_mvt ha_lo
      linarith only [hP_mvt, ha_lo, abs_nonneg (refA ν β₁ - refA ν β₂)]
    -- **Helper: `stripSet` containment and `barWv` uniform bound on `stripSet Pt C.M`**
    have hbarWv_strip : ∀ t ∈ Icc s₀ S, ∀ hβt : βmin ≤ y.β t,
        ∀ x ∈ stripSet (refP ν (y.β t)) C.M,
          |(y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t| ≤
            tp.CZ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
      intro t ht hβt x hx
      have hFt := hF (y.β t) (hβF_le.trans (hβ_ge t ht)) ν hν
      have hat_pos : 0 < refA ν (y.β t) := by linarith only [hFt.1]
      have hPt8 : (10 : ℝ) ^ 8 ≤ refP ν (y.β t) := hFt.2.2.2.1
      have hPt_pos : 0 < refP ν (y.β t) := by linarith only [hPt8]
      have hlogP_le : Real.log (refP ν (y.β t)) ≤ 3 * refA ν (y.β t) := by
        have h1 : refP ν (y.β t) ≤ 2 * y.β t * refA ν (y.β t) := hFt.2.2.2.2.2.1
        have h2 : 2 * y.β t * refA ν (y.β t) ≤ Real.exp (3 * refA ν (y.β t)) := by
          have hβ_exp : y.β t ≤ Real.exp (refA ν (y.β t)) := by
            have := Real.exp_le_exp.mpr hFt.2.2.1; rwa [Real.exp_log (lt_trans zero_lt_one (hctx.β_gt_one t ht))] at this
          have h2a_exp : 2 * refA ν (y.β t) ≤ Real.exp (2 * refA ν (y.β t)) := by
            linarith only [Real.add_one_le_exp (2 * refA ν (y.β t))]
          calc 2 * y.β t * refA ν (y.β t) = (2 * refA ν (y.β t)) * y.β t := by ring
            _ ≤ Real.exp (2 * refA ν (y.β t)) * Real.exp (refA ν (y.β t)) :=
                mul_le_mul h2a_exp hβ_exp (lt_trans zero_lt_one (hctx.β_gt_one t ht)).le (Real.exp_pos _).le
            _ = Real.exp (3 * refA ν (y.β t)) := by rw [← Real.exp_add]; congr 1; ring
        have h3 := Real.log_le_log hPt_pos (h1.trans h2)
        rwa [Real.log_exp] at h3
      have hstrip_big : 4 * (1 + |innerC0| + C.M * Real.log (refP ν (y.β t))) < refP ν (y.β t) := by
        have h1 := hβstrip (y.β t) (hβstrip_le.trans (hβ_ge t ht))
        rw [div_lt_iff₀ hPt_pos] at h1
        have h2 : C.M * Real.log (refP ν (y.β t)) ≤ C.M * (3 * refA ν (y.β t)) :=
          mul_le_mul_of_nonneg_left hlogP_le C.hM_pos.le
        linarith only [h1, h2, hPt_pos]
      have hsub2 := (stripSet_nonempty_and_sub_Icc_two C.hM_pos hstrip_big (by linarith only [hPt8])).2
      have hbdd : BddAbove ((fun z => max |(y.state t).filtWu PF ρ χ F T hβt z|
          |(y.state t).filtWv PF ρ χ F T hβt z|) '' stripSet (refP ν (y.β t)) C.M) := by
        refine ⟨tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
          deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * 9, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hz2 := hsub2 hz
        have hT3 : |(y.state t).filtWu PF ρ χ F T hβt z| + |(y.state t).filtWv PF ρ χ F T hβt z| +
            |(y.state t).remRu PF ρ χ F T hβt z| + |(y.state t).remRv PF ρ χ F T hβt z| ≤
            tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
              deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + z) ^ 2 :=
          (hT t ht hβt).2.2.2.1 z hz2.1
        have h1z : (1 + z) ^ 2 ≤ 9 := by nlinarith only [hz2.1, hz2.2]
        have hnn : 0 ≤ tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
            deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
          unfold deltaScale
          have := tp.CP.eval_nonneg hat_pos.le; have := M₀.eval_nonneg hat_pos.le
          have := Real.rpow_nonneg (lt_trans zero_lt_one (hctx.β_gt_one t ht)).le (1 - pExp ρ)
          positivity
        have hmax : max |(y.state t).filtWu PF ρ χ F T hβt z| |(y.state t).filtWv PF ρ χ F T hβt z| ≤
            |(y.state t).filtWu PF ρ χ F T hβt z| + |(y.state t).filtWv PF ρ χ F T hβt z| :=
          max_le (by linarith only [abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt z)])
            (by linarith only [abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt z)])
        have hsum : |(y.state t).filtWu PF ρ χ F T hβt z| + |(y.state t).filtWv PF ρ χ F T hβt z| ≤
            tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
              deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + z) ^ 2 := by
          linarith only [hT3, abs_nonneg ((y.state t).remRu PF ρ χ F T hβt z),
            abs_nonneg ((y.state t).remRv PF ρ χ F T hβt z)]
        exact hmax.trans (hsum.trans (mul_le_mul_of_nonneg_left h1z hnn))
      have hJ1 := hJ_ge1 t ht
      have h1 : |(y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t| ≤
          |(y.state t).filtWv PF ρ χ F T hβt x| := by
        rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hJ1)]
        exact div_le_self (abs_nonneg _) hJ1
      have h2 : |(y.state t).filtWv PF ρ χ F T hβt x| ≤
          stripSupFn (refP ν (y.β t)) C.M ((y.state t).filtWu PF ρ χ F T hβt)
            ((y.state t).filtWv PF ρ χ F T hβt) :=
        (le_max_right _ _).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
      have h3 : stripSupFn (refP ν (y.β t)) C.M ((y.state t).filtWu PF ρ χ F T hβt)
          ((y.state t).filtWv PF ρ χ F T hβt) ≤
          y0FnNorm (refA ν (y.β t)) (refP ν (y.β t)) C.M (profEvalE ν (y.β t))
            ((y.state t).filtWu PF ρ χ F T hβt) ((y.state t).filtWv PF ρ χ F T hβt) := by
        unfold y0FnNorm
        have := mul_nonneg (Real.rpow_nonneg hat_pos.le (-(1 / 4 : ℝ)))
          (xNorm_nonneg (refA ν (y.β t))
            (fun x => √(profEvalE ν (y.β t) x) * (y.state t).filtWu PF ρ χ F T hβt x))
        linarith only [this]
      exact h1.trans (h2.trans (h3.trans (hT t ht hβt).2.2.1))
    -- **Part 3: Near-regime bound on `|Est t|`**
    have hNear_est : ∀ t ∈ Icc s₀ S, |refA ν (y.β t) - as| ≤ 1 →
        |Est t| ≤ N_nearA.eval as * Ps ^ θ * es * |t - s| * tp.CZ.eval as * Δs +
          (y.state t).eps ν ρ * tp.K.eval (refA ν (y.β t)) *
            deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
      intro t ht hnear
      have hβt : βmin ≤ y.β t := hβ_min t ht
      have hβt_pos : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t ht)
      have hFt := hF (y.β t) (hβF_le.trans (hβ_ge t ht)) ν hν
      have hat_pos : 0 < refA ν (y.β t) := by linarith only [hFt.1]
      have hPt8 : (10 : ℝ) ^ 8 ≤ refP ν (y.β t) := hFt.2.2.2.1
      have hPt_pos : 0 < refP ν (y.β t) := by linarith only [hPt8]
      set barWu := fun x => (y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t
      set barWv := fun x => (y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t
      have hbarWv_cont : ContinuousOn barWv (Icc (1 / 4 : ℝ) 2) :=
        ((hfw hχ hctx t ht hβt (hβfw_le.trans (hβ_ge t ht))).mono
          fun x (hx : x ∈ Icc (1 / 4 : ℝ) 2) => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩).div_const _
      -- Bound `(Pt * ℓ_t - Ps * ℓ_s) barW_t` via MVT on `u ↦ refP ν (exp u) * pinFnAt ... (exp u)`
      set uS := Real.log (y.β s); set uT := Real.log (y.β t)
      set uL := min uS uT; set uR := max uS uT
      have hexp_star : ∀ u ∈ Icc uL uR, βstar ≤ Real.exp u := fun u hu => by
        have h1 : Real.exp uL ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
        rw [show Real.exp uL = min (y.β s) (y.β t) by
          dsimp only [uL, uS, uT]; rw [Monotone.map_min Real.exp_monotone, Real.exp_log hβs_pos, Real.exp_log hβt_pos]] at h1
        exact le_trans (le_min (hβ_ge s hs) (hβ_ge t ht)) h1
      have hexp_a_near : ∀ u ∈ Icc uL uR, |refA ν (Real.exp u) - as| ≤ 1 ∧ |refA ν (Real.exp u) - refA ν (y.β t)| ≤ 1 := by
        intro u hu
        have hlo : min (y.β s) (y.β t) ≤ Real.exp u := by
          have := Real.exp_le_exp.mpr hu.1
          rwa [show Real.exp uL = min (y.β s) (y.β t) by
            dsimp only [uL, uS, uT]; rw [Monotone.map_min Real.exp_monotone, Real.exp_log hβs_pos, Real.exp_log hβt_pos]] at this
        have hhi : Real.exp u ≤ max (y.β s) (y.β t) := by
          have := Real.exp_le_exp.mpr hu.2
          rwa [show Real.exp uR = max (y.β s) (y.β t) by
            dsimp only [uR, uS, uT]; rw [Monotone.map_max Real.exp_monotone, Real.exp_log hβs_pos, Real.exp_log hβt_pos]] at this
        have hβuF : βF ≤ Real.exp u := hβF_le.trans (hexp_star u hu)
        have hβsF : βF ≤ y.β s := hβF_le.trans (hβ_ge s hs)
        have hβtF : βF ≤ y.β t := hβF_le.trans (hβ_ge t ht)
        rcases le_total (y.β s) (y.β t) with hle | hle
        · rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi
          have h1 := ha_mono_ref hβsF hβuF hlo
          have h2 := ha_mono_ref hβuF hβtF hhi
          have h3 := (abs_le.mp hnear).2
          exact ⟨abs_le.mpr ⟨by linarith only [h1], by linarith only [h2, h3]⟩,
            abs_le.mpr ⟨by linarith only [h1, h3], by linarith only [h2]⟩⟩
        · rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi
          have h1 := ha_mono_ref hβtF hβuF hlo
          have h2 := ha_mono_ref hβuF hβsF hhi
          have h3 := (abs_le.mp hnear).1
          exact ⟨abs_le.mpr ⟨by linarith only [h1, h3], by linarith only [h2]⟩,
            abs_le.mpr ⟨by linarith only [h1], by linarith only [h2, h3]⟩⟩
      set Ssup : ℝ := tp.CZ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)
      have hSsup_nn : 0 ≤ Ssup := by
        dsimp only [Ssup, deltaScale]
        exact mul_nonneg (tp.CZ.eval_nonneg hat_pos.le)
          (mul_nonneg (M₀.eval_nonneg hat_pos.le) (Real.rpow_nonneg hβt_pos.le _))
      have hM_bound : ∀ u ∈ Icc uL uR,
          HasDerivAt (fun v => refP ν (Real.exp v) * pinFnAt wPin ν (Real.exp v) barWu barWv)
            (refDot (fun β' => refP ν β' * pinFnAt wPin ν β' barWu barWv) (Real.exp u)) u ∧
          |refDot (fun β' => refP ν β' * pinFnAt wPin ν β' barWu barWv) (Real.exp u)| ≤
            ((2 : ℝ) ^ Npin.deg * Npin.eval as) * Ssup := by
        intro u hu
        have hstar_u := hexp_star u hu
        have hbar_bd_Icc : ∀ x ∈ Icc (1 / 4 : ℝ) 2, |barWv x| ≤ tp.CP.eval (refA ν (y.β t)) *
            refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * 9 := fun x hx => by
          have hT3 : |(y.state t).filtWu PF ρ χ F T hβt x| + |(y.state t).filtWv PF ρ χ F T hβt x| +
        |(y.state t).remRu PF ρ χ F T hβt x| + |(y.state t).remRv PF ρ χ F T hβt x| ≤
        tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
          deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 :=
      (hT t ht hβt).2.2.2.1 x (by linarith only [hx.1])
          have h1x : (1 + x) ^ 2 ≤ 9 := by nlinarith only [hx.1, hx.2]
          have hJ1 := hJ_ge1 t ht
          have h1 : |barWv x| ≤ |(y.state t).filtWv PF ρ χ F T hβt x| := by
            dsimp only [barWv]; rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hJ1)]
            exact div_le_self (abs_nonneg _) hJ1
          have hnn : 0 ≤ tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
              deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
            unfold deltaScale
            exact mul_nonneg (mul_nonneg (tp.CP.eval_nonneg hat_pos.le) hPt_pos.le)
              (mul_nonneg (M₀.eval_nonneg hat_pos.le) (Real.rpow_nonneg hβt_pos.le _))
          have hsum : |(y.state t).filtWv PF ρ χ F T hβt x| ≤
              tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
                deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 := by
            linarith only [hT3, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x),
              abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x),
              abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
          exact h1.trans (hsum.trans (mul_le_mul_of_nonneg_left h1x hnn))
        have hdiff_u := (hpin (Real.exp u) (hβpin_le.trans hstar_u)).2.2.2 barWu barWv _ hbarWv_cont hbar_bd_Icc |>.1
        have hderiv : HasDerivAt (fun v => refP ν (Real.exp v) * pinFnAt wPin ν (Real.exp v) barWu barWv)
            (refDot (fun β' => refP ν β' * pinFnAt wPin ν β' barWu barWv) (Real.exp u)) u := by
          have hc := hdiff_u.hasDerivAt.comp u (Real.hasDerivAt_exp u)
          exact hc.congr_deriv (by unfold refDot; ring)
        -- Show `{x ≥ 0 | |etaCoord (refP ν (exp u)) x| ≤ 1} ⊆ stripSet (refP ν (y.β t)) C.M`
        have hsub_strip : ∀ x ≥ (0 : ℝ), |etaCoord (refP ν (Real.exp u)) x| ≤ 1 →
            x ∈ stripSet (refP ν (y.β t)) C.M := by
          intro x hx0 hη
          refine ⟨hx0, ?_⟩
          have hFu := hF (Real.exp u) (hβF_le.trans hstar_u) ν hν
          have hPu_pos : 0 < refP ν (Real.exp u) := by linarith only [hFu.2.2.2.1]
          have hratio : refP ν (y.β t) / refP ν (Real.exp u) ≤ 8 := by
            have hlp := hlogP_lip (y.β t) (Real.exp u) (hβF_le.trans (hβ_ge t ht)) (hβF_le.trans hstar_u)
            have h2 : Real.log (refP ν (y.β t)) - Real.log (refP ν (Real.exp u)) ≤ 2 := by
              have hnear_ut := (hexp_a_near u hu).2
              rw [abs_sub_comm] at hnear_ut
              linarith only [(abs_le.mp hlp).2, hnear_ut]
            have h3 : Real.exp (Real.log (refP ν (y.β t)) - Real.log (refP ν (Real.exp u))) ≤ Real.exp 2 :=
              Real.exp_le_exp.mpr h2
            rw [Real.exp_sub, Real.exp_log hPt_pos, Real.exp_log hPu_pos] at h3
            have he2 : Real.exp 2 ≤ 8 := by
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
              have := Real.exp_one_lt_d9; nlinarith only [this, Real.exp_pos 1]
            exact h3.trans he2
          have heta_eq : etaCoord (refP ν (y.β t)) x =
              innerC0 + (refP ν (y.β t) / refP ν (Real.exp u)) * (etaCoord (refP ν (Real.exp u)) x - innerC0) := by
            unfold etaCoord; field_simp [hPu_pos.ne']; ring
          have hMlog : 9 * |innerC0| + 8 ≤ C.M * Real.log (refP ν (y.β t)) := by
            have h1 : Real.exp ((9 * |innerC0| + 8) / C.M) < refP ν (y.β t) := by
              have hlt : Real.exp ((9 * |innerC0| + 8) / C.M) < βlogM := by dsimp only [βlogM]; linarith only []
              exact lt_of_lt_of_le hlt ((hβlogM_le.trans (hβ_ge t ht)).trans hFt.2.2.2.2.1)
            have h2 := Real.log_le_log (Real.exp_pos _) h1.le
            rw [Real.log_exp] at h2
            exact (div_le_iff₀ C.hM_pos).mp h2 |>.trans_eq (mul_comm _ _)
          rw [heta_eq]
          calc |innerC0 + (refP ν (y.β t) / refP ν (Real.exp u)) * (etaCoord (refP ν (Real.exp u)) x - innerC0)|
              ≤ |innerC0| + |(refP ν (y.β t) / refP ν (Real.exp u)) * (etaCoord (refP ν (Real.exp u)) x - innerC0)| :=
                abs_add_le _ _
            _ = |innerC0| + (refP ν (y.β t) / refP ν (Real.exp u)) * |etaCoord (refP ν (Real.exp u)) x - innerC0| := by
                rw [abs_mul, abs_of_pos (div_pos hPt_pos hPu_pos)]
            _ ≤ |innerC0| + 8 * (1 + |innerC0|) := by
                have hsub : |etaCoord (refP ν (Real.exp u)) x - innerC0| ≤ 1 + |innerC0| :=
                  (abs_sub _ _).trans (by linarith only [hη])
                have := mul_le_mul hratio hsub (abs_nonneg _) (by norm_num)
                linarith only [this]
            _ = 9 * |innerC0| + 8 := by ring
            _ ≤ C.M * Real.log (refP ν (y.β t)) := hMlog
        have hcont_pin : ContinuousOn barWv {x | 0 ≤ x ∧ |etaCoord (refP ν (Real.exp u)) x| ≤ 1} :=
          hbarWv_cont.mono fun x hx => (hpin (Real.exp u) (hβpin_le.trans hstar_u)).2.2.1 x hx.1 hx.2
        have hbd_pin : ∀ x ≥ (0 : ℝ), |etaCoord (refP ν (Real.exp u)) x| ≤ 1 → |barWv x| ≤ Ssup :=
          fun x hx0 hη => hbarWv_strip t ht hβt x (hsub_strip x hx0 hη)
        have hdot_bd := hpinD (Real.exp u) (hβpinD_le.trans hstar_u) barWu barWv Ssup hcont_pin hbd_pin
        have hau_le : refA ν (Real.exp u) ≤ 2 * as := by
          have := (abs_le.mp (hexp_a_near u hu).1).2; linarith only [this, has1]
        have hau_nn : 0 ≤ refA ν (Real.exp u) := by
          have := (hF (Real.exp u) (hβF_le.trans hstar_u) ν hν).1; linarith only [this]
        have hNpin_le : Npin.eval (refA ν (Real.exp u)) ≤ (2 : ℝ) ^ Npin.deg * Npin.eval as :=
          (posPoly_eval_mono Npin hau_nn hau_le).trans (posPoly_eval_two_mul_le Npin has_pos.le)
        exact ⟨hderiv, hdot_bd.trans (mul_le_mul_of_nonneg_right hNpin_le hSsup_nn)⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun v => refP ν (Real.exp v) * pinFnAt wPin ν (Real.exp v) barWu barWv)
        (f' := fun v => refDot (fun β' => refP ν β' * pinFnAt wPin ν β' barWu barWv) (Real.exp v))
        (s := Icc uL uR) (C := ((2 : ℝ) ^ Npin.deg * Npin.eval as) * Ssup)
        (fun u hu => (hM_bound u hu).1.hasDerivWithinAt)
        (fun u hu => by rw [Real.norm_eq_abs]; exact (hM_bound u hu).2)
        (convex_Icc uL uR) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      simp only [Real.norm_eq_abs, uS, uT, Real.exp_log hβs_pos, Real.exp_log hβt_pos] at hmvt
      have hsp_st := hsp_all.2.2.2.2.1 s hs t ht hnear
      have hat_le : refA ν (y.β t) ≤ 2 * as := by linarith only [(abs_le.mp hnear).2, has1]
      have hCZ_le : tp.CZ.eval (refA ν (y.β t)) ≤ (2 : ℝ) ^ tp.CZ.deg * tp.CZ.eval as :=
        (posPoly_eval_mono tp.CZ hat_pos.le hat_le).trans (posPoly_eval_two_mul_le tp.CZ has_pos.le)
      have hSsup_le : Ssup ≤ (2 : ℝ) ^ tp.CZ.deg * Cnear * tp.CZ.eval as * Δs := by
        dsimp only [Ssup]
        have h1 := mul_le_mul hCZ_le hsp_st.2.2.2.1
          (by unfold deltaScale; exact mul_nonneg (M₀.eval_nonneg hat_pos.le) (Real.rpow_nonneg hβt_pos.le _))
          (by have := tp.CZ.eval_nonneg has_pos.le; positivity)
        linarith only [h1]
      have hPsθ : (1 : ℝ) ≤ Ps ^ θ := by rcases hθ with rfl | rfl <;> [simp; simpa using hPs1]
      have hdiff_bd : |refP ν (y.β t) * pinFnAt wPin ν (y.β t) barWu barWv -
          refP ν (y.β s) * pinFnAt wPin ν (y.β s) barWu barWv| ≤
          N_nearA.eval as * Ps ^ θ * es * |t - s| * tp.CZ.eval as * Δs := by
        have h1 : |refP ν (y.β t) * pinFnAt wPin ν (y.β t) barWu barWv -
            refP ν (y.β s) * pinFnAt wPin ν (y.β s) barWu barWv| ≤
            ((2 : ℝ) ^ Npin.deg * Npin.eval as) * ((2 : ℝ) ^ tp.CZ.deg * Cnear * tp.CZ.eval as * Δs) *
              (Cnear * es * |t - s|) := by
          calc |refP ν (y.β t) * pinFnAt wPin ν (y.β t) barWu barWv -
                  refP ν (y.β s) * pinFnAt wPin ν (y.β s) barWu barWv|
              ≤ ((2 : ℝ) ^ Npin.deg * Npin.eval as) * Ssup * |Real.log (y.β t) - Real.log (y.β s)| := hmvt
            _ ≤ ((2 : ℝ) ^ Npin.deg * Npin.eval as) * ((2 : ℝ) ^ tp.CZ.deg * Cnear * tp.CZ.eval as * Δs) *
                  (Cnear * es * |t - s|) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hSsup_le (by have := Npin.eval_nonneg has_pos.le; positivity))
                  hsp_st.2.2.2.2 (abs_nonneg _) (by have := Npin.eval_nonneg has_pos.le; have := tp.CZ.eval_nonneg has_pos.le; positivity)
        have hN_eq : N_nearA.eval as = c_near_A * Npin.eval as := by
          dsimp only [N_nearA]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
        have hrew : ((2 : ℝ) ^ Npin.deg * Npin.eval as) * ((2 : ℝ) ^ tp.CZ.deg * Cnear * tp.CZ.eval as * Δs) *
            (Cnear * es * |t - s|) = N_nearA.eval as * 1 * es * |t - s| * tp.CZ.eval as * Δs := by
          rw [hN_eq]; dsimp only [c_near_A]; ring
        rw [hrew] at h1
        have hmul : N_nearA.eval as * 1 * es * |t - s| * tp.CZ.eval as * Δs ≤
            N_nearA.eval as * Ps ^ θ * es * |t - s| * tp.CZ.eval as * Δs := by
          have hnn1 : 0 ≤ N_nearA.eval as := N_nearA.eval_nonneg has_pos.le
          have hnn2 : 0 ≤ es * |t - s| * tp.CZ.eval as * Δs := by
            have := tp.CZ.eval_nonneg has_pos.le; positivity
          calc N_nearA.eval as * 1 * es * |t - s| * tp.CZ.eval as * Δs
              = (N_nearA.eval as * 1) * (es * |t - s| * tp.CZ.eval as * Δs) := by ring
            _ ≤ (N_nearA.eval as * Ps ^ θ) * (es * |t - s| * tp.CZ.eval as * Δs) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPsθ hnn1) hnn2
            _ = N_nearA.eval as * Ps ^ θ * es * |t - s| * tp.CZ.eval as * Δs := by ring
        exact h1.trans hmul
      have hk_bd : |(y.state t).eps ν ρ * (y.k t / y.factorJ ν ρ s₀ t)| ≤
          (y.state t).eps ν ρ * tp.K.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
        rw [abs_mul, abs_of_nonneg (hε_nn t ht), abs_div,
          abs_of_pos (lt_of_lt_of_le zero_lt_one (hJ_ge1 t ht))]
        have h1 : |y.k t| / y.factorJ ν ρ s₀ t ≤ |y.k t| := div_le_self (abs_nonneg _) (hJ_ge1 t ht)
        have h2 : |y.k t| ≤ tp.K.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) :=
          (hT t ht hβt).2.2.2.2.1
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h1.trans h2) (hε_nn t ht)
      dsimp only [Est]; simp only [hβt, ↓reduceDIte]; unfold pairDefectE
      exact (abs_sub _ _).trans (add_le_add hdiff_bd hk_bd)
    -- **Global uniform bound on `|Est r|` for `r ∈ Icc s₀ s` (gives integrability & far bound)**
    have hEst_far_pt : ∀ r ∈ Icc s₀ s,
        |Est r| ≤ (36 * Cpin * tp.CP.eval as * as +
            (Ng.eval as + 8 * as ^ 2) * tp.K.eval as) * Ps ^ 3 * Δs := by
      intro r hr
      have hr_cc : r ∈ Icc s₀ S := ⟨hr.1, hr.2.trans hs.2⟩
      have hβr : βmin ≤ y.β r := hβ_min r hr_cc
      have hβr_pos : 0 < y.β r := lt_trans zero_lt_one (hctx.β_gt_one r hr_cc)
      have hFr := hF (y.β r) (hβF_le.trans (hβ_ge r hr_cc)) ν hν
      have har_pos : 0 < refA ν (y.β r) := by linarith only [hFr.1]
      have hβr_le_s : y.β r ≤ y.β s := hβ_mono hr_cc hs hr.2
      have har_le_s : refA ν (y.β r) ≤ as := ha_mono_y hr_cc hs hr.2
      have hPr_le : refP ν (y.β r) ≤ 2 * Ps * as := by
        calc refP ν (y.β r) ≤ 2 * y.β r * refA ν (y.β r) := hFr.2.2.2.2.2.1
          _ ≤ 2 * y.β s * as := by nlinarith only [hβr_le_s, har_le_s, hβr_pos, has_pos]
          _ ≤ 2 * Ps * as := by nlinarith only [hFs.2.2.2.2.1, has_pos]
      have hΔr_le : deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) ≤ Ps ^ 2 * Δs := by
        have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
        have hp2 : pExp ρ ≤ 2 := by
          unfold pExp
          have hρ1 : (1 : ℝ) < ρ := by exact_mod_cast (by omega : 1 < ρ)
          have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
          rw [div_le_iff₀ (by linarith only [hρ1])]; linarith only [hρ2]
        have hM_le : M₀.eval (refA ν (y.β r)) ≤ M₀.eval as := posPoly_eval_mono M₀ har_pos.le har_le_s
        have h1 : (y.β r) ^ (1 - pExp ρ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (hctx.β_gt_one r hr_cc).le (by linarith only [hp1])
        have h2 : (1 : ℝ) ≤ Ps ^ 2 * (y.β s) ^ (1 - pExp ρ) := by
          have hβs_pow : (y.β s) ^ (pExp ρ - 1) ≤ Ps ^ 2 := by
            calc (y.β s) ^ (pExp ρ - 1) ≤ Ps ^ (pExp ρ - 1) :=
                  Real.rpow_le_rpow hβs_pos.le hFs.2.2.2.2.1 (by linarith only [hp1])
              _ ≤ Ps ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hp2])
              _ = Ps ^ 2 := Real.rpow_natCast Ps 2
          have hmul : (y.β s) ^ (pExp ρ - 1) * (y.β s) ^ (1 - pExp ρ) = 1 := by
            rw [← Real.rpow_add hβs_pos]; ring_nf; exact Real.rpow_zero _
          calc (1 : ℝ) = (y.β s) ^ (pExp ρ - 1) * (y.β s) ^ (1 - pExp ρ) := hmul.symm
            _ ≤ Ps ^ 2 * (y.β s) ^ (1 - pExp ρ) :=
                mul_le_mul_of_nonneg_right hβs_pow (Real.rpow_nonneg hβs_pos.le _)
        unfold deltaScale
        calc M₀.eval (refA ν (y.β r)) * (y.β r) ^ (1 - pExp ρ)
            ≤ M₀.eval as * 1 := mul_le_mul hM_le h1 (Real.rpow_nonneg hβr_pos.le _) (M₀.eval_nonneg has_pos.le)
          _ ≤ M₀.eval as * (Ps ^ 2 * (y.β s) ^ (1 - pExp ρ)) := mul_le_mul_of_nonneg_left h2 (M₀.eval_nonneg has_pos.le)
          _ = Ps ^ 2 * (M₀.eval as * (y.β s) ^ (1 - pExp ρ)) := by ring
      set barWu := fun x => (y.state r).filtWu PF ρ χ F T hβr x / y.factorJ ν ρ s₀ r
      set barWv := fun x => (y.state r).filtWv PF ρ χ F T hβr x / y.factorJ ν ρ s₀ r
      have hbar_cont : ContinuousOn barWv (Icc (1 / 4 : ℝ) 2) :=
        ((hfw hχ hctx r hr_cc hβr (hβfw_le.trans (hβ_ge r hr_cc))).mono
          fun x (hx : x ∈ Icc (1 / 4 : ℝ) 2) => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩).div_const _
      have hbar_bd : ∀ x ∈ Icc (1 / 4 : ℝ) 2, |barWv x| ≤ 18 * tp.CP.eval as * as * Ps ^ 3 * Δs := fun x hx => by
        have hT3 : |(y.state r).filtWu PF ρ χ F T hβr x| + |(y.state r).filtWv PF ρ χ F T hβr x| +
            |(y.state r).remRu PF ρ χ F T hβr x| + |(y.state r).remRv PF ρ χ F T hβr x| ≤
            tp.CP.eval (refA ν (y.β r)) * refP ν (y.β r) *
              deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) * (1 + x) ^ 2 :=
          (hT r hr_cc hβr).2.2.2.1 x (by linarith only [hx.1])
        have h1x : (1 + x) ^ 2 ≤ 9 := by nlinarith only [hx.1, hx.2]
        have hJ1 := hJ_ge1 r hr_cc
        have h1 : |barWv x| ≤ |(y.state r).filtWv PF ρ χ F T hβr x| := by
          dsimp only [barWv]; rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hJ1)]
          exact div_le_self (abs_nonneg _) hJ1
        have hCP_le := posPoly_eval_mono tp.CP har_pos.le har_le_s
        have hΔr_nn : 0 ≤ deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) := by
          unfold deltaScale; exact mul_nonneg (M₀.eval_nonneg har_pos.le) (Real.rpow_nonneg hβr_pos.le _)
        have hPr_nn : 0 ≤ refP ν (y.β r) := by linarith only [hFr.2.2.2.1]
        have hsum : |(y.state r).filtWv PF ρ χ F T hβr x| ≤
            tp.CP.eval (refA ν (y.β r)) * refP ν (y.β r) *
              deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) * (1 + x) ^ 2 := by
          linarith only [hT3, abs_nonneg ((y.state r).filtWu PF ρ χ F T hβr x),
            abs_nonneg ((y.state r).remRu PF ρ χ F T hβr x),
            abs_nonneg ((y.state r).remRv PF ρ χ F T hβr x)]
        calc |barWv x|
            ≤ tp.CP.eval (refA ν (y.β r)) * refP ν (y.β r) *
                deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) * (1 + x) ^ 2 := h1.trans hsum
          _ ≤ (tp.CP.eval as * (2 * Ps * as) * (Ps ^ 2 * Δs)) * 9 := by
              have hA := mul_le_mul (mul_le_mul hCP_le hPr_le hPr_nn (tp.CP.eval_nonneg has_pos.le))
                hΔr_le hΔr_nn (by have := tp.CP.eval_nonneg has_pos.le; positivity)
              exact mul_le_mul hA h1x (sq_nonneg _) (by have := tp.CP.eval_nonneg has_pos.le; positivity)
          _ = 18 * tp.CP.eval as * as * Ps ^ 3 * Δs := by ring
      have hp1 := (hpin (y.β r) (hβpin_le.trans (hβ_ge r hr_cc))).2.2.2 barWu barWv _ hbar_cont hbar_bd |>.2
      have hp2 := (hpin (y.β s) (hβpin_le.trans (hβ_ge s hs))).2.2.2 barWu barWv _ hbar_cont hbar_bd |>.2
      -- Bound `ε_r ≤ Ng(as) + 8 * as ^ 2`
      have hεr_le : (y.state r).eps ν ρ ≤ Ng.eval as + 8 * as ^ 2 := by
        unfold ChartState.eps ChartState.A
        have her : (y.state r).speedE ν ρ ≤ Ng.eval as := by
          have h1 := (hH1 r hr_cc).2.2.2.1
          have h2 : (y.β r) ^ (-pExp ρ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (hctx.β_gt_one r hr_cc).le
              (by have := Dyn.V.one_lt_pExp_of_ge_two hρ; linarith only [this])
          have h3 := posPoly_eval_mono Ng har_pos.le har_le_s
          calc (y.state r).speedE ν ρ ≤ Ng.eval (refA ν (y.β r)) * (y.β r) ^ (-pExp ρ) := h1
            _ ≤ Ng.eval as * 1 := mul_le_mul h3 h2 (Real.rpow_nonneg hβr_pos.le _) (Ng.eval_nonneg has_pos.le)
            _ = Ng.eval as := mul_one _
        have hhr : |y.h r| ≤ 1 / 4 := by
          have h1 : |(y.state r).b| + |y.h r| + |y.cVelOn ν (Icc s₀ S) r| ≤
              Ng.eval (refA ν (y.β r)) * deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) := (hH1 r hr_cc).2.2.2.2
          have hfar_h : Ng.eval (refA ν (y.β r)) * deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) ≤ 1 / 4 := by
            have h3 := hβfar_le.trans (hβ_ge r hr_cc)
            dsimp only [βfar] at h3; simp only [hρ, ↓reduceDIte] at h3
            have h3' := Classical.choose_spec (eventually_atTop.mp
              ((posPoly_refA_mul_exp_neg_tendsto_zero (Ng.mul M₀) hν
                (show (0 : ℝ) < (pExp ρ - 1) / 3 by
                  have := Dyn.V.one_lt_pExp_of_ge_two hρ; linarith only [this])).eventually
                (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))) (y.β r)
              (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h3)
            have hβr_pow : (y.β r) ^ (1 - pExp ρ) ≤ Real.exp (-((pExp ρ - 1) / 3 * refA ν (y.β r))) := by
              rw [Real.rpow_def_of_pos hβr_pos]
              apply Real.exp_le_exp.mpr
              have hloga : refA ν (y.β r) / 3 ≤ Real.log (y.β r) := by linarith only [hFr.2.1]
              have hp1 : 0 < pExp ρ - 1 := sub_pos.mpr (Dyn.V.one_lt_pExp_of_ge_two hρ)
              nlinarith only [hloga, hp1]
            unfold deltaScale
            have hmul : (Ng.mul M₀).eval (refA ν (y.β r)) = Ng.eval (refA ν (y.β r)) * M₀.eval (refA ν (y.β r)) :=
              PosPoly.eval_mul _ _ _
            rw [hmul] at h3'
            have h4 : Ng.eval (refA ν (y.β r)) * (M₀.eval (refA ν (y.β r)) * (y.β r) ^ (1 - pExp ρ)) ≤
                Ng.eval (refA ν (y.β r)) * M₀.eval (refA ν (y.β r)) *
                  Real.exp (-((pExp ρ - 1) / 3 * refA ν (y.β r))) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_left hβr_pow (mul_nonneg (Ng.eval_nonneg har_pos.le) (M₀.eval_nonneg har_pos.le))
            linarith only [h4, h3']
          linarith only [h1, hfar_h, abs_nonneg (y.state r).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) r)]
        have hAr : Real.exp (2 * y.h r) ≤ 2 := by
          have h1 : 2 * y.h r ≤ 1 / 2 := by linarith only [(abs_le.mp hhr).2]
          have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have := Real.add_one_le_exp (-(1 / 2 : ℝ))
            have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
            nlinarith only [this, hmul, Real.exp_pos (1 / 2 : ℝ)]
          exact (Real.exp_le_exp.mpr h1).trans h2
        have hμr : refMu ν (y.β r) ≤ 4 * as ^ 2 := by
          have h1 := (hμ_as (y.β r) (hβμ_le.trans (hβ_ge r hr_cc))).2
          have hsqrt : √(2 * refA ν (y.β r) / (Real.pi * ν)) ≤ 2 * refA ν (y.β r) := by
            have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
            have hden : (3 / 2 : ℝ) ≤ Real.pi * ν := by nlinarith only [hpi, hν1]
            have ha1 : 1 ≤ refA ν (y.β r) := by linarith only [hFr.1]
            have hq : 2 * refA ν (y.β r) / (Real.pi * ν) ≤ (2 * refA ν (y.β r)) ^ 2 := by
              rw [div_le_iff₀ (by positivity)]; nlinarith only [ha1, hden]
            exact (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq (mul_nonneg two_pos.le har_pos.le))
          have hexp1 : Real.exp (-(refA ν (y.β r) / (2 * ν))) ≤ 1 := by
            apply Real.exp_le_one_iff.mpr
            have : 0 ≤ refA ν (y.β r) / (2 * ν) := div_nonneg har_pos.le (by linarith only [hν1])
            linarith only [this]
          calc refMu ν (y.β r)
              ≤ 2 * (refA ν (y.β r) * √(2 * refA ν (y.β r) / (Real.pi * ν)) *
                  Real.exp (-(refA ν (y.β r) / (2 * ν)))) := h1
            _ ≤ 2 * (refA ν (y.β r) * (2 * refA ν (y.β r)) * 1) := by gcongr
            _ = 4 * refA ν (y.β r) ^ 2 := by ring
            _ ≤ 4 * as ^ 2 := by gcongr
        have hμr_nn : 0 ≤ refMu ν (y.β r) := hFr.2.2.2.2.2.2.2.1.le
        have hprod : Real.exp (2 * y.h r) * refMu ν (y.β r) ≤ 2 * (4 * as ^ 2) :=
          mul_le_mul hAr hμr hμr_nn (by norm_num)
        change (y.state r).speedE ν ρ + Real.exp (2 * y.h r) * refMu ν (y.β r) ≤ _
        linarith only [her, hprod]
      have hk_bd : |(y.state r).eps ν ρ * (y.k r / y.factorJ ν ρ s₀ r)| ≤
          (Ng.eval as + 8 * as ^ 2) * tp.K.eval as * Ps ^ 3 * Δs := by
        rw [abs_mul, abs_of_nonneg (hε_nn r hr_cc), abs_div,
          abs_of_pos (lt_of_lt_of_le zero_lt_one (hJ_ge1 r hr_cc))]
        have h1 : |y.k r| / y.factorJ ν ρ s₀ r ≤ tp.K.eval (refA ν (y.β r)) * deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) :=
          (div_le_self (abs_nonneg _) (hJ_ge1 r hr_cc)).trans (hT r hr_cc hβr).2.2.2.2.1
        have hK_le := posPoly_eval_mono tp.K har_pos.le har_le_s
        have h2 : tp.K.eval (refA ν (y.β r)) * deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) ≤
            tp.K.eval as * (Ps ^ 3 * Δs) := by
          have hP23 : Ps ^ 2 ≤ Ps ^ 3 := by nlinarith only [hPs1]
          have hΔr_nn : 0 ≤ deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) := by
            unfold deltaScale; exact mul_nonneg (M₀.eval_nonneg har_pos.le) (Real.rpow_nonneg hβr_pos.le _)
          exact mul_le_mul hK_le (hΔr_le.trans (mul_le_mul_of_nonneg_right hP23 hΔs_pos.le))
            hΔr_nn (tp.K.eval_nonneg has_pos.le)
        calc (y.state r).eps ν ρ * (|y.k r| / y.factorJ ν ρ s₀ r)
            ≤ (Ng.eval as + 8 * as ^ 2) * (tp.K.eval as * (Ps ^ 3 * Δs)) :=
              mul_le_mul hεr_le (h1.trans h2)
                (div_nonneg (abs_nonneg _) (lt_of_lt_of_le zero_lt_one (hJ_ge1 r hr_cc)).le)
                (by have := Ng.eval_nonneg has_pos.le; positivity)
          _ = (Ng.eval as + 8 * as ^ 2) * tp.K.eval as * Ps ^ 3 * Δs := by ring
      dsimp only [Est]; simp only [hβr, ↓reduceDIte]; unfold pairDefectE
      have htri : |refP ν (y.β r) * pinFnAt wPin ν (y.β r) barWu barWv -
          refP ν (y.β s) * pinFnAt wPin ν (y.β s) barWu barWv -
          (y.state r).eps ν ρ * (y.k r / y.factorJ ν ρ s₀ r)| ≤
          |refP ν (y.β r) * pinFnAt wPin ν (y.β r) barWu barWv| +
          |refP ν (y.β s) * pinFnAt wPin ν (y.β s) barWu barWv| +
          |(y.state r).eps ν ρ * (y.k r / y.factorJ ν ρ s₀ r)| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      change |refP ν (y.β r) * pinFnAt wPin ν (y.β r) barWu barWv -
          refP ν (y.β s) * pinFnAt wPin ν (y.β s) barWu barWv -
          (y.state r).eps ν ρ * (y.k r / y.factorJ ν ρ s₀ r)| ≤ _
      linarith only [htri, hp1, hp2, hk_bd]
    -- **Integrability of `r ↦ exp(-(Ps * (s - r))) * Est r` on `Icc s₀ s`**
    set M_Est : ℝ := (36 * Cpin * tp.CP.eval as * as +
        (Ng.eval as + 8 * as ^ 2) * tp.K.eval as) * Ps ^ 3 * Δs
    have hM_Est_nn : 0 ≤ M_Est := by
      dsimp only [M_Est]
      have := tp.CP.eval_nonneg has_pos.le; have := tp.K.eval_nonneg has_pos.le
      have := Ng.eval_nonneg has_pos.le; positivity
    have hInt_kpair : IntegrableOn (fun r => Real.exp (-(Ps * (s - r))) * Est r) (Icc s₀ s) := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
      · simp [Icc_self]
      · have hcont_Ioo : ContinuousOn (fun r => Real.exp (-(Ps * (s - r))) * Est r) (Ioo s₀ s) :=
          (Real.continuous_exp.comp ((continuous_const.sub continuous_id).const_mul Ps |>.neg)).continuousOn.mul
            ((hcontE hχ hctx hk_cont (fun t ht => hβcontE_le.trans (hβ_ge t ht)) hT s hs).mono
              (Ioo_subset_Ioo le_rfl hs.2))
        have hIoo_int : IntegrableOn (fun r => Real.exp (-(Ps * (s - r))) * Est r) (Ioo s₀ s) := by
          refine Integrable.mono' (integrableOn_const (C := M_Est) (hs := measure_Ioo_lt_top.ne))
            (hcont_Ioo.aestronglyMeasurable measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-(Ps * (s - r))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith only [hPs_pos, hr.2])
          exact (mul_le_mul hexp1 (hEst_far_pt r ⟨hr.1.le, hr.2.le⟩) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact hIoo_int.congr_set_ae Ioo_ae_eq_Icc.symm
    -- **Part 4: `kpair` bound via `near ∪ far` split**
    have hkpair_bd : |kpair| ≤
        (N_nearA.eval as * Ps ^ θ * es * tp.CZ.eval as * Δs) / Ps ^ 2 +
        (c_near_B * εs * tp.K.eval as * Δs) / Ps +
        Ps ^ (-(J' + 1)) * Δs := by
      let nearSet : Set ℝ := {r ∈ Icc s₀ s | |refA ν (y.β r) - as| ≤ 1}
      let farSet : Set ℝ := {r ∈ Icc s₀ s | 1 < |refA ν (y.β r) - as|}
      have hca_cont : ContinuousOn (fun r => refA ν (y.β r)) (Icc s₀ S) := fun r hr => by
        obtain ⟨a', ha', _, _⟩ := (hF (y.β r) (hβF_le.trans (hβ_ge r hr)) ν hν).2.2.2.2.2.2.2.2.2.1
        exact ha'.continuousAt.comp_continuousWithinAt (hctx.cont_β r hr)
      have hnear_meas : MeasurableSet nearSet := by
        have h1 : MeasurableSet {r ∈ Icc s₀ s | |refA ν (y.β r) - as| ≤ 1} := by
          have hsub : Icc s₀ s ⊆ Icc s₀ S := Icc_subset_Icc_right hs.2
          have hc : ContinuousOn (fun r => |refA ν (y.β r) - as|) (Icc s₀ s) :=
            ((hca_cont.mono hsub).sub continuousOn_const).abs
          have hcl : IsClosed {r ∈ Icc s₀ s | |refA ν (y.β r) - as| ≤ 1} :=
            hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          exact hcl.measurableSet
        exact h1
      have hfar_meas : MeasurableSet farSet := by
        have heq : farSet = Icc s₀ s \ nearSet := by
          ext r
          change (r ∈ Icc s₀ s ∧ 1 < |refA ν (y.β r) - as|) ↔
            (r ∈ Icc s₀ s ∧ ¬ (r ∈ Icc s₀ s ∧ |refA ν (y.β r) - as| ≤ 1))
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, h3⟩ => not_lt.mpr h3 h2⟩,
            fun ⟨h1, h2⟩ => ⟨h1, lt_of_not_ge fun h3 => h2 ⟨h1, h3⟩⟩⟩
        rw [heq]; exact measurableSet_Icc.diff hnear_meas
      have hunion : Icc s₀ s = nearSet ∪ farSet := by
        ext r; simp only [nearSet, farSet, mem_union]
        constructor
        · intro hr; rcases le_or_gt |refA ν (y.β r) - as| 1 with h | h <;> [exact Or.inl ⟨hr, h⟩; exact Or.inr ⟨hr, h⟩]
        · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
      have hdisj : Disjoint nearSet farSet :=
        Set.disjoint_left.mpr fun r h1 h2 => not_lt.mpr h1.2 h2.2
      have habs_int : IntegrableOn (fun r => Real.exp (-(Ps * (s - r))) * |Est r|) (Icc s₀ s) :=
        hInt_kpair.norm.congr (Eventually.of_forall fun r => by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
      have htri_k : |kpair| ≤ (∫ r in nearSet, Real.exp (-(Ps * (s - r))) * |Est r|) +
          (∫ r in farSet, Real.exp (-(Ps * (s - r))) * |Est r|) := by
        calc |kpair| ≤ ∫ r in Icc s₀ s, ‖Real.exp (-(Ps * (s - r))) * Est r‖ := norm_integral_le_integral_norm _
          _ = ∫ r in Icc s₀ s, Real.exp (-(Ps * (s - r))) * |Est r| :=
              setIntegral_congr_fun measurableSet_Icc fun r _ => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          _ = (∫ r in nearSet, Real.exp (-(Ps * (s - r))) * |Est r|) +
              (∫ r in farSet, Real.exp (-(Ps * (s - r))) * |Est r|) := by
              rw [hunion, setIntegral_union hdisj hfar_meas
                (habs_int.mono_set fun _ h => h.1) (habs_int.mono_set fun _ h => h.1)]
      -- **Bound on `nearSet`**
      set A_near : ℝ := N_nearA.eval as * Ps ^ θ * es * tp.CZ.eval as * Δs
      set B_near : ℝ := c_near_B * εs * tp.K.eval as * Δs
      have hA_near_nn : 0 ≤ A_near := by
        dsimp only [A_near]
        have := N_nearA.eval_nonneg has_pos.le; have := tp.CZ.eval_nonneg has_pos.le; positivity
      have hB_near_nn : 0 ≤ B_near := by
        dsimp only [B_near]; have := tp.K.eval_nonneg has_pos.le; positivity
      have hnear_pt : ∀ r ∈ nearSet, |Est r| ≤ A_near * (s - r) + B_near := by
        intro r ⟨hr, hr_near⟩
        have hr_cc : r ∈ Icc s₀ S := ⟨hr.1, hr.2.trans hs.2⟩
        have h1 := hNear_est r hr_cc hr_near
        rw [abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub] at h1
        have hFr := hF (y.β r) (hβF_le.trans (hβ_ge r hr_cc)) ν hν
        have har_pos : 0 < refA ν (y.β r) := by linarith only [hFr.1]
        have har_le : refA ν (y.β r) ≤ 2 * as := by linarith only [(abs_le.mp hr_near).2, has1]
        have hK_le : tp.K.eval (refA ν (y.β r)) ≤ (2 : ℝ) ^ tp.K.deg * tp.K.eval as :=
          (posPoly_eval_mono tp.K har_pos.le har_le).trans (posPoly_eval_two_mul_le tp.K has_pos.le)
        have hsp_sr := hsp_all.2.2.2.2.1 s hs r hr_cc hr_near
        -- Compare `ε_r ≤ (Cnear + 192) * ε_s`
        have hε_comp : (y.state r).eps ν ρ ≤ (Cnear + 192) * εs := by
          unfold ChartState.eps ChartState.A
          have he_le : (y.state r).speedE ν ρ ≤ Cnear * es := hsp_sr.2.2.1
          -- `|h r| ≤ 1/4` and `|h s| ≤ 1/4`
          have hh_bd : ∀ t ∈ Icc s₀ S, |y.h t| ≤ 1 / 4 := fun t ht => by
            have h1' : |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤
                Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := (hH1 t ht).2.2.2.2
            have hFt := hF (y.β t) (hβF_le.trans (hβ_ge t ht)) ν hν
            have h3 := hβfar_le.trans (hβ_ge t ht)
            dsimp only [βfar] at h3; simp only [hρ, ↓reduceDIte] at h3
            have h3' := Classical.choose_spec (eventually_atTop.mp
              ((posPoly_refA_mul_exp_neg_tendsto_zero (Ng.mul M₀) hν
                (show (0 : ℝ) < (pExp ρ - 1) / 3 by
                  have := Dyn.V.one_lt_pExp_of_ge_two hρ; linarith only [this])).eventually
                (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))) (y.β t)
              (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h3)
            have hβt_pos' : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t ht)
            have hβt_pow : (y.β t) ^ (1 - pExp ρ) ≤ Real.exp (-((pExp ρ - 1) / 3 * refA ν (y.β t))) := by
              rw [Real.rpow_def_of_pos hβt_pos']
              apply Real.exp_le_exp.mpr
              have hloga : refA ν (y.β t) / 3 ≤ Real.log (y.β t) := by linarith only [hFt.2.1]
              have hp1 : 0 < pExp ρ - 1 := sub_pos.mpr (Dyn.V.one_lt_pExp_of_ge_two hρ)
              nlinarith only [hloga, hp1]
            unfold deltaScale at h1'
            have hmul : (Ng.mul M₀).eval (refA ν (y.β t)) = Ng.eval (refA ν (y.β t)) * M₀.eval (refA ν (y.β t)) :=
              PosPoly.eval_mul _ _ _
            rw [hmul] at h3'
            have hat_nn' : 0 ≤ refA ν (y.β t) := by linarith only [hFt.1]
            have h4 : Ng.eval (refA ν (y.β t)) * (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) ≤
                Ng.eval (refA ν (y.β t)) * M₀.eval (refA ν (y.β t)) *
                  Real.exp (-((pExp ρ - 1) / 3 * refA ν (y.β t))) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_left hβt_pow (mul_nonneg (Ng.eval_nonneg hat_nn') (M₀.eval_nonneg hat_nn'))
            linarith only [h1', h4, h3', abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) t)]
          have hAr : Real.exp (2 * y.h r) ≤ 2 := by
            have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
              have := Real.add_one_le_exp (-(1 / 2 : ℝ))
              have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
              nlinarith only [this, hmul, Real.exp_pos (1 / 2 : ℝ)]
            exact (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hh_bd r hr_cc)).2])).trans h2
          have hAs : 1 / 2 ≤ Real.exp (2 * y.h s) := by
            have h2 : 1 / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith only [Real.add_one_le_exp (-(1 / 2 : ℝ))]
            exact h2.trans (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hh_bd s hs)).1]))
          have hμ_le : refMu ν (y.β r) ≤ 48 * refMu ν (y.β s) := by
            have hμr := (hμ_as (y.β r) (hβμ_le.trans (hβ_ge r hr_cc))).2
            have hμs := (hμ_as (y.β s) (hβμ_le.trans (hβ_ge s hs))).1
            have hsqrt_le : √(2 * refA ν (y.β r) / (Real.pi * ν)) ≤ 2 * √(2 * as / (Real.pi * ν)) := by
              have h1 : 2 * refA ν (y.β r) / (Real.pi * ν) ≤ 4 * (2 * as / (Real.pi * ν)) := by
                have hden : 0 < Real.pi * ν := mul_pos Real.pi_pos (by linarith only [hν1])
                rw [← mul_div_assoc, div_le_div_iff_of_pos_right hden]; linarith only [har_le, has_pos]
              calc √(2 * refA ν (y.β r) / (Real.pi * ν))
                  ≤ √(4 * (2 * as / (Real.pi * ν))) := Real.sqrt_le_sqrt h1
                _ = √4 * √(2 * as / (Real.pi * ν)) := Real.sqrt_mul (by norm_num) _
                _ = 2 * √(2 * as / (Real.pi * ν)) := by
                    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            have hexp_le : Real.exp (-(refA ν (y.β r) / (2 * ν))) ≤ 3 * Real.exp (-(as / (2 * ν))) := by
              have hdiff : -(refA ν (y.β r) / (2 * ν)) ≤ 1 + -(as / (2 * ν)) := by
                have h1 : as - refA ν (y.β r) ≤ 1 := by linarith only [(abs_le.mp hr_near).1]
                have h2 : (as - refA ν (y.β r)) / (2 * ν) ≤ 1 := by
                  rw [div_le_one (by linarith only [hν1])]; linarith only [h1, hν1]
                have heq : (as - refA ν (y.β r)) / (2 * ν) = as / (2 * ν) - refA ν (y.β r) / (2 * ν) := sub_div _ _ _
                linarith only [h2, heq]
              have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
              calc Real.exp (-(refA ν (y.β r) / (2 * ν)))
                  ≤ Real.exp (1 + -(as / (2 * ν))) := Real.exp_le_exp.mpr hdiff
                _ = Real.exp 1 * Real.exp (-(as / (2 * ν))) := Real.exp_add _ _
                _ ≤ 3 * Real.exp (-(as / (2 * ν))) := mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
            have hprod : refA ν (y.β r) * √(2 * refA ν (y.β r) / (Real.pi * ν)) *
                Real.exp (-(refA ν (y.β r) / (2 * ν))) ≤
                12 * (as * √(2 * as / (Real.pi * ν)) * Real.exp (-(as / (2 * ν)))) := by
              have h1 := mul_le_mul har_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
              have h2 := mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
              linarith only [h2]
            linarith only [hμr, hμs, hprod]
          have hAμ : Real.exp (2 * y.h r) * refMu ν (y.β r) ≤ 192 * (Real.exp (2 * y.h s) * refMu ν (y.β s)) := by
            have hμs_pos : 0 < refMu ν (y.β s) := hFs.2.2.2.2.2.2.2.1
            have hμr_nn : 0 ≤ refMu ν (y.β r) := hFr.2.2.2.2.2.2.2.1.le
            calc Real.exp (2 * y.h r) * refMu ν (y.β r)
                ≤ 2 * (48 * refMu ν (y.β s)) := mul_le_mul hAr hμ_le hμr_nn (by norm_num)
              _ = 192 * ((1 / 2) * refMu ν (y.β s)) := by ring
              _ ≤ 192 * (Real.exp (2 * y.h s) * refMu ν (y.β s)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAs hμs_pos.le) (by norm_num)
          have hAμs_nn : 0 ≤ Real.exp (2 * y.h s) * refMu ν (y.β s) :=
            mul_nonneg (Real.exp_pos _).le hFs.2.2.2.2.2.2.2.1.le
          change (y.state r).speedE ν ρ + Real.exp (2 * y.h r) * refMu ν (y.β r) ≤
            (Cnear + 192) * (es + Real.exp (2 * y.h s) * refMu ν (y.β s))
          nlinarith only [he_le, hAμ, hes_nn, hAμs_nn, hCnear1]
        have hB_le : (y.state r).eps ν ρ * tp.K.eval (refA ν (y.β r)) *
            deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) ≤ B_near := by
          have hΔr_nn : 0 ≤ deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) := by
            unfold deltaScale
            exact mul_nonneg (M₀.eval_nonneg har_pos.le)
              (Real.rpow_nonneg (lt_trans zero_lt_one (hctx.β_gt_one r hr_cc)).le _)
          have h1 := mul_le_mul hε_comp hK_le (tp.K.eval_nonneg har_pos.le) (by positivity)
          have h2 := mul_le_mul h1 hsp_sr.2.2.2.1 hΔr_nn (by have := tp.K.eval_nonneg has_pos.le; positivity)
          calc (y.state r).eps ν ρ * tp.K.eval (refA ν (y.β r)) * deltaScale M₀ ρ (refA ν (y.β r)) (y.β r)
              ≤ (Cnear + 192) * εs * ((2 : ℝ) ^ tp.K.deg * tp.K.eval as) * (Cnear * Δs) := h2
            _ = B_near := by dsimp only [B_near, c_near_B]; ring
        have hA_eq : N_nearA.eval as * Ps ^ θ * es * (s - r) * tp.CZ.eval as * Δs = A_near * (s - r) := by
          dsimp only [A_near]; ring
        linarith only [h1, hA_eq, hB_le]
      have hnear_int : (∫ r in nearSet, Real.exp (-(Ps * (s - r))) * |Est r|) ≤
          A_near / Ps ^ 2 + B_near / Ps := by
        have hg_cont : Continuous (fun r => Real.exp (-(Ps * (s - r))) * (A_near * (s - r) + B_near)) := by
          fun_prop
        have h1 : (∫ r in nearSet, Real.exp (-(Ps * (s - r))) * |Est r|) ≤
            ∫ r in nearSet, Real.exp (-(Ps * (s - r))) * (A_near * (s - r) + B_near) :=
          setIntegral_mono_on (habs_int.mono_set fun _ h => h.1)
            (hg_cont.continuousOn.integrableOn_Icc.mono_set fun _ h => h.1) hnear_meas fun r hr =>
              mul_le_mul_of_nonneg_left (hnear_pt r hr) (Real.exp_pos _).le
        have h2 : (∫ r in nearSet, Real.exp (-(Ps * (s - r))) * (A_near * (s - r) + B_near)) ≤
            ∫ r in Icc s₀ s, Real.exp (-(Ps * (s - r))) * (A_near * (s - r) + B_near) := by
          refine setIntegral_mono_set hg_cont.continuousOn.integrableOn_Icc ?_
            (Eventually.of_forall fun _ h => h.1)
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          exact mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg hA_near_nn (sub_nonneg.mpr hr.2)) hB_near_nn)
        have h3 : (∫ r in Icc s₀ s, Real.exp (-(Ps * (s - r))) * (A_near * (s - r) + B_near)) =
            ∫ r in s₀..s, Real.exp (-(Ps * (s - r))) * (A_near * (s - r) + B_near) := by
          rw [intervalIntegral.integral_of_le hs.1, integral_Icc_eq_integral_Ioc]
        rw [h3, pair_moment_integral hPs_pos] at h2
        have hsub_nn : 0 ≤ Real.exp (-(Ps * (s - s₀))) *
            (A_near * (s - s₀) / Ps + A_near / Ps ^ 2 + B_near / Ps) :=
          mul_nonneg (Real.exp_pos _).le
            (add_nonneg (add_nonneg (div_nonneg (mul_nonneg hA_near_nn (sub_nonneg.mpr hs.1)) hPs_pos.le)
              (div_nonneg hA_near_nn (sq_nonneg Ps))) (div_nonneg hB_near_nn hPs_pos.le))
        linarith only [h1, h2, hsub_nn]
      -- **Bound on `farSet`**
      have hfar_int : (∫ r in farSet, Real.exp (-(Ps * (s - r))) * |Est r|) ≤ Ps ^ (-(J' + 1)) * Δs := by
        have hsr_big : ∀ r ∈ farSet, Ps ≤ Ps * (s - r) / 2 := by
          intro r ⟨hr, hr_far⟩
          have hr_cc : r ∈ Icc s₀ S := ⟨hr.1, hr.2.trans hs.2⟩
          have hdist := hsp_all.2.2.2.2.2 s hs r hr_cc hr_far
          rw [abs_of_nonneg (sub_nonneg.mpr hr.2)] at hdist
          -- Show `2 * Cv * as ^ (Ng.deg + 2) ≤ Ps ^ (pExp ρ - 1)` from `βfar`
          have hβfar_s := hβfar_le.trans (hβ_ge s hs)
          dsimp only [βfar] at hβfar_s; simp only [hρ, ↓reduceDIte] at hβfar_s
          set α : ℝ := pExp ρ - 1
          have hα_pos : 0 < α := sub_pos.mpr (Dyn.V.one_lt_pExp_of_ge_two hρ)
          let P_cv : PosPoly := (PosPoly.const (2 * Cv + 1) (by positivity)).mul
            ((PosPoly.linear 1 1 one_pos zero_le_one).pow (Ng.deg + 2))
          have hcv_lt := Classical.choose_spec (eventually_atTop.mp
            ((posPoly_refA_mul_exp_neg_tendsto_zero P_cv hν (half_pos hα_pos)).eventually
              (gt_mem_nhds one_pos))) (y.β s) (le_trans (le_max_left _ _) hβfar_s)
          have hcv_le_Pα : 2 * Cv * as ^ (Ng.deg + 2) ≤ Ps ^ α := by
            have h1 : 2 * Cv * as ^ (Ng.deg + 2) ≤ P_cv.eval as := by
              dsimp only [P_cv]
              simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow]
              have hlin : as ≤ (PosPoly.linear 1 1 one_pos zero_le_one).eval as := by
                simp [PosPoly.linear, PosPoly.eval, Finset.sum_range_succ]
              have hpow := pow_le_pow_left₀ has_pos.le hlin (Ng.deg + 2)
              have : 2 * Cv ≤ 2 * Cv + 1 := by linarith only []
              exact mul_le_mul this hpow (pow_nonneg has_pos.le _) (by positivity)
            have hexp_Pα : Real.exp (α / 2 * as) ≤ Ps ^ α := by
              calc Real.exp (α / 2 * as) = (Real.exp (as / 2)) ^ α := by
                    rw [← Real.exp_mul]; congr 1; ring
                _ ≤ Ps ^ α := Real.rpow_le_rpow (Real.exp_pos _).le hFs.2.2.2.2.2.2.1 hα_pos.le
            have hcancel : Real.exp (-(α / 2 * as)) * Real.exp (α / 2 * as) = 1 := by
              rw [← Real.exp_add]; simp
            calc 2 * Cv * as ^ (Ng.deg + 2)
                ≤ P_cv.eval as * 1 := by rw [mul_one]; exact h1
              _ = (P_cv.eval as * Real.exp (-(α / 2 * as))) * Real.exp (α / 2 * as) := by rw [mul_assoc, hcancel]
              _ ≤ 1 * Ps ^ α := mul_le_mul hcv_lt.le hexp_Pα (Real.exp_pos _).le zero_le_one
              _ = Ps ^ α := one_mul _
          have hsr_ge2 : 2 ≤ s - r := by
            have hP_split : Ps ^ pExp ρ = Ps * Ps ^ α := by
              conv_lhs => rw [show pExp ρ = 1 + α by dsimp only [α]; ring]
              rw [Real.rpow_add hPs_pos, Real.rpow_one]
            have hden_pos : 0 < Cv * as ^ (Ng.deg + 2) := by positivity
            calc (2 : ℝ) ≤ Ps * (2 * Cv * as ^ (Ng.deg + 2)) / (Cv * as ^ (Ng.deg + 2)) := by
                  rw [le_div_iff₀ hden_pos]; nlinarith only [hPs1, hden_pos]
              _ ≤ Ps * Ps ^ α / (Cv * as ^ (Ng.deg + 2)) := by gcongr
              _ = Ps ^ pExp ρ / (Cv * as ^ (Ng.deg + 2)) := by rw [hP_split]
              _ ≤ s - r := hdist
          nlinarith only [hPs_pos, hsr_ge2]
        -- Show `exp(-Ps) * M_Est * (2 / Ps) ≤ Ps ^ (-(J' + 1)) * Δs` from `βfar`
        have hexp_crush : Real.exp (-Ps) * M_Est * (2 / Ps) ≤ Ps ^ (-(J' + 1)) * Δs := by
          have hβfar_s := hβfar_le.trans (hβ_ge s hs)
          dsimp only [βfar] at hβfar_s; simp only [hρ, ↓reduceDIte] at hβfar_s
          let Pfar : PosPoly :=
            (PosPoly.const (36 * Cpin + 20) (by positivity)).mul
              ((PosPoly.linear 1 1 one_pos zero_le_one).pow 2 |>.mul
                ((tp.CP.add tp.K).mul (Ng.add (PosPoly.const 1 one_pos))))
          let K_exp : ℕ := Nat.ceil (J' + 10) + Pfar.deg + 4
          have hβ_exp_ge : Real.exp (2 * ((K_exp.factorial : ℝ) + 1) * (Pfar.eval 1 + 1)) + 2 ≤ y.β s :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβfar_s
          have hPs_big : 2 * ((K_exp.factorial : ℝ) + 1) * (Pfar.eval 1 + 1) ≤ Ps := by
            have h1 : Real.exp (2 * ((K_exp.factorial : ℝ) + 1) * (Pfar.eval 1 + 1)) ≤ Ps :=
              (by linarith only [hβ_exp_ge] : Real.exp _ ≤ y.β s).trans hFs.2.2.2.2.1
            have h2 := Real.add_one_le_exp (2 * ((K_exp.factorial : ℝ) + 1) * (Pfar.eval 1 + 1))
            linarith only [h1, h2]
          have hM_le_Pfar : 2 * (36 * Cpin * tp.CP.eval as * as +
              (Ng.eval as + 8 * as ^ 2) * tp.K.eval as) ≤ 2 * Pfar.eval as := by
            have hlin : as ≤ (PosPoly.linear 1 1 one_pos zero_le_one).eval as := by
              simp [PosPoly.linear, PosPoly.eval, Finset.sum_range_succ]
            have hlin1 : 1 ≤ (PosPoly.linear 1 1 one_pos zero_le_one).eval as := by
              simp [PosPoly.linear, PosPoly.eval, Finset.sum_range_succ]; linarith only [has_pos]
            have ha_sq : as ≤ ((PosPoly.linear 1 1 one_pos zero_le_one).eval as) ^ 2 := by nlinarith only [hlin, hlin1, has1]
            have ha2_sq : as ^ 2 ≤ ((PosPoly.linear 1 1 one_pos zero_le_one).eval as) ^ 2 :=
              pow_le_pow_left₀ has_pos.le hlin 2
            have h1_sq : 1 ≤ ((PosPoly.linear 1 1 one_pos zero_le_one).eval as) ^ 2 := by nlinarith only [hlin1]
            have hPfar_eq : Pfar.eval as = (36 * Cpin + 20) *
                (((PosPoly.linear 1 1 one_pos zero_le_one).eval as) ^ 2 *
                  ((tp.CP.eval as + tp.K.eval as) * (Ng.eval as + 1))) := by
              dsimp only [Pfar]
              simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_add]
            rw [hPfar_eq]
            have hCP_nn := tp.CP.eval_nonneg has_pos.le
            have hK_nn := tp.K.eval_nonneg has_pos.le
            have hNg_nn := Ng.eval_nonneg has_pos.le
            have ht1 : 36 * Cpin * tp.CP.eval as * as ≤
                36 * Cpin * (((PosPoly.linear 1 1 one_pos zero_le_one).eval as) ^ 2 *
                  ((tp.CP.eval as + tp.K.eval as) * (Ng.eval as + 1))) := by
              have hA : tp.CP.eval as ≤ (tp.CP.eval as + tp.K.eval as) * (Ng.eval as + 1) := by
                nlinarith only [hCP_nn, hK_nn, hNg_nn]
              have hB := mul_le_mul ha_sq hA hCP_nn (sq_nonneg _)
              nlinarith only [hB, hCpin_pos]
            have ht2 : (Ng.eval as + 8 * as ^ 2) * tp.K.eval as ≤
                20 * (((PosPoly.linear 1 1 one_pos zero_le_one).eval as) ^ 2 *
                  ((tp.CP.eval as + tp.K.eval as) * (Ng.eval as + 1))) := by
              have hA : Ng.eval as + 8 * as ^ 2 ≤ 9 * ((PosPoly.linear 1 1 one_pos zero_le_one).eval as) ^ 2 * (Ng.eval as + 1) := by
                nlinarith only [h1_sq, ha2_sq, hNg_nn]
              have hB : tp.K.eval as ≤ tp.CP.eval as + tp.K.eval as := by linarith only [hCP_nn]
              have hC := mul_le_mul hA hB hK_nn (by positivity)
              nlinarith only [hC, hK_nn, hCP_nn, hNg_nn, sq_nonneg ((PosPoly.linear 1 1 one_pos zero_le_one).eval as)]
            linarith only [ht1, ht2]
          have hPfar_pow : Pfar.eval as ≤ Pfar.eval 1 * Ps ^ Pfar.deg := by
            have has_le_Ps : as ≤ Ps := lt_of_lt_of_le (lt_exp_half_of_ge (by linarith only [has5])) hFs.2.2.2.2.2.2.1 |>.le
            exact (posPoly_eval_le_const_mul_pow Pfar has1).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ has_pos.le has_le_Ps _) (Pfar.eval_nonneg zero_le_one))
          have hpow_exp : Ps ^ K_exp ≤ (K_exp.factorial : ℝ) * Real.exp Ps := by
            have h1 := Real.pow_div_factorial_le_exp Ps hPs_pos.le K_exp
            exact (div_le_iff₀ (by positivity : (0 : ℝ) < K_exp.factorial)).mp h1 |>.trans_eq (mul_comm _ _)
          have hK_ge : J' + 3 + (Pfar.deg : ℝ) + 1 ≤ (K_exp : ℝ) := by
            dsimp only [K_exp]; push_cast
            have := Nat.le_ceil (J' + 10); linarith only [this]
          have hPs_pow_le : 2 * Pfar.eval 1 * Ps ^ (J' + 3 + (Pfar.deg : ℝ)) ≤ Real.exp Ps := by
            have h1 : Ps ^ (J' + 3 + (Pfar.deg : ℝ)) * Ps ≤ Ps ^ K_exp := by
              rw [← Real.rpow_natCast Ps K_exp]
              calc Ps ^ (J' + 3 + (Pfar.deg : ℝ)) * Ps
                  = Ps ^ (J' + 3 + (Pfar.deg : ℝ) + 1) := by symm; rw [Real.rpow_add hPs_pos, Real.rpow_one]
                _ ≤ Ps ^ (K_exp : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1 hK_ge
            have h2 : 2 * Pfar.eval 1 * (K_exp.factorial : ℝ) ≤ Ps := by
              have hP1_nn := Pfar.eval_nonneg zero_le_one
              have hf_nn : (0 : ℝ) ≤ K_exp.factorial := Nat.cast_nonneg _
              nlinarith only [hPs_big, hP1_nn, hf_nn]
            have h3 : (K_exp.factorial : ℝ) * (2 * Pfar.eval 1 * Ps ^ (J' + 3 + (Pfar.deg : ℝ))) ≤
                (K_exp.factorial : ℝ) * Real.exp Ps := by
              calc (K_exp.factorial : ℝ) * (2 * Pfar.eval 1 * Ps ^ (J' + 3 + (Pfar.deg : ℝ)))
                  = (2 * Pfar.eval 1 * (K_exp.factorial : ℝ)) * Ps ^ (J' + 3 + (Pfar.deg : ℝ)) := by ring
                _ ≤ Ps * Ps ^ (J' + 3 + (Pfar.deg : ℝ)) :=
                    mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hPs_pos.le _)
                _ = Ps ^ (J' + 3 + (Pfar.deg : ℝ)) * Ps := mul_comm _ _
                _ ≤ Ps ^ K_exp := h1
                _ ≤ (K_exp.factorial : ℝ) * Real.exp Ps := hpow_exp
            exact le_of_mul_le_mul_left h3 (by positivity : (0 : ℝ) < K_exp.factorial)
          have hratio_le : Real.exp (-Ps) * (2 * Pfar.eval as * Ps ^ 2) ≤ Ps ^ (-(J' + 1)) := by
            rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos Ps)]
            have h1 : 2 * Pfar.eval as * Ps ^ 2 ≤ 2 * Pfar.eval 1 * Ps ^ (Pfar.deg + 2) := by
              calc 2 * Pfar.eval as * Ps ^ 2 ≤ 2 * (Pfar.eval 1 * Ps ^ Pfar.deg) * Ps ^ 2 := by gcongr
                _ = 2 * Pfar.eval 1 * Ps ^ (Pfar.deg + 2) := by rw [pow_add]; ring
            have h2 : 2 * Pfar.eval 1 * Ps ^ (Pfar.deg + 2) * Ps ^ (J' + 1) ≤ Real.exp Ps := by
              have heq : Ps ^ (Pfar.deg + 2) * Ps ^ (J' + 1) = Ps ^ (J' + 3 + (Pfar.deg : ℝ)) := by
                rw [← Real.rpow_natCast Ps (Pfar.deg + 2), ← Real.rpow_add hPs_pos]; congr 1; push_cast; ring
              rw [mul_assoc, heq]; exact hPs_pow_le
            have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hPs_pos.le (J' + 1))
            have h4 : (2 * Pfar.eval as * Ps ^ 2) * Ps ^ (J' + 1) ≤ Real.exp Ps := h3.trans h2
            have h5 : Ps ^ (-(J' + 1)) * Ps ^ (J' + 1) = 1 := by
              rw [← Real.rpow_add hPs_pos]; simp
            have h6 : 2 * Pfar.eval as * Ps ^ 2 = (2 * Pfar.eval as * Ps ^ 2 * Ps ^ (J' + 1)) * Ps ^ (-(J' + 1)) := by
              calc 2 * Pfar.eval as * Ps ^ 2 = (2 * Pfar.eval as * Ps ^ 2) * 1 := (mul_one _).symm
                _ = (2 * Pfar.eval as * Ps ^ 2) * (Ps ^ (J' + 1) * Ps ^ (-(J' + 1))) := by
                    rw [mul_comm (Ps ^ (J' + 1)), h5]
                _ = (2 * Pfar.eval as * Ps ^ 2 * Ps ^ (J' + 1)) * Ps ^ (-(J' + 1)) := by ring
            rw [h6]
            exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hPs_pos.le _)
          calc Real.exp (-Ps) * M_Est * (2 / Ps)
              = Real.exp (-Ps) * (2 * (36 * Cpin * tp.CP.eval as * as +
                  (Ng.eval as + 8 * as ^ 2) * tp.K.eval as) * Ps ^ 2) * Δs := by
                dsimp only [M_Est]; field_simp [hPs_pos.ne']
            _ ≤ Real.exp (-Ps) * (2 * Pfar.eval as * Ps ^ 2) * Δs := by gcongr
            _ ≤ Ps ^ (-(J' + 1)) * Δs := mul_le_mul_of_nonneg_right hratio_le hΔs_pos.le
        have hint_exp : IntegrableOn (fun r => Real.exp (-(Ps / 2 * (s - r)))) (Iic s) :=
          ((integrableOn_exp_mul_Iic (half_pos hPs_pos) s).const_mul (Real.exp (-(Ps / 2 * s)))).congr
            (Eventually.of_forall fun r => by dsimp only; rw [← Real.exp_add]; congr 1; ring)
        have h1 : (∫ r in farSet, Real.exp (-(Ps * (s - r))) * |Est r|) ≤
            ∫ r in farSet, (Real.exp (-Ps) * M_Est) * Real.exp (-(Ps / 2 * (s - r))) := by
          refine setIntegral_mono_on (habs_int.mono_set fun _ h => h.1)
            (Integrable.const_mul (IntegrableOn.mono_set (s := farSet) (t := Iic s) hint_exp
              fun r hr => hr.1.2) _) hfar_meas fun r hr => ?_
          have hsplit : Real.exp (-(Ps * (s - r))) =
              Real.exp (-(Ps * (s - r) / 2)) * Real.exp (-(Ps / 2 * (s - r))) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hsplit]
          have hle1 : Real.exp (-(Ps * (s - r) / 2)) ≤ Real.exp (-Ps) :=
            Real.exp_le_exp.mpr (by linarith only [hsr_big r hr])
          have hle2 := hEst_far_pt r hr.1
          calc Real.exp (-(Ps * (s - r) / 2)) * Real.exp (-(Ps / 2 * (s - r))) * |Est r|
              = (Real.exp (-(Ps * (s - r) / 2)) * |Est r|) * Real.exp (-(Ps / 2 * (s - r))) := by ring
            _ ≤ (Real.exp (-Ps) * M_Est) * Real.exp (-(Ps / 2 * (s - r))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 (abs_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
        have h2 : (∫ r in farSet, (Real.exp (-Ps) * M_Est) * Real.exp (-(Ps / 2 * (s - r)))) ≤
            ∫ r in Iic s, (Real.exp (-Ps) * M_Est) * Real.exp (-(Ps / 2 * (s - r))) :=
          setIntegral_mono_set (hint_exp.const_mul _)
            (Eventually.of_forall fun r => mul_nonneg (mul_nonneg (Real.exp_pos _).le hM_Est_nn) (Real.exp_pos _).le)
            (Eventually.of_forall fun r hr => hr.1.2)
        have h3 : (∫ r in Iic s, (Real.exp (-Ps) * M_Est) * Real.exp (-(Ps / 2 * (s - r)))) =
            Real.exp (-Ps) * M_Est * (2 / Ps) := by
          rw [integral_const_mul]
          congr 1
          have hfun : (fun r => Real.exp (-(Ps / 2 * (s - r)))) =
              fun r => Real.exp (-(Ps / 2 * s)) * Real.exp ((Ps / 2) * r) := by
            funext r; rw [← Real.exp_add]; congr 1; ring
          rw [hfun, integral_const_mul, integral_exp_mul_Iic (half_pos hPs_pos) s]
          have hcancel : Real.exp (-(Ps / 2 * s)) * Real.exp (Ps / 2 * s) = 1 := by
            rw [← Real.exp_add]; simp
          rw [← mul_div_assoc, hcancel]
          field_simp [hPs_pos.ne']
        rw [h3] at h2
        exact (h1.trans h2).trans hexp_crush
      linarith only [htri_k, hnear_int, hfar_int]
    -- **Assemble `y0FnNorm ... Wpair + |kpair| + |kpair'|`**
    have hlogPs_le : Real.log Ps ≤ 3 * as := by
      have h1 : Ps ≤ 2 * y.β s * as := hFs.2.2.2.2.2.1
      have h2 : 2 * y.β s * as ≤ Real.exp (3 * as) := by
        have hβ_exp : y.β s ≤ Real.exp as := by
          have := Real.exp_le_exp.mpr hFs.2.2.1; rwa [Real.exp_log hβs_pos] at this
        have h2a_exp : 2 * as ≤ Real.exp (2 * as) := by linarith only [Real.add_one_le_exp (2 * as)]
        calc 2 * y.β s * as = (2 * as) * y.β s := by ring
          _ ≤ Real.exp (2 * as) * Real.exp as := mul_le_mul h2a_exp hβ_exp hβs_pos.le (Real.exp_pos _).le
          _ = Real.exp (3 * as) := by rw [← Real.exp_add]; congr 1; ring
      have h3 := Real.log_le_log hPs_pos (h1.trans h2)
      rwa [Real.log_exp] at h3
    have hstrip_s_big : 4 * (1 + |innerC0| + C.M * Real.log Ps) < Ps := by
      have h1 := hβstrip (y.β s) (hβstrip_le.trans (hβ_ge s hs))
      rw [div_lt_iff₀ hPs_pos] at h1
      have h2 : C.M * Real.log Ps ≤ C.M * (3 * as) := mul_le_mul_of_nonneg_left hlogPs_le C.hM_pos.le
      linarith only [h1, h2, hPs_pos]
    obtain ⟨hstrip_ne, hstrip_sub2⟩ :=
      stripSet_nonempty_and_sub_Icc_two C.hM_pos hstrip_s_big (by linarith only [hPs8])
    obtain ⟨_, hFa_pt_s, _, hFa_y0_s⟩ := hcol_bd (y.β s) hβs (hβcol_le.trans (hβ_ge s hs))
    have hFa_bdd : BddAbove ((fun x => max |refFaU ν (y.β s) x| |refFaV ν (y.β s) x|) '' stripSet Ps C.M) := by
      refine ⟨Ncol.eval as * Ps * 3, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hx2 := hstrip_sub2 hx
      have hpt := hFa_pt_s x hx2.1
      have hmax : max |refFaU ν (y.β s) x| |refFaV ν (y.β s) x| ≤ |refFaU ν (y.β s) x| + |refFaV ν (y.β s) x| :=
        max_le (by linarith only [abs_nonneg (refFaV ν (y.β s) x)]) (by linarith only [abs_nonneg (refFaU ν (y.β s) x)])
      have hnn : 0 ≤ Ncol.eval as * Ps := mul_nonneg (Ncol.eval_nonneg has_pos.le) hPs_pos.le
      exact hmax.trans (hpt.trans (mul_le_mul_of_nonneg_left (by linarith only [hx2.2]) hnn))
    have hWpair_le : y0FnNorm as Ps C.M (profEvalE ν (y.β s)) WpairU WpairV ≤
        Ncol.eval as * Ps * |kpair| := by
      have h1 := y0FnNorm_neg_mul_le (E := profEvalE ν (y.β s)) (c := kpair) has_pos hstrip_ne hFa_bdd
      have h2 := mul_le_mul_of_nonneg_left hFa_y0_s (abs_nonneg kpair)
      linarith only [h1, h2]
    have hkpair'_le : |kpair'| ≤ εs * tp.K.eval as * Δs + Ps * |kpair| := by
      have h1 : |Est s| ≤ εs * tp.K.eval as * Δs := by
        rw [hEst_s, abs_neg, abs_mul, abs_of_nonneg hεs_nn, abs_div,
          abs_of_pos (lt_of_lt_of_le zero_lt_one (hJ_ge1 s hs))]
        have hks : |y.k s| ≤ tp.K.eval as * Δs := (hT s hs hβs).2.2.2.2.1
        exact (mul_le_mul_of_nonneg_left ((div_le_self (abs_nonneg _) (hJ_ge1 s hs)).trans hks) hεs_nn).trans_eq
          (mul_assoc _ _ _).symm
      calc |kpair'| = |Est s - Ps * kpair| := rfl
        _ ≤ |Est s| + |Ps * kpair| := abs_sub _ _
        _ = |Est s| + Ps * |kpair| := by rw [abs_mul, abs_of_pos hPs_pos]
        _ ≤ εs * tp.K.eval as * Δs + Ps * |kpair| := by linarith only [h1]
    have htot_le : y0FnNorm as Ps C.M (profEvalE ν (y.β s)) WpairU WpairV + |kpair| + |kpair'| ≤
        (Ncol.eval as + 2) * (Ps * |kpair|) + εs * tp.K.eval as * Δs := by
      have h1 : |kpair| ≤ Ps * |kpair| := le_mul_of_one_le_left (abs_nonneg _) hPs1
      linarith only [hWpair_le, hkpair'_le, h1]
    have hPs_kpair : Ps * |kpair| ≤
        N_nearA.eval as * es * Ps ^ ((θ : ℝ) - 1) * tp.CZ.eval as * Δs +
        c_near_B * εs * tp.K.eval as * Δs + Ps ^ (-J') * Δs := by
      have h1 := mul_le_mul_of_nonneg_left hkpair_bd hPs_pos.le
      have hr1 : Ps * ((N_nearA.eval as * Ps ^ θ * es * tp.CZ.eval as * Δs) / Ps ^ 2) =
          N_nearA.eval as * es * Ps ^ ((θ : ℝ) - 1) * tp.CZ.eval as * Δs := by
        have hpow : Ps ^ θ / Ps = Ps ^ ((θ : ℝ) - 1) := by
          rw [← Real.rpow_natCast Ps θ, sub_eq_add_neg, Real.rpow_add hPs_pos, Real.rpow_neg_one, div_eq_mul_inv]
        rw [← hpow]; field_simp [hPs_pos.ne']
      have hr2 : Ps * ((c_near_B * εs * tp.K.eval as * Δs) / Ps) = c_near_B * εs * tp.K.eval as * Δs := by
        field_simp [hPs_pos.ne']
      have hr3 : Ps * (Ps ^ (-(J' + 1)) * Δs) = Ps ^ (-J') * Δs := by
        rw [← mul_assoc]
        congr 1
        conv_lhs => arg 1; rw [← Real.rpow_one Ps]
        rw [← Real.rpow_add hPs_pos]; congr 1; ring
      linarith only [h1, hr1, hr2, hr3]
    have hN_eval : N_final.eval as =
        10 * (c_near_B + 2) * ((Ncol.eval as + 4) * (N_nearA.eval as + 2)) := by
      dsimp only [N_final]
      simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_add]
    have hNcol_nn := Ncol.eval_nonneg has_pos.le
    have hNnearA_nn := N_nearA.eval_nonneg has_pos.le
    have hCZ_nn := tp.CZ.eval_nonneg has_pos.le
    have hK_nn := tp.K.eval_nonneg has_pos.le
    have hcb1 : 1 ≤ c_near_B + 2 := by linarith only [hc_near_B_pos]
    have hA1 : 2 ≤ N_nearA.eval as + 2 := by linarith only [hNnearA_nn]
    have hC1' : 4 ≤ Ncol.eval as + 4 := by linarith only [hNcol_nn]
    have hcoeff1 : (Ncol.eval as + 2) * N_nearA.eval as ≤ N_final.eval as := by
      rw [hN_eval]
      have h1 : (Ncol.eval as + 2) * N_nearA.eval as ≤ (Ncol.eval as + 4) * (N_nearA.eval as + 2) := by
        nlinarith only [hNcol_nn, hNnearA_nn]
      have hpos : 0 ≤ (Ncol.eval as + 4) * (N_nearA.eval as + 2) :=
        mul_nonneg (by linarith only [hNcol_nn]) (by linarith only [hNnearA_nn])
      nlinarith only [h1, hcb1, hpos]
    have hcoeff2 : (Ncol.eval as + 2) * c_near_B + 1 ≤ N_final.eval as := by
      rw [hN_eval]
      have h1 : 2 * (Ncol.eval as + 4) ≤ (Ncol.eval as + 4) * (N_nearA.eval as + 2) := by
        nlinarith only [hNcol_nn, hA1]
      nlinarith only [h1, hc_near_B_pos, hNcol_nn]
    have hcoeff3 : Ncol.eval as + 2 ≤ N_final.eval as := by
      rw [hN_eval]
      have h1 : 2 * (Ncol.eval as + 4) ≤ (Ncol.eval as + 4) * (N_nearA.eval as + 2) := by
        nlinarith only [hNcol_nn, hA1]
      nlinarith only [h1, hc_near_B_pos, hNcol_nn]
    have hfinal_bd : y0FnNorm as Ps C.M (profEvalE ν (y.β s)) WpairU WpairV + |kpair| + |kpair'| ≤
        N_final.eval as * (es * Ps ^ ((θ : ℝ) - 1) * tp.CZ.eval as + εs * tp.K.eval as) * Δs +
          N_final.eval as * Ps ^ (-J') * Δs := by
      have h1 := htot_le.trans (add_le_add (mul_le_mul_of_nonneg_left hPs_kpair (by linarith only [hNcol_nn])) le_rfl)
      have ht1 : (Ncol.eval as + 2) * (N_nearA.eval as * es * Ps ^ ((θ : ℝ) - 1) * tp.CZ.eval as * Δs) ≤
          N_final.eval as * (es * Ps ^ ((θ : ℝ) - 1) * tp.CZ.eval as) * Δs := by
        have hfac : 0 ≤ es * Ps ^ ((θ : ℝ) - 1) * tp.CZ.eval as * Δs := by
          have := Real.rpow_nonneg hPs_pos.le ((θ : ℝ) - 1); positivity
        have := mul_le_mul_of_nonneg_right hcoeff1 hfac
        linarith only [this]
      have ht2 : (Ncol.eval as + 2) * (c_near_B * εs * tp.K.eval as * Δs) + εs * tp.K.eval as * Δs ≤
          N_final.eval as * (εs * tp.K.eval as) * Δs := by
        have hfac : 0 ≤ εs * tp.K.eval as * Δs := by positivity
        have := mul_le_mul_of_nonneg_right hcoeff2 hfac
        linarith only [this]
      have ht3 : (Ncol.eval as + 2) * (Ps ^ (-J') * Δs) ≤ N_final.eval as * Ps ^ (-J') * Δs := by
        have hfac : 0 ≤ Ps ^ (-J') * Δs := mul_nonneg (Real.rpow_nonneg hPs_pos.le _) hΔs_pos.le
        have := mul_le_mul_of_nonneg_right hcoeff3 hfac
        linarith only [this]
      linarith only [h1, ht1, ht2, ht3]
    have hNear_final : ∀ t ∈ Icc s₀ S, |refA ν (y.β t) - as| ≤ 1 →
        |Est t| ≤ N_final.eval as * Ps ^ θ * es * |t - s| * tp.CZ.eval as * Δs +
          (y.state t).eps ν ρ * tp.K.eval (refA ν (y.β t)) *
            deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
      intro t ht hnear
      have h1 := hNear_est t ht hnear
      have hle : N_nearA.eval as ≤ N_final.eval as := by
        rw [hN_eval]
        have h1' : 4 * (N_nearA.eval as + 2) ≤ (Ncol.eval as + 4) * (N_nearA.eval as + 2) := by
          nlinarith only [hC1', hA1]
        nlinarith only [h1', hcb1, hNnearA_nn]
      have hfac : 0 ≤ Ps ^ θ * es * |t - s| * tp.CZ.eval as * Δs := by positivity
      have h2 := mul_le_mul_of_nonneg_right hle hfac
      linarith only [h1, h2]
    exact ⟨hInt_kpair, hEst_s, hNear_final, hfinal_bd⟩

/-! ### 3. Helpers & Proof of `#34 fimiv7:cutprepared` (`fimiv7_cutprepared_of`) -/

/-- Derivative bounds and support vanishing for a physical cutoff `IsPhysCutoff R χ`. -/
lemma isPhysCutoff_deriv_bounds {R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hχ : IsPhysCutoff R χ) :
    (∀ X, |X| < R → deriv χ X = 0 ∧ deriv (deriv χ) X = 0) ∧
    (∀ X, 2 * R ≤ |X| → deriv χ X = 0 ∧ deriv (deriv χ) X = 0) ∧
    ∃ Cχ : ℝ, 0 < Cχ ∧ ∀ X, |deriv χ X| ≤ Cχ ∧ |deriv (deriv χ) X| ≤ Cχ := by
  have hcd1 : ContDiff ℝ ∞ (deriv χ) := contDiff_infty_deriv hχ.1
  have hcd2 : ContDiff ℝ ∞ (deriv (deriv χ)) := contDiff_infty_deriv hcd1
  have hlt : ∀ X, |X| < R → deriv χ X = 0 ∧ deriv (deriv χ) X = 0 := by
    intro X hX
    have hopen : IsOpen {t : ℝ | |t| < R} := isOpen_lt continuous_abs continuous_const
    have hev : χ =ᶠ[𝓝 X] fun _ => 1 := by
      filter_upwards [hopen.mem_nhds hX] with t ht; exact hχ.2.2.2.1 t ht.le
    have h1 : deriv χ X = 0 := hev.deriv_eq.trans (by simp)
    have hev1 : deriv χ =ᶠ[𝓝 X] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hX] with t ht
      have hevt : χ =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [hopen.mem_nhds ht] with z hz; exact hχ.2.2.2.1 z hz.le
      exact hevt.deriv_eq.trans (by simp)
    exact ⟨h1, hev1.deriv_eq.trans (by simp)⟩
  have hgt : ∀ X, 2 * R < |X| → deriv χ X = 0 ∧ deriv (deriv χ) X = 0 := by
    intro X hX
    have hopen : IsOpen {t : ℝ | 2 * R < |t|} := isOpen_lt continuous_const continuous_abs
    have hev : χ =ᶠ[𝓝 X] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hX] with t ht; exact hχ.2.2.2.2 t ht.le
    have h1 : deriv χ X = 0 := hev.deriv_eq.trans (by simp)
    have hev1 : deriv χ =ᶠ[𝓝 X] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hX] with t ht
      have hevt : χ =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds ht] with z hz; exact hχ.2.2.2.2 z hz.le
      exact hevt.deriv_eq.trans (by simp)
    exact ⟨h1, hev1.deriv_eq.trans (by simp)⟩
  have hge : ∀ X, 2 * R ≤ |X| → deriv χ X = 0 ∧ deriv (deriv χ) X = 0 := by
    intro X hX
    rcases eq_or_lt_of_le hX with heq | hlt'
    · have hlim_zero : ∀ (g : ℝ → ℝ), Continuous g → (∀ t, 2 * R < |t| → g t = 0) → g X = 0 := by
        intro g hg hgz
        rcases le_total 0 X with h0 | h0
        · have hXeq : X = 2 * R := by rw [abs_of_nonneg h0] at heq; exact heq.symm
          subst hXeq
          have hseq : Tendsto (fun n : ℕ => 2 * R + 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 * R)) := by
            simpa using (tendsto_const_nhds (x := 2 * R)).add tendsto_one_div_add_atTop_nhds_zero_nat
          have h1 : Tendsto (fun n : ℕ => g (2 * R + 1 / ((n : ℝ) + 1))) atTop (𝓝 (g (2 * R))) :=
            hg.continuousAt.tendsto.comp hseq
          have h2 : (fun n : ℕ => g (2 * R + 1 / ((n : ℝ) + 1))) = fun _ => 0 := funext fun n => by
            apply hgz; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            rw [abs_of_pos (by linarith only [hR, this])]; linarith only [this]
          rw [h2] at h1; exact tendsto_nhds_unique h1 tendsto_const_nhds
        · have hXeq : X = -(2 * R) := by rw [abs_of_nonpos h0] at heq; linarith only [heq]
          subst hXeq
          have hseq : Tendsto (fun n : ℕ => -(2 * R) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (-(2 * R))) := by
            simpa using (tendsto_const_nhds (x := -(2 * R))).sub tendsto_one_div_add_atTop_nhds_zero_nat
          have h1 : Tendsto (fun n : ℕ => g (-(2 * R) - 1 / ((n : ℝ) + 1))) atTop (𝓝 (g (-(2 * R)))) :=
            hg.continuousAt.tendsto.comp hseq
          have h2 : (fun n : ℕ => g (-(2 * R) - 1 / ((n : ℝ) + 1))) = fun _ => 0 := funext fun n => by
            apply hgz; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            rw [abs_of_neg (by linarith only [hR, this])]; linarith only [this]
          rw [h2] at h1; exact tendsto_nhds_unique h1 tendsto_const_nhds
      exact ⟨hlim_zero (deriv χ) hcd1.continuous fun t ht => (hgt t ht).1,
        hlim_zero (deriv (deriv χ)) hcd2.continuous fun t ht => (hgt t ht).2⟩
    · exact hgt X hlt'
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcd1.continuous.continuousOn (s := Icc (-(2 * R)) (2 * R)))
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcd2.continuous.continuousOn (s := Icc (-(2 * R)) (2 * R)))
  set Cχ : ℝ := max (max M1 M2) 1
  refine ⟨hlt, hge, Cχ, lt_of_lt_of_le one_pos (le_max_right _ _), fun X => ?_⟩
  by_cases h : |X| ≤ 2 * R
  · have hmem : X ∈ Icc (-(2 * R)) (2 * R) := abs_le.mp h
    have hm1 : |deriv χ X| ≤ M1 := by simpa [Real.norm_eq_abs] using hM1 X hmem
    have hm2 : |deriv (deriv χ) X| ≤ M2 := by simpa [Real.norm_eq_abs] using hM2 X hmem
    exact ⟨hm1.trans (le_trans (le_max_left _ _) (le_max_left _ _)),
      hm2.trans (le_trans (le_max_right _ _) (le_max_left _ _))⟩
  · have hz := hge X (le_of_not_ge h)
    rw [hz.1, hz.2, abs_zero]
    exact ⟨le_trans zero_le_one (le_max_right _ _), le_trans zero_le_one (le_max_right _ _)⟩

/-- `cutResU'` and `cutResV'` vanish identically for `0 ≤ x < ys.Xi ρ C.R`. -/
private lemma cutRes_eq_zero_of_lt_Xi {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {I : Set ℝ} {s x : ℝ}
    (hχ : IsPhysCutoff C.R χ) (hx0 : 0 ≤ x) (hx : x < (y.state s).Xi ρ C.R) :
    y.cutResU' ν ρ χ F T I s x = 0 ∧ y.cutResV' ν ρ χ F T I s x = 0 := by
  have hlam : 0 < (y.state s).lam ρ := Real.exp_pos _
  have hlt : |(y.state s).lam ρ * x| < C.R := by
    rw [abs_of_nonneg (mul_nonneg hlam.le hx0)]
    have h1 := mul_lt_mul_of_pos_left hx hlam
    unfold ChartState.Xi at h1
    rwa [mul_div_cancel₀ _ hlam.ne'] at h1
  have hχ1 : χ ((y.state s).lam ρ * x) = 1 := hχ.2.2.2.1 _ hlt.le
  obtain ⟨hd1, hd2⟩ := (isPhysCutoff_deriv_bounds C.hR_pos hχ).1 _ hlt
  have hVu : (y.state s).cutVu ν ρ χ F x = (y.state s).rawZu ν ρ F x := by
    unfold ChartState.cutVu; rw [hχ1, one_mul]
  have hVv : (y.state s).cutVv ν ρ χ T x = (y.state s).rawZv ν ρ T x := by
    unfold ChartState.cutVv; rw [hχ1, one_mul]
  constructor
  · unfold ChartTraj.cutResU'
    dsimp only
    rw [hχ1, hd1, hd2]
    have hN : nonlinExpOnlyU ν (y.β s) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x =
        nonlinExpOnlyU ν (y.β s) ((y.state s).rawZu ν ρ F) ((y.state s).rawZv ν ρ T) x := by
      unfold nonlinExpOnlyU; rw [hVu, hVv]
    have hL : lawRemLhU ν ρ (y.state s) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x =
        lawRemLhU ν ρ (y.state s) ((y.state s).rawZu ν ρ F) ((y.state s).rawZv ν ρ T) x := by
      unfold lawRemLhU; rw [hVu, hVv]
    rw [hN, hL]; ring
  · unfold ChartTraj.cutResV'
    dsimp only
    rw [hχ1, hd1, hd2]
    have hN : nonlinExpOnlyV ν (y.β s) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x =
        nonlinExpOnlyV ν (y.β s) ((y.state s).rawZu ν ρ F) ((y.state s).rawZv ν ρ T) x := by
      unfold nonlinExpOnlyV; rw [hVu, hVv]
    have hL : lawRemLhV ν ρ (y.state s) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x =
        lawRemLhV ν ρ (y.state s) ((y.state s).rawZu ν ρ F) ((y.state s).rawZv ν ρ T) x := by
      unfold lawRemLhV; rw [hVu, hVv]
    rw [hN, hL]; ring

set_option maxHeartbeats 2500000 in
/-- **#34 Lemma `fimiv7:cutprepared` (paper line 26535).**
Proves `fimiv7_cutprepared_statement' ν ρ C χ` verbatim from `cutresv6_small_statement' ν ρ C χ`
(Track EVI), with **ZERO `Need.*`** predicates. -/
theorem fimiv7_cutprepared_of (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hsmall : cutresv6_small_statement' ν ρ C χ) :
    fimiv7_cutprepared_statement' ν ρ C χ := by
  intro hν1 hν2 hρ hρν hχ M₀ Ng Nδ Nn Ngi Ngrad Cstar CF S0 Ccap m m1 H'
    hCstar hCF hS0 hCcap hm1_nn hm1_lt hH'
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρ1 : 1 ≤ ρ := by omega
  have hρR1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := sub_pos.mpr hp1
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hR0 : 0 < C.R := C.hR_pos
  have hJsp4 : 4 ≤ C.Jsp := C.hJsp
  have hH6 : 6 ≤ C.H := C.hH
  have hJf6 : 6 ≤ C.Jf := hH6.trans C.hJf
  -- 1. Gaussian `L²` bound from `cutresv6_small_statement'` with `j = 0`, `H = H' + 2`
  obtain ⟨_, _, βsm, _, _, hβsm1, hsm⟩ :=
    hsmall hν1 hν2 hρ hρν hχ M₀ Ng Nδ Nn Ngi Cstar CF S0 Ccap (H' + 2) 0
      hCstar hCF hS0 hCcap (by linarith only [hH'])
  -- 2. Reference profile, hot tail, and chart-B asymptotics
  obtain ⟨βF, hβF1, hF⟩ := refA_facts_eventually
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA_asm, hA_asm⟩ := asm_facts canonColdFamily
  set B_hot : ℝ := C.H + H' + 10
  have hB_hot_pos : 0 < B_hot := by dsimp only [B_hot]; linarith only [hH6, hH']
  obtain ⟨βhot, hhot⟩ := hot_profile_family canonColdFamily hB_hot_pos
  obtain ⟨βfdot, hfdot⟩ := hot_fdot_family canonColdFamily hB_hot_pos
  obtain ⟨βFu, _, hF_up⟩ := Dyn.V.profF_global_upper
  obtain ⟨βT, hT_shape⟩ := thermal_shapes canonColdFamily
  obtain ⟨_, hχ_ge, Cχ, hCχ_pos, hχ_d⟩ := isPhysCutoff_deriv_bounds hR0 hχ
  -- Exponent `γ > 0` for annulus suppression `Ξ^{-γ}`
  set γ : ℝ := min (C.Jsp + 1 - m1) 1
  have hγ_pos : 0 < γ := lt_min (by linarith only [hm1_lt]) one_pos
  have hγ_le1 : γ ≤ 1 := min_le_right _ _
  have hγ_lem : γ ≤ C.Jsp + 1 - m1 := min_le_left _ _
  -- Choose `A_pow > 0` large enough that `P^{A_pow * γ}` beats every `P` power in the annulus
  set A_pow : ℝ := (|m| + C.H + H' + 20) / γ
  have hA_pow_pos : 0 < A_pow := by dsimp only [A_pow]; positivity
  -- Thresholds for:
  -- (a) `Ng * Δ ≤ 1/4` and `2 * (max 2 Ccap)^{ρ - 1} * Nδ * Δ ≤ 1`
  set Ccap2 : ℝ := max 2 Ccap
  have hCcap2_ge2 : 2 ≤ Ccap2 := le_max_left _ _
  set Ccap_fac : ℝ := max 1 (2 * Ccap2 ^ (ρ - 1))
  have hCcap_fac_pos : 0 < Ccap_fac := lt_of_lt_of_le one_pos (le_max_left _ _)
  let Q_sm : PosPoly := (Ng.add Nδ).mul M₀
  obtain ⟨βQsm, _, hQsm⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_sm hpm1
    (show (0 : ℝ) < 1 / (8 * Ccap_fac) by positivity)
  -- (b) `B - calW β ≥ 4 * A_pow * (3 * a) + 2 * |log C.R| + 20` and `B ≥ 2 * (10 + 4 * a)`
  -- Use `cB * β^p ≤ B`, `calW β ≤ 4 * a`, and `posPoly_refA_mul_rpow_neg_le`!
  set cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcB_pos : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  let Q_B : PosPoly := PosPoly.linear (2 * |Real.log C.R| + 100) (12 * A_pow + 20)
    (by positivity) (by positivity)
  obtain ⟨βQB, _, hQB⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_B hpm1 (show (0 : ℝ) < cB / 4 by positivity)
  -- (c) Polynomial in `a` vs `P^2` (for annulus and far-reference constants)
  set C_ann : ℝ := 100 * (Cχ + 1) * (C.R ^ 2 + C.R + 1) * (CF + Cstar + 10) * (3 : ℝ) ^ m1 + 1000000
  have hC_ann_pos : 0 < C_ann := by dsimp only [C_ann]; positivity
  let Q_ann : PosPoly := (PosPoly.const C_ann hC_ann_pos).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).mul
      (Ngrad.add (Nn.add (Ng.add (PosPoly.const 10 (by norm_num))))))
  obtain ⟨βQann, hβQann⟩ := eventually_atTop.mp
    ((posPoly_refA_mul_exp_neg_tendsto_zero Q_ann hν (show (0 : ℝ) < 1 / 2 by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))
  -- (d) `(6 * a + |innerC0| + (20 * B_hot + C.Kh) * (3 * a)) / P < 1/2` (so `aR + 20 B_hot log P / P ≤ 2` and `bh ≤ 2`)
  have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
  have hcut_lim : Tendsto (fun β => (6 * refA ν β + |innerC0| + (20 * B_hot + C.Kh) * (3 * refA ν β)) / refP ν β) atTop (𝓝 0) := by
    have h1 := posPoly_refA_mul_exp_neg_tendsto_zero
      (PosPoly.linear (|innerC0| + 1) (6 + 3 * (20 * B_hot + C.Kh)) (by positivity) (by positivity))
      hν (show (0 : ℝ) < 1 / 2 by norm_num)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
      have ha_pos : 0 < refA ν β := by linarith only [hFb.1]
      have hP_pos : 0 < refP ν β := by linarith only [hFb.2.2.2.1]
      positivity
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
      have ha_pos : 0 < refA ν β := by linarith only [hFb.1]
      have hP_ge : Real.exp (refA ν β / 2) ≤ refP ν β := hFb.2.2.2.2.2.2.1
      rw [div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hP_ge)]
      let L_hc : PosPoly := PosPoly.linear (|innerC0| + 1) (6 + 3 * (20 * B_hot + C.Kh)) (by positivity) (by positivity)
      have hlin : 6 * refA ν β + |innerC0| + (20 * B_hot + C.Kh) * (3 * refA ν β) ≤ L_hc.eval (refA ν β) := by
        dsimp only [L_hc]; simp [PosPoly.linear, PosPoly.eval, Finset.sum_range_succ]; linarith only []
      have hexp : Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc 6 * refA ν β + |innerC0| + (20 * B_hot + C.Kh) * (3 * refA ν β)
          ≤ L_hc.eval (refA ν β) * 1 := by rw [mul_one]; exact hlin
        _ = L_hc.eval (refA ν β) * (Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2)) := by rw [hexp]
        _ = (L_hc.eval (refA ν β) * Real.exp (-(1 / 2 * refA ν β))) * Real.exp (refA ν β / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hP_ge (mul_nonneg (L_hc.eval_nonneg ha_pos.le) (Real.exp_pos _).le)
  obtain ⟨βhcut, hβhcut⟩ := eventually_atTop.mp (hcut_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set βstar : ℝ := max (max (max (max βsm βF) (max βZ βA_asm)) (max (max βhot βfdot) (max βFu βQsm)))
    (max (max βQB βQann) (max (max βhcut βT) (max (300 * C.R + 10) 10)))
  have hβstar_gt1 : 1 < βstar := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hβsm_le : βsm ≤ βstar := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hβF_le : βF ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hβZ_le : βZ ≤ βstar := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hβA_le : βA_asm ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hβhot_le : βhot ≤ βstar := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hβfdot_le : βfdot ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hβFu_le : βFu ≤ βstar := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hβQsm_le : βQsm ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hβQB_le : βQB ≤ βstar := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hβQann_le : βQann ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hβhcut_le : βhcut ≤ βstar := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hβT_le : βT ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hβR_le : 300 * C.R + 10 ≤ βstar := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨βstar, hβstar_gt1, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hExt hgi1 hgi2 hgi3 s hs => ?_⟩
  have hβ_ge : βstar ≤ y.β s :=
    le_trans hβ₀ (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 hs)
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set P := refP ν β
  set B := ys.B ρ
  set μ := refMu ν β
  set Δ := deltaScale M₀ ρ a β
  set δ := Nδ.eval a * Δ
  set Xi := ys.Xi ρ C.R
  have hFs := hF β (hβF_le.trans hβ_ge) ν hν
  have ha5 : 50000 ≤ a := hFs.1
  have ha_pos : 0 < a := by linarith only [ha5]
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hFs.2.2.2.1
  have hP_pos : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hβ_pos : 0 < β := lt_trans zero_lt_one (hctx.β_gt_one s hs)
  have hβ_ge10 : 10 ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβ_ge
  have hH1s := hH1 s hs
  obtain ⟨⟨_, _⟩, _, hN3, _, _⟩ := (hH2 s hs).1
  have hTcap := (hH2 s hs).2.1
  obtain ⟨_, hExt_hot, hExt_Fcap, hExt_grad⟩ := hExt s hs
  -- **Step 1: Gaussian bound from `cutresv6_small_statement'`**
  have hsm_s := hsm F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ (hβsm_le.trans hβ₀) hH1 hH2
    (fun t ht => let ⟨a1, a2, a3, _⟩ := hExt t ht; ⟨a1, a2, a3⟩) hgi1 hgi2 hgi3 s hs
  have hG_bd : x2Norm a (y.cutResU' ν ρ χ F T (Icc s₀ S) s) (y.cutResV' ν ρ χ F T (Icc s₀ S) s) ≤
      P ^ (-(H' + 1)) / 2 := by
    have h1 : x2Norm a (fun x => (1 + x) ^ 0 * y.cutResU' ν ρ χ F T (Icc s₀ S) s x)
        (fun x => (1 + x) ^ 0 * y.cutResV' ν ρ χ F T (Icc s₀ S) s x) ≤ P ^ (-(H' + 2)) :=
      hsm_s.2.2.2.1.trans hsm_s.2.2.2.2
    simp only [pow_zero, one_mul] at h1
    have h2 : P ^ (-(H' + 2)) ≤ P ^ (-(H' + 1)) / 2 := by
      have heq : P ^ (-(H' + 2)) = P ^ (-(H' + 1)) / P := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hP_pos]; congr 1; ring
      rw [heq]; exact div_le_div_of_nonneg_left (Real.rpow_nonneg hP_pos.le _) two_pos (by linarith only [hP8])
    exact h1.trans h2
  -- **Step 2: Smallness of `Δ`, `δ`, `|h|`, `|c|`, and huge lower bound `P ^ A_pow ≤ Xi` and `4 ≤ Xi`**
  have hQsm_s : (Ng.eval a + Nδ.eval a) * Δ ≤ 1 / (8 * Ccap_fac) := by
    have h := hQsm ν hν β (hβQsm_le.trans hβ_ge)
    have hp : β ^ (-(pExp ρ - 1)) = β ^ (1 - pExp ρ) := by congr 1; ring
    rw [hp] at h
    have hev : Q_sm.eval a * β ^ (1 - pExp ρ) = (Ng.eval a + Nδ.eval a) * Δ := by
      dsimp only [Q_sm, Δ, deltaScale]; rw [PosPoly.eval_mul, PosPoly.eval_add]; ring
    rwa [hev] at h
  have hNg_Δ : Ng.eval a * Δ ≤ 1 / 8 := by
    have h1 : Ng.eval a * Δ ≤ (Ng.eval a + Nδ.eval a) * Δ := by
      have : 0 ≤ Nδ.eval a * Δ := by
        unfold Δ deltaScale; exact mul_nonneg (Nδ.eval_nonneg ha_pos.le)
          (mul_nonneg (M₀.eval_nonneg ha_pos.le) (Real.rpow_nonneg hβ_pos.le _))
      linarith only [this]
    have h2 : 1 / (8 * Ccap_fac) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [le_max_left (1 : ℝ) (2 * Ccap2 ^ (ρ - 1))])
    linarith only [h1, hQsm_s, h2]
  have hNδ_Δ : δ ≤ 1 / (8 * Ccap_fac) := by
    have h1 : δ ≤ (Ng.eval a + Nδ.eval a) * Δ := by
      have : 0 ≤ Ng.eval a * Δ := by
        unfold Δ deltaScale; exact mul_nonneg (Ng.eval_nonneg ha_pos.le)
          (mul_nonneg (M₀.eval_nonneg ha_pos.le) (Real.rpow_nonneg hβ_pos.le _))
      dsimp only [δ]; linarith only [this]
    linarith only [h1, hQsm_s]
  have hδ_le1 : δ ≤ 1 := hNδ_Δ.trans ((div_le_one (by positivity)).mpr
    (by linarith only [le_max_left (1 : ℝ) (2 * Ccap2 ^ (ρ - 1))]))
  have hCcap2_δ : 2 * Ccap2 ^ (ρ - 1) * δ ≤ 1 := by
    have hle : 2 * Ccap2 ^ (ρ - 1) ≤ Ccap_fac := le_max_right _ _
    have hδ_nn : 0 ≤ δ := by
      unfold δ Δ deltaScale
      exact mul_nonneg (Nδ.eval_nonneg ha_pos.le) (mul_nonneg (M₀.eval_nonneg ha_pos.le) (Real.rpow_nonneg hβ_pos.le _))
    calc 2 * Ccap2 ^ (ρ - 1) * δ ≤ Ccap_fac * (1 / (8 * Ccap_fac)) := mul_le_mul hle hNδ_Δ hδ_nn hCcap_fac_pos.le
      _ = 1 / 8 := by field_simp [hCcap_fac_pos.ne']
      _ ≤ 1 := by norm_num
  have hbc_le : |ys.b| + |y.h s| + |y.cVelOn ν (Icc s₀ S) s| ≤ 1 / 8 :=
    (show |ys.b| + |y.h s| + |y.cVelOn ν (Icc s₀ S) s| ≤ Ng.eval a * Δ from hH1s.2.2.2.2).trans hNg_Δ
  have hh_abs : |y.h s| ≤ 1 / 8 := by linarith only [hbc_le, abs_nonneg ys.b, abs_nonneg (y.cVelOn ν (Icc s₀ S) s)]
  have hc_abs : |y.cVelOn ν (Icc s₀ S) s| ≤ 1 / 8 := by linarith only [hbc_le, abs_nonneg ys.b, abs_nonneg (y.h s)]
  have hb_abs : |ys.b| ≤ 1 / 8 := by linarith only [hbc_le, abs_nonneg (y.h s), abs_nonneg (y.cVelOn ν (Icc s₀ S) s)]
  have hlogP_le : Real.log P ≤ 3 * a := by
    have h1 : P ≤ 2 * β * a := hFs.2.2.2.2.2.1
    have h2 : 2 * β * a ≤ Real.exp (3 * a) := by
      have hβ_exp : β ≤ Real.exp a := by
        have := Real.exp_le_exp.mpr hFs.2.2.1; rwa [Real.exp_log hβ_pos] at this
      have h2a_exp : 2 * a ≤ Real.exp (2 * a) := by linarith only [Real.add_one_le_exp (2 * a)]
      calc 2 * β * a = (2 * a) * β := by ring
        _ ≤ Real.exp (2 * a) * Real.exp a := mul_le_mul h2a_exp hβ_exp hβ_pos.le (Real.exp_pos _).le
        _ = Real.exp (3 * a) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.log_le_log hP_pos (h1.trans h2)
    rwa [Real.log_exp] at h3
  have hB_lo : cB * β ^ pExp ρ ≤ B := by
    have hb : (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ B :=
      (Dyn.V.chartB_bounds hρ C.hKminus_pos hH1s.1 hH1s.2.1 hβ_pos).1
    have heq : (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ = cB * β ^ pExp ρ := by
      dsimp only [cB]
      rw [Real.div_rpow hβ_pos.le (mul_pos hρ0 hKp0).le, Real.rpow_neg (mul_pos hρ0 hKp0).le]; ring
    exact heq.symm.le.trans hb
  have hQB_s : 2 * |Real.log C.R| + 100 + (12 * A_pow + 20) * a ≤ B / 4 := by
    have h1 := hQB ν hν β (hβQB_le.trans hβ_ge)
    have hpow_mul : β ^ (-(pExp ρ - 1)) * β ^ pExp ρ = β := by
      rw [← Real.rpow_add hβ_pos]; ring_nf; exact Real.rpow_one β
    have h2 : Q_B.eval a * β ≤ (cB / 4) * β ^ pExp ρ := by
      calc Q_B.eval a * β = (Q_B.eval a * β ^ (-(pExp ρ - 1))) * β ^ pExp ρ := by rw [mul_assoc, hpow_mul]
        _ ≤ (cB / 4) * β ^ pExp ρ := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβ_pos.le _)
    have h3 : Q_B.eval a ≤ Q_B.eval a * β := le_mul_of_one_le_right (Q_B.eval_nonneg ha_pos.le) (by linarith only [hβ_ge10])
    have hev : Q_B.eval a = 2 * |Real.log C.R| + 100 + (12 * A_pow + 20) * a := by
      dsimp only [Q_B]; simp [PosPoly.linear, PosPoly.eval, Finset.sum_range_succ]
    rw [← hev]; linarith only [h3, h2, hB_lo]
  have hB_pos : 0 < B := by nlinarith only [hQB_s, ha_pos, abs_nonneg (Real.log C.R), hA_pow_pos]
  have hcalW_le : calW β ≤ 4 * a := by
    unfold calW
    have hlogβ_pos : 0 < Real.log β := Real.log_pos (by linarith only [hβ_ge10])
    have hlog2 : Real.log (Real.log β) ≤ Real.log β := by
      have := Real.log_le_sub_one_of_pos hlogβ_pos; linarith only [this]
    have hloga : Real.log β ≤ a := hFs.2.2.1
    linarith only [hlog2, hloga]
  have hXi_pow : P ^ A_pow ≤ Xi ∧ 4 ≤ Xi := by
    unfold Xi ChartState.Xi ChartState.lam
    have h1 : Real.log P * A_pow + 10 ≤ (B - calW β) / 2 - y.h s + Real.log C.R := by
      have hAP : Real.log P * A_pow ≤ 3 * A_pow * a :=
        (mul_le_mul_of_nonneg_right hlogP_le hA_pow_pos.le).trans_eq (by ring)
      have hlogR : -|Real.log C.R| ≤ Real.log C.R := neg_abs_le _
      have hAa : 0 ≤ A_pow * a := mul_nonneg hA_pow_pos.le ha_pos.le
      linarith only [hQB_s, hcalW_le, hAP, hlogR, (abs_le.mp hh_abs).2, ha_pos, hAa, abs_nonneg (Real.log C.R)]
    have hXi_eq : C.R / Real.exp ((calW β - B) / 2 + y.h s) =
        Real.exp ((B - calW β) / 2 - y.h s + Real.log C.R) := by
      conv_rhs => rw [Real.exp_add, Real.exp_log hR0]
      rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]
      congr 2; ring
    change P ^ A_pow ≤ C.R / Real.exp ((calW β - B) / 2 + y.h s) ∧
      4 ≤ C.R / Real.exp ((calW β - B) / 2 + y.h s)
    rw [hXi_eq]
    refine ⟨?_, ?_⟩
    · rw [Real.rpow_def_of_pos hP_pos]
      exact Real.exp_le_exp.mpr (by linarith only [h1])
    · have h4 : 4 ≤ Real.exp (10 : ℝ) := by
        have := Real.add_one_le_exp (10 : ℝ); linarith only [this]
      have h0 : 0 ≤ Real.log P * A_pow := mul_nonneg (Real.log_nonneg hP1) hA_pow_pos.le
      exact h4.trans (Real.exp_le_exp.mpr (by linarith only [h1, h0]))
  -- **Step 3: Compact supremum on `Icc 0 3` vanishes (`S3 = 0`)**
  have hS3 : ∀ x ∈ Icc (0 : ℝ) 3,
      |y.cutResU' ν ρ χ F T (Icc s₀ S) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ S) s x| ≤ 0 := fun x hx => by
    have hlt : x < Xi := lt_of_le_of_lt hx.2 (by linarith only [hXi_pow.2])
    obtain ⟨h1, h2⟩ := cutRes_eq_zero_of_lt_Xi hχ hx.1 hlt
    rw [h1, h2, abs_zero, add_zero]
  -- **Step 4: Weighted tail bound `∀ x ≥ x(K_in), (1 + x)^{-Jsp} |cutResU' x| ≤ P^{-(H + H')} / 2`**
  -- First note `Q_ann.eval a * P^{-1} ≤ 1 / 16`
  have hQann_le : Q_ann.eval a / P ≤ 1 / 16 := by
    have h1 := hβQann β (hβQann_le.trans hβ_ge)
    have hexp_P : Real.exp (a / 2) ≤ P := hFs.2.2.2.2.2.2.1
    have hcancel : Real.exp (-(1 / 2 * a)) * Real.exp (a / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [div_le_iff₀ hP_pos]
    calc Q_ann.eval a = Q_ann.eval a * (Real.exp (-(1 / 2 * a)) * Real.exp (a / 2)) := by rw [hcancel, mul_one]
      _ = (Q_ann.eval a * Real.exp (-(1 / 2 * a))) * Real.exp (a / 2) := by ring
      _ ≤ (1 / 16) * P := mul_le_mul h1.le hexp_P (Real.exp_pos _).le (by norm_num)
  have hQann_eval : Q_ann.eval a = C_ann * ((1 + a) * (Ngrad.eval a + (Nn.eval a + (Ng.eval a + 10)))) := by
    dsimp only [Q_ann]
    simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_add]
    have : (PosPoly.linear 1 1 one_pos zero_le_one).eval a = 1 + a := by
      simp [PosPoly.linear, PosPoly.eval, Finset.sum_range_succ]
    rw [this]
  -- Hot cut `aR β (mZero ...) + 20 * B_hot * log P / P ≤ 2 < 4 ≤ Xi`
  have haR_le2 : aR β (mZero canonK canonK' β ν) + 20 * B_hot * Real.log P / P ≤ 2 := by
    obtain ⟨hy, hy0⟩ := hZ β (hβZ_le.trans hβ_ge) ν hν
    have F_asm := hA_asm β (hβA_le.trans hβ_ge) ν hν _ hy hy0
    have hRe : aR β (mZero canonK canonK' β ν) = 1 + (6 * Real.log β - innerC0) / P := by
      have h1 := F_asm.hηR
      change innerC0 + P * (aR β (mZero canonK canonK' β ν) - 1) = 6 * Real.log β at h1
      field_simp [hP_pos.ne']; linarith only [h1]
    rw [hRe]
    have h1 := hβhcut β (hβhcut_le.trans hβ_ge)
    have hnum : 6 * Real.log β - innerC0 + 20 * B_hot * Real.log P ≤
        6 * a + |innerC0| + (20 * B_hot + C.Kh) * (3 * a) := by
      have hlogβ : Real.log β ≤ a := hFs.2.2.1
      have hc0 : -innerC0 ≤ |innerC0| := neg_le_abs innerC0
      have h20 : 20 * B_hot * Real.log P ≤ (20 * B_hot + C.Kh) * (3 * a) := by
        have hA : 20 * B_hot * Real.log P ≤ 20 * B_hot * (3 * a) :=
          mul_le_mul_of_nonneg_left hlogP_le (by positivity)
        have hB : 0 ≤ C.Kh * (3 * a) := by positivity
        linarith only [hA, hB]
      linarith only [hlogβ, hc0, h20]
    have hsum : (6 * Real.log β - innerC0) / P + 20 * B_hot * Real.log P / P =
        (6 * Real.log β - innerC0 + 20 * B_hot * Real.log P) / P := (add_div _ _ _).symm
    rw [add_assoc, hsum]
    have hdiv := (div_le_div_of_nonneg_right hnum hP_pos.le).trans h1.le
    linarith only [hdiv]
  have hT_bd : ∀ x ≥ 1 + (C.Kin * Real.log P - innerC0) / P,
      (1 + x) ^ (-C.Jsp) * |y.cutResU' ν ρ χ F T (Icc s₀ S) s x| ≤ P ^ (-(C.H + H')) / 2 := by
    intro x hx_cut
    have hx_nn : 0 ≤ x := by
      have hKin_pos : 0 < C.Kin := lt_trans (lt_trans (by linarith only [C.hKf]) C.hK0)
        (lt_trans C.hK01 C.hKin_gt_K1)
      have hlogP_nn : 0 ≤ Real.log P := Real.log_nonneg hP1
      have hc0_le : |innerC0| / P ≤ 1 / 2 := by
        have h1 := hβhcut β (hβhcut_le.trans hβ_ge)
        have h2 : |innerC0| ≤ 6 * a + |innerC0| + (20 * B_hot + C.Kh) * (3 * a) := by
          have : 0 ≤ (20 * B_hot + C.Kh) * (3 * a) := by positivity
          linarith only [ha_pos, this]
        exact (div_le_div_of_nonneg_right h2 hP_pos.le).trans h1.le
      have h3 : -innerC0 / P ≥ -1 / 2 := by
        have : -innerC0 ≥ -|innerC0| := by linarith only [le_abs_self innerC0]
        have := div_le_div_of_nonneg_right this hP_pos.le
        rw [neg_div] at this; linarith only [this, hc0_le]
      have h4 : 0 ≤ C.Kin * Real.log P / P := by positivity
      have hsplit : (C.Kin * Real.log P - innerC0) / P = C.Kin * Real.log P / P + (-innerC0) / P := by ring
      rw [hsplit] at hx_cut; linarith only [hx_cut, h3, h4]
    by_cases hx_lt : x < Xi
    · rw [(cutRes_eq_zero_of_lt_Xi hχ hx_nn hx_lt).1, abs_zero, mul_zero]; positivity
    have hx_Xi : Xi ≤ x := le_of_not_gt hx_lt
    have hx4 : 4 ≤ x := hXi_pow.2.trans hx_Xi
    have hx1 : 1 ≤ x := by linarith only [hx4]
    have hx0 : 0 < 1 + x := by linarith only [hx4]
    have hXi_pos : 0 < Xi := by linarith only [hXi_pow.2]
    have hXi1 : 1 ≤ Xi := by linarith only [hXi_pow.2]
    have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
    have hlam_eq : ys.lam ρ = C.R / Xi := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
    -- Bound the 4 pieces of `cutResU'` separately:
    -- **Piece A: Far reference term `-(1 - χ) (c F_a + 2 μ b F_0 + e (F_0 - Sdot_u))` (all `x ≥ Xi`)**
    have hFar_ref : (1 + x) ^ (-C.Jsp) *
        |(1 - χ (ys.lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) s * refFaU ν β x +
          2 * μ * ys.b * refF0U ν β x + ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x))| ≤
        P ^ (-(C.H + H')) / 4 := by
      have hx_hot : aR β (mZero canonK canonK' β ν) + 20 * B_hot * Real.log P / P ≤ x :=
        haR_le2.trans (by linarith only [hx4])
      obtain ⟨hμa, hhot_all⟩ := hhot β (hβhot_le.trans hβ_ge) ν hν
      obtain ⟨hf_hot, hxf'_hot, _, _⟩ := hhot_all x hx_hot
      obtain ⟨fd, hfd, _, hffdot⟩ := hfdot β (hβfdot_le.trans hβ_ge) ν hν x hx_hot
      have hμa_nn : 0 ≤ μ / a := div_nonneg hFs.2.2.2.2.2.2.2.1.le ha_pos.le
      have hf_eq : refF0U ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
        unfold refF0U profF; rw [abs_of_nonneg hx_nn]
      have hFa_eq : |refFaU ν β x| = |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
        unfold refFaU profF'; simp [hx_nn]
      have hSdot_eq : refF0U ν β x - refSdotU ν β x =
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) x - β * fd := by
        rw [hf_eq]; unfold refSdotU refDot
        have hfun : (fun β' => profF ν β' x) = fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x :=
          funext fun β' => by unfold profF; rw [abs_of_nonneg hx_nn]
        rw [hfun, hfd.deriv]
      have hμa' : μ / a ≤ 1 / 4 := hμa
      have hpow_le : (1 + x) ^ (1 + μ / a) ≤ (1 + x) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx4]) (by linarith only [hμa'])
      have hpow_le0 : (1 + x) ^ (μ / a) ≤ (1 + x) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx4]) (by linarith only [hμa'])
      have hP_B : P ^ (-B_hot) ≤ P ^ (1 - B_hot) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [])
      have hF0_bd : |refF0U ν β x| ≤ P ^ (1 - B_hot) * (1 + x) ^ (5 / 2 : ℝ) := by
        unfold refF0U
        rw [abs_of_pos ((hF_up ν hν β (hβFu_le.trans hβ_ge)).1 x hx_nn).1,
          show profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x by
            unfold profF; rw [abs_of_nonneg hx_nn]]
        exact hf_hot.trans (mul_le_mul hP_B hpow_le0 (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hP_pos.le _))
      have hFa_bd : |refFaU ν β x| ≤ 5 * P ^ (2 - B_hot) * (1 + x) ^ (5 / 2 : ℝ) := by
        rw [hFa_eq]
        have hPB2 : P * P ^ (-B_hot) = P ^ (1 - B_hot) := by
          conv_lhs => arg 1; rw [← Real.rpow_one P]
          rw [← Real.rpow_add hP_pos, sub_eq_add_neg]
        have h1 : 5 * P * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤
            5 * P ^ (1 - B_hot) * (1 + x) ^ (5 / 2 : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_left (hf_hot.trans
            (mul_le_mul_of_nonneg_left hpow_le0 (Real.rpow_nonneg hP_pos.le _))) (by positivity : 0 ≤ 5 * P)
          calc 5 * P * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x
              ≤ 5 * P * (P ^ (-B_hot) * (1 + x) ^ (5 / 2 : ℝ)) := h2
            _ = 5 * (P * P ^ (-B_hot)) * (1 + x) ^ (5 / 2 : ℝ) := by ring
            _ = 5 * P ^ (1 - B_hot) * (1 + x) ^ (5 / 2 : ℝ) := by rw [hPB2]
        have hP12 : P ^ (1 - B_hot) ≤ P ^ (2 - B_hot) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [])
        exact hxf'_hot.trans (h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hP12 (by norm_num)) (Real.rpow_nonneg hx0.le _)))
      have hSd_bd : |refF0U ν β x - refSdotU ν β x| ≤ 200000 * P ^ (1 - B_hot) * (1 + x) ^ (5 / 2 : ℝ) := by
        rw [hSdot_eq]
        exact hffdot.trans (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by norm_num) (Real.rpow_nonneg hP_pos.le _)))
      have h1mχ : |1 - χ (ys.lam ρ * x)| ≤ 1 := by
        obtain ⟨h0, h1⟩ := hχ.2.2.1 (ys.lam ρ * x)
        rw [abs_of_nonneg (by linarith only [h1])]; linarith only [h0]
      have he_le : |ys.speedE ν ρ| ≤ Ng.eval a := by
        rw [abs_of_nonneg hH1s.2.2.1]
        have h1 : β ^ (-pExp ρ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hβ_ge10]) (by linarith only [hp1])
        exact hH1s.2.2.2.1.trans ((mul_le_mul_of_nonneg_left h1 (Ng.eval_nonneg ha_pos.le)).trans_eq (mul_one _))
      have hμ_le_a : μ ≤ a := by
        have : μ / a ≤ 1 / 4 := hμa; have := (div_le_iff₀ ha_pos).mp this; linarith only [this, ha_pos]
      have hP12 : P ^ (1 - B_hot) ≤ P ^ (2 - B_hot) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [])
      have hinner : |y.cVelOn ν (Icc s₀ S) s * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
          ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)| ≤
          (200000 * (Ng.eval a + a + 1)) * P ^ (2 - B_hot) * (1 + x) ^ (5 / 2 : ℝ) := by
        have ht1 : |y.cVelOn ν (Icc s₀ S) s * refFaU ν β x| ≤ 5 * P ^ (2 - B_hot) * (1 + x) ^ (5 / 2 : ℝ) := by
          rw [abs_mul]
          have h1 := mul_le_mul (hc_abs.trans (by norm_num : (1 / 8 : ℝ) ≤ 1)) hFa_bd (abs_nonneg _) zero_le_one
          linarith only [h1]
        have ht2 : |2 * μ * ys.b * refF0U ν β x| ≤ a * P ^ (2 - B_hot) * (1 + x) ^ (5 / 2 : ℝ) := by
          rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hFs.2.2.2.2.2.2.2.1]
          have h2μb : 2 * μ * |ys.b| ≤ a := by nlinarith only [hμ_le_a, hb_abs, hFs.2.2.2.2.2.2.2.1]
          have h1 := mul_le_mul h2μb (hF0_bd.trans (mul_le_mul_of_nonneg_right hP12 (Real.rpow_nonneg hx0.le _)))
            (abs_nonneg _) ha_pos.le
          linarith only [h1]
        have ht3 : |ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)| ≤
            200000 * Ng.eval a * P ^ (2 - B_hot) * (1 + x) ^ (5 / 2 : ℝ) := by
          rw [abs_mul]
          have h1 := mul_le_mul he_le (hSd_bd.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hP12 (by norm_num)) (Real.rpow_nonneg hx0.le _)))
            (abs_nonneg _) (Ng.eval_nonneg ha_pos.le)
          linarith only [h1]
        have htri : |y.cVelOn ν (Icc s₀ S) s * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
            ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)| ≤
            |y.cVelOn ν (Icc s₀ S) s * refFaU ν β x| + |2 * μ * ys.b * refF0U ν β x| +
            |ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have hnn : 0 ≤ P ^ (2 - B_hot) * (1 + x) ^ (5 / 2 : ℝ) :=
          mul_nonneg (Real.rpow_nonneg hP_pos.le _) (Real.rpow_nonneg hx0.le _)
        have hcoef : 5 + a + 200000 * Ng.eval a ≤ 200000 * (Ng.eval a + a + 1) := by
          have := Ng.eval_nonneg ha_pos.le; linarith only [this, ha1]
        have h4 := mul_le_mul_of_nonneg_right hcoef hnn
        linarith only [htri, ht1, ht2, ht3, h4]
      have hcoef_Q : 200000 * (Ng.eval a + a + 1) ≤ Q_ann.eval a := by
        rw [hQann_eval]
        have h1 : 1000000 ≤ C_ann := by dsimp only [C_ann]; linarith only [show 0 ≤ 100 * (Cχ + 1) * (C.R ^ 2 + C.R + 1) * (CF + Cstar + 10) * (3 : ℝ) ^ m1 by positivity]
        have h2 : Ng.eval a + a + 1 ≤ (1 + a) * (Ngrad.eval a + (Nn.eval a + (Ng.eval a + 10))) := by
          have := Ngrad.eval_nonneg ha_pos.le; have := Nn.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le
          nlinarith only [this, ha1, Ngrad.eval_nonneg ha_pos.le, Nn.eval_nonneg ha_pos.le]
        have hnn : 0 ≤ (1 + a) * (Ngrad.eval a + (Nn.eval a + (Ng.eval a + 10))) := by
          have := Ngrad.eval_nonneg ha_pos.le; have := Nn.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; positivity
        nlinarith only [h1, h2, hnn]
      have hQ_P : Q_ann.eval a * P ^ (2 - B_hot) ≤ P ^ (-(C.H + H')) / 4 := by
        have hP_split : P * P ^ (2 - B_hot) ≤ P ^ (-(C.H + H')) := by
          conv_lhs => arg 1; rw [← Real.rpow_one P]
          rw [← Real.rpow_add hP_pos]
          exact Real.rpow_le_rpow_of_exponent_le hP1 (by dsimp only [B_hot]; linarith only [])
        calc Q_ann.eval a * P ^ (2 - B_hot)
            = (Q_ann.eval a / P) * (P * P ^ (2 - B_hot)) := by field_simp [hP_pos.ne']
          _ ≤ (1 / 16) * P ^ (-(C.H + H')) := mul_le_mul hQann_le hP_split (by positivity) (by norm_num)
          _ ≤ P ^ (-(C.H + H')) / 4 := by linarith only [Real.rpow_nonneg hP_pos.le (-(C.H + H'))]
      rw [abs_mul]
      have hfw := cut_far_weight hx_nn (by linarith only [hJsp4] : 5 / 2 ≤ C.Jsp)
        (mul_nonneg (Q_ann.eval_nonneg ha_pos.le) (Real.rpow_nonneg hP_pos.le (2 - B_hot)))
      calc (1 + x) ^ (-C.Jsp) * (|1 - χ (ys.lam ρ * x)| *
              |y.cVelOn ν (Icc s₀ S) s * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
                ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)|)
          ≤ (1 + x) ^ (-C.Jsp) * (1 * (Q_ann.eval a * P ^ (2 - B_hot) * (1 + x) ^ (5 / 2 : ℝ))) := by
            gcongr
            exact hinner.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_Q
              (Real.rpow_nonneg hP_pos.le _)) (Real.rpow_nonneg hx0.le _))
        _ = (1 + x) ^ (-C.Jsp) * ((Q_ann.eval a * P ^ (2 - B_hot)) * (1 + x) ^ (5 / 2 : ℝ)) := by ring
        _ ≤ Q_ann.eval a * P ^ (2 - B_hot) := hfw
        _ ≤ P ^ (-(C.H + H')) / 4 := hQ_P
    -- If `2 * Xi ≤ x`, ALL other pieces vanish (`χ = χ' = χ'' = 0`, `Vu = Vv = 0`)!
    by_cases hx_far : 2 * Xi ≤ x
    · have hge2R : 2 * C.R ≤ |ys.lam ρ * x| := by
        rw [abs_of_nonneg (mul_nonneg hlam_pos.le hx_nn), hlam_eq]
        have := mul_le_mul_of_nonneg_left hx_far (div_pos hR0 hXi_pos).le
        field_simp [hXi_pos.ne'] at this ⊢; linarith only [this]
      have hχ0 : χ (ys.lam ρ * x) = 0 := hχ.2.2.2.2 _ hge2R
      obtain ⟨hd1, hd2⟩ := hχ_ge _ hge2R
      have hVu0 : ys.cutVu ν ρ χ F x = 0 := by unfold ChartState.cutVu; rw [hχ0, zero_mul]
      have hVv0 : ys.cutVv ν ρ χ T x = 0 := by unfold ChartState.cutVv; rw [hχ0, zero_mul]
      have hN0 : nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x = 0 := by
        unfold nonlinExpOnlyU; rw [hVu0, hVv0]; simp
      have hcut_eq : y.cutResU' ν ρ χ F T (Icc s₀ S) s x =
          -((1 - χ (ys.lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) s * refFaU ν β x +
            2 * μ * ys.b * refF0U ν β x + ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x))) := by
        unfold ChartTraj.cutResU'; dsimp only
        rw [hχ0, hd1, hd2, hN0]
        change -(ν * (ys.lam ρ ^ 2 * 0 * ys.rawZu ν ρ F x + 2 * ys.lam ρ * 0 * deriv (ys.rawZu ν ρ F) x)) +
          (0 * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x - 0) +
          0 * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) -
          (1 - 0) * (y.cVelOn ν (Icc s₀ S) s * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
            ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)) =
          -((1 - 0) * (y.cVelOn ν (Icc s₀ S) s * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
            ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)))
        ring
      rw [hcut_eq, abs_neg]
      exact hFar_ref.trans (by linarith only [Real.rpow_nonneg hP_pos.le (-(C.H + H'))])
    -- **Annulus `Xi ≤ x ≤ 2 * Xi`**: bound commutator & nonlinear/law-rem cutoff difference!
    have hx_2Xi : x ≤ 2 * Xi := le_of_not_ge hx_far
    -- Commutator `|ν (λ² χ'' Zu + 2 λ χ' deriv Zu)|`
    have hComm : (1 + x) ^ (-C.Jsp) *
        |-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
          2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))| ≤
        P ^ (-(C.H + H')) / 8 := by
      have hZu_bd : |ys.rawZu ν ρ F x| ≤ (CF + 2) * P * (1 + x) := by
        have hF1 : 0 ≤ ys.q * ν * F (y.τ s) (ys.lam ρ * x) :=
          mul_nonneg (mul_nonneg (hctx.q_pos hs).le (by linarith only [hν1]))
            (hctx.nonneg_F (y.τ s) (hctx.τ_mem s hs) _)
        have hF2 : ys.q * ν * F (y.τ s) (ys.lam ρ * x) ≤ CF * β := hExt_Fcap (ys.lam ρ * x)
        obtain ⟨hf0, hfle⟩ := (hF_up ν hν β (hβFu_le.trans hβ_ge)).1 x hx_nn
        have h1x_4 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
          conv_rhs => rw [← Real.rpow_one (1 + x)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx4]) (by norm_num)
        have h1 : |ys.rawZu ν ρ F x| ≤ CF * β + 2 * β * (1 + x) := by
          unfold ChartState.rawZu
          calc |ys.q * ν * F (y.τ s) (ys.lam ρ * x) - profF ν β x|
              ≤ |ys.q * ν * F (y.τ s) (ys.lam ρ * x)| + |profF ν β x| := abs_sub _ _
            _ = ys.q * ν * F (y.τ s) (ys.lam ρ * x) + profF ν β x := by
                rw [abs_of_nonneg hF1, abs_of_pos hf0]
            _ ≤ CF * β + 2 * β * (1 + x) ^ (1 / 4 : ℝ) := add_le_add hF2 hfle
            _ ≤ CF * β + 2 * β * (1 + x) := by
                have := mul_le_mul_of_nonneg_left h1x_4 (by positivity : 0 ≤ 2 * β); linarith only [this]
        have h2 : CF * β + 2 * β * (1 + x) ≤ (CF + 2) * P * (1 + x) := by
          have hβP : β ≤ P := hFs.2.2.2.2.1
          have h2a : β ≤ P * (1 + x) := by nlinarith only [hβ_pos, hβP, hx4]
          have h2b : CF * β ≤ CF * (P * (1 + x)) := mul_le_mul_of_nonneg_left h2a hCF.le
          have h2c : 2 * β * (1 + x) ≤ 2 * P * (1 + x) := by nlinarith only [hβP, hx4]
          linarith only [h2b, h2c]
        exact h1.trans h2
      have hdZu_bd : |deriv (ys.rawZu ν ρ F) x| ≤ Ngrad.eval a * P ^ m * (1 + x) ^ m1 :=
        hExt_grad x ⟨hx_Xi, hx_2Xi⟩
      obtain ⟨hd1_bd, hd2_bd⟩ := hχ_d (ys.lam ρ * x)
      have hterm_bd : |-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
          2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))| ≤
          Cχ * C.R ^ 2 * (CF + 2) * P * (1 + x) / Xi ^ 2 +
          2 * Cχ * C.R * Ngrad.eval a * P ^ m * (1 + x) ^ m1 / Xi := by
        rw [abs_neg, abs_mul, abs_of_pos (by linarith only [hν1] : 0 < ν)]
        have hν_le1 : ν ≤ 1 := hν2.le
        have h1 : |ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x| ≤
            Cχ * C.R ^ 2 * (CF + 2) * P * (1 + x) / Xi ^ 2 := by
          have hlam2 : |ys.lam ρ ^ 2| = C.R ^ 2 / Xi ^ 2 := by
            rw [abs_of_pos (sq_pos_of_pos hlam_pos), hlam_eq, div_pow]
          rw [abs_mul, abs_mul, hlam2]
          have hA := mul_le_mul hd2_bd hZu_bd (abs_nonneg _) hCχ_pos.le
          calc C.R ^ 2 / Xi ^ 2 * |deriv (deriv χ) (ys.lam ρ * x)| * |ys.rawZu ν ρ F x|
              = C.R ^ 2 / Xi ^ 2 * (|deriv (deriv χ) (ys.lam ρ * x)| * |ys.rawZu ν ρ F x|) := by ring
            _ ≤ C.R ^ 2 / Xi ^ 2 * (Cχ * ((CF + 2) * P * (1 + x))) :=
                mul_le_mul_of_nonneg_left hA (div_nonneg (sq_nonneg C.R) (sq_nonneg Xi))
            _ = Cχ * C.R ^ 2 * (CF + 2) * P * (1 + x) / Xi ^ 2 := by ring
        have h2 : |2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x| ≤
            2 * Cχ * C.R * Ngrad.eval a * P ^ m * (1 + x) ^ m1 / Xi := by
          have hlam1 : |ys.lam ρ| = C.R / Xi := by rw [abs_of_pos hlam_pos, hlam_eq]
          rw [abs_mul, abs_mul, abs_mul, abs_two, hlam1]
          have hA := mul_le_mul hd1_bd hdZu_bd (abs_nonneg _) hCχ_pos.le
          calc 2 * (C.R / Xi) * |deriv χ (ys.lam ρ * x)| * |deriv (ys.rawZu ν ρ F) x|
              = 2 * (C.R / Xi) * (|deriv χ (ys.lam ρ * x)| * |deriv (ys.rawZu ν ρ F) x|) := by ring
            _ ≤ 2 * (C.R / Xi) * (Cχ * (Ngrad.eval a * P ^ m * (1 + x) ^ m1)) :=
                mul_le_mul_of_nonneg_left hA (by positivity)
            _ = 2 * Cχ * C.R * Ngrad.eval a * P ^ m * (1 + x) ^ m1 / Xi := by ring
        have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
        have hnn : 0 ≤ Cχ * C.R ^ 2 * (CF + 2) * P * (1 + x) / Xi ^ 2 +
            2 * Cχ * C.R * Ngrad.eval a * P ^ m * (1 + x) ^ m1 / Xi := by
          have := Ngrad.eval_nonneg ha_pos.le
          have := Real.rpow_nonneg hP_pos.le m
          have := Real.rpow_nonneg hx0.le m1; positivity
        exact (mul_le_mul hν_le1 htri (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h1x_3Xi : 1 + x ≤ 3 * Xi := by linarith only [hx_2Xi, hXi1]
      have hXi_pow_m : Xi ^ (-γ) ≤ P ^ (-(|m| + C.H + H' + 20)) := by
        have h1 := cut_power_small hP1 hXi_pow.1 hγ_pos.le
        have h2 : A_pow * γ = |m| + C.H + H' + 20 := by
          dsimp only [A_pow]; exact div_mul_cancel₀ _ hγ_pos.ne'
        rwa [h2] at h1
      have hw1 : (1 + x) ^ (-C.Jsp) * ((1 + x) / Xi ^ 2) ≤ 3 * Xi ^ (-γ) := by
        have h1 : (1 + x) ^ (-C.Jsp) * (1 + x) = (1 + x) ^ (1 - C.Jsp) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (1 + x)]
          rw [← Real.rpow_add hx0]; congr 1; ring
        have h2 : (1 + x) ^ (1 - C.Jsp) ≤ Xi ^ (1 - C.Jsp) :=
          Real.rpow_le_rpow_of_nonpos hXi_pos (by linarith only [hx_Xi]) (by linarith only [hJsp4])
        have h3 : Xi ^ (1 - C.Jsp) / Xi ^ 2 = Xi ^ (-(C.Jsp + 1)) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast Xi 2, ← Real.rpow_neg hXi_pos.le, ← Real.rpow_add hXi_pos]
          congr 1; ring
        have h4 : Xi ^ (-(C.Jsp + 1)) ≤ Xi ^ (-γ) :=
          Real.rpow_le_rpow_of_exponent_le hXi1 (by linarith only [hJsp4, hγ_le1])
        calc (1 + x) ^ (-C.Jsp) * ((1 + x) / Xi ^ 2)
            = ((1 + x) ^ (-C.Jsp) * (1 + x)) / Xi ^ 2 := by ring
          _ = (1 + x) ^ (1 - C.Jsp) / Xi ^ 2 := by rw [h1]
          _ ≤ Xi ^ (1 - C.Jsp) / Xi ^ 2 := div_le_div_of_nonneg_right h2 (sq_nonneg Xi)
          _ = Xi ^ (-(C.Jsp + 1)) := h3
          _ ≤ Xi ^ (-γ) := h4
          _ ≤ 3 * Xi ^ (-γ) := by linarith only [Real.rpow_nonneg hXi_pos.le (-γ)]
      have hw2 : (1 + x) ^ (-C.Jsp) * ((1 + x) ^ m1 / Xi) ≤ (3 : ℝ) ^ m1 * Xi ^ (-γ) := by
        have h1 : (1 + x) ^ (-C.Jsp) ≤ Xi ^ (-C.Jsp) :=
          Real.rpow_le_rpow_of_nonpos hXi_pos (by linarith only [hx_Xi]) (by linarith only [hJsp4])
        have h2 : (1 + x) ^ m1 ≤ (3 : ℝ) ^ m1 * Xi ^ m1 := by
          rw [← Real.mul_rpow (by norm_num) hXi_pos.le]
          exact Real.rpow_le_rpow hx0.le h1x_3Xi hm1_nn
        have h3 : Xi ^ (-C.Jsp) * (Xi ^ m1 / Xi) = Xi ^ (-(C.Jsp + 1 - m1)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hXi_pos, ← Real.rpow_add hXi_pos]
          congr 1; ring
        have h4 : Xi ^ (-(C.Jsp + 1 - m1)) ≤ Xi ^ (-γ) :=
          Real.rpow_le_rpow_of_exponent_le hXi1 (by linarith only [hγ_lem])
        calc (1 + x) ^ (-C.Jsp) * ((1 + x) ^ m1 / Xi)
            ≤ Xi ^ (-C.Jsp) * ((3 : ℝ) ^ m1 * Xi ^ m1 / Xi) := by gcongr
          _ = (3 : ℝ) ^ m1 * (Xi ^ (-C.Jsp) * (Xi ^ m1 / Xi)) := by ring
          _ = (3 : ℝ) ^ m1 * Xi ^ (-(C.Jsp + 1 - m1)) := by rw [h3]
          _ ≤ (3 : ℝ) ^ m1 * Xi ^ (-γ) := mul_le_mul_of_nonneg_left h4 (by positivity)
      have hPm_le : P ^ m ≤ P ^ (|m| + 1) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [le_abs_self m])
      have hP1_le : P ≤ P ^ (|m| + 1) := by
        conv_lhs => rw [← Real.rpow_one P]
        exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [abs_nonneg m])
      have hcoef_Q2 : 3 * Cχ * C.R ^ 2 * (CF + 2) + 2 * (3 : ℝ) ^ m1 * Cχ * C.R * Ngrad.eval a ≤ Q_ann.eval a := by
        rw [hQann_eval]
        have h3m1 : (1 : ℝ) ≤ (3 : ℝ) ^ m1 := Real.one_le_rpow (by norm_num) hm1_nn
        have h1 : 3 * Cχ * C.R ^ 2 * (CF + 2) + 2 * (3 : ℝ) ^ m1 * Cχ * C.R * Ngrad.eval a ≤
            C_ann * (Ngrad.eval a + 10) := by
          have hC1 : 3 * Cχ * C.R ^ 2 * (CF + 2) ≤ C_ann := by
            dsimp only [C_ann]
            have hA : Cχ ≤ Cχ + 1 := by linarith only []
            have hB : C.R ^ 2 ≤ C.R ^ 2 + C.R + 1 := by linarith only [hR0]
            have hC' : CF + 2 ≤ CF + Cstar + 10 := by linarith only [hCstar]
            have hAB := mul_le_mul hA hB (sq_nonneg C.R) (by positivity)
            have hABC := mul_le_mul hAB hC' (by positivity) (by positivity)
            have hABCD := (hABC.trans (le_mul_of_one_le_right
              (by positivity : 0 ≤ (Cχ + 1) * (C.R ^ 2 + C.R + 1) * (CF + Cstar + 10)) h3m1))
            have hnn : 0 ≤ Cχ * C.R ^ 2 * (CF + 2) := by positivity
            linarith only [hABCD, hnn]
          have hC2 : 2 * (3 : ℝ) ^ m1 * Cχ * C.R ≤ C_ann := by
            dsimp only [C_ann]
            have hA : Cχ ≤ Cχ + 1 := by linarith only []
            have hB : C.R ≤ C.R ^ 2 + C.R + 1 := by nlinarith only [sq_nonneg C.R]
            have hC' : (1 : ℝ) ≤ CF + Cstar + 10 := by linarith only [hCF, hCstar]
            have hAB := mul_le_mul hA hB hR0.le (by positivity)
            have hABC := le_mul_of_one_le_right (by positivity : 0 ≤ (Cχ + 1) * (C.R ^ 2 + C.R + 1)) hC'
            have hABCD := mul_le_mul_of_nonneg_right (hAB.trans hABC) (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ m1)
            have hnn : 0 ≤ Cχ * C.R * (3 : ℝ) ^ m1 := by positivity
            linarith only [hABCD, hnn]
          have hNg_nn := Ngrad.eval_nonneg ha_pos.le
          nlinarith only [hC1, hC2, hNg_nn, hC_ann_pos]
        have h2 : Ngrad.eval a + 10 ≤ (1 + a) * (Ngrad.eval a + (Nn.eval a + (Ng.eval a + 10))) := by
          have := Ngrad.eval_nonneg ha_pos.le; have := Nn.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le
          nlinarith only [this, ha1, Ngrad.eval_nonneg ha_pos.le, Nn.eval_nonneg ha_pos.le]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_ann_pos.le)
      have hP_crush : Q_ann.eval a * P ^ (|m| + 1) * P ^ (-(|m| + C.H + H' + 20)) ≤ P ^ (-(C.H + H')) / 8 := by
        have hP_split : P * P ^ (|m| + 1) * P ^ (-(|m| + C.H + H' + 20)) ≤ P ^ (-(C.H + H')) := by
          conv_lhs => arg 1; arg 1; rw [← Real.rpow_one P]
          rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
          exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [])
        calc Q_ann.eval a * P ^ (|m| + 1) * P ^ (-(|m| + C.H + H' + 20))
            = (Q_ann.eval a / P) * (P * P ^ (|m| + 1) * P ^ (-(|m| + C.H + H' + 20))) := by field_simp [hP_pos.ne']
          _ ≤ (1 / 16) * P ^ (-(C.H + H')) := mul_le_mul hQann_le hP_split (by positivity) (by norm_num)
          _ ≤ P ^ (-(C.H + H')) / 8 := by linarith only [Real.rpow_nonneg hP_pos.le (-(C.H + H'))]
      calc (1 + x) ^ (-C.Jsp) *
              |-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
                2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))|
          ≤ (1 + x) ^ (-C.Jsp) * (Cχ * C.R ^ 2 * (CF + 2) * P * (1 + x) / Xi ^ 2 +
              2 * Cχ * C.R * Ngrad.eval a * P ^ m * (1 + x) ^ m1 / Xi) :=
            mul_le_mul_of_nonneg_left hterm_bd (Real.rpow_nonneg hx0.le _)
        _ = Cχ * C.R ^ 2 * (CF + 2) * P * ((1 + x) ^ (-C.Jsp) * ((1 + x) / Xi ^ 2)) +
            2 * Cχ * C.R * Ngrad.eval a * P ^ m * ((1 + x) ^ (-C.Jsp) * ((1 + x) ^ m1 / Xi)) := by ring
        _ ≤ Cχ * C.R ^ 2 * (CF + 2) * P * (3 * Xi ^ (-γ)) +
            2 * Cχ * C.R * Ngrad.eval a * P ^ m * ((3 : ℝ) ^ m1 * Xi ^ (-γ)) := by
            have := Ngrad.eval_nonneg ha_pos.le; have := Real.rpow_nonneg hP_pos.le m
            exact add_le_add (mul_le_mul_of_nonneg_left hw1 (by positivity))
              (mul_le_mul_of_nonneg_left hw2 (by positivity))
        _ ≤ (3 * Cχ * C.R ^ 2 * (CF + 2) + 2 * (3 : ℝ) ^ m1 * Cχ * C.R * Ngrad.eval a) *
              P ^ (|m| + 1) * Xi ^ (-γ) := by
            have ht1 : Cχ * C.R ^ 2 * (CF + 2) * P * (3 * Xi ^ (-γ)) ≤
                (3 * Cχ * C.R ^ 2 * (CF + 2)) * P ^ (|m| + 1) * Xi ^ (-γ) := by
              have := mul_le_mul_of_nonneg_left hP1_le (by positivity : 0 ≤ 3 * Cχ * C.R ^ 2 * (CF + 2))
              have := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hXi_pos.le (-γ))
              linarith only [this]
            have ht2 : 2 * Cχ * C.R * Ngrad.eval a * P ^ m * ((3 : ℝ) ^ m1 * Xi ^ (-γ)) ≤
                (2 * (3 : ℝ) ^ m1 * Cχ * C.R * Ngrad.eval a) * P ^ (|m| + 1) * Xi ^ (-γ) := by
              have hnn : 0 ≤ 2 * (3 : ℝ) ^ m1 * Cχ * C.R * Ngrad.eval a := by
                have := Ngrad.eval_nonneg ha_pos.le; positivity
              have := mul_le_mul_of_nonneg_left hPm_le hnn
              have := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hXi_pos.le (-γ))
              linarith only [this]
            linarith only [ht1, ht2]
        _ ≤ Q_ann.eval a * P ^ (|m| + 1) * P ^ (-(|m| + C.H + H' + 20)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef_Q2 (Real.rpow_nonneg hP_pos.le _))
              hXi_pow_m (Real.rpow_nonneg hXi_pos.le _) (by have := Q_ann.eval_nonneg ha_pos.le; positivity)
        _ ≤ P ^ (-(C.H + H')) / 8 := hP_crush
    -- **Piece B: Nonlinear & law-remainder cutoff difference on `[Xi, 2 * Xi]`**
    have hNonlin_bd : (1 + x) ^ (-C.Jsp) *
        |(χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
          χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)| ≤
        P ^ (-(C.H + H')) / 8 := by
      -- Prove `x ∈ Icc bh (2 * Xi)` (since `bh ≤ 2 < 4 ≤ Xi ≤ x`)
      set bh : ℝ := cutPoint C.Kh P
      have hbh_gt1 : 1 < bh := by
        unfold bh cutPoint
        have h1 : innerC0 < C.Kh * Real.log P := by
          have hKh2 : 2 < C.Kh := by linarith only [C.hKf, C.hKh]
          have hlogP : 8 < Real.log P := by
            have h1' : Real.exp 8 < P := by
              have : Real.exp 8 < (10 : ℝ) ^ 8 := by
                have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
                have hpow : Real.exp 1 ^ 8 < (3 : ℝ) ^ 8 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
                rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith only [hpow]
              linarith only [this, hP8]
            have := Real.log_lt_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
          nlinarith only [innerC0_bounds.2, hKh2, hlogP]
        have : 0 < (C.Kh * Real.log P - innerC0) / P := div_pos (by linarith only [h1]) hP_pos
        linarith only [this]
      have hbh_le2 : bh ≤ 2 := by
        unfold bh cutPoint
        have h1 := hβhcut β (hβhcut_le.trans hβ_ge)
        have hnum : C.Kh * Real.log P - innerC0 ≤ 6 * a + |innerC0| + (20 * B_hot + C.Kh) * (3 * a) := by
          have hA : C.Kh * Real.log P ≤ C.Kh * (3 * a) := mul_le_mul_of_nonneg_left hlogP_le hKh_pos.le
          have hB : -innerC0 ≤ |innerC0| := neg_le_abs innerC0
          have hC' : 0 ≤ 6 * a + 20 * B_hot * (3 * a) := by positivity
          linarith only [hA, hB, hC']
        have hdiv := (div_le_div_of_nonneg_right hnum hP_pos.le).trans h1.le
        linarith only [hdiv]
      -- Hot-region estimates from `(N3)` at `x ∈ Icc bh (2 * Xi)`
      obtain ⟨hF_nn, hF_le, hf_le, hv_lo, hv_hi, _⟩ := hN3 x ⟨hbh_le2.trans (by linarith only [hx4]), hx_2Xi⟩
      set E := profEvalE ν β
      set f := profF ν β
      set u := ys.rawZu ν ρ F
      set v := ys.rawZv ν ρ T
      set χx := χ (ys.lam ρ * x)
      have hχx_nn : 0 ≤ χx := (hχ.2.2.1 _).1
      have hχx_le1 : χx ≤ 1 := (hχ.2.2.1 _).2
      have hE_hot_lo : P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ E x := by
        have hTs := (hT_shape β (hβT_le.trans hβ_ge) ν hν).2.2 x hx1
        have hE_eq : E x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
          unfold E profEvalE profW; rw [abs_of_nonneg hx_nn]
        rw [hE_eq]; exact hTs.1
      have h1x_3Xi : 1 + x ≤ 3 * Xi := by linarith only [hx_2Xi, hXi1]
      have hyh_ge : -B ≤ ys.yh ν x := by
        have h1 : P ^ 2 / (9 * 10 ^ 4 * Xi ^ 2) ≤ E x := by
          have hsq : (1 + x) ^ 2 ≤ (3 * Xi) ^ 2 := pow_le_pow_left₀ hx0.le h1x_3Xi 2
          calc P ^ 2 / (9 * 10 ^ 4 * Xi ^ 2) = P ^ 2 / (10 ^ 4 * (3 * Xi) ^ 2) := by ring
            _ ≤ P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) :=
                div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) (by nlinarith only [hsq])
            _ ≤ E x := hE_hot_lo
        have hP_300R : 300 * C.R ≤ P := by
          have h1' : 300 * C.R ≤ β := by linarith only [hβR_le.trans hβ_ge]
          exact h1'.trans hFs.2.2.2.2.1
        have hratio : (ys.lam ρ) ^ 2 ≤ E x := by
          rw [hlam_eq, div_pow]
          have hnum : C.R ^ 2 ≤ P ^ 2 / (9 * 10 ^ 4) := by
            rw [le_div_iff₀ (by positivity)]
            have := pow_le_pow_left₀ (by positivity) hP_300R 2; linarith only [this]
          calc C.R ^ 2 / Xi ^ 2 ≤ (P ^ 2 / (9 * 10 ^ 4)) / Xi ^ 2 :=
                div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = P ^ 2 / (9 * 10 ^ 4 * Xi ^ 2) := by ring
            _ ≤ E x := h1
        rw [ChartCtx.lam_sq_eq ys ρ] at hratio
        change Real.exp (calW β - B + 2 * ys.h) ≤ Real.exp (profW ν β x) at hratio
        have hlog := Real.exp_le_exp.mp hratio
        unfold ChartState.yh ChartState.Wh
        change -B ≤ profW ν β x - (calW β + 2 * ys.h)
        linarith only [hlog]
      have hQyh_nn : 0 ≤ lawQB ρ B (ys.yh ν x) := by
        have h := QB_nonneg (z := ys.yh ν x) hB_pos hρR1 (by nlinarith only [hyh_ge, hρR1, hB_pos])
        rwa [Real.rpow_natCast] at h
      have hyh_le : ys.yh ν x ≤ (ρ : ℝ) * B := by
        have hE_hi : E x ≤ 6 * P ^ 2 := by
          have hhot_x := (hhot β (hβhot_le.trans hβ_ge) ν hν).2 x (haR_le2.trans (by linarith only [hx4]))
          have hE_eq : E x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
            unfold E profEvalE profW; rw [abs_of_nonneg hx_nn]
          rw [hE_eq]
          exact hhot_x.2.2.2.trans (div_le_self (by positivity) (by nlinarith only [hx1]))
        have hw_le : profW ν β x ≤ 6 * a + 2 := by
          have hlog := Real.log_le_log (Real.exp_pos _) hE_hi
          change Real.log (Real.exp (profW ν β x)) ≤ Real.log (6 * P ^ 2) at hlog
          rw [Real.log_exp] at hlog
          rw [Real.log_mul (by norm_num) (sq_pos_of_pos hP_pos).ne', Real.log_pow] at hlog
          have hlog6 : Real.log 6 ≤ 2 := by
            have h6 : (6 : ℝ) ≤ Real.exp 2 := by
              have h1 := Real.add_one_le_exp (1 : ℝ)
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
              nlinarith only [h1, Real.exp_one_gt_d9]
            have := Real.log_le_log (by norm_num) h6; rwa [Real.log_exp] at this
          push_cast at hlog
          linarith only [hlog, hlog6, hlogP_le]
        have hWh_ge : -1 ≤ ys.Wh := by
          unfold ChartState.Wh calW
          have hlogβ_ge : 1 ≤ Real.log β := by
            have he1 : Real.exp 1 ≤ β := by have := Real.exp_one_lt_d9; linarith only [this, hβ_ge10]
            have := Real.log_le_log (Real.exp_pos 1) he1; rwa [Real.log_exp] at this
          have hlog2 : 0 ≤ Real.log (Real.log β) := Real.log_nonneg hlogβ_ge
          change -1 ≤ (2 * Real.log β + 2 * Real.log (Real.log β)) + 2 * y.h s
          linarith only [hlogβ_ge, hlog2, (abs_le.mp hh_abs).1]
        have hB_big : 6 * a + 3 ≤ (ρ : ℝ) * B := by nlinarith only [hQB_s, hρR1, ha_pos, hB_pos, abs_nonneg (Real.log C.R), hA_pow_pos]
        unfold ChartState.yh
        change profW ν β x - ys.Wh ≤ (ρ : ℝ) * B
        linarith only [hw_le, hWh_ge, hB_big]
      set Y := 1 + ys.yh ν x / ((ρ : ℝ) * B)
      have hY_pos : 0 < Y := by
        dsimp only [Y]
        have h1 : -(1 / (ρ : ℝ)) ≤ ys.yh ν x / ((ρ : ℝ) * B) := by
          rw [← neg_div, div_le_div_iff₀ hρ0 (mul_pos hρ0 hB_pos)]; nlinarith only [hyh_ge, hρ0]
        have h2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
        have h3 : 1 / (ρ : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hρ0 two_pos]; linarith only [h2]
        linarith only [h1, h3]
      have hY_le2 : Y ≤ 2 := by
        dsimp only [Y]
        have : ys.yh ν x / ((ρ : ℝ) * B) ≤ 1 := (div_le_one (mul_pos hρ0 hB_pos)).mpr hyh_le
        linarith only [this]
      set X_Z := 1 + (ys.yh ν x + v x) / ((ρ : ℝ) * B)
      have hTh_pos : 0 < ys.Theta ρ := hctx.Theta_pos hρ hs
      have hq_pos : 0 < ys.q := hctx.q_pos hs
      have hqTh : ys.q * ys.Theta ρ = (ρ : ℝ) * B := Dyn.V.q_mul_Theta_eq hρ hβ_pos (hctx.K_pos s hs)
      have hXZ_eq : X_Z = T (y.τ s) (ys.lam ρ * x) / ys.Theta ρ := by
        dsimp only [X_Z]
        have hyhv : ys.yh ν x + v x = ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) := by
          change (profW ν β x - ys.Wh) + (ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) - profW ν β x + ys.Wh) = _
          ring
        rw [hyhv, ← hqTh]; field_simp [hq_pos.ne', hTh_pos.ne']; ring
      have hXZ_nn : 0 ≤ X_Z := by rw [hXZ_eq]; exact div_nonneg (hTcap (ys.lam ρ * x)).1 hTh_pos.le
      have hXZ_le : X_Z ≤ Ccap2 := by
        have h1 : X_Z ≤ Ccap := by rw [hXZ_eq, div_le_iff₀ hTh_pos]; exact (hTcap (ys.lam ρ * x)).2
        exact h1.trans (le_max_right _ _)
      -- Exponential comparison for ANY `w` with `w ≤ 2 * δ` and `1 + (yh + w)/(ρ B) ∈ [0, Ccap2]`
      have hexp_any : ∀ w : ℝ, w ≤ 2 * δ → 0 ≤ 1 + (ys.yh ν x + w) / ((ρ : ℝ) * B) →
          1 + (ys.yh ν x + w) / ((ρ : ℝ) * B) ≤ Ccap2 →
          Real.exp (w + lawQB ρ B (ys.yh ν x + w)) ≤ 3 * Real.exp (lawQB ρ B (ys.yh ν x)) := by
        intro w hw_hi hXw_nn hXw_le
        set Xw := 1 + (ys.yh ν x + w) / ((ρ : ℝ) * B)
        have hdiff_id : w + lawQB ρ B (ys.yh ν x + w) = lawQB ρ B (ys.yh ν x) + B * (Xw ^ ρ - Y ^ ρ) := by
          unfold lawQB; dsimp only [Xw, Y]; ring
        rw [hdiff_id, Real.exp_add]
        have hBdiff : B * (Xw ^ ρ - Y ^ ρ) ≤ 1 := by
          rcases le_or_gt w 0 with hw0 | hw0
          · have hXY : Xw ≤ Y := by
              dsimp only [Xw, Y]
              have : (ys.yh ν x + w) / ((ρ : ℝ) * B) ≤ ys.yh ν x / ((ρ : ℝ) * B) :=
                div_le_div_of_nonneg_right (by linarith only [hw0]) (by positivity)
              linarith only [this]
            have hpow : Xw ^ ρ ≤ Y ^ ρ := pow_le_pow_left₀ hXw_nn hXY ρ
            have : B * (Xw ^ ρ - Y ^ ρ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB_pos.le (by linarith only [hpow])
            linarith only [this]
          · have hYX : Y ≤ Xw := by
              dsimp only [Xw, Y]
              have : ys.yh ν x / ((ρ : ℝ) * B) ≤ (ys.yh ν x + w) / ((ρ : ℝ) * B) :=
                div_le_div_of_nonneg_right (by linarith only [hw0]) (by positivity)
              linarith only [this]
            have hmv := rpow_sub_rpow_le_mul hY_pos hYX hρR1
            rw [Real.rpow_natCast, Real.rpow_natCast] at hmv
            have hXmY : Xw - Y = w / ((ρ : ℝ) * B) := by dsimp only [Xw, Y]; ring
            have hXrpow : Xw ^ ((ρ : ℝ) - 1) = Xw ^ (ρ - 1) := by
              rw [← Real.rpow_natCast, Nat.cast_sub hρ1, Nat.cast_one]
            rw [hXmY, hXrpow] at hmv
            have h1 : B * (Xw ^ ρ - Y ^ ρ) ≤ Xw ^ (ρ - 1) * w := by
              calc B * (Xw ^ ρ - Y ^ ρ) ≤ B * ((ρ : ℝ) * Xw ^ (ρ - 1) * (w / ((ρ : ℝ) * B))) :=
                    mul_le_mul_of_nonneg_left hmv hB_pos.le
                _ = Xw ^ (ρ - 1) * w := by field_simp [hρ0.ne', hB_pos.ne']
            have h2 : Xw ^ (ρ - 1) * w ≤ Ccap2 ^ (ρ - 1) * (2 * δ) :=
              mul_le_mul (pow_le_pow_left₀ hXw_nn hXw_le (ρ - 1)) hw_hi hw0.le (by positivity)
            linarith only [h1, h2, hCcap2_δ]
        have he1 : Real.exp (B * (Xw ^ ρ - Y ^ ρ)) ≤ 3 :=
          (Real.exp_le_exp.mpr hBdiff).trans (by have := Real.exp_one_lt_d9; linarith only [this])
        calc Real.exp (lawQB ρ B (ys.yh ν x)) * Real.exp (B * (Xw ^ ρ - Y ^ ρ))
            ≤ Real.exp (lawQB ρ B (ys.yh ν x)) * 3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
          _ = 3 * Real.exp (lawQB ρ B (ys.yh ν x)) := by ring
      -- Unified bound on `|nonlinExpOnlyU u' v' x| + |lawRemLhU u' v' x|` for `(Zu, Zv)` and `(Vu, Vv)`
      have hE_pos : 0 < E x := Real.exp_pos _
      set Fbar : ℝ := Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
        (E x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x)
      have hFbar_nn : 0 ≤ Fbar := by dsimp only [Fbar]; positivity
      have hEFbar : E x * Real.exp (lawQB ρ B (ys.yh ν x)) * Fbar ≤ Cstar * a := by
        have hcancel : E x * Real.exp (lawQB ρ B (ys.yh ν x)) * Fbar =
            Cstar * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x) := by
          dsimp only [Fbar]; field_simp [hE_pos.ne', (Real.exp_pos _).ne']
        rw [hcancel]
        have hδ_nn : 0 ≤ δ := by
          unfold δ Δ deltaScale; exact mul_nonneg (Nδ.eval_nonneg ha_pos.le)
            (mul_nonneg (M₀.eval_nonneg ha_pos.le) (Real.rpow_nonneg hβ_pos.le _))
        have hδ2 : δ ^ 2 ≤ 1 := by nlinarith only [hδ_nn, hδ_le1]
        have hPJ : P ^ (-C.Jf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hJf6])
        have hbhx : √(bh / x) ≤ 1 := by
          rw [Real.sqrt_le_one]; exact (div_le_one (by linarith only [hx4])).mpr (hbh_le2.trans (by linarith only [hx4]))
        calc Cstar * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x)
            ≤ Cstar * a * 1 * 1 * 1 := by gcongr
          _ = Cstar * a := by ring
      have hEFbar0 : E x * Fbar ≤ Cstar * a := by
        have h1 : 1 ≤ Real.exp (lawQB ρ B (ys.yh ν x)) := Real.one_le_exp hQyh_nn
        calc E x * Fbar = E x * 1 * Fbar := by ring
          _ ≤ E x * Real.exp (lawQB ρ B (ys.yh ν x)) * Fbar := by gcongr
          _ ≤ Cstar * a := hEFbar
      have hv_abs : |v x| ≤ (Nn.eval a + 2) * (1 + x) := by
        have hxbh_le : √(x / bh) ≤ 1 + x := by
          have h1 : x / bh ≤ x := div_le_self hx_nn hbh_gt1.le
          have h2 : √(x / bh) ≤ √x := Real.sqrt_le_sqrt h1
          have h3 : √x ≤ 1 + x := by
            have := Real.sq_sqrt hx_nn; nlinarith only [this, Real.sqrt_nonneg x]
          exact h2.trans h3
        have hδ_nn : 0 ≤ δ := by
          unfold δ Δ deltaScale; exact mul_nonneg (Nδ.eval_nonneg ha_pos.le)
            (mul_nonneg (M₀.eval_nonneg ha_pos.le) (Real.rpow_nonneg hβ_pos.le _))
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have h1 : Nn.eval a * δ * √(x / bh) ≤ Nn.eval a * 1 * (1 + x) := by
            have := Nn.eval_nonneg ha_pos.le; gcongr
          have h2 : 0 ≤ 2 * (1 + x) := by positivity
          change -(Nn.eval a * δ * √(x / bh)) ≤ v x at hv_lo
          linarith only [hv_lo, h1, h2]
        · change v x ≤ 2 * δ at hv_hi
          have h1 : 2 * δ ≤ 2 * (1 + x) := by nlinarith only [hδ_le1, hx4]
          have h2 : 0 ≤ Nn.eval a * (1 + x) := mul_nonneg (Nn.eval_nonneg ha_pos.le) hx0.le
          linarith only [hv_hi, h1, h2]
      have hpair_bd : ∀ (uu vv : ℝ → ℝ),
          |uu x| ≤ Fbar → 0 ≤ f x + uu x → f x + uu x ≤ Fbar →
          |vv x| ≤ (Nn.eval a + 2) * (1 + x) → vv x ≤ 2 * δ →
          0 ≤ 1 + (ys.yh ν x + vv x) / ((ρ : ℝ) * B) →
          1 + (ys.yh ν x + vv x) / ((ρ : ℝ) * B) ≤ Ccap2 →
          |nonlinExpOnlyU ν β uu vv x| + |lawRemLhU ν ρ ys uu vv x| ≤
            Cstar * a * (Nn.eval a + 32) * (1 + x) := by
        intro uu vv hu_le hfu_nn hfu_le hvv_abs hvv_hi hXvv_nn hXvv_le
        have hev_le8 : Real.exp (vv x) ≤ 8 := by
          have h2 : vv x ≤ 2 := by linarith only [hvv_hi, hδ_le1]
          have he2 : Real.exp 2 ≤ 8 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            have := Real.exp_one_lt_d9; nlinarith only [this, Real.exp_pos 1]
          exact (Real.exp_le_exp.mpr h2).trans he2
        have hN_bd : |nonlinExpOnlyU ν β uu vv x| ≤ Cstar * a * (Nn.eval a + 20) * (1 + x) := by
          unfold nonlinExpOnlyU
          change |-(E x * (f x * (Real.exp (vv x) - 1 - vv x) + uu x * (Real.exp (vv x) - 1)))| ≤ _
          rw [abs_neg, abs_mul, abs_of_pos hE_pos]
          have hf_pos : 0 < f x := ((hF_up ν hν β (hβFu_le.trans hβ_ge)).1 x hx_nn).1
          have ht1 : |f x * (Real.exp (vv x) - 1 - vv x)| ≤ Fbar * ((Nn.eval a + 11) * (1 + x)) := by
            rw [abs_mul, abs_of_pos hf_pos]
            have h1 : |Real.exp (vv x) - 1 - vv x| ≤ (Nn.eval a + 11) * (1 + x) := by
              have htri := (abs_sub (Real.exp (vv x) - 1) (vv x)).trans (add_le_add (abs_sub (Real.exp (vv x)) 1) le_rfl)
              rw [abs_of_pos (Real.exp_pos _), abs_one] at htri
              nlinarith only [htri, hev_le8, hvv_abs, hx4]
            have hf_le' : f x ≤ Fbar := hf_le
            exact mul_le_mul hf_le' h1 (abs_nonneg _) hFbar_nn
          have ht2 : |uu x * (Real.exp (vv x) - 1)| ≤ Fbar * (9 * (1 + x)) := by
            rw [abs_mul]
            have h1 : |Real.exp (vv x) - 1| ≤ 9 * (1 + x) := by
              have htri := abs_sub (Real.exp (vv x)) 1
              rw [abs_of_pos (Real.exp_pos _), abs_one] at htri
              nlinarith only [htri, hev_le8, hx4]
            exact mul_le_mul hu_le h1 (abs_nonneg _) hFbar_nn
          have htri := (abs_add_le _ _).trans (add_le_add ht1 ht2)
          have hsum : Fbar * ((Nn.eval a + 11) * (1 + x)) + Fbar * (9 * (1 + x)) =
              Fbar * ((Nn.eval a + 20) * (1 + x)) := by ring
          rw [hsum] at htri
          calc E x * |f x * (Real.exp (vv x) - 1 - vv x) + uu x * (Real.exp (vv x) - 1)|
              ≤ E x * (Fbar * ((Nn.eval a + 20) * (1 + x))) := mul_le_mul_of_nonneg_left htri hE_pos.le
            _ = (E x * Fbar) * ((Nn.eval a + 20) * (1 + x)) := by ring
            _ ≤ (Cstar * a) * ((Nn.eval a + 20) * (1 + x)) :=
                mul_le_mul_of_nonneg_right hEFbar0 (by have := Nn.eval_nonneg ha_pos.le; positivity)
            _ = Cstar * a * (Nn.eval a + 20) * (1 + x) := by ring
        have hL_bd : |lawRemLhU ν ρ ys uu vv x| ≤ 11 * Cstar * a * (1 + x) := by
          unfold lawRemLhU
          change |-(E x * (f x + uu x) * Real.exp (vv x) *
            (Real.exp (lawQB ρ B (ys.yh ν x + vv x)) - 1))| ≤ _
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hE_pos,
            abs_of_nonneg hfu_nn, abs_of_pos (Real.exp_pos _)]
          have h1 : Real.exp (vv x) * |Real.exp (lawQB ρ B (ys.yh ν x + vv x)) - 1| ≤
              3 * Real.exp (lawQB ρ B (ys.yh ν x)) + 8 := by
            have htri := abs_sub (Real.exp (lawQB ρ B (ys.yh ν x + vv x))) 1
            rw [abs_of_pos (Real.exp_pos _), abs_one] at htri
            have hmul := mul_le_mul_of_nonneg_left htri (Real.exp_pos (vv x)).le
            have hexp_eq : Real.exp (vv x) * (Real.exp (lawQB ρ B (ys.yh ν x + vv x)) + 1) =
                Real.exp (vv x + lawQB ρ B (ys.yh ν x + vv x)) + Real.exp (vv x) := by
              rw [mul_add, ← Real.exp_add, mul_one]
            rw [hexp_eq] at hmul
            have he := hexp_any (vv x) hvv_hi hXvv_nn hXvv_le
            linarith only [hmul, he, hev_le8]
          calc E x * (f x + uu x) * Real.exp (vv x) * |Real.exp (lawQB ρ B (ys.yh ν x + vv x)) - 1|
              = E x * (f x + uu x) * (Real.exp (vv x) * |Real.exp (lawQB ρ B (ys.yh ν x + vv x)) - 1|) := by ring
            _ ≤ E x * Fbar * (3 * Real.exp (lawQB ρ B (ys.yh ν x)) + 8) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hfu_le hE_pos.le) h1
                  (by positivity) (mul_nonneg hE_pos.le hFbar_nn)
            _ = 3 * (E x * Real.exp (lawQB ρ B (ys.yh ν x)) * Fbar) + 8 * (E x * Fbar) := by ring
            _ ≤ 3 * (Cstar * a) + 8 * (Cstar * a) := by linarith only [hEFbar, hEFbar0]
            _ = 11 * Cstar * a := by ring
            _ ≤ 11 * Cstar * a * (1 + x) := le_mul_of_one_le_right (by positivity) (by linarith only [hx4])
        have hpos_ca : 0 ≤ Cstar * a * (1 + x) := by positivity
        linarith only [hN_bd, hL_bd, hpos_ca]
      have hF_le' : ys.fullFuel ν ρ F x ≤ Fbar := hF_le
      have hf_le' : f x ≤ Fbar := hf_le
      have hfu_Z : f x + u x = ys.fullFuel ν ρ F x := by
        unfold f u ChartState.rawZu ChartState.fullFuel
        change profF ν β x + (ys.q * ν * F (y.τ s) (ys.lam ρ * x) - profF ν β x) =
          ys.q * ν * F (y.τ s) (ys.lam ρ * x)
        ring
      have hZu_le_Fbar : |u x| ≤ Fbar := by
        have hf_pos : 0 < f x := ((hF_up ν hν β (hβFu_le.trans hβ_ge)).1 x hx_nn).1
        have h1 : u x = ys.fullFuel ν ρ F x - f x := by linarith only [hfu_Z]
        rw [h1, abs_le]
        exact ⟨by linarith only [hF_nn, hf_le'], by linarith only [hF_le', hf_pos]⟩
      have hZ_bd := hpair_bd u v hZu_le_Fbar (by rw [hfu_Z]; exact hF_nn) (by rw [hfu_Z]; exact hF_le')
        hv_abs hv_hi hXZ_nn hXZ_le
      have hfu_V_eq : f x + ys.cutVu ν ρ χ F x = (1 - χx) * f x + χx * ys.fullFuel ν ρ F x := by
        unfold ChartState.cutVu; change f x + χx * u x = _; linear_combination χx * hfu_Z
      have hVu_le_Fbar : |ys.cutVu ν ρ χ F x| ≤ Fbar := by
        unfold ChartState.cutVu; rw [abs_mul, abs_of_nonneg hχx_nn]
        exact (mul_le_of_le_one_left (abs_nonneg _) hχx_le1).trans hZu_le_Fbar
      have hfu_V_nn : 0 ≤ f x + ys.cutVu ν ρ χ F x := by
        rw [hfu_V_eq]
        have hf_nn : 0 ≤ f x := ((hF_up ν hν β (hβFu_le.trans hβ_ge)).1 x hx_nn).1.le
        exact add_nonneg (mul_nonneg (by linarith only [hχx_le1]) hf_nn) (mul_nonneg hχx_nn hF_nn)
      have hfu_V_le : f x + ys.cutVu ν ρ χ F x ≤ Fbar := by
        rw [hfu_V_eq]
        have h1 := mul_le_mul_of_nonneg_left hf_le' (by linarith only [hχx_le1] : 0 ≤ 1 - χx)
        have h2 := mul_le_mul_of_nonneg_left hF_le' hχx_nn
        linarith only [h1, h2]
      have hVv_abs : |ys.cutVv ν ρ χ T x| ≤ (Nn.eval a + 2) * (1 + x) := by
        unfold ChartState.cutVv; rw [abs_mul, abs_of_nonneg hχx_nn]
        exact (mul_le_of_le_one_left (abs_nonneg _) hχx_le1).trans hv_abs
      have hVv_hi : ys.cutVv ν ρ χ T x ≤ 2 * δ := by
        unfold ChartState.cutVv
        have hδ_nn : 0 ≤ δ := by
          unfold δ Δ deltaScale; exact mul_nonneg (Nδ.eval_nonneg ha_pos.le)
            (mul_nonneg (M₀.eval_nonneg ha_pos.le) (Real.rpow_nonneg hβ_pos.le _))
        rcases le_or_gt (v x) 0 with hv0 | hv0
        · have : χx * v x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hχx_nn hv0; linarith only [this, hδ_nn]
        · exact (mul_le_of_le_one_left hv0.le hχx_le1).trans hv_hi
      have hXV_eq : 1 + (ys.yh ν x + ys.cutVv ν ρ χ T x) / ((ρ : ℝ) * B) = (1 - χx) * Y + χx * X_Z := by
        unfold ChartState.cutVv; dsimp only [Y, X_Z]; ring
      have hXV_nn : 0 ≤ 1 + (ys.yh ν x + ys.cutVv ν ρ χ T x) / ((ρ : ℝ) * B) := by
        rw [hXV_eq]; exact add_nonneg (mul_nonneg (by linarith only [hχx_le1]) hY_pos.le) (mul_nonneg hχx_nn hXZ_nn)
      have hXV_le : 1 + (ys.yh ν x + ys.cutVv ν ρ χ T x) / ((ρ : ℝ) * B) ≤ Ccap2 := by
        rw [hXV_eq]
        have h1 := mul_le_mul_of_nonneg_left (hY_le2.trans hCcap2_ge2) (by linarith only [hχx_le1] : 0 ≤ 1 - χx)
        have h2 := mul_le_mul_of_nonneg_left hXZ_le hχx_nn
        linarith only [h1, h2]
      have hV_bd := hpair_bd (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T)
        hVu_le_Fbar hfu_V_nn hfu_V_le hVv_abs hVv_hi hXV_nn hXV_le
      have hmid_le : |(χx * nonlinExpOnlyU ν β u v x -
            nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
          χx * (lawRemLhU ν ρ ys u v x -
            lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)| ≤
          2 * Cstar * a * (Nn.eval a + 32) * (1 + x) := by
        have h1 : |χx * nonlinExpOnlyU ν β u v x - nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x| ≤
            |nonlinExpOnlyU ν β u v x| + |nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x| := by
          refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_of_nonneg hχx_nn]; exact mul_le_of_le_one_left (abs_nonneg _) hχx_le1
        have h2 : |χx * (lawRemLhU ν ρ ys u v x - lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)| ≤
            |lawRemLhU ν ρ ys u v x| + |lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x| := by
          rw [abs_mul, abs_of_nonneg hχx_nn]
          exact (mul_le_of_le_one_left (abs_nonneg _) hχx_le1).trans (abs_sub _ _)
        have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
        linarith only [htri, hZ_bd, hV_bd]
      have hcoef_Q3 : 2 * Cstar * a * (Nn.eval a + 32) ≤ Q_ann.eval a := by
        rw [hQann_eval]
        have hC_ge : 10 * Cstar ≤ C_ann := by
          dsimp only [C_ann]
          have h3m1 : (1 : ℝ) ≤ (3 : ℝ) ^ m1 := Real.one_le_rpow (by norm_num) hm1_nn
          have h1 : 1 ≤ Cχ + 1 := by linarith only [hCχ_pos]
          have h2 : 1 ≤ C.R ^ 2 + C.R + 1 := by nlinarith only [hR0]
          have h3 : Cstar ≤ CF + Cstar + 10 := by linarith only [hCF]
          have h12 : 1 ≤ (Cχ + 1) * (C.R ^ 2 + C.R + 1) := by nlinarith only [h1, h2]
          have h123 : Cstar ≤ (Cχ + 1) * (C.R ^ 2 + C.R + 1) * (CF + Cstar + 10) := by nlinarith only [h12, h3, hCstar]
          have h1234 : Cstar ≤ (Cχ + 1) * (C.R ^ 2 + C.R + 1) * (CF + Cstar + 10) * (3 : ℝ) ^ m1 :=
            h123.trans (le_mul_of_one_le_right (by positivity) h3m1)
          nlinarith only [h1234, hCstar]
        have hA : a ≤ 1 + a := by linarith only []
        have hB : Nn.eval a + 32 ≤ 4 * (Ngrad.eval a + (Nn.eval a + (Ng.eval a + 10))) := by
          have := Ngrad.eval_nonneg ha_pos.le; have := Nn.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le
          linarith only [this, Ngrad.eval_nonneg ha_pos.le, Nn.eval_nonneg ha_pos.le]
        have hC2 : 2 * Cstar * (a * (Nn.eval a + 32)) ≤
            C_ann * ((1 + a) * (Ngrad.eval a + (Nn.eval a + (Ng.eval a + 10)))) := by
          have hAB := mul_le_mul hA hB (by have := Nn.eval_nonneg ha_pos.le; positivity) (by positivity)
          have h4 := mul_le_mul (show 8 * Cstar ≤ C_ann by linarith only [hC_ge, hCstar])
            (show a * (Nn.eval a + 32) / 4 ≤ (1 + a) * (Ngrad.eval a + (Nn.eval a + (Ng.eval a + 10))) by linarith only [hAB])
            (by have := Nn.eval_nonneg ha_pos.le; positivity) hC_ann_pos.le
          linarith only [h4]
        linarith only [hC2]
      have hXi_pow_m : Xi ^ (-γ) ≤ P ^ (-(|m| + C.H + H' + 20)) := by
        have h1 := cut_power_small hP1 hXi_pow.1 hγ_pos.le
        have h2 : A_pow * γ = |m| + C.H + H' + 20 := by dsimp only [A_pow]; exact div_mul_cancel₀ _ hγ_pos.ne'
        rwa [h2] at h1
      have hw_1 : (1 + x) ^ (-C.Jsp) * (1 + x) ≤ Xi ^ (-γ) := by
        have h1 : (1 + x) ^ (-C.Jsp) * (1 + x) = (1 + x) ^ (1 - C.Jsp) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (1 + x)]
          rw [← Real.rpow_add hx0]; congr 1; ring
        rw [h1]
        have h2 : (1 + x) ^ (1 - C.Jsp) ≤ Xi ^ (1 - C.Jsp) :=
          Real.rpow_le_rpow_of_nonpos hXi_pos (by linarith only [hx_Xi]) (by linarith only [hJsp4])
        have h3 : Xi ^ (1 - C.Jsp) ≤ Xi ^ (-γ) :=
          Real.rpow_le_rpow_of_exponent_le hXi1 (by linarith only [hJsp4, hγ_le1])
        exact h2.trans h3
      have hP_crush2 : Q_ann.eval a * P ^ (-(|m| + C.H + H' + 20)) ≤ P ^ (-(C.H + H')) / 8 := by
        have hP_split : P * P ^ (-(|m| + C.H + H' + 20)) ≤ P ^ (-(C.H + H')) := by
          conv_lhs => arg 1; rw [← Real.rpow_one P]
          rw [← Real.rpow_add hP_pos]
          exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [abs_nonneg m])
        calc Q_ann.eval a * P ^ (-(|m| + C.H + H' + 20))
            = (Q_ann.eval a / P) * (P * P ^ (-(|m| + C.H + H' + 20))) := by field_simp [hP_pos.ne']
          _ ≤ (1 / 16) * P ^ (-(C.H + H')) := mul_le_mul hQann_le hP_split (by positivity) (by norm_num)
          _ ≤ P ^ (-(C.H + H')) / 8 := by linarith only [Real.rpow_nonneg hP_pos.le (-(C.H + H'))]
      calc (1 + x) ^ (-C.Jsp) *
              |(χx * nonlinExpOnlyU ν β u v x -
                  nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
                χx * (lawRemLhU ν ρ ys u v x -
                  lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)|
          ≤ (1 + x) ^ (-C.Jsp) * (2 * Cstar * a * (Nn.eval a + 32) * (1 + x)) :=
            mul_le_mul_of_nonneg_left hmid_le (Real.rpow_nonneg hx0.le _)
        _ = (2 * Cstar * a * (Nn.eval a + 32)) * ((1 + x) ^ (-C.Jsp) * (1 + x)) := by ring
        _ ≤ Q_ann.eval a * Xi ^ (-γ) :=
            mul_le_mul hcoef_Q3 hw_1 (by positivity) (Q_ann.eval_nonneg ha_pos.le)
        _ ≤ Q_ann.eval a * P ^ (-(|m| + C.H + H' + 20)) :=
            mul_le_mul_of_nonneg_left hXi_pow_m (Q_ann.eval_nonneg ha_pos.le)
        _ ≤ P ^ (-(C.H + H')) / 8 := hP_crush2
    -- Combine `hComm`, `hNonlin_bd`, `hFar_ref` via triangle inequality
    have htri_cut : |y.cutResU' ν ρ χ F T (Icc s₀ S) s x| ≤
        |-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
          2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))| +
        |(χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
          χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)| +
        |(1 - χ (ys.lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) s * refFaU ν β x +
          2 * μ * ys.b * refF0U ν β x + ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x))| := by
      unfold ChartTraj.cutResU'; dsimp only
      change |(-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
          2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) +
        (χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
          nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
        χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
          lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) -
        (1 - χ (ys.lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) s * refFaU ν β x +
          2 * μ * ys.b * refF0U ν β x + ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x))| ≤ _
      have h1 := abs_sub
        ((-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) +
          (χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
          χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x))
        ((1 - χ (ys.lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) s * refFaU ν β x +
          2 * μ * ys.b * refF0U ν β x + ys.speedE ν ρ * (refF0U ν β x - refSdotU ν β x)))
      have h2 := abs_add_le
        (-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x)))
        ((χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
          χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x))
      have h1' : |(-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) +
          (χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
          χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)| =
        |(-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) +
          ((χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
          χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x))| := by rw [add_assoc]
      linarith only [h1, h1', h2]
    have hmul := mul_le_mul_of_nonneg_left htri_cut (Real.rpow_nonneg hx0.le (-C.Jsp))
    linarith only [hmul, hComm, hNonlin_bd, hFar_ref]
  -- **Step 5: Assemble via `prepNorm_le` and `BoundChains.cutprepared_assembly`**
  have hprep := prepNorm_le (H := C.H) hP_pos.le hG_bd hS3 hT_bd
  have hass := cutprepared_assembly hP1 (le_refl (P ^ (-(H' + 1)) / 2)) rfl (le_refl (P ^ (-(C.H + H')) / 2))
  exact hprep.trans hass

end ThermoBlowup.Dyn.VIIA
