import ThermoBlowup.InitNonlin
import ThermoBlowup.ExactKappa
import ThermoBlowup.FinalQfreeAt

/-!
# The parameter derivative of the constraint row

* `pinH_norm`: the pin `ℓ_β` is bounded on `X²_β`, uniformly for large `β`;
* `ellDot_bound_strip`: `|ℓ̇U| ≤ C(sup_{|η| ≤ 1}|U_v| + |ℓU|)`;
* `sigmaDot_formula`: `σ̇(U) = Σ_{i central} [(ℓ̇φ_i + ℓφ̇_i)ψ_i(U) + ℓ(φ_i)ψ̇_i(U)]` in every `C¹` normalization;
* **`sigmaDot_bound`**: `|σ̇(U)| ≤ N(a)‖U‖_{X²}` for the final family.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.HalfDisc ThermoBlowup.Exact
open ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final

/-! ### The pin and its parameter derivative -/

set_option maxHeartbeats 1000000 in
/-- **The parameter derivative of the pin**: `|ℓ̇U| ≤ C(sup_{|η| ≤ 1}|U_v| + |ℓU|)` for classical `U`; the version of
`ellDot_bound_family` in which only the values on the support of the pin weight enter. -/
theorem ellDot_bound_strip {ω : ℝ → ℝ} (hω : IsPinWeight ω) {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ (C β₁ : ℝ), 0 ≤ C ∧ ∀ β, β₁ < β → 0 < refA ν β ∧
      ∀ {u u₁ u₂ v v₁ v₂ : ℝ → ℝ}, ClassicalNeumann u u₁ u₂ → ClassicalNeumann v v₁ v₂ → ∀ S : ℝ,
        0 ≤ S → (∀ x ∈ Icc (1 / 2 : ℝ) 2, |innerC0 + Dyn.refP ν β * (x - 1)| ≤ 1 → |v x| ≤ S) →
        ‖ellDot ω ν β (toX2 (refA ν β) u v)‖ ≤ C * (S + |pinFnAt ω ν β u v|) := by
  obtain ⟨β₁, h1⟩ := pinH_C1 hν hω
  obtain ⟨β₂, h2⟩ := Wave2.pinNormDenom_hasDerivAt_family canonColdFamily hω.1.continuous hω.2.1
  obtain ⟨_, -, hHC⟩ := highv4_coefficients_family canonColdFamily hω.1.continuous hω.2.1 hω.2.2 (M := 1) one_pos
  obtain ⟨β₃, h3⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨β₄, h4⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₅, ⟨-, -, hP⟩, -⟩ := scale_locally_bounded hν
  -- the derivative of the weight
  have c1 : Continuous (deriv ω) := hω.1.continuous_deriv (by simp)
  have hcs : HasCompactSupport ω :=
    HasCompactSupport.intro (K := Icc (-1) 1) isCompact_Icc fun x hx => hω.2.1 x (by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rw [le_abs]
      rcases hx with h | h
      · right; linarith
      · left; linarith)
  obtain ⟨B, hB⟩ := c1.bounded_above_of_compact_support hcs.deriv
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hd0 : ∀ η : ℝ, 1 < |η| → deriv ω η = 0 := by
    intro η hη
    have h5 : ω =ᶠ[𝓝 η] fun _ => 0 := by
      have h6 : ∀ᶠ t in 𝓝 η, 1 < |t| := continuous_abs.continuousAt.eventually (lt_mem_nhds hη)
      filter_upwards [h6] with t ht using hω.2.1 t ht.le
    rw [h5.deriv_eq, deriv_const]
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = ∫ η, ω η * deriv innerTheta η := ⟨_, rfl⟩
  have hd₀0 : d₀ ≠ 0 := by rw [hd₀]; exact hω.2.2
  have hd₀p : 0 < |d₀| := abs_pos.mpr hd₀0
  obtain ⟨Cj, hCj⟩ : ∃ Cj, Cj = 100 * |d₀|⁻¹ * ∫ η, |ω η| := ⟨_, rfl⟩
  have hCj0 : 0 ≤ Cj := by
    rw [hCj]
    exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (abs_nonneg _)))
      (integral_nonneg fun _ => abs_nonneg _)
  refine ⟨27 * |d₀|⁻¹ * B + 2 * Cj, max (max β₁ (β₂ + 1)) (max β₃ (max β₄ β₅)), by positivity, fun β hβ => ?_⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβ
  have hfac := h4 β b4.le ν hν
  have ha0 : 0 < refA ν β := by
    have : (50000 : ℝ) ≤ refA ν β := hfac.ha
    linarith
  refine ⟨ha0, fun {u u₁ u₂ v v₁ v₂} hu hv S hS0 hS => ?_⟩
  obtain ⟨hP0, hC1⟩ := h1 β b1
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have hvc : ContinuousOn v (Icc (1 / 2) 2) := hv.cont0.mono fun x hx => le_trans (by norm_num) hx.1
  -- the scale
  obtain ⟨P', hP', hPb'⟩ := hfac.hdP
  have dP : HasDerivAt (Dyn.refP ν) P' β := hP'
  have hPb : |β * P'| ≤ 3 * Dyn.refP ν β := hPb'
  have ev5 : ∀ᶠ t in 𝓝 β, 5 ≤ Dyn.refP ν t :=
    (dP.continuousAt.eventually (lt_mem_nhds (show (5 : ℝ) < Dyn.refP ν β by linarith))).mono fun t ht => ht.le
  -- the denominator
  have hden : ∀ b : ℝ, R10.pinNormDenom ω (Dyn.refP ν b) (profW' ν b) =
      R10.pinNormDenom ω (Pstar (mZero canonK canonK' b ν).2.2.2.1)
        (asmW' canonK canonK' b ν (mZero canonK canonK' b ν)) := by
    intro b
    unfold R10.pinNormDenom pinRaw
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have e : profW' ν b x = asmW' canonK canonK' b ν (mZero canonK canonK' b ν) x := by
      show (if 0 ≤ x then _ else _) = _
      simp only [hx0, ↓reduceIte]
    show ω (innerC0 + Dyn.refP ν b * (x - 1)) * (-(x * profW' ν b x) - 2) = _
    rw [e]; rfl
  obtain ⟨j', hj, hjb⟩ := h2 β (by linarith) ν hν
  obtain ⟨-, -, -, -, hj1, -⟩ := h3 β b3.le ν hν
  have dj : HasDerivAt (fun b => R10.pinNormDenom ω (Dyn.refP ν b) (profW' ν b)) j' β :=
    hj.congr_of_eventuallyEq (Eventually.of_forall hden)
  obtain ⟨j, hjd⟩ : ∃ j : ℝ, j = R10.pinNormDenom ω (Dyn.refP ν β) (profW' ν β) := ⟨_, rfl⟩
  have hj1' : |j - 1| ≤ 1 / 2 := by rw [hjd, hden]; exact hj1
  have hjlo : 1 / 2 ≤ j := by linarith [(abs_le.mp hj1').1]
  have hj0 : j ≠ 0 := by linarith
  have hji : |j|⁻¹ ≤ 2 := by
    rw [abs_of_pos (by linarith), inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hjb2 : |β * j'| ≤ Cj := by rw [hCj, hd₀]; exact hjb
  -- the raw pin
  have h12 : (1 / 2 : ℝ) ≤ 2 := by norm_num
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ → ℝ, g' = fun x => deriv ω (innerC0 + Dyn.refP ν β * (x - 1)) * (x - 1) := ⟨_, rfl⟩
  have hg'c : Continuous g' := by rw [hg']; fun_prop
  have dq : HasDerivAt (fun t => pinJ (1 / 2) 2 h12 (dens ω (Dyn.refP ν t)) (resK (1 / 2) 2 v))
      (P' * pinJ (1 / 2) 2 h12 (resK (1 / 2) 2 g') (resK (1 / 2) 2 v)) β := by
    have k1 : HasDerivAt (fun t => dens ω (Dyn.refP ν t)) (P' • resK (1 / 2) 2 g') β := by
      rw [hg']; exact (dens_C1 hω.1 (Dyn.refP ν β)).1.scomp β dP
    have k2 := ((pinJ (1 / 2) 2 h12).flip (resK (1 / 2) 2 v)).hasFDerivAt.comp_hasDerivAt β k1
    refine k2.congr_deriv ?_
    rw [map_smul, smul_eq_mul]; rfl
  obtain ⟨q', hq'⟩ : ∃ q', q' = pinJ (1 / 2) 2 h12 (resK (1 / 2) 2 g') (resK (1 / 2) 2 v) := ⟨_, rfl⟩
  have hq'b : |q'| ≤ 9 / 2 * (B * S) / Dyn.refP ν β := by
    rw [hq', pinJ_apply h12 hg'c.continuousOn hvc]
    have hb : ∀ x ∈ Ioc (1 / 2 : ℝ) 2, ‖g' x * v x‖ ≤ 3 * (B * S) / Dyn.refP ν β := by
      intro x hx
      have hx' : x ∈ Icc (1 / 2 : ℝ) 2 := ⟨hx.1.le, hx.2⟩
      rcases le_or_gt |innerC0 + Dyn.refP ν β * (x - 1)| 1 with h | h
      · have k1 : |g' x| ≤ 3 * B / Dyn.refP ν β := by
          rw [hg']
          show |deriv ω (innerC0 + Dyn.refP ν β * (x - 1)) * (x - 1)| ≤ _
          rw [abs_mul]
          have k2 : |x - 1| ≤ 3 / Dyn.refP ν β := by
            obtain ⟨c1, c2⟩ := innerC0_bounds
            have k3 : |Dyn.refP ν β * (x - 1)| ≤ 3 := by
              have e : Dyn.refP ν β * (x - 1) = (innerC0 + Dyn.refP ν β * (x - 1)) - innerC0 := by ring
              rw [e]
              refine (abs_sub _ _).trans ?_
              have : |innerC0| ≤ 2 := by rw [abs_le]; constructor <;> linarith
              linarith
            rw [abs_mul, abs_of_pos hP0] at k3
            rw [le_div_iff₀ hP0]; linarith
          calc _ ≤ B * (3 / Dyn.refP ν β) := mul_le_mul (hB _) k2 (abs_nonneg _) hB0
            _ = _ := by ring
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |g' x| * |v x| ≤ 3 * B / Dyn.refP ν β * S := mul_le_mul k1 (hS x hx' h) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · have k1 : g' x = 0 := by
          rw [hg']
          show deriv ω (innerC0 + Dyn.refP ν β * (x - 1)) * (x - 1) = 0
          rw [hd0 _ h, zero_mul]
        rw [k1, zero_mul, norm_zero]; positivity
    have k5 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (1 / 2 : ℝ) 2) (by simp) hb
    rw [Real.norm_eq_abs] at k5
    refine k5.trans (le_of_eq ?_)
    rw [Real.volume_real_Ioc_of_le h12]; ring
  -- the pin along the family
  have dpin : HasDerivAt (fun t => pinFnAt ω ν t u v)
      ((d₀⁻¹ * (P' * q') * j - pinRaw ω (Dyn.refP ν β) v * j') / j ^ 2) β := by
    have k1 : HasDerivAt (fun t => pinRaw ω (Dyn.refP ν t) v) (d₀⁻¹ * (P' * q')) β := by
      rw [hq']
      refine (dq.const_mul d₀⁻¹).congr_of_eventuallyEq ?_
      filter_upwards [ev5] with t ht
      rw [pinRaw_eq_pinJ hω.1.continuous hω.2.1 ht hvc, hd₀]
    have k2 := k1.div dj (by rw [← hjd]; exact hj0)
    rw [← hjd] at k2
    exact k2
  -- the functional derivative
  have hN : HasDerivAt (fun t => pinH ω ν t (refA ν β)) (deriv (fun t => pinH ω ν t (refA ν β)) β) β :=
    ((hC1 _ ha0).differentiableAt one_ne_zero).hasDerivAt
  have k3 := hasDerivAt_clm_apply hN (hasDerivAt_const β (toX2 (refA ν β) u v))
  rw [map_zero, add_zero] at k3
  have k4 : HasDerivAt (fun t => pinH ω ν t (refA ν β) (toX2 (refA ν β) u v))
      ((((d₀⁻¹ * (P' * q') * j - pinRaw ω (Dyn.refP ν β) v * j') / j ^ 2 : ℝ)) : ℂ) β := by
    refine dpin.ofReal_comp.congr_of_eventuallyEq ?_
    filter_upwards [ev5] with t ht
    exact pinH_toX2 ha0 hω (by linarith) hu hv
  have k5 := k3.unique k4
  have e1 : ellDot ω ν β (toX2 (refA ν β) u v) =
      ((β * ((d₀⁻¹ * (P' * q') * j - pinRaw ω (Dyn.refP ν β) v * j') / j ^ 2) : ℝ) : ℂ) := by
    show ((β : ℝ) : ℂ) • deriv (fun t => pinH ω ν t (refA ν β)) β (toX2 (refA ν β) u v) = _
    rw [k5, smul_eq_mul]; push_cast; ring
  have e2 : pinRaw ω (Dyn.refP ν β) v = j * pinFnAt ω ν β u v := by
    unfold pinFnAt; rw [← hjd]; field_simp
  rw [e1, Complex.norm_real, Real.norm_eq_abs, e2]
  obtain ⟨p, hp⟩ : ∃ p, p = pinFnAt ω ν β u v := ⟨_, rfl⟩
  rw [← hp]
  have e3 : β * ((d₀⁻¹ * (P' * q') * j - j * p * j') / j ^ 2) =
      j⁻¹ * (d₀⁻¹ * (β * P' * q')) - j⁻¹ * (p * (β * j')) := by field_simp
  rw [e3]
  refine (abs_sub _ _).trans ?_
  have t1 : |j⁻¹ * (d₀⁻¹ * (β * P' * q'))| ≤ 2 * (|d₀|⁻¹ * (27 / 2 * (B * S))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_inv]
    refine mul_le_mul hji (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd₀p.le)) (by positivity) (by norm_num)
    calc |β * P'| * |q'| ≤ 3 * Dyn.refP ν β * (9 / 2 * (B * S) / Dyn.refP ν β) :=
          mul_le_mul hPb hq'b (abs_nonneg _) (by positivity)
      _ = 27 / 2 * (B * S) := by field_simp; ring
  have t2 : |j⁻¹ * (p * (β * j'))| ≤ 2 * (|p| * Cj) := by
    rw [abs_mul, abs_mul, abs_inv]
    exact mul_le_mul hji (mul_le_mul_of_nonneg_left hjb2 (abs_nonneg _)) (by positivity) (by norm_num)
  have hdB : 0 ≤ |d₀|⁻¹ * B := by positivity
  have t3 : 0 ≤ 2 * Cj * S := by positivity
  have t4 : 0 ≤ 27 * (|d₀|⁻¹ * B) * |p| := by positivity
  linarith


/-- The weight of the pin has bounded norm in `L²(e^{−ax²/2})`. -/
lemma pinWeight_norm {ω : ℝ → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ η, ‖ω η‖ ≤ B) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) {a P : ℝ} (ha0 : 0 < a) (hP0 : 0 < P) (h3P1 : 3 / P ≤ 1 / 10)
    (hexpP : Real.exp (a / 2) ≤ P) (haP : a * (3 / P) ≤ 1 / 10) :
    ‖(R10.memLp_pinWeight a hP0 hω hωs).toLp (R10.pinWeight a ω P)‖ ≤ 5 * B := by
  have e1 : (R10.memLp_pinWeight a hP0 hω hωs).toLp (R10.pinWeight a ω P) =
      R10.toLpOU a (fun x => ((ω (innerC0 + P * (x - 1)) / ouW a x : ℝ) : ℂ)) :=
    (R10.toLpOU_eq_of_memLp (R10.memLp_pinWeight a hP0 hω hωs)).symm
  rw [e1, VIIA.norm_toLpOU_eq_xNorm (R10.memLp_pinWeight a hP0 hω hωs)]
  unfold xNorm
  rw [Real.sqrt_le_left (by positivity)]
  obtain ⟨J, hJ⟩ : ∃ J : Set ℝ, J = Icc (1 - 3 / P) (1 + 3 / P) := ⟨_, rfl⟩
  have hJm : MeasurableSet J := by rw [hJ]; exact measurableSet_Icc
  have h3P : 0 < 3 / P := by positivity
  have hle : ∀ x ∈ Ioi (0 : ℝ), (ω (innerC0 + P * (x - 1)) / ouW a x) ^ 2 * gw a x ≤
      J.indicator (fun _ => B ^ 2 * (3 * P)) x := by
    intro x hx
    have hgw : ouW a x = gw a x := by unfold ouW gw; ring_nf
    have hg0 : 0 < gw a x := gw_pos a x
    have e2 : (ω (innerC0 + P * (x - 1)) / ouW a x) ^ 2 * gw a x = ω (innerC0 + P * (x - 1)) ^ 2 * (gw a x)⁻¹ := by
      rw [hgw]; field_simp
    rw [e2]
    rcases le_or_gt |innerC0 + P * (x - 1)| 1 with h | h
    · have k2 : |x - 1| ≤ 3 / P := by
        obtain ⟨c1, c2⟩ := innerC0_bounds
        have k3 := abs_le.mp h
        have k4 : |P * (x - 1)| ≤ 3 := by rw [abs_le]; constructor <;> linarith
        rw [abs_mul, abs_of_pos hP0] at k4
        rw [le_div_iff₀ hP0]; linarith
      have hxJ : x ∈ J := by
        rw [hJ]
        have := abs_le.mp k2
        exact ⟨by linarith, by linarith⟩
      rw [indicator_of_mem hxJ]
      have k5 : ω (innerC0 + P * (x - 1)) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs, ← Real.norm_eq_abs]; exact pow_le_pow_left₀ (norm_nonneg _) (hB _) 2
      have k6 : (gw a x)⁻¹ ≤ 3 * P := by
        unfold gw
        rw [← Real.exp_neg]
        have k7 : -(-(a * x ^ 2) / 2) ≤ 1 + a / 2 := by
          have k8 := abs_le.mp k2
          have k9 : a * (x - 1) ≤ 1 / 10 := (mul_le_mul_of_nonneg_left k8.2 ha0.le).trans haP
          have k11 : a * (x - 1) * (x + 1) ≤ 1 / 10 * (x + 1) :=
            mul_le_mul_of_nonneg_right k9 (by linarith [show (0 : ℝ) < x from hx])
          have k12 : -(-(a * x ^ 2) / 2) = a / 2 + a * (x - 1) * (x + 1) / 2 := by ring
          rw [k12]
          linarith [k8.2]
        calc Real.exp (-(-(a * x ^ 2) / 2)) ≤ Real.exp (1 + a / 2) := Real.exp_le_exp.mpr k7
          _ = Real.exp 1 * Real.exp (a / 2) := Real.exp_add _ _
          _ ≤ 3 * P := mul_le_mul (by linarith [Real.exp_one_lt_d9]) hexpP (Real.exp_pos _).le (by norm_num)
      exact mul_le_mul k5 k6 (by positivity) (by positivity)
    · rw [hωs _ h.le]
      have : 0 ≤ J.indicator (fun _ => B ^ 2 * (3 * P)) x := indicator_nonneg (fun _ _ => by positivity) x
      simpa using this
  have hint : Integrable (J.indicator fun _ => B ^ 2 * (3 * P)) := by
    refine IntegrableOn.integrable_indicator ?_ hJm
    rw [hJ]; exact integrableOn_const (by simp)
  have h2 : ∫ x in Ioi (0 : ℝ), (ω (innerC0 + P * (x - 1)) / ouW a x) ^ 2 * gw a x ≤
      ∫ x in Ioi (0 : ℝ), J.indicator (fun _ => B ^ 2 * (3 * P)) x := by
    refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ =>
      mul_nonneg (sq_nonneg _) (gw_pos a x).le)) hint.integrableOn
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hle))
  have h5 : ∫ x in Ioi (0 : ℝ), J.indicator (fun _ => B ^ 2 * (3 * P)) x ≤ ∫ x, J.indicator (fun _ => B ^ 2 * (3 * P)) x :=
    setIntegral_le_integral hint (Eventually.of_forall fun x => indicator_nonneg (fun _ _ => by positivity) x)
  refine h2.trans (h5.trans ?_)
  rw [integral_indicator hJm, setIntegral_const, hJ, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  have e3 : (1 + 3 / P - (1 - 3 / P)) * (B ^ 2 * (3 * P)) = 18 * B ^ 2 := by field_simp; ring
  rw [e3]
  have := sq_nonneg B
  have e4 : (5 * B) ^ 2 = 25 * B ^ 2 := by ring
  linarith

/-- The norm of the normalized pin functional. -/
lemma pinCLM_norm {ω : ℝ → ℝ} {a P : ℝ} (w' : ℝ → ℝ) (hP0 : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) {A B D : ℝ} (hA : |(R10.pinNormDenom ω P w')⁻¹| ≤ A)
    (hD : |(∫ η, ω η * deriv innerTheta η)⁻¹| ≤ D)
    (hB : ‖(R10.memLp_pinWeight a hP0 hω hωs).toLp (R10.pinWeight a ω P)‖ ≤ B) :
    ‖R10.pinCLM a ω P w' hP0 hω hωs‖ ≤ A * (D * B) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  unfold R10.pinCLM R10.pinRawCLM
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul hA (mul_le_mul hD ?_ (norm_nonneg _) hD0) (by positivity) hA0
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))‖ ≤ 1 :=
    ContinuousLinearMap.norm_snd_le _ _ _
  rw [innerSL_apply_norm]
  calc _ ≤ B * 1 := mul_le_mul hB h1 (norm_nonneg _) hB0
    _ = B := mul_one B

/-- **The pin is bounded on `X²_β`**, uniformly for large `β`. -/
theorem pinH_norm {ω : ℝ → ℝ} (hω : IsPinWeight ω) {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ β in atTop, ‖pinH ω ν β (refA ν β)‖ ≤ C := by
  obtain ⟨_, -, hHC⟩ := highv4_coefficients_family canonColdFamily hω.1.continuous hω.2.1 hω.2.2 (M := 1) one_pos
  obtain ⟨β₃, h3⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨β₄, h4⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  have hcs : HasCompactSupport ω :=
    HasCompactSupport.intro (K := Icc (-1) 1) isCompact_Icc fun x hx => hω.2.1 x (by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rw [le_abs]
      rcases hx with h | h
      · right; linarith
      · left; linarith)
  obtain ⟨B, hB⟩ := hω.1.continuous.bounded_above_of_compact_support hcs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨D, hD⟩ : ∃ D, D = |(∫ η, ω η * deriv innerTheta η)⁻¹| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact abs_nonneg _
  refine ⟨2 * (D * (5 * B)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop β₃, eventually_ge_atTop β₄, eventually_gt_atTop 0,
    ev_poly hν (PosPoly.linear 1 1 one_pos zero_le_one) (κ := 1) one_pos (η := 1 / 100) (by norm_num)] with β b3 b4 b0 q5
  have hfac := h4 β b4 ν hν
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hexpP : Real.exp (refA ν β / 2) ≤ Dyn.refP ν β := hfac.hexpP
  have hβP : β ≤ Dyn.refP ν β := hfac.hPβ
  have ha0 : 0 < refA ν β := by
    have : (50000 : ℝ) ≤ refA ν β := hfac.ha
    linarith
  obtain ⟨-, -, -, -, hj1, -⟩ := h3 β b3 ν hν
  have hden : R10.pinNormDenom ω (Dyn.refP ν β) (profW' ν β) =
      pinRaw ω (Pstar (mZero canonK canonK' β ν).2.2.2.1)
        (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) := by
    unfold R10.pinNormDenom pinRaw
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have e : profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      show (if 0 ≤ x then _ else _) = _
      simp only [hx0, ↓reduceIte]
    show ω (innerC0 + Dyn.refP ν β * (x - 1)) * (-(x * profW' ν β x) - 2) = _
    rw [e]; rfl
  have hji : |(R10.pinNormDenom ω (Dyn.refP ν β) (profW' ν β))⁻¹| ≤ 2 := by
    rw [← hden] at hj1
    have hjlo := (abs_le.mp hj1).1
    rw [abs_inv, abs_of_pos (by linarith), inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [PosPoly.eval_linear, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ b0] at q5
  have haP : refA ν β * (3 / Dyn.refP ν β) ≤ 1 / 10 := by
    rw [mul_div_assoc', div_le_iff₀ hP0]; linarith
  have h3P1 : 3 / Dyn.refP ν β ≤ 1 / 10 := by rw [div_le_iff₀ hP0]; linarith
  have hcond : 0 < Dyn.refP ν β ∧ Continuous ω ∧ ∀ η, 1 ≤ |η| → ω η = 0 := ⟨hP0, hω.1.continuous, hω.2.1⟩
  unfold pinH
  rw [dite_eq_left hcond]
  exact pinCLM_norm (profW' ν β) hP0 hω.1.continuous hω.2.1 hji (le_of_eq hD.symm)
    (pinWeight_norm hB0 hB hω.1.continuous hω.2.1 ha0 hP0 h3P1 hexpP haP)

/-! ### The parameter derivative of `σ` -/

section Formula

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The contribution of one central mode to `σ̇(U)`. -/
noncomputable def sigTerm (G : SmoothModes PF lam) (i : ModeIdx) {β₀ : ℝ} (h₀ : βmin ≤ β₀) (U : H2Space (refA ν β₀)) : ℂ :=
  (ellDot ω ν β₀ (G.phi i h₀) + pinH ω ν β₀ (refA ν β₀) (dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot i h₀))) *
    G.psi i h₀ U + pinH ω ν β₀ (refA ν β₀) (G.phi i h₀) * G.psiDot i h₀ U

/-- **`σ̇(U) = Σ_{i central} [(ℓ̇φ_i + ℓφ̇_i)ψ_i(U) + ℓ(φ_i)ψ̇_i(U)]`** in every `C¹` normalization of the columns. -/
theorem sigmaDot_formula (h : IsNamed PF lam) (G : SmoothModes PF lam) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ β₀ (h₀ : βmin ≤ β₀), β₁ < β₀ → ∀ {u v : ℝ → ℝ}, InL2 u → InL2 v →
      sigmaDotFn PF β₀ u v = (sigTerm G .weak h₀ (toX2 (refA ν β₀) u v) + sigTerm G .amp h₀ (toX2 (refA ν β₀) u v)).re := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, h1⟩ := pinH_C1 hν PF.hwPin
  obtain ⟨β₃, h3⟩ := h.columns_classical
  refine ⟨max G.βs (max β₁ β₃), le_max_left _ _, fun β₀ h₀ hβ₀ {u v} hu hv => ?_⟩
  simp only [max_lt_iff] at hβ₀
  obtain ⟨hb0, hb1, hb3⟩ := hβ₀
  have ha₀ := (PF.coupled β₀ h₀).ha
  obtain ⟨U, hU⟩ : ∃ U, U = toX2 (refA ν β₀) u v := ⟨_, rfl⟩
  rw [← hU]
  have dL : HasDerivAt (fun β => pinH ω ν β (refA ν β₀)) (deriv (fun β => pinH ω ν β (refA ν β₀)) β₀) β₀ :=
    (((h1 β₀ hb1).2 (refA ν β₀) ha₀).differentiableAt one_ne_zero).hasDerivAt
  have d1 : ∀ i, HasDerivAt (fun β => pinH ω ν β (refA ν β₀) (dom0Incl ha₀ (G.Φ i β₀ h₀ β)) * G.Ψ i β₀ h₀ β U)
      ((deriv (fun β => pinH ω ν β (refA ν β₀)) β₀ (dom0Incl ha₀ (G.Φ i β₀ h₀ β₀)) +
        pinH ω ν β₀ (refA ν β₀) (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β₀))) * G.Ψ i β₀ h₀ β₀ U +
        pinH ω ν β₀ (refA ν β₀) (dom0Incl ha₀ (G.Φ i β₀ h₀ β₀)) * deriv (G.Ψ i β₀ h₀) β₀ U) β₀ := by
    intro i
    have k1 := hasDerivAt_clm_apply dL (hasDerivAt_clm_const (T := dom0Incl ha₀) (G.hasDerivAt_Φ i h₀ hb0))
    have k2 := hasDerivAt_clm_apply (G.hasDerivAt_Ψ i h₀ hb0) (hasDerivAt_const β₀ U)
    rw [map_zero, add_zero] at k2
    exact k1.mul k2
  have d2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt β₀ ((d1 .weak).add (d1 .amp))
  -- the functional near `β₀`
  have hev : (fun β => if hβ : βmin ≤ β then (PF.five β hβ).sigmaFn u v else 0) =ᶠ[𝓝 β₀]
      fun β => (pinH ω ν β (refA ν β₀) (dom0Incl ha₀ (G.Φ .weak β₀ h₀ β)) * G.Ψ .weak β₀ h₀ β U +
        pinH ω ν β (refA ν β₀) (dom0Incl ha₀ (G.Φ .amp β₀ h₀ β)) * G.Ψ .amp β₀ h₀ β U).re := by
    have key : ∀ i, ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β, (pinH ω ν β (refA ν β₀) (dom0Incl ha₀ (G.Φ i β₀ h₀ β)) *
        G.Ψ i β₀ h₀ β U).re = (PF.five β hβ).pinCoeff i * (PF.five β hβ).psiFn i u v := by
      intro i
      filter_upwards [G.Φ_rep i β₀ h₀ hb0, G.Ψ_rep i β₀ h₀ hb0, Ioi_mem_nhds hb1, Ioi_mem_nhds hb3] with β q1 q2 q3 q4 hβ
      have haβ := (PF.coupled β hβ).ha
      obtain ⟨k1, k2⟩ := h3 β hβ (le_of_lt q4) i
      have hP := (h1 β q3).1
      have e1 : pinH ω ν β (refA ν β₀) (colIn (PF.five β hβ) i (refA ν β₀)) = (((PF.five β hβ).pinCoeff i : ℝ) : ℂ) := by
        show pinH ω ν β (refA ν β₀) (toX2 (refA ν β₀) ((PF.five β hβ).phiU i) ((PF.five β hβ).phiV i)) = _
        rw [pinH_toX2_memLp PF.hwPin hP (memLp_complex (k2.memLp0 ha₀)), ← VIIB.pinCoeff_eq_pinFnAt]
      have e2 := q2 hβ U (toX2 (refA ν β) u v) (by
        rw [hU]; exact sameFn_toX2 (hu _ ha₀) (hv _ ha₀) (hu _ haβ) (hv _ haβ))
      have hg : (G.g i β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.g_ne i β)
      rw [q1 hβ, map_smul, e1, e2, smul_eq_mul]
      have e3 : (G.g i β : ℂ) * (((PF.five β hβ).pinCoeff i : ℝ) : ℂ) * ((G.g i β : ℂ)⁻¹ *
          (PF.five β hβ).psi i (toX2 (refA ν β) u v)) =
          (((PF.five β hβ).pinCoeff i : ℝ) : ℂ) * (PF.five β hβ).psi i (toX2 (refA ν β) u v) := by
        field_simp
      rw [e3, Complex.re_ofReal_mul]
      rfl
    filter_upwards [key .weak, key .amp, Ioi_mem_nhds hb0] with β q1 q2 q3
    have hβ : βmin ≤ β := G.hβs.trans (le_of_lt q3)
    rw [dite_eq_left hβ, Complex.add_re, q1 hβ, q2 hβ]
    rfl
  have d3 : HasDerivAt (fun β => if hβ : βmin ≤ β then (PF.five β hβ).sigmaFn u v else 0) _ β₀ :=
    HasDerivAt.congr_of_eventuallyEq d2 hev
  unfold sigmaDotFn refDot
  rw [d3.deriv]
  have e4 : ∀ z : ℂ, β₀ * z.re = (((β₀ : ℝ) : ℂ) * z).re := fun z => (Complex.re_ofReal_mul β₀ z).symm
  rw [Complex.reCLM_apply, e4]
  congr 1
  unfold sigTerm ellDot SmoothModes.phiDot SmoothModes.psiDot SmoothModes.phi SmoothModes.phiD SmoothModes.psi
  simp only [map_smul, smul_eq_mul, smul_apply]
  ring

end Formula

/-! ### The final family -/

/-- The temperature of the central columns on the support of the pin weight. -/
theorem central_strip {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) : ∃ N : PosPoly, ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β,
    ∀ i ∈ centralModes, ∀ x ∈ Icc (1 / 2 : ℝ) 2, |innerC0 + Dyn.refP ν β * (x - 1)| ≤ 1 →
      |(Φ.PF.five β hβ).phiV i x| ≤ N.eval (refA ν β) := by
  have hν := hνI Φ
  obtain ⟨Nc, βc, -, h1⟩ := final_mainsec Φ PF.canonCutsData
  obtain ⟨β₂, -, h2⟩ := columns_contDiff Φ.PF
  obtain ⟨β₃, -, h3⟩ := V.strip_profile_bounds
  refine ⟨(PosPoly.const 100 (by norm_num)).mul Nc, ?_⟩
  filter_upwards [eventually_ge_atTop βc, eventually_ge_atTop β₂, eventually_ge_atTop β₃, ev_scales hν,
    eventually_ge_atTop (Real.exp 1)] with β q1 q2 q3 ⟨s1, s2, s3, s4, s5, _⟩ q4 hβ i hi x hx hη
  obtain ⟨-, -, -, -, -, -, hcen, -⟩ := h1 β hβ q1
  obtain ⟨c1, c2⟩ := hcen i hi
  have ha0 : 0 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx.1
  obtain ⟨-, -, -, -, k⟩ := h2 β hβ q2
  obtain ⟨-, -, k1, k2⟩ := k i
  have hN0 := Nc.eval_nonneg ha0
  -- `x` lies in the observation strip
  have hM1 : (1 : ℝ) ≤ PF.canonCutsData.M := by
    have h5 := PF.canonCutsData.hM_gt_Kin
    have h6 := PF.canonCutsData.hKin_gt_prof
    have h7 := PF.canonCutsData.hH
    linarith
  have hlP : 1 ≤ Real.log (Dyn.refP ν β) := by
    rw [Real.le_log_iff_exp_le hP0]; linarith
  have hxs : x ∈ stripSet (Dyn.refP ν β) PF.canonCutsData.M := by
    refine ⟨hx0, ?_⟩
    show |innerC0 + Dyn.refP ν β * (x - 1)| ≤ _
    refine hη.trans ?_
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul hM1 hlP zero_le_one (by linarith)
  have h5 := le_stripSup hP0 k1.continuous.continuousOn k2.continuous.continuousOn hxs
  have h6 : stripSupFn (Dyn.refP ν β) PF.canonCutsData.M ((Φ.PF.five β hβ).chiU i) ((Φ.PF.five β hβ).chiV i) ≤
      Nc.eval (refA ν β) := by
    have h7 : 0 ≤ (refA ν β) ^ (-(1 / 4 : ℝ)) * xNorm (refA ν β) (fun x => √(profEvalE ν β x) *
        (Φ.PF.five β hβ).chiU i x) := mul_nonneg (Real.rpow_nonneg ha0 _) (xNorm_nonneg _ _)
    have h8 : y0FnNorm (refA ν β) (Dyn.refP ν β) PF.canonCutsData.M (profEvalE ν β) ((Φ.PF.five β hβ).chiU i)
        ((Φ.PF.five β hβ).chiV i) ≤ Nc.eval (refA ν β) := by
      have h9 : 0 ≤ y0FnNorm (refA ν β) (Dyn.refP ν β) PF.canonCutsData.M (profEvalE ν β) ((Φ.PF.five β hβ).chiU i)
        ((Φ.PF.five β hβ).chiV i) := y0FnNorm_nonneg (by linarith) _ _ _ _ _
      exact (le_mul_of_one_le_left h9 hP1).trans c1
    unfold y0FnNorm at h8
    linarith
  have h7 : |(Φ.PF.five β hβ).chiV i x| ≤ Nc.eval (refA ν β) := h5.2.trans h6
  obtain ⟨-, -, -, g4, -⟩ := h3 ν hν β q3
  have h8 := (g4 x hx0).2
  have e : (Φ.PF.five β hβ).phiV i x = (Φ.PF.five β hβ).chiV i x + (Φ.PF.five β hβ).pinCoeff i * refFaV ν β x := by
    unfold FiveModeData.chiV; ring
  rw [e, PosPoly.eval_mul, PosPoly.eval_const]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h9 : |(Φ.PF.five β hβ).pinCoeff i| * |refFaV ν β x| ≤ 90 * Nc.eval (refA ν β) := by
    calc |(Φ.PF.five β hβ).pinCoeff i| * |refFaV ν β x| ≤ |(Φ.PF.five β hβ).pinCoeff i| * (30 * Dyn.refP ν β * (1 + x)) :=
          mul_le_mul_of_nonneg_left h8 (abs_nonneg _)
      _ = (Dyn.refP ν β * |(Φ.PF.five β hβ).pinCoeff i|) * (30 * (1 + x)) := by ring
      _ ≤ Nc.eval (refA ν β) * (30 * (1 + x)) := mul_le_mul_of_nonneg_right c2 (by linarith)
      _ ≤ Nc.eval (refA ν β) * 90 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hN0
      _ = _ := by ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **`|σ̇(U)| ≤ N(a)‖U‖_{X²}`** for the final family. -/
theorem sigmaDot_bound {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) : ∃ N : PosPoly, ∀ᶠ β in atTop,
    ∀ _ : Φ.β₁ ≤ β, ∀ u v : ℝ → ℝ, InL2 u → InL2 v →
      |sigmaDotFn Φ.PF β u v| ≤ N.eval (refA ν β) * x2Norm (refA ν β) u v := by
  have hν := hνI Φ
  have h := Φ.isNamed
  obtain ⟨G, g1, g2⟩ := exists_smoothModes h
  obtain ⟨β₁, hβ₁, h1⟩ := sigmaDot_formula h G
  obtain ⟨C₂, n₂, hC₂, β₂, -, h2⟩ := central_dot_family h G (g1 .amp (Or.inl rfl)) (g2 .weak (Or.inl rfl))
  obtain ⟨C₃, n₃, hC₃, β₃, h3⟩ := central_common h
  obtain ⟨β₄, -, h4⟩ := SmoothModes.deriv_formulas h G
  obtain ⟨C₅, hC₅, h5⟩ := pinH_norm Φ.hwPin hν
  obtain ⟨C₆, β₆, hC₆, h6⟩ := ellDot_bound_strip Φ.hwPin hν
  obtain ⟨N₇, h7⟩ := central_strip Φ
  obtain ⟨N₈, h8⟩ := pinCoeff_central_le Φ
  obtain ⟨β₉, h9⟩ := h.columns_classical
  obtain ⟨Na, hNa⟩ := exists_posPoly_ge C₂ n₂
  obtain ⟨Nb, hNb⟩ := exists_posPoly_ge C₃ n₃
  -- the polynomial
  obtain ⟨c5, hc5⟩ : ∃ c5 : PosPoly, c5 = PosPoly.const (C₅ + 1) (by linarith) := ⟨_, rfl⟩
  obtain ⟨c6, hc6⟩ : ∃ c6 : PosPoly, c6 = PosPoly.const (C₆ + 1) (by linarith) := ⟨_, rfl⟩
  obtain ⟨Nd, hNd⟩ : ∃ Nd : PosPoly, Nd = ((PosPoly.const 3 (by norm_num)).mul (Nb.mul (Nb.mul Nb))).add
      ((Na.mul (Nb.add (PosPoly.const 1 one_pos))).mul Na) := ⟨_, rfl⟩
  refine ⟨(PosPoly.const 2 two_pos).mul ((((c6.mul (N₇.add N₈)).add (c5.mul Nd)).mul Na).add ((c5.mul Na).mul Na)), ?_⟩
  filter_upwards [eventually_gt_atTop β₁, eventually_gt_atTop β₂, eventually_ge_atTop β₃, eventually_gt_atTop β₄, h5,
    eventually_gt_atTop β₆, h7, h8, eventually_ge_atTop β₉, ev_scales hν] with β q1 q2 q3 q4 q5 q6 q7 q8 q9
      ⟨s1, s2, s3, s4, s5, _⟩ h₀ u v hu hv
  have ha0 : 0 ≤ refA ν β := by linarith
  have hapos : 0 < refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have hb : G.βs < β := lt_of_le_of_lt hβ₁ q1
  obtain ⟨U, hU⟩ : ∃ U, U = toX2 (refA ν β) u v := ⟨_, rfl⟩
  have hUn : ‖U‖ ≤ x2Norm (refA ν β) u v := by
    rw [hU]; exact VIIA.norm_toLpOU_pair_le_x2Norm (hu _ hapos) (hv _ hapos)
  obtain ⟨X, hX⟩ : ∃ X, X = x2Norm (refA ν β) u v := ⟨_, rfl⟩
  rw [← hX] at hUn ⊢
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hUn
  obtain ⟨na, hna⟩ : ∃ n, n = Na.eval (refA ν β) := ⟨_, rfl⟩
  obtain ⟨nb, hnb⟩ : ∃ n, n = Nb.eval (refA ν β) := ⟨_, rfl⟩
  obtain ⟨n7, hn7⟩ : ∃ n, n = N₇.eval (refA ν β) := ⟨_, rfl⟩
  obtain ⟨n8, hn8⟩ : ∃ n, n = N₈.eval (refA ν β) := ⟨_, rfl⟩
  have hna' := hNa (refA ν β) ha0
  have hnb' := hNb (refA ν β) ha0
  rw [← hna] at hna'
  rw [← hnb] at hnb'
  have hn70 : 0 ≤ n7 := by rw [hn7]; exact N₇.eval_nonneg ha0
  have hn80 : 0 ≤ n8 := by rw [hn8]; exact N₈.eval_nonneg ha0
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := h2 β q2 h₀ _ rfl
  obtain ⟨m1, m2, BS, BA, -⟩ := h3 β h₀ q3 _ rfl
  have hM0 : 0 ≤ C₃ * refA ν β ^ n₃ := by linarith
  have hnb0 : 0 ≤ nb := hM0.trans hnb'
  have hna0 : 0 ≤ na := le_trans (by positivity) hna'
  have hμP : refMu ν β * Dyn.refP ν β ≤ nb := m2.trans hnb'
  -- one central mode
  have key : ∀ i ∈ centralModes, |G.g i β| ≤ 1 → ‖G.psiDot i h₀‖ ≤ na → ‖G.gam i h₀‖ ≤ na * (nb + 1) →
      ‖G.phi i h₀‖ ≤ na → ‖G.psi i h₀‖ ≤ na →
      ‖G.redS i h₀ (opDot (Φ.PF.coupled β h₀) (dom0OfDom (Φ.PF.coupled β h₀).ha ((Φ.PF.five β h₀).phi i)))‖ ≤
        3 * (nb * (nb * nb)) →
      ‖sigTerm G i h₀ U‖ ≤ (((C₆ + 1) * (n7 + n8) + (C₅ + 1) * (3 * (nb * (nb * nb)) + na * (nb + 1) * na)) * na +
        (C₅ + 1) * na * na) * X := by
    intro i hi hg e1 e2 e3 e4 e5
    have ha := (Φ.PF.coupled β h₀).ha
    obtain ⟨k1, k2⟩ := h9 β h₀ q9 i
    -- `φ̇_i`
    have f1 : ‖dom0Incl ha (G.phiDot i h₀)‖ ≤ 3 * (nb * (nb * nb)) + na * (nb + 1) * na := by
      rw [(h4 β h₀ q4 i).2]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have e6 : G.phiD i h₀ = (G.g i β : ℂ) • dom0OfDom ha ((Φ.PF.five β h₀).phi i) := by
          apply dom0Incl_injective ha
          rw [map_smul, dom0Incl_dom0OfDom]; exact G.phi_eq i h₀ hb
        rw [e6, map_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hg).trans e5
      · rw [norm_smul]
        exact mul_le_mul e2 e3 (norm_nonneg _) (by positivity)
    -- `ℓ̇φ_i`
    have f2 : ‖ellDot wPin ν β (G.phi i h₀)‖ ≤ (C₆ + 1) * (n7 + n8) := by
      rw [G.phi_eq i h₀ hb, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, phi_eq_toX2 (Φ.PF.five β h₀) i]
      refine (mul_le_of_le_one_left (norm_nonneg _) hg).trans ?_
      refine ((h6 β q6).2 k1 k2 n7 hn70 fun x hx hη => ?_).trans ?_
      · rw [hn7]; exact q7 h₀ i hi x hx hη
      · rw [← VIIB.pinCoeff_eq_pinFnAt]
        have f3 : |(Φ.PF.five β h₀).pinCoeff i| ≤ n8 := by
          refine (q8 h₀ i hi).trans ?_
          rw [← hn8]; exact div_le_self hn80 hP1
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have f4 : ‖pinH wPin ν β (refA ν β) (dom0Incl ha (G.phiDot i h₀))‖ ≤
        (C₅ + 1) * (3 * (nb * (nb * nb)) + na * (nb + 1) * na) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (by linarith) f1 (norm_nonneg _) (by linarith))
    have f5 : ‖pinH wPin ν β (refA ν β) (G.phi i h₀)‖ ≤ (C₅ + 1) * na :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (by linarith) e3 (norm_nonneg _) (by linarith))
    have f6 : ‖G.psi i h₀ U‖ ≤ na * X := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul e4 hUn (norm_nonneg _) hna0)
    have f7 : ‖G.psiDot i h₀ U‖ ≤ na * X := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul e1 hUn (norm_nonneg _) hna0)
    unfold sigTerm
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have f8 := (norm_add_le (ellDot wPin ν β (G.phi i h₀)) (pinH wPin ν β (refA ν β) (dom0Incl ha (G.phiDot i h₀)))).trans
      (add_le_add f2 f4)
    have f9 := mul_le_mul f8 f6 (norm_nonneg _) (by positivity)
    have f10 := mul_le_mul f5 f7 (norm_nonneg _) (by positivity)
    refine (add_le_add f9 f10).trans (le_of_eq ?_)
    ring
  have hM3 : 3 * (C₃ * refA ν β ^ n₃) ^ 3 ≤ 3 * (nb * (nb * nb)) := by
    have := pow_le_pow_left₀ hM0 hnb' 3
    calc 3 * (C₃ * refA ν β ^ n₃) ^ 3 ≤ 3 * nb ^ 3 := by linarith
      _ = _ := by ring
  have hw := key .weak (by simp [centralModes]) (weak_factor (Φ.PF.five β h₀).hnorm_weak (g2 .weak (Or.inl rfl) β h₀)).1
    (d2.trans hna') (d4.trans (hna'.trans (le_mul_of_one_le_right hna0 (by linarith)))) (d6.trans hna') (d8.trans hna')
    ((BS.red_dot h G m1).trans hM3)
  have hgA : |G.g .amp β| ≤ 1 := by rw [g1 .amp (Or.inl rfl) β, abs_one]
  have hμP0 : 0 ≤ refMu ν β * Dyn.refP ν β := by
    have h10 := norm_nonneg (G.gam .amp h₀)
    by_contra hneg
    push Not at hneg
    have h11 : 0 < C₂ * refA ν β ^ n₂ := by positivity
    have h12 := mul_neg_of_pos_of_neg h11 hneg
    linarith
  have ha' := key .amp (by simp [centralModes]) hgA (d1.trans hna') (d3.trans (mul_le_mul hna' (by linarith) hμP0 hna0))
    (d5.trans hna') (d7.trans hna') ((BA.red_dot h G m1).trans hM3)
  rw [h1 β h₀ q1 hu hv, ← hU]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ((add_le_add hw ha').trans (le_of_eq ?_)))
  rw [hNd, hc5, hc6]
  simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
  rw [← hna, ← hnb, ← hn7, ← hn8]
  ring

end ThermoBlowup.Datum
