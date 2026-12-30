import ThermoBlowup.ExactFrameRow
import ThermoBlowup.ExactUnstable
import ThermoBlowup.ExactCentral
import ThermoBlowup.FimiPinFamily

/-!
# Lemma `uc8:kappa`: the connection coefficients of the frame modes

* `ellDot_bound_family`: the parameter derivative of the pin, `|ℓ̇(φ_j)| ≤ N(a)P` for the pinned frame columns;
* `frame_prepared_family`, `red_split`: the prepared bound of the regular part of the source `𝓛̇φ_j` and the splitting
  of the reduced resolvent;
* **`kappa_bound_family`**: `|ℓ̇(φ_j)| ≤ N(a)P` and `|ℓ(S_j𝓛̇φ_j)| ≤ N(a)P`, `j ∈ {1, 2}`, which are the two terms of the
  connection coefficient `ϰ_j`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.HalfDisc

/-! ### The parameter derivative of the pin -/

set_option maxHeartbeats 1000000 in
/-- **The parameter derivative of the pin**: `|ℓ̇U| ≤ C(sup_{[1/2, 2]}|U_v| + |ℓU|)` for classical `U`. -/
theorem ellDot_bound_family {ω : ℝ → ℝ} (hω : IsPinWeight ω) {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ (C β₁ : ℝ), 0 ≤ C ∧ ∀ β, β₁ < β → 0 < refA ν β ∧
      ∀ {u u₁ u₂ v v₁ v₂ : ℝ → ℝ}, ClassicalNeumann u u₁ u₂ → ClassicalNeumann v v₁ v₂ → ∀ S : ℝ,
        (∀ x ∈ Icc (1 / 2 : ℝ) 2, |v x| ≤ S) →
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
  refine ⟨ha0, fun {u u₁ u₂ v v₁ v₂} hu hv S hS => ?_⟩
  obtain ⟨hP0, hC1⟩ := h1 β b1
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have hvc : ContinuousOn v (Icc (1 / 2) 2) := hv.cont0.mono fun x hx => le_trans (by norm_num) hx.1
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 1 ⟨by norm_num, by norm_num⟩)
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
      have k1 : |g' x| ≤ 3 * B / Dyn.refP ν β := by
        rw [hg']
        show |deriv ω (innerC0 + Dyn.refP ν β * (x - 1)) * (x - 1)| ≤ _
        rw [abs_mul]
        rcases le_or_gt |innerC0 + Dyn.refP ν β * (x - 1)| 1 with h | h
        · have k2 : |x - 1| ≤ 3 / Dyn.refP ν β := by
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
        · rw [hd0 _ h, abs_zero, zero_mul]; positivity
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |g' x| * |v x| ≤ 3 * B / Dyn.refP ν β * S := mul_le_mul k1 (hS x hx') (abs_nonneg _) (by positivity)
        _ = _ := by ring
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

/-! ### Lemma `uc8:kappa` -/

/-- The pin functional on the form domain. -/
lemma pinH_eq_pinX_form {ω : ℝ → ℝ} {ν β a : ℝ} {ha : 0 < a} (hω : IsPinWeight ω) (hP : 0 < Dyn.refP ν β)
    {U : H2Space a} (hU : R10.pairFormDomain ha U) :
    pinH ω ν β a U = R10.pinX ha ω (Dyn.refP ν β) (profW' ν β) U := by
  have hcond : 0 < Dyn.refP ν β ∧ Continuous ω ∧ ∀ η, 1 ≤ |η| → ω η = 0 := ⟨hP, hω.1.continuous, hω.2.1⟩
  rw [R10.pinX_eq_pinCLM hP hω.1.continuous hω.2.1 hU.2]
  unfold pinH
  rw [dite_eq_left hcond]

/-- The fuel component of a prepared source is prepared. -/
lemma preparedLow_fst {a P H J Kg N : ℝ} (hP : 0 < P) {g : H2Space a} (hg : R10.PreparedLow P H J Kg N g) :
    R10.PreparedLow P H J Kg N ((g.1, 0) : H2Space a) := by
  have hN := FimiRed.preparedLow_nonneg hP hg
  obtain ⟨gu, gv, c1, c2, a1, a2, b1, b2⟩ := hg.exists_rep
  refine ⟨⟨gu, fun _ => 0, c1, continuousOn_const, a1, ?_, fun x hx => ⟨(b1 x hx).1, by rw [norm_zero]; exact hN⟩,
    b2⟩, hg.hnorm_fst, by
      show ‖(0 : HSpace a)‖ ≤ _
      rw [norm_zero]; positivity⟩
  exact Lp.coeFn_zero _ _ _

/-- **The frame columns and their dilations as prepared sources**, in the normalization `ℓφ_j = 1`. -/
theorem frame_prepared_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}, IsNamed PF lam →
      ∀ H J M : ℝ, 0 ≤ H → 1 ≤ J → 0 ≤ M → ∃ K₀ : ℝ, ∀ K ≥ K₀, ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ,
        ∀ β (hβ : βmin ≤ β), β₁ ≤ β → ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) → ∀ N P : ℝ,
          N = C * refA ν β ^ n → P = Dyn.refP ν β →
          R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof P M
            (((PF.five β hβ).phi j : H2Space (refA ν β)) - refColAt ν β (refA ν β)) ≤ N ∧
          ‖((PF.five β hβ).phi j : H2Space (refA ν β))‖ ≤ N * √P ∧
          R10.PreparedLow P H J K (N * P) ((PF.five β hβ).phi j : H2Space (refA ν β)) ∧
          R10.PreparedLow P H J K (N * P ^ 2) (dilProd (PF.coupled β hβ).ha ((PF.five β hβ).phi j)) := by
  obtain ⟨ε, hε, h1⟩ := uc8_pinned_family
  refine ⟨ε, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨l, hl, h2⟩ := h1 hL1 hL2
  intro ω βmin PF lam h H J M hH hJ hM
  obtain ⟨N₀, -⟩ := DynCold.exists_posPoly_ge 1 1
  obtain ⟨K₀, h3⟩ := h2 PF.hwPin N₀ H J M hH hJ hM
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨C, n, hC, β₁, h4⟩ := h3 K hK
  obtain ⟨β₂, h5⟩ := h.named.eq_frame hl
  refine ⟨C, n, hC, max β₁ β₂, fun β hβ hb j hj N P hN hP => ?_⟩
  obtain ⟨b1, b2⟩ := max_le_iff.mp hb
  obtain ⟨i, hi, hie⟩ : ∃ i ∈ ({1, 2} : Finset ℕ), lam j β = l i β := by
    obtain ⟨k1, k2⟩ := h5 β b2
    rcases hj with rfl | rfl
    · exact ⟨1, by simp, k1⟩
    · exact ⟨2, by simp, k2⟩
  have he : (PF.five β hβ).eig j = l i β := (h.eig_eq β hβ j).trans hie
  have hc : R10.pinX (PF.coupled β hβ).ha ω P (profW' ν β) ((PF.five β hβ).phi j : H2Space (refA ν β)) = 1 := by
    rw [hP]; exact pin_frame (PF.five β hβ) hj
  have hne : ((PF.five β hβ).phi j : H2Space (refA ν β)) ≠ 0 := fun h0 => by
    have h6 := (PF.five β hβ).hbiorth j j
    rw [h0, map_zero, ite_eq_left rfl] at h6
    exact zero_ne_one h6
  obtain ⟨-, h6⟩ := h4 β b1 (PF.coupled β hβ) i hi
  obtain ⟨-, ⟨-, k1⟩, ⟨-, k2, m1, m2, -⟩, ⟨k3, k4⟩, -⟩ := h6 ((PF.five β hβ).phi j)
    (by rw [(PF.five β hβ).hphi_eig, he]) hne P N _ _ _ _ _ _ _ _ _ hP hN rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
  rw [hc, norm_one, mul_one] at k2 k3 k4
  rw [hc, norm_one, mul_one, one_smul] at k1
  refine ⟨k1, k2, k3, ?_⟩
  have e : dilProd (PF.coupled β hβ).ha ((PF.five β hβ).phi j) = (-1 : ℂ) •
      ((R10.toLpOU (refA ν β) (fun x : ℝ => -((x : ℂ) * ouRepD (PF.coupled β hβ).ha
        ((PF.five β hβ).phi j : H2Space (refA ν β)).1 x)),
        R10.toLpOU (refA ν β) (fun x : ℝ => -((x : ℂ) * ouRepD (PF.coupled β hβ).ha
          ((PF.five β hβ).phi j : H2Space (refA ν β)).2 x))) : H2Space (refA ν β)) := by
    obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp ((PF.five β hβ).phi j).2
    refine Prod.ext ?_ ?_
    · refine Lp.ext ?_
      filter_upwards [dilOp_ae (PF.coupled β hβ).ha ⟨_, p1⟩, rep_smul (-1) (toLpOU_ae m1)] with x q1 q2
      refine q1.trans (Eq.trans ?_ q2.symm)
      ring
    · refine Lp.ext ?_
      filter_upwards [dilOp_ae (PF.coupled β hβ).ha ⟨_, p2⟩, rep_smul (-1) (toLpOU_ae m2)] with x q1 q2
      refine q1.trans (Eq.trans ?_ q2.symm)
      ring
  rw [e]
  have k5 := FimiRed.preparedLow_smul (-1 : ℂ) k4
  rwa [norm_neg, norm_one, one_mul] at k5

/-! ### The connection coefficients -/

/-- `ℓS_jg = ℓS_j^𝒜g + Σ_{i central} ψ_i(g)[(λ_j − λ_i)⁻¹ − (λ_j + a)⁻¹]ℓφ_i` for a functional `ℓ`. -/
lemma red_split {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) {j : ModeIdx}
    (h1 : j ≠ .weak) (h2 : j ≠ .amp) (l1 : S.eig j ≠ S.eig .weak) (l2 : S.eig j ≠ S.eig .amp)
    {Sj SA : H2Space a →L[ℂ] H2Space a} (hSj : Sj = cauchyRes D.res (S.eig j : ℂ) (S.rad j) (S.eig j : ℂ))
    (hSA : SA = Sj * S.projComp + ((S.eig j + a : ℝ) : ℂ)⁻¹ • S.projCentral) (ℓ : H2Space a →L[ℂ] ℂ)
    (g : H2Space a) :
    ℓ (Sj g) = ℓ (SA g) +
      S.psi .weak g * ((((S.eig j - S.eig .weak : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) *
        ℓ (S.phi .weak : H2Space a)) +
      S.psi .amp g * ((((S.eig j - S.eig .amp : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) *
        ℓ (S.phi .amp : H2Space a)) := by
  have hP := central_apply S g
  have e1 : Sj (S.projCentral g) =
      S.psi .weak g • (((S.eig j - S.eig .weak : ℝ) : ℂ)⁻¹ • (S.phi .weak : H2Space a)) +
        S.psi .amp g • (((S.eig j - S.eig .amp : ℝ) : ℂ)⁻¹ • (S.phi .amp : H2Space a)) := by
    rw [hP, map_add, map_smul, map_smul, hSj, red_phi S h1 l1, red_phi S h2 l2]
  have e2 : SA g = Sj (g - S.projCentral g) + ((S.eig j + a : ℝ) : ℂ)⁻¹ • S.projCentral g := by
    rw [hSA]; rfl
  have e3 : Sj g = SA g + Sj (S.projCentral g) - ((S.eig j + a : ℝ) : ℂ)⁻¹ • S.projCentral g := by
    rw [e2, map_sub]; abel
  rw [e3, map_sub, map_add, e1, hP]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 4000000 in
/-- **Lemma `uc8:kappa` (The connection coefficients)** for every profile family with the named eigenvalues:
`|ℓ̇(φ_j)| ≤ N(a)P` and `|ℓ(S_j𝓛̇φ_j)| ≤ N(a)P` for `j ∈ {1, 2}` (`ℓφ_j = 1`). -/
theorem kappa_bound_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}, IsNamed PF lam →
      ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, ∀ β (hβ : βmin ≤ β), β₁ ≤ β →
        ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) →
          ‖ellDot ω ν β ((PF.five β hβ).phi j : H2Space (refA ν β))‖ ≤ C * refA ν β ^ n * Dyn.refP ν β ∧
          ‖pinH ω ν β (refA ν β) (cauchyRes (PF.coupled β hβ).res ((PF.five β hβ).eig j : ℂ)
            ((PF.five β hβ).rad j) ((PF.five β hβ).eig j : ℂ) (opDot (PF.coupled β hβ)
              (dom0OfDom (PF.coupled β hβ).ha ((PF.five β hβ).phi j))))‖ ≤ C * refA ν β ^ n * Dyn.refP ν β := by
  obtain ⟨ε, hε, h1⟩ := frame_prepared_family
  refine ⟨ε, hε, fun {ν} hL1 hL2 {ω βmin PF lam} hN => ?_⟩
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hω := PF.hwPin
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hn := hN.named
  obtain ⟨K₀, h1⟩ := h1 hL1 hL2 hN 6 1 801 (by norm_num) le_rfl (by norm_num)
  obtain ⟨C₁, n₁, hC₁, β₁, h1⟩ := h1 (max K₀ 0) (le_max_left _ _)
  obtain ⟨C₂, n₂, β₂, hC₂, h2⟩ := uc8_Sj_family hN (M := 801) (H := 6) (J := 1) (Kg := max K₀ 0) (by norm_num) le_rfl
    zero_le_one (le_max_right _ _)
  obtain ⟨C₃, n₃, hC₃, β₃, h3⟩ := filteredprepv6_columns_of hν1 hν2 hn.central hω 801
  obtain ⟨β₄, h4⟩ := react_density_family
  obtain ⟨β₅, h5⟩ := opDot_split_family
  obtain ⟨C₆, n₆, β₆, hC₆, h6⟩ := hN.mode_bounds
  obtain ⟨M₀, hM₀, h0⟩ := wpoly_family 2
  obtain ⟨C₇, n₇, hC₇, β₇, h7⟩ := central_common hN
  obtain ⟨C₈, β₈, hC₈, h8⟩ := ellDot_bound_family hω hνI
  obtain ⟨β₉, h9⟩ := hN.columns_classical
  obtain ⟨β₁₀, h10⟩ := frame_poles_family hνI hn 1
  obtain ⟨β₁₁, h11⟩ := family_a_mu_large canonColdFamily 1 one_pos
  obtain ⟨β₁₂, h12⟩ := ampv4_family_column canonColdFamily hν1 hν2
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + C₂ + C₃ + C₆ * M₀ + C₇ + C₈ + 10 ^ 19 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n₁ + n₂ + n₃ + n₆ + n₇ + 5 := ⟨_, rfl⟩
  have hC6M : 1 ≤ C₆ * M₀ := one_le_mul_of_one_le_of_one_le hC₆ hM₀
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀]; linarith
  refine ⟨1000 * C₀ ^ 4, 4 * m, by nlinarith [one_le_pow₀ hC₀1 (n := 4)],
    max (max (max β₁ β₂) (max β₃ β₄)) (max (max (max β₅ β₆) (max β₇ (β₈ + 1)))
      (max (max β₉ β₁₀) (max (max β₁₁ β₁₂) βa))), fun β hβ hb j hj => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨b5, b6⟩, b7, b8⟩, ⟨b9, b10⟩, ⟨b11, b12⟩, ba⟩ := hb
  obtain ⟨ha5, haP⟩ := hβa β ba ν hνI
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  -- one polynomial for all bounds
  obtain ⟨K, hKd⟩ : ∃ K, K = C₀ * refA ν β ^ m := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by linarith
  have hKm : ∀ {C : ℝ} {k : ℕ}, 0 ≤ C → C ≤ C₀ → k ≤ m → C * refA ν β ^ k ≤ K := by
    intro C k h10 h11 h12
    rw [hKd]
    exact mul_le_mul h11 (pow_le_pow_right₀ ha1 h12) (by positivity) hC₀0
  have hK1 : 1 ≤ K := by
    have := hKm (C := 1) (k := 0) zero_le_one hC₀1 (Nat.zero_le _)
    simpa using this
  have K1 : C₁ * refA ν β ^ n₁ ≤ K := hKm (by linarith) (by rw [hC₀]; linarith) (by omega)
  have K2 : C₂ * refA ν β ^ n₂ ≤ K := hKm (by linarith) (by rw [hC₀]; linarith) (by omega)
  have K3 : C₃ * refA ν β ^ n₃ ≤ K := hKm (by linarith) (by rw [hC₀]; linarith) (by omega)
  have K4 : 10 ^ 19 * refA ν β ^ 5 ≤ K := hKm (by norm_num) (by rw [hC₀]; linarith) (by omega)
  have K6 : C₆ * M₀ * refA ν β ^ n₆ ≤ K := hKm (by linarith) (by rw [hC₀]; linarith) (by omega)
  have K7 : C₇ * refA ν β ^ n₇ ≤ K := hKm (by linarith) (by rw [hC₀]; linarith) (by omega)
  have K8 : C₈ ≤ K := by
    have := hKm (C := C₈) (k := 0) hC₈ (by rw [hC₀]; linarith) (Nat.zero_le _)
    simpa using this
  have hKK : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → K ^ k ≤ K ^ 4 := fun k _ hk => pow_le_pow_right₀ hK1 hk
  have hfin : 1000 * C₀ ^ 4 * refA ν β ^ (4 * m) = 1000 * K ^ 4 := by rw [hKd]; ring
  rw [hfin]
  have hK4 : K ≤ K ^ 4 := by simpa using hKK 1 le_rfl (by norm_num)
  have hK24 : K ^ 2 ≤ K ^ 4 := hKK 2 (by norm_num) (by norm_num)
  have hK34 : K ^ 3 ≤ K ^ 4 := hKK 3 (by norm_num) (by norm_num)
  -- the eigenvalues
  obtain ⟨-, r1, r2, -, h10'⟩ := h10 β b10
  have r1' := abs_le.mp r1
  have r2' := abs_le.mp r2
  have he : (PF.five β hβ).eig j = lam j β := hN.eig_eq β hβ j
  have hl : 9 / 10 * refA ν β ≤ lam j β := by rcases hj with rfl | rfl <;> linarith
  obtain ⟨-, hμ0, hμ1⟩ := h11 β b11 ν hνI
  have hμ1' : refMu ν β ≤ 1 := hμ1
  have hμ0' : 0 < refMu ν β := hμ0
  obtain ⟨-, -, -, -, da1, da2, dm, -⟩ := h12 β b12
  have hda : |β * deriv (refA ν) β| ≤ 3 := by
    have d1 : 9 / 5 ≤ β * deriv (refA ν) β := da1
    have d2 : β * deriv (refA ν) β ≤ 11 / 5 := da2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdm : |β * deriv (refMu ν) β| ≤ 5 := by
    have d1 : |β * deriv (refMu ν) β| ≤ 5 * refMu ν β := dm
    linarith
  -- the column
  obtain ⟨p1, p2, p3, p4⟩ := h1 β hβ b1 j hj _ _ rfl rfl
  obtain ⟨cφu, cφv⟩ := h9 β hβ b9 j
  have hφb := h6 β hβ b6 j
  have hφX := phi_eq_toX2 (PF.five β hβ) j
  obtain ⟨⟨⟨hFd, -⟩, -, -, -, hFy⟩, hcen⟩ := h3 β b3 (PF.coupled β hβ) _ _ rfl rfl
  have hφp : R10.pairFormDomain (PF.coupled β hβ).ha ((PF.five β hβ).phi j : H2Space (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain ((PF.five β hβ).phi j).2
  have hFp : R10.pairFormDomain (PF.coupled β hβ).ha (refColAt ν β (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain hFd
  have hsP : √(Dyn.refP ν β) ≤ Dyn.refP ν β := by
    rw [Real.sqrt_le_left hP0.le]
    nlinarith
  have hφn : ‖((PF.five β hβ).phi j : H2Space (refA ν β))‖ ≤ K * Dyn.refP ν β :=
    p2.trans (mul_le_mul K1 hsP (Real.sqrt_nonneg _) (by linarith))
  have hy : R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) 801
      ((PF.five β hβ).phi j : H2Space (refA ν β)) ≤ 2 * (K * Dyn.refP ν β) := by
    have e1 : ((PF.five β hβ).phi j : H2Space (refA ν β)) =
        (((PF.five β hβ).phi j : H2Space (refA ν β)) - refColAt ν β (refA ν β)) + refColAt ν β (refA ν β) := by abel
    rw [e1]
    refine (R10.y0Norm_add_le hP0 (hφp.sub hFp) hFp).trans ?_
    have e2 := hFy.trans (mul_le_mul_of_nonneg_right K3 hP0.le)
    have e3 := p1.trans K1
    have e4 : K ≤ K * Dyn.refP ν β := le_mul_of_one_le_right (by linarith) hP1
    linarith
  -- the weighted column
  obtain ⟨o1, o2⟩ := Submodule.mem_prod.mp ((PF.five β hβ).phi j).2
  have s1 := (ouRep_spec (PF.coupled β hβ).ha (mem_formDomain_of_ouDomain (PF.coupled β hβ).ha ⟨_, o1⟩)).1
  have s2 := (ouRep_spec (PF.coupled β hβ).ha (mem_formDomain_of_ouDomain (PF.coupled β hβ).ha ⟨_, o2⟩)).1
  have hKP : C₆ * refA ν β ^ n₆ * Dyn.refP ν β * M₀ ≤ K * Dyn.refP ν β := by
    have := mul_le_mul_of_nonneg_right K6 hP0.le
    refine le_trans (le_of_eq (by ring)) this
  have hwx : ∀ {f : ℝ → ℂ}, ContinuousOn f (Ici 0) →
      (∀ x, 0 < x → ‖f x‖ ≤ C₆ * refA ν β ^ n₆ * Dyn.refP ν β * (1 + x)) →
      ‖R10.toLpOU (refA ν β) (fun x : ℝ => (x : ℂ) * f x)‖ ≤ K * Dyn.refP ν β := by
    intro f hf hfb
    have hc : 0 ≤ C₆ * refA ν β ^ n₆ * Dyn.refP ν β := by positivity
    refine ((h0 (refA ν β) ha1 _ _ hc (Complex.continuous_ofReal.continuousOn.mul hf) fun x hx => ?_).2).trans hKP
    show ‖((x : ℝ) : ℂ) * f x‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    calc x * ‖f x‖ ≤ (1 + x) * (C₆ * refA ν β ^ n₆ * Dyn.refP ν β * (1 + x)) :=
          mul_le_mul (by linarith) (hfb x hx) (norm_nonneg _) (by linarith)
      _ = _ := by ring
  have hxu := hwx s1 fun x hx => by
    rw [(ouRep_phi (PF.five β hβ) j hx.le).1, Complex.norm_real, Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hφb x hx.le).1
  have hxv := hwx s2 fun x hx => by
    rw [(ouRep_phi (PF.five β hβ) j hx.le).2, Complex.norm_real, Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hφb x hx.le).1
  -- the reaction density
  obtain ⟨Hd, hHd⟩ : ∃ Hd : ℝ → ℂ, Hd = fun x => hDensC ν β
    (ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi j : H2Space (refA ν β)).1 x)
    (ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi j : H2Space (refA ν β)).2 x) x := ⟨_, rfl⟩
  obtain ⟨hHm, hHn⟩ := h4 β b4 ν hνI (PF.coupled β hβ) 801 le_rfl ((PF.five β hβ).phi j) Hd hHd
  have hsplit := h5 ν hνI β b5 (PF.coupled β hβ) (dom0OfDom (PF.coupled β hβ).ha ((PF.five β hβ).phi j))
    (R10.toLpOU (refA ν β) Hd) (by
      refine (toLpOU_ae hHm).trans (ae_of_all _ fun x => ?_)
      rw [hHd]; rfl)
  rw [dom0ToDom_dom0OfDom, dom0Incl_dom0OfDom] at hsplit
  obtain ⟨h, hh⟩ : ∃ h, h = R10.toLpOU (refA ν β) Hd := ⟨_, rfl⟩
  rw [← hh] at hsplit hHn
  have hhn : ‖h‖ ≤ 130 * (K ^ 2 * Dyn.refP ν β) := by
    have hKP1 : 0 ≤ K * Dyn.refP ν β := by positivity
    have e1 := mul_le_mul K4 hy (R10.y0Norm_nonneg _ _ _ _ _) (by linarith)
    have e2 : 32 / Dyn.refP ν β ^ 3 ≤ 32 := div_le_self (by norm_num) (one_le_pow₀ hP1)
    have e3 : 2 * ‖((PF.five β hβ).phi j : H2Space (refA ν β))‖ +
        ‖R10.toLpOU (refA ν β) (fun x : ℝ => (x : ℂ) * ouRep (PF.coupled β hβ).ha
          ((PF.five β hβ).phi j : H2Space (refA ν β)).1 x)‖ +
        ‖R10.toLpOU (refA ν β) (fun x : ℝ => (x : ℂ) * ouRep (PF.coupled β hβ).ha
          ((PF.five β hβ).phi j : H2Space (refA ν β)).2 x)‖ ≤ 4 * (K * Dyn.refP ν β) := by linarith
    have e4 := mul_le_mul e2 e3 (by positivity) (by norm_num)
    have e5 : K * Dyn.refP ν β ≤ K ^ 2 * Dyn.refP ν β :=
      mul_le_mul_of_nonneg_right (by nlinarith) hP0.le
    refine hHn.trans ((add_le_add e1 e4).trans ?_)
    have e6 : K * (2 * (K * Dyn.refP ν β)) = 2 * (K ^ 2 * Dyn.refP ν β) := by ring
    rw [e6]; linarith
  -- the functional and the two reduced resolvents
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = pinH ω ν β (refA ν β) := ⟨_, rfl⟩
  have hℓx : ∀ {U : H2Space (refA ν β)}, R10.pairFormDomain (PF.coupled β hβ).ha U →
      ℓ U = R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β) U := fun hU => by
    rw [hℓ]; exact pinH_eq_pinX_form hω hP0 hU
  obtain ⟨Sj, hSj⟩ : ∃ Sj, Sj = cauchyRes (PF.coupled β hβ).res ((PF.five β hβ).eig j : ℂ)
    ((PF.five β hβ).rad j) ((PF.five β hβ).eig j : ℂ) := ⟨_, rfl⟩
  obtain ⟨SA, hSA⟩ : ∃ SA, SA = Sj * (PF.five β hβ).projComp +
    (((PF.five β hβ).eig j + refA ν β : ℝ) : ℂ)⁻¹ • (PF.five β hβ).projCentral := ⟨_, rfl⟩
  obtain ⟨-, -, -, -, hprep, hburn, -⟩ := h2 β hβ b2 j hj _ _ rfl rfl Sj SA hSj hSA
  have hKP2 : C₂ * refA ν β ^ n₂ / Dyn.refP ν β ≤ K / Dyn.refP ν β := div_le_div_of_nonneg_right K2 hP0.le
  have hKP3 : 0 ≤ K / Dyn.refP ν β := by positivity
  have hprep' : ∀ {G G' : ℝ} {g : H2Space (refA ν β)}, R10.PreparedLow (Dyn.refP ν β) 6 1 (max K₀ 0) G g → G ≤ G' →
      ‖ℓ (SA g)‖ ≤ K / Dyn.refP ν β * G' := by
    intro G G' g hg hGG
    obtain ⟨u1, u2⟩ := hprep G g hg
    have hG0 := FimiRed.preparedLow_nonneg hP0 hg
    rw [hℓx u1]
    have u3 := (le_add_of_nonneg_left (R10.y0Norm_nonneg _ _ _ _ _)).trans u2
    exact u3.trans (mul_le_mul hKP2 hGG hG0 hKP3)
  have q1 := hprep' p4 (mul_le_mul_of_nonneg_right K1 (sq_nonneg (Dyn.refP ν β)))
  have q2 := hprep' (preparedLow_fst hP0 p3) (mul_le_mul_of_nonneg_right K1 hP0.le)
  have q3 : ‖ℓ (SA (R10.burnSource ν (PF.coupled β hβ).prof h))‖ ≤ K / Dyn.refP ν β * (130 * (K ^ 2 * Dyn.refP ν β)) := by
    obtain ⟨u1, -, u2⟩ := hburn h
    rw [hℓx u1]
    exact u2.trans (mul_le_mul hKP2 hhn (norm_nonneg _) hKP3)
  have hg : ‖ℓ (SA (opDot (PF.coupled β hβ) (dom0OfDom (PF.coupled β hβ).ha ((PF.five β hβ).phi j))))‖ ≤
      138 * (K ^ 3 * Dyn.refP ν β) := by
    rw [hsplit]
    simp only [map_add, map_smul]
    have w1 : ‖-((β * deriv (refA ν) β : ℝ) : ℂ) • ℓ (SA (dilProd (PF.coupled β hβ).ha ((PF.five β hβ).phi j)))‖ ≤
        3 * (K / Dyn.refP ν β * (K * Dyn.refP ν β ^ 2)) := by
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hda q1 (norm_nonneg _) (by norm_num)
    have w2 : ‖((β * deriv (refMu ν) β : ℝ) : ℂ) • ℓ (SA (((PF.five β hβ).phi j : H2Space (refA ν β)).1, 0))‖ ≤
        5 * (K / Dyn.refP ν β * (K * Dyn.refP ν β)) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hdm q2 (norm_nonneg _) (by norm_num)
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add w1 w2)) q3).trans ?_)
    have e1 : 3 * (K / Dyn.refP ν β * (K * Dyn.refP ν β ^ 2)) + 5 * (K / Dyn.refP ν β * (K * Dyn.refP ν β)) +
        K / Dyn.refP ν β * (130 * (K ^ 2 * Dyn.refP ν β)) = 3 * (K ^ 2 * Dyn.refP ν β) + 5 * K ^ 2 + 130 * K ^ 3 := by
      field_simp
    rw [e1]
    have e2 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK1 (by norm_num)
    have e3 := mul_le_mul_of_nonneg_right e2 hP0.le
    have e4 : K ^ 3 ≤ K ^ 3 * Dyn.refP ν β := le_mul_of_one_le_right (by positivity) hP1
    linarith
  -- the central parts
  obtain ⟨-, -, B1, B2, -⟩ := h7 β hβ b7 _ rfl
  have hinc : dom0Incl (PF.coupled β hβ).ha (dom0OfDom (PF.coupled β hβ).ha ((PF.five β hβ).phi j)) =
      ((PF.five β hβ).phi j : H2Space (refA ν β)) := dom0Incl_dom0OfDom _ _
  have t1 := B1.left (dom0OfDom (PF.coupled β hβ).ha ((PF.five β hβ).phi j))
  have t2 := B2.left (dom0OfDom (PF.coupled β hβ).ha ((PF.five β hβ).phi j))
  rw [hinc] at t1 t2
  have hφs : ‖((PF.five β hβ).phi j : H2Space (refA ν β))‖ ≤ K * Dyn.refP ν β := hφn
  have hK2P : 0 ≤ K * (K * Dyn.refP ν β) := by positivity
  have t1' := t1.trans (mul_le_mul K7 hφs (norm_nonneg _) (by linarith))
  have t2' := t2.trans (mul_le_mul K7 hφs (norm_nonneg _) (by linarith))
  have cen : ∀ {i : ModeIdx}, (i = .weak ∨ i = .amp) → ‖ℓ ((PF.five β hβ).phi i : H2Space (refA ν β))‖ ≤
      K / Dyn.refP ν β := by
    intro i hi
    rw [hℓx (R10.pairFormDomain.of_ouDomain ((PF.five β hβ).phi i).2)]
    have hφi := (PF.five β hβ).hphi_eig i
    have hcp := hN.centralPair β hβ
    refine ((hcen _ ((PF.five β hβ).phi i) hφi (by
      rcases hi with hi | hi
      · subst hi; exact Or.inl ⟨hN.eig_eq β hβ _, hcp.normS⟩
      · subst hi; exact Or.inr ⟨hN.eig_eq β hβ _, hcp.normA⟩) _ _ rfl rfl).1).trans ?_
    exact div_le_div_of_nonneg_right K3 hP0.le
  have hcr : ∀ i ∈ centralModes, |(PF.five β hβ).eig i| < refA ν β / 32 := fun i hi => by
    have := (PF.five β hβ).hcentral_in i hi
    rwa [hN.rad_eq β hβ] at this
  have w1 := abs_lt.mp (hcr .weak (by unfold centralModes; simp))
  have w2 := abs_lt.mp (hcr .amp (by unfold centralModes; simp))
  rw [← he] at hl
  have coef : ∀ {x y : ℝ}, 1 ≤ x → 1 ≤ y → ‖((x : ℝ) : ℂ)⁻¹ - ((y : ℝ) : ℂ)⁻¹‖ ≤ 2 := by
    intro x y hx hy
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inv, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith), abs_of_pos (by linarith)]
    have := inv_le_one_of_one_le₀ hx
    have := inv_le_one_of_one_le₀ hy
    linarith
  have hjw : j ≠ .weak ∧ j ≠ .amp := by rcases hj with rfl | rfl <;> exact ⟨by decide, by decide⟩
  constructor
  · -- `ℓ̇φ_j`
    obtain ⟨-, h8'⟩ := h8 β (by linarith)
    have hpin : pinFnAt ω ν β ((PF.five β hβ).phiU j) ((PF.five β hβ).phiV j) = 1 := by
      have e1 := pinH_toX2 ha0 hω hP0 cφu cφv
      have e2 := pinH_colIn (PF.five β hβ) hj ha0 cφu cφv hP0 hω.1.continuous hω.2.1
      unfold colIn at e2
      rw [e1] at e2
      exact_mod_cast e2
    have hS : ∀ x ∈ Icc (1 / 2 : ℝ) 2, |(PF.five β hβ).phiV j x| ≤ 3 * (K * Dyn.refP ν β) := by
      intro x hx
      have hx0 : 0 ≤ x := by linarith [hx.1]
      have e1 := (le_add_of_nonneg_left (abs_nonneg _)).trans (hφb x hx0).1
      have hc : 0 ≤ C₆ * refA ν β ^ n₆ * Dyn.refP ν β := by positivity
      have e2 := mul_le_mul_of_nonneg_left (by linarith [hx.2] : 1 + x ≤ 3) hc
      have e3 : C₆ * refA ν β ^ n₆ * Dyn.refP ν β ≤ C₆ * refA ν β ^ n₆ * Dyn.refP ν β * M₀ :=
        le_mul_of_one_le_right hc hM₀
      linarith
    have e1 := h8' cφu cφv _ hS
    rw [hpin, abs_one, ← hφX] at e1
    refine e1.trans ?_
    have hKP1 : 1 ≤ K * Dyn.refP ν β := one_le_mul_of_one_le_of_one_le hK1 hP1
    have e2 := mul_le_mul K8 (by linarith : 3 * (K * Dyn.refP ν β) + 1 ≤ 4 * (K * Dyn.refP ν β)) (by linarith)
      (by linarith)
    refine e2.trans ?_
    have e3 := mul_le_mul_of_nonneg_right hK24 hP0.le
    have e4 : 0 ≤ K ^ 4 * Dyn.refP ν β := by positivity
    have e5 : K * (4 * (K * Dyn.refP ν β)) = 4 * (K ^ 2 * Dyn.refP ν β) := by ring
    rw [e5]; linarith
  · rw [← hℓ, ← hSj, red_split (PF.five β hβ) hjw.1 hjw.2 (by linarith) (by linarith) hSj hSA ℓ]
    have f1 : ∀ {z c l : ℂ}, ‖z‖ ≤ K * (K * Dyn.refP ν β) → ‖c‖ ≤ 2 → ‖l‖ ≤ K / Dyn.refP ν β →
        ‖z * (c * l)‖ ≤ 2 * K ^ 3 := by
      intro z c l hz hc hl
      rw [norm_mul, norm_mul]
      have e1 := mul_le_mul hz (mul_le_mul hc hl (norm_nonneg _) (by norm_num)) (by positivity) hK2P
      refine e1.trans (le_of_eq ?_)
      field_simp
    have g1 := f1 t1' (coef (by linarith : 1 ≤ (PF.five β hβ).eig j - (PF.five β hβ).eig .weak)
      (by linarith : 1 ≤ (PF.five β hβ).eig j + refA ν β)) (cen (Or.inl rfl))
    have g2 := f1 t2' (coef (by linarith : 1 ≤ (PF.five β hβ).eig j - (PF.five β hβ).eig .amp)
      (by linarith : 1 ≤ (PF.five β hβ).eig j + refA ν β)) (cen (Or.inr rfl))
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hg g1)) g2).trans ?_)
    have e3 := mul_le_mul_of_nonneg_right hK34 hP0.le
    have e4 : K ^ 3 ≤ K ^ 3 * Dyn.refP ν β := le_mul_of_one_le_right (by positivity) hP1
    have e5 : 0 ≤ K ^ 4 * Dyn.refP ν β := by positivity
    linarith

end ThermoBlowup.Exact
