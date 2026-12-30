import ThermoBlowup.FinalChart
import ThermoBlowup.FinalGauge

/-!
# Ingredients of Proposition `rc9:cont`

* `columns_joint`: the columns `φ_{i,β}(x)` are jointly continuous in `(β, x)` with local polynomial bounds;
* `den_ne`: along a chart trajectory the denominator `pB − 𝒲̇` of the chart speed does not vanish;
* `traj_velocity`: the velocity of a chart trajectory is continuous.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.ChartC1

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

lemma dom0EvU_le {a₀ : ℝ} (ha₀ : 0 < a₀) {x : ℝ} (hx : 0 ≤ x) (w : dom0Submodule ha₀) :
    ‖dom0EvU ha₀ hx w‖ ≤ 9 * Real.exp (a₀ * (x + 1) ^ 2 / 4) * ‖w‖ := by
  refine ((dom0EvU ha₀ hx).le_opNorm w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- A family of functions given by evaluations of a continuous curve in the fixed domain is jointly continuous. -/
lemma joint_of_curve {a₀ : ℝ} {ha₀ : 0 < a₀} {w : ℝ → dom0Submodule ha₀} {β₀ x₀ : ℝ} (hw : ContinuousAt w β₀)
    {E : ∀ {x : ℝ}, 0 ≤ x → dom0Submodule ha₀ →L[ℂ] ℂ}
    (hE : ∀ {x : ℝ} (hx : 0 ≤ x) w, ‖E hx w‖ ≤ 9 * Real.exp (a₀ * (x + 1) ^ 2 / 4) * ‖w‖) {f : ℝ → ℝ → ℝ}
    (hf : ∀ᶠ β in 𝓝 β₀, ∀ x (hx : 0 ≤ x), f β x = (E hx (w β)).re) (hc : ContinuousOn (f β₀) (Ici 0)) (hx₀ : 0 ≤ x₀)
    {s : Set (ℝ × ℝ)} (hs : ∀ q ∈ s, 0 ≤ q.2) : ContinuousWithinAt (fun q : ℝ × ℝ => f q.1 q.2) s (β₀, x₀) := by
  have t1 : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝[s] (β₀, x₀)) (𝓝 β₀) :=
    (continuous_fst.tendsto (β₀, x₀)).mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝[s] (β₀, x₀)) (𝓝[Ici 0] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_snd.tendsto (β₀, x₀)).mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun q hq => hs q hq⟩
  -- the first part: the fixed function
  have c1 : Tendsto (fun q : ℝ × ℝ => f β₀ q.2) (𝓝[s] (β₀, x₀)) (𝓝 (f β₀ x₀)) := (hc x₀ hx₀).tendsto.comp t2
  -- the second part: the difference
  have c2 : Tendsto (fun q : ℝ × ℝ => 9 * Real.exp (a₀ * (q.2 + 1) ^ 2 / 4) * ‖w q.1 - w β₀‖) (𝓝[s] (β₀, x₀)) (𝓝 0) := by
    have h1 : Tendsto (fun q : ℝ × ℝ => 9 * Real.exp (a₀ * (q.2 + 1) ^ 2 / 4)) (𝓝[s] (β₀, x₀))
        (𝓝 (9 * Real.exp (a₀ * (x₀ + 1) ^ 2 / 4))) := by
      have : Continuous fun q : ℝ × ℝ => 9 * Real.exp (a₀ * (q.2 + 1) ^ 2 / 4) := by fun_prop
      exact (this.tendsto (β₀, x₀)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun q : ℝ × ℝ => ‖w q.1 - w β₀‖) (𝓝[s] (β₀, x₀)) (𝓝 0) := by
      have h3 := (hw.tendsto.sub_const (w β₀)).norm
      rw [sub_self, norm_zero] at h3
      exact h3.comp t1
    simpa using h1.mul h2
  have c3 : Tendsto (fun q : ℝ × ℝ => f q.1 q.2 - f β₀ q.2) (𝓝[s] (β₀, x₀)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ c2
    filter_upwards [t1.eventually hf, self_mem_nhdsWithin] with q hq hqs
    have hx := hs q hqs
    rw [hq q.2 hx, hf.self_of_nhds q.2 hx, ← Complex.sub_re, ← map_sub, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hE hx _)
  have c4 := c1.add c3
  rw [add_zero] at c4
  refine c4.congr fun q => ?_
  ring

/-- **The columns are jointly continuous in `(β, x)`** beyond a threshold, with locally uniform linear bounds. -/
theorem columns_joint (h : IsNamed PF lam) (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ i : ModeIdx,
      ContinuousOn (fun q : ℝ × ℝ => if hβ : βmin ≤ q.1 then (PF.five q.1 hβ).phiU i q.2 else 0)
        (Ioi (max β₁ G.βs) ×ˢ Ici 0) ∧
      ContinuousOn (fun q : ℝ × ℝ => if hβ : βmin ≤ q.1 then (PF.five q.1 hβ).phiV i q.2 else 0)
        (Ioi (max β₁ G.βs) ×ˢ Ici 0) ∧
      ∀ β₀, max β₁ G.βs < β₀ → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ β in 𝓝 β₀, ∀ (hβ : βmin ≤ β), ∀ x, 0 ≤ x →
        |(PF.five β hβ).phiU i x| + |(PF.five β hβ).phiV i x| ≤ A * (1 + x) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₄, h4⟩ := h.columns_classical
  obtain ⟨C, n, β₅, hC, h5⟩ := h.mode_bounds
  obtain ⟨β₆, -, h6⟩ := scale_locally_bounded hν
  refine ⟨max (max β₄ β₅) (max β₆ 2), lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans (le_max_right _ _)),
    fun i => ?_⟩
  have near : ∀ β₀, max (max (max β₄ β₅) (max β₆ 2)) G.βs < β₀ →
      G.βs < β₀ ∧ βmin ≤ β₀ ∧ (∀ᶠ β in 𝓝 β₀, βmin ≤ β ∧ β₄ ≤ β ∧ β₅ ≤ β) ∧ β₆ < β₀ ∧ β₄ ≤ β₀ := by
    intro β₀ hβ₀
    simp only [max_lt_iff] at hβ₀
    obtain ⟨⟨⟨b4, b5⟩, b6, -⟩, bs⟩ := hβ₀
    refine ⟨bs, G.hβs.trans bs.le, ?_, b6, b4.le⟩
    filter_upwards [lt_mem_nhds bs, lt_mem_nhds b4, lt_mem_nhds b5] with β q1 q2 q3
    exact ⟨G.hβs.trans (le_of_lt q1), le_of_lt q2, le_of_lt q3⟩
  -- the columns as evaluations of a curve
  have key : ∀ β₀ (_ : max (max (max β₄ β₅) (max β₆ 2)) G.βs < β₀) (h₀ : βmin ≤ β₀), ∀ᶠ β in 𝓝 β₀, ∀ x (hx : 0 ≤ x),
      (if hβ : βmin ≤ β then (PF.five β hβ).phiU i x else 0) =
        (dom0EvU (PF.coupled β₀ h₀).ha hx (G.Φ i β₀ h₀ β)).re ∧
      (if hβ : βmin ≤ β then (PF.five β hβ).phiV i x else 0) =
        (dom0EvV (PF.coupled β₀ h₀).ha hx (G.Φ i β₀ h₀ β)).re := by
    intro β₀ hβ₀ h₀
    obtain ⟨n1, -, n3, -, -⟩ := near β₀ hβ₀
    filter_upwards [G.Φ_rep i β₀ h₀ n1, n3] with β q ⟨m1, m2, _⟩ x hx
    obtain ⟨c1, c2⟩ := h4 β m1 m2 i
    obtain ⟨r1, r2⟩ := ouRep_smul_colIn (PF.five β m1) i (PF.coupled β₀ h₀).ha c1 c2 (G.g i β : ℂ) x hx
    rw [dite_eq_left m1, dite_eq_left m1, dom0EvU_apply, dom0EvV_apply, q m1, r1, r2, hg, Complex.ofReal_one, one_mul,
      one_mul, Complex.ofReal_re, Complex.ofReal_re]
    exact ⟨rfl, rfl⟩
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun β₀ hβ₀ => ?_⟩
  · obtain ⟨n1, n2, -, -, n5⟩ := near q.1 hq.1
    have cw : ContinuousAt (G.Φ i q.1 n2) q.1 := (G.Φ_C1 i q.1 n2 n1).continuousAt
    refine joint_of_curve (w := G.Φ i q.1 n2) (f := fun β x => if hβ : βmin ≤ β then (PF.five β hβ).phiU i x else 0) cw
      (E := fun hx => dom0EvU (PF.coupled q.1 n2).ha hx) (fun hx w => dom0EvU_le _ hx w)
      ((key q.1 hq.1 n2).mono fun β hβ x hx => (hβ x hx).1) ?_ hq.2 fun p hp => hp.2
    exact ((h4 q.1 n2 n5 i).1.cont0).congr fun x _ => dite_eq_left n2
  · obtain ⟨n1, n2, -, -, n5⟩ := near q.1 hq.1
    have cw : ContinuousAt (G.Φ i q.1 n2) q.1 := (G.Φ_C1 i q.1 n2 n1).continuousAt
    refine joint_of_curve (w := G.Φ i q.1 n2) (f := fun β x => if hβ : βmin ≤ β then (PF.five β hβ).phiV i x else 0) cw
      (E := fun hx => dom0EvV (PF.coupled q.1 n2).ha hx) (fun hx w => Dyn.Final.dom0EvV_le _ hx w)
      ((key q.1 hq.1 n2).mono fun β hβ x hx => (hβ x hx).2) ?_ hq.2 fun p hp => hp.2
    exact ((h4 q.1 n2 n5 i).2.cont0).congr fun x _ => dite_eq_left n2
  · obtain ⟨-, -, n3, n4, -⟩ := near β₀ hβ₀
    obtain ⟨A, hA, h7⟩ := h6 β₀ n4 C n 1
    refine ⟨A, hA, ?_⟩
    filter_upwards [n3, h7] with β ⟨_, _, m3⟩ q hβ x hx
    refine ((h5 β hβ m3 i x hx).1).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    rwa [pow_one] at q

/-! ### The speed along a trajectory -/

set_option maxHeartbeats 1000000 in
/-- **The denominator of the chart speed does not vanish along a trajectory**: at a zero of `D = pB − 𝒲̇` the convention
`e = 0` forces `β' = 0`, `D' = p²ABμ > 0`, so `β' ≥ c/(s − s*)` just after the zero, which is impossible. -/
theorem den_ne {ν : ℝ} {ρ : ℕ} (hρ : 2 ≤ ρ) {smax : EReal} {y : ChartTraj}
    (hβ1 : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → 1 < y.β s) (hK : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → 0 < y.K s)
    (hμ : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → 0 < refMu ν (y.β s))
    (hnum : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → 0 < 2 * refA ν (y.β s) - calWdot (y.β s) * refMu ν (y.β s))
    (ca : ContinuousOn (fun s => refA ν (y.β s)) {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax})
    (cμ : ContinuousOn (fun s => refMu ν (y.β s)) {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax})
    (ch : ContinuousOn y.h {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax})
    (dβ : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → HasDerivWithinAt y.β ((y.state s).phiBeta ν ρ)
      {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax} s)
    (dK : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → HasDerivWithinAt y.K ((y.state s).phiK ν)
      {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax} s) :
    ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → pExp ρ * chartB ρ (y.β s) (y.K s) - calWdot (y.β s) ≠ 0 := by
  intro s₀ h0 h1 hD0
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hp1 : 1 < pExp ρ := one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ))
  have hp0 : 0 < pExp ρ := by linarith
  obtain ⟨J, hJ⟩ : ∃ J : Set ℝ, J = {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax} := ⟨_, rfl⟩
  rw [← hJ] at ca cμ ch
  have hs₀ : s₀ ∈ J := by rw [hJ]; exact ⟨h0, h1⟩
  have b1 := hβ1 s₀ h0 h1
  have k1 := hK s₀ h0 h1
  -- `β'(s₀) = 0`
  have e0 : (y.state s₀).phiBeta ν ρ = 0 := by
    have : (y.state s₀).speedE ν ρ = 0 := by
      show Real.exp (2 * y.h s₀) * (2 * refA ν (y.β s₀) - pExp ρ * chartB ρ (y.β s₀) (y.K s₀) * refMu ν (y.β s₀)) /
        (pExp ρ * chartB ρ (y.β s₀) (y.K s₀) - calWdot (y.β s₀)) = 0
      rw [hD0, div_zero]
    unfold ChartState.phiBeta; rw [this, mul_zero]
  have d1 := dβ s₀ h0 h1
  rw [← hJ, e0] at d1
  have d2 := dK s₀ h0 h1
  rw [← hJ] at d2
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp (2 * y.h s₀) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; exact Real.exp_pos _
  obtain ⟨m0, hm0⟩ : ∃ m, m = refMu ν (y.β s₀) := ⟨_, rfl⟩
  have hm0' : 0 < m0 := by rw [hm0]; exact hμ s₀ h0 h1
  have eK : (y.state s₀).phiK ν = -(A * m0 * y.K s₀) := by rw [hA, hm0]; rfl
  rw [eK] at d2
  obtain ⟨B, hB⟩ : ∃ B, B = chartB ρ (y.β s₀) (y.K s₀) := ⟨_, rfl⟩
  have hr0 : 0 < y.β s₀ / (ρ * y.K s₀) := div_pos (by linarith) (mul_pos hρ0 k1)
  have hB0 : 0 < B := by rw [hB]; exact Real.rpow_pos_of_pos hr0 _
  -- the derivative of the denominator
  have d3 : HasDerivWithinAt (fun s => pExp ρ * chartB ρ (y.β s) (y.K s) - calWdot (y.β s)) (pExp ρ ^ 2 * A * B * m0) J s₀ := by
    have q1 : HasDerivWithinAt (fun s => y.β s / (ρ * y.K s)) (y.β s₀ / (ρ * y.K s₀) * (A * m0)) J s₀ := by
      refine (d1.div (d2.const_mul (ρ : ℝ)) (mul_pos hρ0 k1).ne').congr_deriv ?_
      field_simp; ring
    have q2 : HasDerivWithinAt (fun s => chartB ρ (y.β s) (y.K s)) (pExp ρ * A * B * m0) J s₀ := by
      have q3 := q1.rpow_const (p := pExp ρ) (Or.inl hr0.ne')
      refine q3.congr_deriv ?_
      rw [hB]
      unfold chartB
      have : (y.β s₀ / (ρ * y.K s₀)) ^ pExp ρ = (y.β s₀ / (ρ * y.K s₀)) ^ (pExp ρ - 1) * (y.β s₀ / (ρ * y.K s₀)) := by
        rw [← Real.rpow_add_one hr0.ne']; congr 1; ring
      rw [this]; ring
    have q4 : HasDerivWithinAt (fun s => calWdot (y.β s)) 0 J s₀ := by
      have hl : Real.log (y.β s₀) ≠ 0 := (Real.log_pos b1).ne'
      have q5 : DifferentiableAt ℝ calWdot (y.β s₀) := by
        have h2 : DifferentiableAt ℝ (fun b : ℝ => 2 + 2 / Real.log b) (y.β s₀) :=
          (differentiableAt_const _).add ((differentiableAt_const _).div (Real.differentiableAt_log (by linarith)) hl)
        exact h2
      have q6 := q5.hasDerivAt.comp_hasDerivWithinAt s₀ d1
      exact q6.congr_deriv (by ring)
    refine ((q2.const_mul (pExp ρ)).sub q4).congr_deriv ?_
    ring
  obtain ⟨d, hd⟩ : ∃ d, d = pExp ρ ^ 2 * A * B * m0 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  rw [← hd] at d3
  -- the numerator
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ, N = fun s => Real.exp (2 * y.h s) *
    (2 * refA ν (y.β s) - pExp ρ * chartB ρ (y.β s) (y.K s) * refMu ν (y.β s)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = N s₀ / 2 := ⟨_, rfl⟩
  have hm1 : 0 < m := by
    have h2 := hnum s₀ h0 h1
    have h3 : pExp ρ * chartB ρ (y.β s₀) (y.K s₀) = calWdot (y.β s₀) := by linarith
    rw [hm, hN]
    dsimp only
    rw [h3]
    exact half_pos (mul_pos (Real.exp_pos _) h2)
  have cβ : ContinuousWithinAt y.β J s₀ := d1.continuousWithinAt
  have cB : ContinuousWithinAt (fun s => pExp ρ * chartB ρ (y.β s) (y.K s)) J s₀ := by
    have h2 := d3.continuousWithinAt
    have h3 : ContinuousWithinAt (fun s => calWdot (y.β s)) J s₀ := by
      have hl : Real.log (y.β s₀) ≠ 0 := (Real.log_pos b1).ne'
      have h4 : ContinuousAt calWdot (y.β s₀) := by
        have h5 : ContinuousAt (fun b : ℝ => 2 + 2 / Real.log b) (y.β s₀) :=
          continuousAt_const.add (continuousAt_const.div (Real.continuousAt_log (by linarith)) hl)
        exact h5
      exact h4.comp_continuousWithinAt cβ
    refine (h2.add h3).congr (fun s _ => ?_) ?_ <;> simp
  have cN : ContinuousWithinAt N J s₀ := by
    rw [hN]
    exact ((Real.continuous_exp.continuousAt).comp_continuousWithinAt ((ch s₀ hs₀).const_smul (2 : ℝ))).mul
      ((continuousWithinAt_const.mul (ca s₀ hs₀)).sub (cB.mul (cμ s₀ hs₀)))
  -- the interval just after `s₀`
  have hJo : ∀ s, s₀ ≤ s → (s : EReal) < smax → s ∈ J := fun s h2 h3 => by rw [hJ]; exact ⟨h0.trans h2, h3⟩
  have ho : IsOpen {s : ℝ | (s : EReal) < smax} := isOpen_Iio.preimage continuous_coe_real_ereal
  obtain ⟨c, hc⟩ : ∃ c, c = m / (2 * d) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have ev1 : ∀ᶠ s in 𝓝[J] s₀, |pExp ρ * chartB ρ (y.β s) (y.K s) - calWdot (y.β s) - d * (s - s₀)| ≤ d / 2 * |s - s₀| := by
    have h2 := (hasDerivWithinAt_iff_isLittleO.mp d3).def (half_pos hd0)
    filter_upwards [h2] with s hs
    simp only [hD0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at hs
    rwa [mul_comm (s - s₀) d] at hs
  have ev2 : ∀ᶠ s in 𝓝[J] s₀, m < N s := cN.eventually (lt_mem_nhds (by rw [hm]; linarith [hm ▸ hm1]))
  have ev3 : ∀ᶠ s in 𝓝[J] s₀, |y.β s - y.β s₀| < c / 4 := by
    have h2 := Metric.tendsto_nhds.mp cβ (c / 4) (by linarith)
    exact h2
  have ev : ∀ᶠ s in 𝓝[J] s₀, |pExp ρ * chartB ρ (y.β s) (y.K s) - calWdot (y.β s) - d * (s - s₀)| ≤ d / 2 * |s - s₀| ∧
      m < N s ∧ |y.β s - y.β s₀| < c / 4 := ev1.and (ev2.and ev3)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhdsWithin_iff.mp ev
  obtain ⟨δ₂, hδ₂, hball2⟩ := Metric.isOpen_iff.mp ho s₀ h1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ₁ δ₂ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min hδ₁ hδ₂
  have good : ∀ s, s₀ < s → s < s₀ + δ → s ∈ J ∧ (s : EReal) < smax ∧
      0 < pExp ρ * chartB ρ (y.β s) (y.K s) - calWdot (y.β s) ∧
      pExp ρ * chartB ρ (y.β s) (y.K s) - calWdot (y.β s) ≤ 2 * d * (s - s₀) ∧ m < N s ∧ |y.β s - y.β s₀| < c / 4 := by
    intro s h2 h3
    have hs : |s - s₀| = s - s₀ := abs_of_pos (by linarith)
    have k2 : (s : EReal) < smax := hball2 (by
      rw [Metric.mem_ball, Real.dist_eq, hs]; linarith [min_le_right δ₁ δ₂])
    have k3 : s ∈ J := hJo s h2.le k2
    obtain ⟨g1, g2, g3⟩ := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, hs]; linarith [min_le_left δ₁ δ₂], k3⟩
    rw [hs] at g1
    have g1' := abs_le.mp g1
    have h4 : 0 < d * (s - s₀) := mul_pos hd0 (by linarith)
    exact ⟨k3, k2, by linarith, by linarith, g2, g3⟩
  -- the mean value theorem on `[s₀ + δ/4, s₀ + δ/2]`
  have hlt : s₀ + δ / 4 < s₀ + δ / 2 := by linarith
  have inn : ∀ s ∈ Icc (s₀ + δ / 4) (s₀ + δ / 2), s₀ < s ∧ s < s₀ + δ := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have cont : ContinuousOn y.β (Icc (s₀ + δ / 4) (s₀ + δ / 2)) := fun s hs => by
    obtain ⟨i1, i2⟩ := inn s hs
    obtain ⟨g1, g2, -⟩ := good s i1 i2
    have h2 := dβ s (h0.trans i1.le) g2
    rw [← hJ] at h2
    exact h2.continuousWithinAt.mono fun t ht => (good t (inn t ht).1 (inn t ht).2).1
  have der : ∀ s ∈ Ioo (s₀ + δ / 4) (s₀ + δ / 2), HasDerivAt y.β ((y.state s).phiBeta ν ρ) s := fun s hs => by
    obtain ⟨i1, i2⟩ := inn s (Ioo_subset_Icc_self hs)
    obtain ⟨g1, g2, -⟩ := good s i1 i2
    have h2 := dβ s (h0.trans i1.le) g2
    refine h2.hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds i1 i2) fun t ht => ?_)
    obtain ⟨g3, -⟩ := good t ht.1 ht.2
    rwa [hJ] at g3
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y.β (fun s => (y.state s).phiBeta ν ρ) hlt cont der
  obtain ⟨i1, i2⟩ := inn ξ (Ioo_subset_Icc_self hξ)
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := good ξ i1 i2
  have lower : c / (δ / 2) ≤ (y.state ξ).phiBeta ν ρ := by
    have e1 : (y.state ξ).phiBeta ν ρ = y.β ξ * (N ξ / (pExp ρ * chartB ρ (y.β ξ) (y.K ξ) - calWdot (y.β ξ))) := by
      rw [hN]; rfl
    rw [e1]
    have h2 : 2 * d * (ξ - s₀) ≤ 2 * d * (δ / 2) := mul_le_mul_of_nonneg_left (by linarith [hξ.2]) (by linarith)
    have h3 : c / (δ / 2) ≤ N ξ / (pExp ρ * chartB ρ (y.β ξ) (y.K ξ) - calWdot (y.β ξ)) := by
      rw [hc, div_div]
      exact div_le_div₀ (by linarith) g5.le g3 (g4.trans h2)
    have h4 : 0 ≤ N ξ / (pExp ρ * chartB ρ (y.β ξ) (y.K ξ) - calWdot (y.β ξ)) := le_trans (by positivity) h3
    refine h3.trans (le_mul_of_one_le_left h4 (hβ1 ξ (h0.trans i1.le) g2).le)
  rw [hslope] at lower
  have e2 : s₀ + δ / 2 - (s₀ + δ / 4) = δ / 4 := by ring
  rw [e2, div_le_div_iff₀ (by linarith) (by linarith)] at lower
  have l1 := (good (s₀ + δ / 2) (by linarith) (by linarith)).2.2.2.2.2
  have l2 := (good (s₀ + δ / 4) (by linarith) (by linarith)).2.2.2.2.2
  have l3 := abs_lt.mp l1
  have l4 := abs_lt.mp l2
  have l5 : y.β (s₀ + δ / 2) - y.β (s₀ + δ / 4) < c / 2 := by linarith
  have l6 : (y.β (s₀ + δ / 2) - y.β (s₀ + δ / 4)) * (δ / 2) < c / 2 * (δ / 2) := mul_lt_mul_of_pos_right l5 (by linarith)
  have l7 : c / 2 * (δ / 2) = c * (δ / 4) := by ring
  linarith

end ThermoBlowup.ChartC1
