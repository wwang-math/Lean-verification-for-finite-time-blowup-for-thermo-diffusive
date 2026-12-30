import ThermoBlowup.ExactGaugeDeriv
import ThermoBlowup.SignFlip

/-!
# The weighted square norm of a `C¹` family is `C¹`

`gauss_sq_C1`: `β ↦ ∫_0^∞ e^{−a(β)x²/2}f_β(x)²dx` is `C¹` near `β₀`, for `f_β` with a polynomial envelope and
`|∂_βf_β| ≤ Be^{a₀(x+1)²/4}`, `a₀ = a(β₀)`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

/-- The integrand of the derivative is dominated by a Gauss function. -/
lemma gauss_dom {a₀ x a' A B M ax f f' : ℝ} {k : ℕ} (hx : 0 < x) (ha₀ : 0 < a₀) (hax : 3 / 4 * a₀ ≤ ax)
    (hA : 0 ≤ A) (hM : |a'| ≤ M) (h1 : |f| ≤ A * (1 + x) ^ k)
    (h2 : |f'| ≤ B * Real.exp (a₀ * (x + 1) ^ 2 / 4)) :
    |ouW ax x * (-(a' * x ^ 2 / 2) * f ^ 2 + 2 * f * f')| ≤
      (M * A ^ 2 + 2 * A * B) * Real.exp (5 * a₀ / 4) * (ouW (a₀ / 8) x * ((1 + x) ^ (k + 1)) ^ 2) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hx1 : 1 ≤ 1 + x := by linarith
  have hx0 : 0 < 1 + x := by linarith
  have hB0 : 0 ≤ B := by
    have h3 := (abs_nonneg _).trans h2
    by_contra h4
    push Not at h4
    have := mul_neg_of_neg_of_pos h4 (Real.exp_pos (a₀ * (x + 1) ^ 2 / 4))
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + x) ^ k := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact one_le_pow₀ hx1
  rw [← hq] at h1
  have hW : 0 < ouW ax x := Real.exp_pos _
  have hx2 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx.le (by linarith) 2
  -- the exponents
  have e1 : ouW ax x ≤ Real.exp (5 * a₀ / 4) * ouW (a₀ / 8) x := by
    show Real.exp (-(ax * x ^ 2 / 2)) ≤ Real.exp (5 * a₀ / 4) * Real.exp (-(a₀ / 8 * x ^ 2 / 2))
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h3 := mul_le_mul_of_nonneg_right hax (sq_nonneg x)
    have h4 : 0 ≤ a₀ * x ^ 2 := by positivity
    linarith
  have e2 : ouW ax x * Real.exp (a₀ * (x + 1) ^ 2 / 4) ≤ Real.exp (5 * a₀ / 4) * ouW (a₀ / 8) x := by
    show Real.exp (-(ax * x ^ 2 / 2)) * Real.exp (a₀ * (x + 1) ^ 2 / 4) ≤
      Real.exp (5 * a₀ / 4) * Real.exp (-(a₀ / 8 * x ^ 2 / 2))
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h3 := mul_le_mul_of_nonneg_right hax (sq_nonneg x)
    have h4 := mul_nonneg ha₀.le (sq_nonneg (x / 4 - 1))
    linarith
  have t1 : |ouW ax x * (-(a' * x ^ 2 / 2) * f ^ 2)| ≤
      M * A ^ 2 * (Real.exp (5 * a₀ / 4) * ouW (a₀ / 8) x) * ((1 + x) * q) ^ 2 := by
    have h3 : f ^ 2 ≤ (A * q) ^ 2 := by
      rw [← sq_abs f]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : |-(a' * x ^ 2 / 2) * f ^ 2| ≤ M * (1 + x) ^ 2 * (A * q) ^ 2 := by
      rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg f), abs_two]
      refine mul_le_mul ?_ h3 (sq_nonneg _) (by positivity)
      have h5 := mul_le_mul hM hx2 (sq_nonneg x) hM0
      have h6 : 0 ≤ |a'| * x ^ 2 := by positivity
      linarith
    rw [abs_mul, abs_of_pos hW]
    calc ouW ax x * |-(a' * x ^ 2 / 2) * f ^ 2| ≤
          (Real.exp (5 * a₀ / 4) * ouW (a₀ / 8) x) * (M * (1 + x) ^ 2 * (A * q) ^ 2) :=
          mul_le_mul e1 h4 (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = _ := by ring
  have t2 : |ouW ax x * (2 * f * f')| ≤
      2 * A * B * (Real.exp (5 * a₀ / 4) * ouW (a₀ / 8) x) * ((1 + x) * q) ^ 2 := by
    have h3 : |2 * f * f'| ≤ 2 * (A * q) * (B * Real.exp (a₀ * (x + 1) ^ 2 / 4)) := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (abs_nonneg _) (by positivity)
    have h4 : q ≤ ((1 + x) * q) ^ 2 := by
      have h5 : q ≤ (1 + x) * q := le_mul_of_one_le_left (by linarith) hx1
      exact h5.trans (le_self_pow₀ (hq1.trans h5) two_ne_zero)
    rw [abs_mul, abs_of_pos hW]
    calc ouW ax x * |2 * f * f'| ≤ ouW ax x * (2 * (A * q) * (B * Real.exp (a₀ * (x + 1) ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left h3 hW.le
      _ = 2 * A * B * (ouW ax x * Real.exp (a₀ * (x + 1) ^ 2 / 4)) * q := by ring
      _ ≤ 2 * A * B * (Real.exp (5 * a₀ / 4) * ouW (a₀ / 8) x) * ((1 + x) * q) ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left e2 (by positivity)) h4 (by linarith) ?_
          exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  rw [mul_add]
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
  rw [hq, pow_succ]
  ring

set_option maxHeartbeats 800000 in
/-- **The weighted square norm of a `C¹` family is `C¹`.** -/
lemma gauss_sq_C1 {a₀ : ℝ} (ha₀ : 0 < a₀) {a a' : ℝ → ℝ} {β₀ : ℝ} (h0 : a β₀ = a₀)
    (hA : ∀ᶠ β in 𝓝 β₀, HasDerivAt a (a' β) β ∧ ContinuousAt a' β)
    {f f' : ℝ → ℝ → ℝ} {A B : ℝ} {k : ℕ} (hA0 : 0 ≤ A)
    (hc : ∀ᶠ β in 𝓝 β₀, ContinuousOn (f β) (Ici 0) ∧ ContinuousOn (f' β) (Ici 0))
    (hf : ∀ᶠ β in 𝓝 β₀, ∀ x, 0 < x →
      |f β x| ≤ A * (1 + x) ^ k ∧ |f' β x| ≤ B * Real.exp (a₀ * (x + 1) ^ 2 / 4))
    (hd : ∀ᶠ β in 𝓝 β₀, ∀ x, 0 < x → HasDerivAt (fun s => f s x) (f' β x) β ∧
      ContinuousAt (fun s => f' s x) β) :
    ContDiffAt ℝ 1 (fun β => ∫ x in Ioi (0 : ℝ), ouW (a β) x * f β x ^ 2) β₀ := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℝ, F = fun β x => ouW (a β) x * f β x ^ 2 := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ → ℝ → ℝ, F' = fun β x =>
    ouW (a β) x * (-(a' β * x ^ 2 / 2) * f β x ^ 2 + 2 * f β x * f' β x) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun x => ((|a' β₀| + 1) * A ^ 2 + 2 * A * B) * Real.exp (5 * a₀ / 4) *
    (ouW (a₀ / 8) x * ((1 + x) ^ (k + 1)) ^ 2) := ⟨_, rfl⟩
  have hca : ContinuousAt a β₀ := hA.self_of_nhds.1.continuousAt
  have hca' : ContinuousAt a' β₀ := hA.self_of_nhds.2
  have ha1 : ∀ᶠ β in 𝓝 β₀, 3 / 4 * a₀ < a β :=
    hca.eventually (lt_mem_nhds (by rw [h0]; linarith))
  have ha2 : ∀ᶠ β in 𝓝 β₀, |a' β| < |a' β₀| + 1 :=
    hca'.abs.eventually (gt_mem_nhds (by linarith))
  have ib : IntegrableOn b (Ioi 0) := by
    rw [hb]
    refine Integrable.const_mul ?_ _
    exact (sq_int (b := a₀ / 8) (by positivity) (g := fun x => (1 + x) ^ (k + 1)) (A := 1) (k := k + 1)
      (by fun_prop) fun x hx => by rw [one_mul, abs_of_nonneg (by positivity)]).1
  have meas : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici 0) →
      AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) := fun hg =>
    (hg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  -- everything on a ball
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hA.and (hc.and (hf.and (hd.and (ha1.and ha2)))))
  have mF : ∀ β ∈ ball β₀ δ, AEStronglyMeasurable (F β) (volume.restrict (Ioi (0 : ℝ))) := by
    intro β hβ
    obtain ⟨-, ⟨c1, -⟩, -⟩ := hball β hβ
    have g6 : ContinuousOn (F β) (Ici 0) := by
      rw [hF]; exact (continuous_ouW (a β)).continuousOn.mul (c1.pow 2)
    exact meas g6
  have mF' : ∀ β ∈ ball β₀ δ, AEStronglyMeasurable (F' β) (volume.restrict (Ioi (0 : ℝ))) := by
    intro β hβ
    obtain ⟨-, ⟨c1, c2⟩, -⟩ := hball β hβ
    have g1 : ContinuousOn (fun x => -(a' β * x ^ 2 / 2)) (Ici 0) := by fun_prop
    have g2 : ContinuousOn (fun x => -(a' β * x ^ 2 / 2) * f β x ^ 2) (Ici 0) := g1.mul (c1.pow 2)
    have g3 : ContinuousOn (fun x => 2 * f β x) (Ici 0) := continuousOn_const.mul c1
    have g4 : ContinuousOn (fun x => 2 * f β x * f' β x) (Ici 0) := g3.mul c2
    have g5 : ContinuousOn (fun x => -(a' β * x ^ 2 / 2) * f β x ^ 2 + 2 * f β x * f' β x) (Ici 0) := g2.add g4
    have g6 : ContinuousOn (F' β) (Ici 0) := by
      rw [hF']; exact (continuous_ouW (a β)).continuousOn.mul g5
    exact meas g6
  have bF' : ∀ β ∈ ball β₀ δ, ∀ x, 0 < x → ‖F' β x‖ ≤ b x := by
    intro β hβ x hx
    obtain ⟨-, -, h1, -, h3, h4⟩ := hball β hβ
    rw [hF', hb, Real.norm_eq_abs]
    exact gauss_dom hx ha₀ h3.le hA0 h4.le (h1 x hx).1 (h1 x hx).2
  have dF : ∀ β ∈ ball β₀ δ, ∀ x, 0 < x → HasDerivAt (fun s => F s x) (F' β x) β := by
    intro β hβ x hx
    obtain ⟨⟨da, -⟩, -, -, hd, -⟩ := hball β hβ
    obtain ⟨df, -⟩ := hd x hx
    have h1 : HasDerivAt (fun s => ouW (a s) x) (ouW (a β) x * -(a' β * x ^ 2 / 2)) β := by
      have h2 := (((da.mul_const (x ^ 2)).div_const 2).neg).exp
      exact h2
    rw [hF, hF']
    have h2 := h1.fun_mul (df.fun_pow 2)
    refine h2.congr_deriv ?_
    simp only []
    push_cast
    ring
  have cF' : ∀ β ∈ ball β₀ δ, ∀ x, 0 < x → ContinuousAt (fun s => F' s x) β := by
    intro β hβ x hx
    obtain ⟨⟨da, ca'⟩, -, -, hd, -⟩ := hball β hβ
    obtain ⟨df, cf'⟩ := hd x hx
    have ca := da.continuousAt
    have cf := df.continuousAt
    rw [hF']
    have h1 : ContinuousAt (fun s => ouW (a s) x) β := by
      show ContinuousAt (fun s => Real.exp (-(a s * x ^ 2 / 2))) β
      exact Real.continuous_exp.continuousAt.comp ((ca.mul_const _).div_const _).neg
    refine h1.mul (ContinuousAt.add ?_ ?_)
    · exact ((ca'.mul_const _).div_const _).neg.mul (cf.pow 2)
    · exact (continuousAt_const.mul cf).mul cf'
  -- integrability of `F`
  have iF : ∀ β ∈ ball β₀ δ, IntegrableOn (F β) (Ioi 0) := by
    intro β hβ
    obtain ⟨-, ⟨c1, -⟩, h1, -, h3, -⟩ := hball β hβ
    rw [hF]
    exact (sq_int (b := a β) (by linarith) c1 fun x hx => (h1 x hx).1).1
  have key : ∀ β ∈ ball β₀ δ, HasDerivAt (fun s => ∫ x in Ioi (0 : ℝ), F s x) (∫ x in Ioi (0 : ℝ), F' β x) β := by
    intro β hβ
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := b) (isOpen_ball.mem_nhds hβ)
      (eventually_of_mem (isOpen_ball.mem_nhds hβ) mF) (iF β hβ) (mF' β hβ) ?_ ib ?_).2
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx s hs => bF' s hs x hx)
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx s hs => dF s hs x hx)
  have key2 : ∀ β ∈ ball β₀ δ, ContinuousAt (fun s => ∫ x in Ioi (0 : ℝ), F' s x) β := by
    intro β hβ
    refine continuousAt_of_dominated (bound := b) (eventually_of_mem (isOpen_ball.mem_nhds hβ) mF') ?_ ib ?_
    · exact eventually_of_mem (isOpen_ball.mem_nhds hβ) fun s hs =>
        (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => bF' s hs x hx)
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => cF' β hβ x hx)
  have hnb : ball β₀ δ ∈ 𝓝 β₀ := ball_mem_nhds _ hδ
  have := contDiffAt_one_of_eventually (eventually_of_mem hnb key) (eventually_of_mem hnb key2)
  rw [hF] at this
  exact this

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

lemma dom0EvV_le {a₀ : ℝ} (ha₀ : 0 < a₀) {x : ℝ} (hx : 0 ≤ x) (w : dom0Submodule ha₀) :
    ‖dom0EvV ha₀ hx w‖ ≤ 9 * Real.exp (a₀ * (x + 1) ^ 2 / 4) * ‖w‖ := by
  refine ((dom0EvV ha₀ hx).le_opNorm w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

set_option maxHeartbeats 1000000 in
/-- **The gauge of a mode with dominating temperature component is `C¹`**: if `‖φ_{i,v}‖ = 1` in `X_β` for all
large `β`, then `|g_i|` is `C¹` in `β`. -/
theorem gauge_C1 (h : IsNamed PF lam) (G : SmoothModes PF lam) {i : ModeIdx} {βd : ℝ}
    (hdom : ∀ β (hβ : βmin ≤ β), βd ≤ β → ‖((PF.five β hβ).phi i : H2Space (refA ν β)).2‖ = 1) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ β₀, β₁ < β₀ → ContDiffAt ℝ 1 (fun β => |G.g i β|) β₀ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨Cb, n, β₁, hCb, h1⟩ := h.mode_bounds
  obtain ⟨β₃, ⟨hA, -, -⟩, h3⟩ := scale_locally_bounded hνI
  obtain ⟨β₄, h4⟩ := h.columns_classical
  refine ⟨max G.βs (max (max β₁ βd) (max β₃ β₄)), le_max_left _ _, fun β₀ hβ₀ => ?_⟩
  have hb : G.βs < β₀ := (le_max_left _ _).trans_lt hβ₀
  have h₀ : βmin ≤ β₀ := G.hβs.trans hb.le
  simp only [max_lt_iff] at hβ₀
  obtain ⟨-, ⟨b1, b2⟩, b3, b4⟩ := hβ₀
  have ha₀ := (PF.coupled β₀ h₀).ha
  have hnear : ∀ᶠ β in 𝓝 β₀, βmin ≤ β ∧ β₁ < β ∧ βd < β ∧ β₄ < β := by
    filter_upwards [lt_mem_nhds hb, lt_mem_nhds b1, lt_mem_nhds b2, lt_mem_nhds b4] with β q0 q1 q2 q4
    exact ⟨G.hβs.trans (le_of_lt q0), q1, q2, q4⟩
  obtain ⟨B, hB⟩ := G.g_bdd i β₀ hb
  obtain ⟨A', hA'0, hA'⟩ := h3 β₀ b3 Cb n 1
  have hΦ := eventually_of_contDiffAt_one (G.Φ_C1 i β₀ h₀ hb)
  have ha := eventually_of_contDiffAt_one (hA.contDiffAt (Ici_mem_nhds b3))
  obtain ⟨w, hw⟩ : ∃ w : ℝ → dom0Submodule ha₀, w = G.Φ i β₀ h₀ := ⟨_, rfl⟩
  rw [← hw] at hΦ
  classical
  obtain ⟨f, hf⟩ : ∃ f : dom0Submodule ha₀ → ℝ → ℝ, f = fun u x =>
    if hx : 0 ≤ x then (dom0EvV ha₀ hx u).re else 0 := ⟨_, rfl⟩
  have fe : ∀ u x (hx : 0 ≤ x), f u x = (dom0EvV ha₀ hx u).re := fun u x hx => by
    rw [hf]; exact dite_eq_left hx
  have fc : ∀ u, ContinuousOn (f u) (Ici 0) := by
    intro u
    have h2 := mem_formDomain_of_ouDomain ha₀
      ⟨(dom0Incl ha₀ u).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ u).2).2⟩
    refine (Complex.continuous_re.comp_continuousOn (ouRep_spec ha₀ h2).1).congr fun x hx => ?_
    rw [fe u x hx, dom0EvV_apply]; rfl
  -- the values of the curve
  have key : ∀ᶠ β in 𝓝 β₀, ∀ (q0 : βmin ≤ β), ∀ x, 0 ≤ x → f (w β) x = G.g i β * (PF.five β q0).phiV i x := by
    filter_upwards [G.Φ_rep i β₀ h₀ hb, hnear] with β q ⟨_, _, _, q4⟩ q0 x hx
    obtain ⟨c1, c2⟩ := h4 β q0 q4.le i
    obtain ⟨-, r2⟩ := ouRep_smul_colIn (PF.five β q0) i ha₀ c1 c2 (G.g i β : ℂ) x hx
    rw [fe _ x hx, dom0EvV_apply, hw, q q0, r2, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- the `C¹` norm
  have hw' : ∀ᶠ β in 𝓝 β₀, ‖deriv w β‖ < ‖deriv w β₀‖ + 1 :=
    hΦ.self_of_nhds.2.norm.eventually (gt_mem_nhds (by linarith))
  have hC1 := gauss_sq_C1 (a₀ := refA ν β₀) ha₀ (a := refA ν) (a' := deriv (refA ν)) (β₀ := β₀) rfl ha
    (f := fun β x => f (w β) x) (f' := fun β x => f (deriv w β) x) (A := |B| * A')
    (B := 9 * (‖deriv w β₀‖ + 1)) (k := 1) (by positivity)
    (Eventually.of_forall fun β => ⟨fc (w β), fc (deriv w β)⟩) (by
      filter_upwards [key, hnear, hB, hA', hw'] with β q ⟨q0, q1, _, _⟩ r1 r2 r3 x hx
      constructor
      · rw [q q0 x hx.le, abs_mul, pow_one, mul_assoc]
        have h5 := (h1 β q0 q1.le i x hx.le).1
        rw [pow_one] at r2
        have h6 : Cb * refA ν β ^ n * Dyn.refP ν β * (1 + x) ≤ A' * (1 + x) :=
          mul_le_mul_of_nonneg_right r2 (by linarith)
        have h7 := abs_nonneg ((PF.five β q0).phiU i x)
        exact mul_le_mul (r1.trans (le_abs_self B)) (by linarith) (abs_nonneg _) (abs_nonneg _)
      · rw [fe _ x hx.le]
        refine (Complex.abs_re_le_norm _).trans ((dom0EvV_le ha₀ hx.le _).trans ?_)
        have h5 := mul_le_mul_of_nonneg_left r3.le
          (by positivity : 0 ≤ 9 * Real.exp (refA ν β₀ * (x + 1) ^ 2 / 4))
        exact h5.trans (le_of_eq (by ring))) (by
      filter_upwards [hΦ] with β ⟨d1, c1⟩ x hx
      have e : ∀ v : ℝ → dom0Submodule ha₀, (fun s => f (v s) x) = fun s =>
          Complex.reCLM (dom0EvV ha₀ hx.le (v s)) := fun v => funext fun s => fe _ x hx.le
      constructor
      · rw [e, fe _ x hx.le]
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt β (hasDerivAt_clm_const (T := dom0EvV ha₀ hx.le) d1)
      · rw [e]
        exact Complex.reCLM.continuous.continuousAt.comp
          ((dom0EvV ha₀ hx.le).continuous.continuousAt.comp c1))
  have hN : (fun β => ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * f (w β) x ^ 2) =ᶠ[𝓝 β₀]
      fun β => G.g i β ^ 2 := by
    filter_upwards [key, hnear] with β q ⟨q0, _, q2, q4⟩
    obtain ⟨-, c2⟩ := h4 β q0 q4.le i
    have haβ := (PF.coupled β q0).ha
    obtain ⟨A, k, hA⟩ := c2.growth
    have h5 := (sq_int haβ c2.cont0 (fun x hx => (hA x hx).1)).2
    have h6 := hdom β q0 q2.le
    have h7 : ‖((PF.five β q0).phi i : H2Space (refA ν β)).2‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * (PF.five β q0).phiV i x ^ 2 := by
      rw [phi_eq_toX2]; exact h5
    rw [h6, one_pow] at h7
    have h8 : ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * f (w β) x ^ 2 =
        ∫ x in Ioi (0 : ℝ), G.g i β ^ 2 * (ouW (refA ν β) x * (PF.five β q0).phiV i x ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      show ouW (refA ν β) x * f (w β) x ^ 2 = _
      rw [q q0 x (le_of_lt hx)]; ring
    rw [h8, integral_const_mul, ← h7, mul_one]
  have hC2 : ContDiffAt ℝ 1 (fun β => G.g i β ^ 2) β₀ := hC1.congr_of_eventuallyEq hN.symm
  have hC3 := hC2.sqrt (pow_ne_zero 2 (G.g_ne i β₀))
  have e : (fun β => √(G.g i β ^ 2)) = fun β => |G.g i β| := funext fun β => Real.sqrt_sq_eq_abs _
  rwa [e] at hC3

end Family

section Flip

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

lemma flip_isNamed (h : IsNamed PF lam) {σ : ℝ → ModeIdx → ℝ} (hσ : ∀ β, IsSign (σ β)) :
    IsNamed (PF.flip σ hσ) lam :=
  ⟨h.named, fun β hβ i => h.eig_eq β hβ i, fun β hβ => h.rad_eq β hβ⟩

lemma toLpOU_sign {a s : ℝ} (hs : s = 1 ∨ s = -1) (f : ℝ → ℝ) :
    R10.toLpOU a (fun x => ((s * f x : ℝ) : ℂ)) = ((s : ℝ) : ℂ) • R10.toLpOU a (fun x => (f x : ℂ)) := by
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  by_cases hm : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a)
  · have e : (fun x => ((s * f x : ℝ) : ℂ)) = fun x => ((s : ℝ) : ℂ) * (f x : ℂ) := by
      funext x; push_cast; ring
    rw [e]
    exact toLpOU_smul' _ hm
  · have hm' : ¬ MemLp (fun x => ((s * f x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      intro h6
      apply hm
      have h7 := h6.const_mul ((s : ℂ)⁻¹)
      refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp h7
      show (s : ℂ)⁻¹ * ((s * f x : ℝ) : ℂ) = (f x : ℂ)
      have := Complex.ofReal_ne_zero.mpr hs0
      push_cast; field_simp
    have z : ∀ {g : ℝ → ℂ}, ¬ MemLp g 2 (ouMeasure a) → R10.toLpOU a g = 0 :=
      fun hf => by unfold R10.toLpOU; exact dite_eq_right hf
    rw [z hm, z hm', smul_zero]

lemma flip_colIn {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) {σ : ModeIdx → ℝ}
    (hσ : IsSign σ) (i : ModeIdx) (b : ℝ) :
    colIn (S.flip σ hσ) i b = ((σ i : ℝ) : ℂ) • colIn S i b := by
  unfold colIn toX2
  refine Prod.ext ?_ ?_
  · show R10.toLpOU b (fun x => (((S.flip σ hσ).phiU i x : ℝ) : ℂ)) = _
    simp only [FiveModeData.flip_phiU]
    exact toLpOU_sign (hσ.pm i) _
  · show R10.toLpOU b (fun x => (((S.flip σ hσ).phiV i x : ℝ) : ℂ)) = _
    simp only [FiveModeData.flip_phiV]
    exact toLpOU_sign (hσ.pm i) _

lemma contDiffAt_smul_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℝ → ℝ} {w : ℝ → E}
    {t : ℝ} (hr : ContDiffAt ℝ 1 r t) (hw : ContDiffAt ℝ 1 w t) :
    ContDiffAt ℝ 1 (fun s => ((r s : ℝ) : ℂ) • w s) t := by
  have h1 := hr.smul hw
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact Complex.coe_smul (r s) (w s)

set_option maxHeartbeats 1000000 in
/-- **Signs that make the columns `C¹`**: if the temperature component dominates the weak and the fast column,
then there are signs `σ_i(β)` such that the columns and rows of the family with these signs are themselves
`C¹` in `β` (normalization factors `g_i = 1`). -/
theorem exists_smooth_flip (h : IsNamed PF lam)
    (hw : ∃ β₀ : ℝ, ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      ‖((PF.five β hβ).phi .weak : H2Space (refA ν β)).1‖ <
        ‖((PF.five β hβ).phi .weak : H2Space (refA ν β)).2‖)
    (hf : ∃ β₀ : ℝ, ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).1‖ <
        ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).2‖) :
    ∃ (σ : ℝ → ModeIdx → ℝ) (hσ : ∀ β, IsSign (σ β)) (G : SmoothModes (PF.flip σ hσ) lam),
      ∀ i β, G.g i β = 1 := by
  classical
  obtain ⟨G, hG1, -⟩ := exists_smoothModes h
  obtain ⟨βw, hw⟩ := hw
  obtain ⟨βf, hf⟩ := hf
  have dw : ∀ β (hβ : βmin ≤ β), βw ≤ β → ‖((PF.five β hβ).phi .weak : H2Space (refA ν β)).2‖ = 1 := by
    intro β hβ hb
    have hn := (PF.five β hβ).hnorm_weak
    rwa [Prod.norm_def, max_eq_right (hw β hβ hb).le] at hn
  have df : ∀ β (hβ : βmin ≤ β), βf ≤ β → ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).2‖ = 1 := by
    intro β hβ hb
    have hn := (PF.five β hβ).hnorm_fast
    rwa [Prod.norm_def, max_eq_right (hf β hβ hb).le] at hn
  obtain ⟨b₁, hb₁, g1⟩ := gauge_C1 h G dw
  obtain ⟨b₂, hb₂, g2⟩ := gauge_C1 h G df
  -- the absolute value of the gauge
  have hgC : ∀ i β₀, max b₁ b₂ < β₀ → ContDiffAt ℝ 1 (fun β => |G.g i β|) β₀ := by
    intro i β₀ hβ₀
    obtain ⟨h1, h2⟩ := max_lt_iff.mp hβ₀
    have h3 : ∀ {j}, (∀ β, G.g j β = 1) → ContDiffAt ℝ 1 (fun β => |G.g j β|) β₀ := fun hj => by
      simp only [hj]; exact contDiffAt_const
    cases i with
    | weak => exact g1 β₀ h1
    | amp => exact h3 (hG1 _ (Or.inl rfl))
    | frame1 => exact h3 (hG1 _ (Or.inr (Or.inl rfl)))
    | frame2 => exact h3 (hG1 _ (Or.inr (Or.inr rfl)))
    | fast => exact g2 β₀ h2
  have hg0 : ∀ i β, |G.g i β| ≠ 0 := fun i β => abs_ne_zero.mpr (G.g_ne i β)
  obtain ⟨σ, hσe⟩ : ∃ σ : ℝ → ModeIdx → ℝ, σ = fun β i => G.g i β / |G.g i β| := ⟨_, rfl⟩
  have hσ : ∀ β, IsSign (σ β) := by
    intro β
    have h1 : ∀ i, G.g i β = 1 → σ β i = 1 := fun i hi => by rw [hσe]; simp [hi]
    refine ⟨fun i => ?_, h1 _ (hG1 _ (Or.inl rfl) β), h1 _ (hG1 _ (Or.inr (Or.inl rfl)) β),
      h1 _ (hG1 _ (Or.inr (Or.inr rfl)) β)⟩
    rw [hσe]
    rcases lt_or_gt_of_ne (G.g_ne i β) with hn | hp
    · right
      show G.g i β / |G.g i β| = -1
      rw [abs_of_neg hn, div_neg, div_self hn.ne]
    · left
      show G.g i β / |G.g i β| = 1
      rw [abs_of_pos hp, div_self hp.ne']
  have hσ1 : ∀ i β, |G.g i β|⁻¹ * G.g i β = σ β i := fun i β => by rw [hσe, inv_mul_eq_div]
  have hσ2 : ∀ i β, |G.g i β| * (G.g i β)⁻¹ = σ β i := fun i β => by
    rw [hσe]
    show |G.g i β| * (G.g i β)⁻¹ = G.g i β / |G.g i β|
    have h1 := G.g_ne i β
    have h2 := hg0 i β
    field_simp
    rw [sq_abs]
  refine ⟨σ, hσ, ⟨max b₁ b₂, (G.hβs.trans hb₁).trans (le_max_left _ _), fun _ _ => 1, fun _ _ => one_ne_zero,
    fun i β₀ hb => G.lam_C1 i β₀ ((hb₁.trans (le_max_left _ _)).trans_lt hb),
    fun i β₀ h₀ β => ((|G.g i β|⁻¹ : ℝ) : ℂ) • G.Φ i β₀ h₀ β,
    fun i β₀ h₀ β => ((|G.g i β| : ℝ) : ℂ) • G.Ψ i β₀ h₀ β,
    fun i β₀ h₀ hb => ?_, fun i β₀ h₀ hb => ?_, fun i β₀ h₀ hb => ?_, fun i β₀ h₀ hb => ?_,
    fun i β₀ h₀ hb => ?_, fun i β₀ h₀ hb => ?_,
    fun i β₀ hb => ⟨1, Eventually.of_forall fun β => by rw [abs_one]⟩⟩, fun i β => rfl⟩ <;>
  have hb' : G.βs < β₀ := (hb₁.trans (le_max_left _ _)).trans_lt hb
  · exact contDiffAt_smul_ofReal ((hgC i β₀ hb).inv (hg0 i β₀)) (G.Φ_C1 i β₀ h₀ hb')
  · exact contDiffAt_smul_ofReal (hgC i β₀ hb) (G.Ψ_C1 i β₀ h₀ hb')
  · filter_upwards [G.Φ_rep i β₀ h₀ hb'] with β q hβ
    have h1 := q hβ
    show dom0Incl (PF.coupled β₀ h₀).ha (((|G.g i β|⁻¹ : ℝ) : ℂ) • G.Φ i β₀ h₀ β) =
      (((1 : ℝ)) : ℂ) • colIn ((PF.five β hβ).flip (σ β) (hσ β)) i (refA ν β₀)
    rw [map_smul, h1, flip_colIn, smul_smul, smul_smul, ← Complex.ofReal_mul, hσ1, ← Complex.ofReal_mul, one_mul]
  · filter_upwards [G.Ψ_rep i β₀ h₀ hb'] with β q hβ U₀ U hU
    have h1 := q hβ U₀ U hU
    show ((|G.g i β| : ℝ) : ℂ) * G.Ψ i β₀ h₀ β U₀ =
      (((1 : ℝ)) : ℂ)⁻¹ * (((σ β i : ℝ) : ℂ) * (PF.five β hβ).psi i U)
    rw [h1, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hσ2, Complex.ofReal_one, inv_one, one_mul]
  · filter_upwards [G.Φ_eig i β₀ h₀ hb'] with β q
    show opDom (PF.coupled β₀ h₀) β (((|G.g i β|⁻¹ : ℝ) : ℂ) • G.Φ i β₀ h₀ β) =
      (lam i β : ℂ) • dom0Incl (PF.coupled β₀ h₀).ha (((|G.g i β|⁻¹ : ℝ) : ℂ) • G.Φ i β₀ h₀ β)
    rw [map_smul, map_smul, q, smul_comm]
  · filter_upwards [G.Ψ_eig i β₀ h₀ hb'] with β q w
    show ((|G.g i β| : ℝ) : ℂ) * G.Ψ i β₀ h₀ β (opDom (PF.coupled β₀ h₀) β w) =
      (lam i β : ℂ) * (((|G.g i β| : ℝ) : ℂ) * G.Ψ i β₀ h₀ β (dom0Incl (PF.coupled β₀ h₀).ha w))
    rw [q w]; ring

end Flip

end ThermoBlowup.Dyn.Final
