import ThermoBlowup.TermPDE
import ThermoBlowup.Chart
import ThermoBlowup.HotFlatComparison

/-!
# Corollary `evo:terminal`: the chart calculus

For a global chart trajectory (`ChartTrajectory` together with `K_s = -AμK`):

* the derivatives of `B`, `q = β/K`, `L = 𝒲 - B` (so `λ² = Ae^L`, `L_s = -2aA`), `log β`;
* `tT = Θ + (-B + 3 log β)/q`, a temperature barrier which is constant in space, and
  `tF = e^{-L - tT^ρ}/(8q)`, a fuel barrier: `tT_s ≥ a/(4q)`, `tF_s ≥ 0`;
* `exterior_barrier`: `F ≤ tF` and `T ≤ tT` on `X ≥ R'` when they hold at `X = R'` and the data
  vanish there;
* `clock_lag`: `τ_∞ - τ(s) ≤ 3e^{L(s)}/(2a₀)` when `a ≥ a₀` on `[s, ∞)`.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Terminal

/-- A global chart trajectory together with the equation for `K`. -/
structure TChart (ρ : ℕ) (β K A a μ τ : ℝ → ℝ) (K₀ : ℝ) : Prop where
  ch : ChartTrajectory ρ 0 β K A a μ τ K₀ 1
  contK : ContinuousOn K (Ici 0)
  dK : ∀ s > 0, HasDerivAt K (-(A s * μ s * K s)) s

section Defs

variable (ρ : ℕ) (β K A a μ : ℝ → ℝ)

/-- `B(s)`. -/
noncomputable def tB (s : ℝ) : ℝ := chartB ρ (β s) (K s)

/-- `q(s) = β/K`. -/
noncomputable def tq (s : ℝ) : ℝ := β s / K s

/-- `L(s) = 𝒲(β) - B`, so that `λ² = Ae^L`. -/
noncomputable def tL (s : ℝ) : ℝ := calW (β s) - tB ρ β K s

/-- The chart speed `e(s)`. -/
noncomputable def te (s : ℝ) : ℝ :=
  chartSpeed (A s) (a s) (pExp ρ * tB ρ β K s) (μ s) (calWdot (β s))

/-- `B_s = pB(e + Aμ)`. -/
noncomputable def tB' (s : ℝ) : ℝ := pExp ρ * tB ρ β K s * (te ρ β K A a μ s + A s * μ s)

/-- The temperature barrier `Θ + (-B + 3 log β)/q = ((ρ - 1)B + 3 log β)/q`. -/
noncomputable def tT (s : ℝ) : ℝ :=
  (((ρ : ℝ) - 1) * tB ρ β K s + 3 * Real.log (β s)) / tq β K s

/-- The fuel barrier `e^{-L - tT^ρ}/(8q)`. -/
noncomputable def tF (s : ℝ) : ℝ :=
  1 / 8 * (tq β K s)⁻¹ * Real.exp (-(tL ρ β K s) - tT ρ β K s ^ ρ)

end Defs

/-- The size conditions on `β` used by the barriers. -/
def TGood (ρ : ℕ) (β K : ℝ → ℝ) (s : ℝ) : Prop :=
  1 ≤ Real.log (β s) ∧ 24 * Real.log (β s) ≤ tB ρ β K s ∧ 8 * (ρ : ℝ) ≤ tB ρ β K s

namespace TChart

variable {ρ : ℕ} {β K A a μ τ : ℝ → ℝ} {K₀ : ℝ}

section Basic

variable (h : TChart ρ β K A a μ τ K₀)
include h

lemma rho2 : (2 : ℝ) ≤ ρ := by exact_mod_cast h.ch.two_le_rho

lemma beta1 {s : ℝ} (hs : 0 ≤ s) : 1 < β s := h.ch.β_gt_one s hs

lemma beta0 {s : ℝ} (hs : 0 ≤ s) : 0 < β s := by linarith [h.beta1 hs]

lemma K0 {s : ℝ} (hs : 0 ≤ s) : 0 < K s := h.ch.K_pos hs

lemma q0 {s : ℝ} (hs : 0 ≤ s) : 0 < tq β K s := div_pos (h.beta0 hs) (h.K0 hs)

lemma B0 {s : ℝ} (hs : 0 ≤ s) : 0 < tB ρ β K s := h.ch.B_pos hs

lemma e0 {s : ℝ} (hs : 0 ≤ s) : 0 < te ρ β K A a μ s := h.ch.speed_pos hs

lemma A0 {s : ℝ} (hs : 0 ≤ s) : 0 < A s := by linarith [(h.ch.A_bounds s hs).1]

lemma a1 {s : ℝ} (hs : 0 ≤ s) : 1 ≤ a s := h.ch.a_lower s hs

lemma Amu {s : ℝ} (hs : 0 ≤ s) : 0 ≤ A s * μ s := mul_nonneg (h.A0 hs).le (h.ch.μ_nonneg s hs)

lemma p1 : 1 < pExp ρ := h.ch.p_gt_one

/-- `B_s = 2aA + 𝒲̇e`. -/
lemma dB_eq {s : ℝ} (hs : 0 ≤ s) :
    tB' ρ β K A a μ s = 2 * a s * A s + calWdot (β s) * te ρ β K A a μ s := by
  have hWd := calWdot_pos (h.beta1 hs)
  have hsm : 2 * calWdot (β s) ≤ pExp ρ * tB ρ β K s := h.ch.small_W s hs
  have hD : pExp ρ * tB ρ β K s - calWdot (β s) ≠ 0 := by
    have : 0 < pExp ρ * tB ρ β K s - calWdot (β s) := by linarith
    exact this.ne'
  have h1 : te ρ β K A a μ s * (pExp ρ * tB ρ β K s - calWdot (β s)) =
      A s * (2 * a s - pExp ρ * tB ρ β K s * μ s) := by
    unfold te chartSpeed
    rw [div_mul_cancel₀ _ hD]
  unfold tB'
  linarith

/-- `a ≤ B_s`. -/
lemma dB_ge {s : ℝ} (hs : 0 ≤ s) : a s ≤ tB' ρ β K A a μ s := by
  rw [h.dB_eq hs]
  have h1 := (h.ch.A_bounds s hs).1
  have h2 := h.a1 hs
  have h3 := mul_pos (calWdot_pos (h.beta1 hs)) (h.e0 hs)
  nlinarith

lemma hasDerivAt_logbeta {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => Real.log (β t)) (te ρ β K A a μ s) s := by
  have h1 : HasDerivAt β (β s * te ρ β K A a μ s) s := h.ch.deriv_β s hs
  have h2 := h1.log (h.beta0 hs.le).ne'
  rwa [mul_div_cancel_left₀ _ (h.beta0 hs.le).ne'] at h2

lemma hasDerivAt_q {s : ℝ} (hs : 0 < s) :
    HasDerivAt (tq β K) (tq β K s * (te ρ β K A a μ s + A s * μ s)) s := by
  have h1 : HasDerivAt β (β s * te ρ β K A a μ s) s := h.ch.deriv_β s hs
  have hK := h.K0 hs.le
  refine (h1.div (h.dK s hs) hK.ne').congr_deriv ?_
  unfold tq
  field_simp
  ring

lemma hasDerivAt_B {s : ℝ} (hs : 0 < s) : HasDerivAt (tB ρ β K) (tB' ρ β K A a μ s) s := by
  have hρ0 : (0 : ℝ) < ρ := by linarith [h.rho2]
  have hK := h.K0 hs.le
  have hβ := h.beta0 hs.le
  have hu : 0 < β s / ((ρ : ℝ) * K s) := by positivity
  have h1 : HasDerivAt (fun t => tq β K t / ρ)
      (tq β K s * (te ρ β K A a μ s + A s * μ s) / ρ) s := (h.hasDerivAt_q hs).div_const _
  have e1 : (fun t => tq β K t / ρ) = fun t => β t / ((ρ : ℝ) * K t) := by
    funext t; unfold tq; rw [div_div, mul_comm]
  rw [e1] at h1
  have h2 := h1.rpow_const (p := pExp ρ) (Or.inl hu.ne')
  refine h2.congr_deriv ?_
  have h3 : tB ρ β K s = (β s / ((ρ : ℝ) * K s)) ^ (pExp ρ - 1) * (β s / ((ρ : ℝ) * K s)) := by
    unfold tB chartB
    rw [Real.rpow_sub_one hu.ne']
    field_simp
  unfold tB'
  rw [h3]
  unfold tq
  field_simp

lemma hasDerivAt_L {s : ℝ} (hs : 0 < s) : HasDerivAt (tL ρ β K) (-(2 * a s * A s)) s := by
  have h1 : HasDerivAt β (β s * te ρ β K A a μ s) s := h.ch.deriv_β s hs
  have h2 := (hasDerivAt_calW h1 (h.beta1 hs.le)).sub (h.hasDerivAt_B hs)
  refine h2.congr_deriv ?_
  rw [mul_div_cancel_left₀ _ (h.beta0 hs.le).ne', h.dB_eq hs.le]
  ring

lemma hasDerivAt_tau {s : ℝ} (hs : 0 < s) :
    HasDerivAt τ (A s * Real.exp (tL ρ β K s)) s := h.ch.deriv_τ s hs

lemma cont_q : ContinuousOn (tq β K) (Ici 0) :=
  h.ch.cont_β.div h.contK fun _ hs => (h.K0 hs).ne'

lemma cont_logbeta : ContinuousOn (fun t => Real.log (β t)) (Ici 0) :=
  h.ch.cont_β.log fun _ hs => (h.beta0 hs).ne'

lemma cont_B : ContinuousOn (tB ρ β K) (Ici 0) := by
  have hρ0 : (0 : ℝ) < ρ := by linarith [h.rho2]
  have h1 : ContinuousOn (fun s => β s / ((ρ : ℝ) * K s)) (Ici 0) :=
    h.ch.cont_β.div (continuousOn_const.mul h.contK) fun s hs => (mul_pos hρ0 (h.K0 hs)).ne'
  exact h1.rpow_const fun s hs =>
    Or.inl (div_pos (h.beta0 hs) (mul_pos hρ0 (h.K0 hs))).ne'

lemma cont_L : ContinuousOn (tL ρ β K) (Ici 0) := by
  have h1 : ContinuousOn (fun s => calW (β s)) (Ici 0) := by
    unfold calW
    exact (continuousOn_const.mul h.cont_logbeta).add (continuousOn_const.mul
      (h.cont_logbeta.log fun s hs => (Real.log_pos (h.beta1 hs)).ne'))
  exact h1.sub h.cont_B

lemma cont_T : ContinuousOn (tT ρ β K) (Ici 0) :=
  ((continuousOn_const.mul h.cont_B).add (continuousOn_const.mul h.cont_logbeta)).div h.cont_q
    fun _ hs => (h.q0 hs).ne'

lemma cont_F : ContinuousOn (tF ρ β K) (Ici 0) :=
  (continuousOn_const.mul (h.cont_q.inv₀ fun _ hs => (h.q0 hs).ne')).mul
    ((h.cont_L.neg.sub (h.cont_T.pow ρ)).rexp)

/-- `B`, `q`, `β` increase along the trajectory. -/
lemma mono_B : MonotoneOn (tB ρ β K) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) h.cont_B ?_ ?_
  · intro s hs
    rw [interior_Ici] at hs
    exact (h.hasDerivAt_B hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    rw [(h.hasDerivAt_B hs).deriv]
    exact le_trans (by linarith [h.a1 (le_of_lt hs)]) (h.dB_ge (le_of_lt hs))

lemma mono_q : MonotoneOn (tq β K) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) h.cont_q ?_ ?_
  · intro s hs
    rw [interior_Ici] at hs
    exact (h.hasDerivAt_q hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    rw [(h.hasDerivAt_q hs).deriv]
    exact mul_nonneg (h.q0 (le_of_lt hs)).le
      (add_nonneg (h.e0 (le_of_lt hs)).le (h.Amu (le_of_lt hs)))

lemma mono_beta : MonotoneOn β (Ici 0) := h.ch.strictMonoOn_beta.monotoneOn

lemma anti_L : AntitoneOn (tL ρ β K) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h.cont_L ?_ ?_
  · intro s hs
    rw [interior_Ici] at hs
    exact (h.hasDerivAt_L hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    rw [(h.hasDerivAt_L hs).deriv]
    have h1 := h.a1 (le_of_lt hs)
    have h2 := h.A0 (le_of_lt hs)
    have : 0 ≤ 2 * a s * A s := by positivity
    linarith

/-- `K` decreases along the trajectory. -/
lemma anti_K : AntitoneOn K (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h.contK ?_ ?_
  · intro s hs
    rw [interior_Ici] at hs
    exact (h.dK s hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    rw [(h.dK s hs).deriv]
    have := mul_nonneg (h.Amu (le_of_lt hs)) (h.K0 (le_of_lt hs)).le
    linarith

end Basic

/-! ### The amplitude -/

/-- The amplitude `Θ = (q/ρ)^{1/(ρ-1)}` with `Θ^ρ = B`, `qΘ = ρB`, `ρΘ^{ρ-1} = q`. -/
lemma amp_exists (h : TChart ρ β K A a μ τ K₀) {s : ℝ} (hs : 0 ≤ s) :
    ∃ Θ : ℝ, 0 < Θ ∧ Θ = (β s / ((ρ : ℝ) * K s)) ^ (1 / ((ρ : ℝ) - 1)) ∧ Θ ^ ρ = tB ρ β K s ∧
      tq β K s * Θ = ρ * tB ρ β K s ∧ (ρ : ℝ) * Θ ^ (ρ - 1) = tq β K s ∧
      Θ = tB ρ β K s ^ (1 / (ρ : ℝ)) := by
  have hρ2 := h.rho2
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hρ1 : (0 : ℝ) < (ρ : ℝ) - 1 := by linarith
  have hu : 0 < β s / ((ρ : ℝ) * K s) := div_pos (h.beta0 hs) (mul_pos hρ0 (h.K0 hs))
  have hK := h.K0 hs
  have hΘ : 0 < (β s / ((ρ : ℝ) * K s)) ^ (1 / ((ρ : ℝ) - 1)) := Real.rpow_pos_of_pos hu _
  have hpow : ((β s / ((ρ : ℝ) * K s)) ^ (1 / ((ρ : ℝ) - 1))) ^ ρ = tB ρ β K s := by
    unfold tB chartB pExp
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    congr 1; ring
  have hpow' : ((β s / ((ρ : ℝ) * K s)) ^ (1 / ((ρ : ℝ) - 1))) ^ (ρ - 1) =
      β s / ((ρ : ℝ) * K s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    have : (1 / ((ρ : ℝ) - 1)) * ((ρ - 1 : ℕ) : ℝ) = 1 := by
      have h1 := h.ch.two_le_rho
      rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  have hq : (ρ : ℝ) * ((β s / ((ρ : ℝ) * K s)) ^ (1 / ((ρ : ℝ) - 1))) ^ (ρ - 1) = tq β K s := by
    rw [hpow']; unfold tq; field_simp
  refine ⟨_, hΘ, rfl, hpow, ?_, hq, ?_⟩
  · rw [← hq, ← hpow]
    obtain ⟨n, hn⟩ : ∃ n, ρ = n + 1 := ⟨ρ - 1, by have := h.ch.two_le_rho; omega⟩
    have h2 : ρ - 1 = n := by omega
    rw [h2]
    conv_rhs => rw [show ∀ z : ℝ, z ^ ρ = z ^ (n + 1) from fun z => by rw [hn]]
    rw [pow_succ]; ring
  · rw [← hpow, ← Real.rpow_natCast, ← Real.rpow_mul hΘ.le, mul_one_div_cancel hρ0.ne',
      Real.rpow_one]

/-! ### The barriers -/

section Barrier

variable (h : TChart ρ β K A a μ τ K₀)
include h

lemma T_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ tT ρ β K s := by
  have h1 := h.rho2
  have h2 := h.B0 hs
  have h3 := Real.log_pos (h.beta1 hs)
  have h4 := h.q0 hs
  have h5 : 0 ≤ ((ρ : ℝ) - 1) * tB ρ β K s := mul_nonneg (by linarith) h2.le
  exact div_nonneg (by linarith) h4.le

lemma F_pos {s : ℝ} (hs : 0 ≤ s) : 0 < tF ρ β K s := by
  have := h.q0 hs
  unfold tF; positivity

/-- `tT ≤ Θ(1 - 1/(2ρ))` and `tT^ρ ≤ (1 - 1/(2ρ))B`. -/
lemma T_pow_le {s : ℝ} (hs : 0 ≤ s) (hg : TGood ρ β K s) :
    (ρ : ℝ) * tT ρ β K s ^ (ρ - 1) ≤ tq β K s ∧
      tT ρ β K s ^ ρ ≤ (1 - 1 / (2 * (ρ : ℝ))) * tB ρ β K s := by
  obtain ⟨Θ, hΘ0, -, hΘB, hqΘ, hΘq, -⟩ := h.amp_exists hs
  have hρ2 := h.rho2
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hB := h.B0 hs
  have hq := h.q0 hs
  have hT0 := h.T_nonneg hs
  have hle : tT ρ β K s ≤ Θ * (1 - 1 / (2 * (ρ : ℝ))) := by
    unfold tT
    rw [div_le_iff₀ hq]
    have e : Θ * (1 - 1 / (2 * (ρ : ℝ))) * tq β K s = ρ * tB ρ β K s * (1 - 1 / (2 * (ρ : ℝ))) := by
      rw [← hqΘ]; ring
    have e2 : (ρ : ℝ) * tB ρ β K s * (1 - 1 / (2 * (ρ : ℝ))) = ρ * tB ρ β K s - tB ρ β K s / 2 := by
      field_simp
    rw [e, e2]
    linarith [hg.2.1, h.ch.β_gt_one s hs]
  have hc0 : 0 ≤ 1 - 1 / (2 * (ρ : ℝ)) := by
    have : 1 / (2 * (ρ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hc1 : 1 - 1 / (2 * (ρ : ℝ)) ≤ 1 := by
    have : 0 ≤ 1 / (2 * (ρ : ℝ)) := by positivity
    linarith
  constructor
  · rw [← hΘq]
    apply mul_le_mul_of_nonneg_left _ hρ0.le
    exact pow_le_pow_left₀ hT0 (hle.trans (mul_le_of_le_one_right hΘ0.le hc1)) _
  · calc tT ρ β K s ^ ρ ≤ (Θ * (1 - 1 / (2 * (ρ : ℝ)))) ^ ρ := pow_le_pow_left₀ hT0 hle ρ
      _ = tB ρ β K s * (1 - 1 / (2 * (ρ : ℝ))) ^ ρ := by rw [mul_pow, hΘB]
      _ ≤ tB ρ β K s * (1 - 1 / (2 * (ρ : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hB.le
          calc (1 - 1 / (2 * (ρ : ℝ))) ^ ρ ≤ (1 - 1 / (2 * (ρ : ℝ))) ^ 1 :=
                pow_le_pow_of_le_one hc0 hc1 (by have := h.ch.two_le_rho; omega)
            _ = _ := pow_one _
      _ = _ := by ring

lemma hasDerivAt_T {s : ℝ} (hs : 0 < s) :
    HasDerivAt (tT ρ β K) ((((ρ : ℝ) - 1) / ρ * tB' ρ β K A a μ s + 3 * te ρ β K A a μ s -
      3 * Real.log (β s) * (te ρ β K A a μ s + A s * μ s)) / tq β K s) s := by
  have hq := h.q0 hs.le
  have hρ2 := h.rho2
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have h1 : HasDerivAt (fun t => ((ρ : ℝ) - 1) * tB ρ β K t + 3 * Real.log (β t))
      (((ρ : ℝ) - 1) * tB' ρ β K A a μ s + 3 * te ρ β K A a μ s) s :=
    ((h.hasDerivAt_B hs).const_mul _).fun_add ((h.hasDerivAt_logbeta hs).const_mul 3)
  refine (h1.div (h.hasDerivAt_q hs) hq.ne').congr_deriv ?_
  have hp : pExp (ρ : ℝ) = ρ / ((ρ : ℝ) - 1) := rfl
  have hρ1 : ((ρ : ℝ) - 1) ≠ 0 := by
    have : 0 < (ρ : ℝ) - 1 := by linarith
    exact this.ne'
  unfold tB'
  rw [hp]
  field_simp
  ring

/-- `tT_s ≥ a/(4q)`. -/
lemma dT_ge {s : ℝ} (hs : 0 ≤ s) (hg : TGood ρ β K s) :
    a s / (4 * tq β K s) ≤ (((ρ : ℝ) - 1) / ρ * tB' ρ β K A a μ s + 3 * te ρ β K A a μ s -
      3 * Real.log (β s) * (te ρ β K A a μ s + A s * μ s)) / tq β K s := by
  have hq := h.q0 hs
  have hρ2 := h.rho2
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hB := h.B0 hs
  have hB' := h.dB_ge hs
  have he := h.e0 hs
  have ha := h.a1 hs
  have hg0 : 0 ≤ te ρ β K A a μ s + A s * μ s := add_nonneg he.le (h.Amu hs)
  have h1 : (1 : ℝ) / 2 ≤ ((ρ : ℝ) - 1) / ρ := by
    rw [div_le_div_iff₀ (by norm_num) hρ0]; linarith
  -- `3 log β (e + Aμ) ≤ B_s/8`
  have h2 : 3 * Real.log (β s) * (te ρ β K A a μ s + A s * μ s) ≤ tB' ρ β K A a μ s / 8 := by
    unfold tB'
    have h3 : 24 * Real.log (β s) ≤ pExp ρ * tB ρ β K s :=
      hg.2.1.trans (le_mul_of_one_le_left hB.le h.p1.le)
    have := mul_le_mul_of_nonneg_right h3 hg0
    linarith
  have h3 : a s / (4 * tq β K s) = a s / 4 / tq β K s := by rw [div_div]
  rw [h3]
  apply div_le_div_of_nonneg_right _ hq.le
  have h4 : 1 / 2 * tB' ρ β K A a μ s ≤ ((ρ : ℝ) - 1) / ρ * tB' ρ β K A a μ s :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  linarith

/-- The fuel barrier is nondecreasing. -/
lemma dF_nonneg {s : ℝ} (hs : 0 < s) (hg : TGood ρ β K s) :
    ∃ F', HasDerivAt (tF ρ β K) F' s ∧ 0 ≤ F' := by
  have hq := h.q0 hs.le
  have hρ2 := h.rho2
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hB := h.B0 hs.le
  have he := h.e0 hs.le
  have hAμ := h.Amu hs.le
  obtain ⟨T', hT'⟩ : ∃ T', T' = (((ρ : ℝ) - 1) / ρ * tB' ρ β K A a μ s + 3 * te ρ β K A a μ s -
      3 * Real.log (β s) * (te ρ β K A a μ s + A s * μ s)) / tq β K s := ⟨_, rfl⟩
  have hdT := h.hasDerivAt_T hs
  rw [← hT'] at hdT
  have hd1 : HasDerivAt (fun t => -(tL ρ β K t) - tT ρ β K t ^ ρ)
      (-(-(2 * a s * A s)) - (ρ : ℝ) * tT ρ β K s ^ (ρ - 1) * T') s := by
    have h1 := (h.hasDerivAt_L hs).fun_neg.fun_sub (hdT.fun_pow ρ)
    exact h1
  have hd2 := (((h.hasDerivAt_q hs).inv hq.ne').const_mul (1 / 8)).mul hd1.exp
  refine ⟨_, hd2, ?_⟩
  -- the bracket
  have hTq := (h.T_pow_le hs.le hg).1
  have hT'0 : 0 ≤ T' := by
    rw [hT']
    exact le_trans (div_nonneg (by linarith [h.a1 hs.le]) (by positivity)) (h.dT_ge hs.le hg)
  have hB'0 : 0 ≤ tB' ρ β K A a μ s := by linarith [h.dB_ge hs.le, h.a1 hs.le]
  have hlog : 0 ≤ Real.log (β s) := by linarith [hg.1]
  have h1 : (ρ : ℝ) * tT ρ β K s ^ (ρ - 1) * T' ≤
      ((ρ : ℝ) - 1) / ρ * tB' ρ β K A a μ s + 3 * te ρ β K A a μ s := by
    have h2 := mul_le_mul_of_nonneg_right hTq hT'0
    have h3 : tq β K s * T' = ((ρ : ℝ) - 1) / ρ * tB' ρ β K A a μ s + 3 * te ρ β K A a μ s -
        3 * Real.log (β s) * (te ρ β K A a μ s + A s * μ s) := by
      rw [hT', mul_div_cancel₀ _ hq.ne']
    have h4 : 0 ≤ 3 * Real.log (β s) * (te ρ β K A a μ s + A s * μ s) := by positivity
    linarith
  have hWd : calWdot (β s) ≤ 4 := by
    unfold calWdot
    have : 2 / Real.log (β s) ≤ 2 := by
      rw [div_le_iff₀ (by linarith [hg.1])]; linarith [hg.1]
    linarith
  have h2 := h.dB_eq hs.le
  have h3 : 8 * (te ρ β K A a μ s + A s * μ s) ≤ tB' ρ β K A a μ s / ρ := by
    rw [le_div_iff₀ hρ0]
    unfold tB'
    have h4 : 8 * (ρ : ℝ) ≤ pExp ρ * tB ρ β K s :=
      hg.2.2.trans (le_mul_of_one_le_left hB.le h.p1.le)
    have := mul_le_mul_of_nonneg_right h4 (add_nonneg he.le hAμ)
    linarith
  have h5 : ((ρ : ℝ) - 1) / ρ * tB' ρ β K A a μ s = tB' ρ β K A a μ s - tB' ρ β K A a μ s / ρ := by
    field_simp
  have h6 : calWdot (β s) * te ρ β K A a μ s ≤ 4 * te ρ β K A a μ s :=
    mul_le_mul_of_nonneg_right hWd he.le
  have key : 0 ≤ -(te ρ β K A a μ s + A s * μ s) +
      (-(-(2 * a s * A s)) - (ρ : ℝ) * tT ρ β K s ^ (ρ - 1) * T') := by linarith
  have e : 1 / 8 * (-(tq β K s * (te ρ β K A a μ s + A s * μ s)) / tq β K s ^ 2) *
        Real.exp (-(tL ρ β K s) - tT ρ β K s ^ ρ) +
      1 / 8 * (tq β K s)⁻¹ * (Real.exp (-(tL ρ β K s) - tT ρ β K s ^ ρ) *
        (-(-(2 * a s * A s)) - (ρ : ℝ) * tT ρ β K s ^ (ρ - 1) * T')) =
      tF ρ β K s * (-(te ρ β K A a μ s + A s * μ s) +
        (-(-(2 * a s * A s)) - (ρ : ℝ) * tT ρ β K s ^ (ρ - 1) * T')) := by
    unfold tF
    field_simp
  have h7 := mul_nonneg (h.F_pos hs.le).le key
  rw [← e] at h7
  exact h7

end Barrier

/-! ### The exterior comparison -/

section Exterior

variable {ν : ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- **The exterior comparison.** Let `(F, T)` be a nonnegative classical solution on
`[0, τ(s₁))`-slabs beyond the chart time `s₁`, with data vanishing on `X ≥ R'`, and let the
trajectory satisfy the size conditions `TGood` on `[0, s₁]`. If `F(τ(s), R') ≤ tF(s)` and
`T(τ(s), R') ≤ tT(s)` on `[0, s₁]`, then the same bounds hold for all `X ≥ R'`. -/
theorem exterior_barrier (h : TChart ρ β K A a μ τ K₀) (hν : 0 ≤ ν) {τmax s₁ R' : ℝ}
    (hs₁ : 0 ≤ s₁) (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T)
    (hτ0 : τ 0 = 0) (hτm : τ s₁ < τmax)
    (hg : ∀ s ∈ Icc 0 s₁, TGood ρ β K s)
    (hF₀ : ∀ X, R' ≤ X → F₀ X = 0) (hT₀ : ∀ X, R' ≤ X → T₀ X = 0)
    (hFn : ∀ t ∈ Ico 0 τmax, ∀ X, 0 ≤ F t X)
    (hbF : ∀ s ∈ Icc 0 s₁, F (τ s) R' ≤ tF ρ β K s)
    (hbT : ∀ s ∈ Icc 0 s₁, T (τ s) R' ≤ tT ρ β K s) :
    ∀ s ∈ Icc 0 s₁, ∀ X, R' ≤ X → F (τ s) X ≤ tF ρ β K s ∧ T (τ s) X ≤ tT ρ β K s := by
  have hsub : Icc (0 : ℝ) s₁ ⊆ Ici 0 := fun s hs => hs.1
  have hτc : ContinuousOn τ (Icc 0 s₁) := h.ch.cont_τ.mono hsub
  have hmono : MonotoneOn τ (Icc 0 s₁) := h.ch.strictMonoOn_tau.monotoneOn.mono hsub
  have hrange : ∀ s ∈ Icc 0 s₁, τ s ∈ Icc 0 (τ s₁) := fun s hs =>
    ⟨by rw [← hτ0]; exact hmono ⟨le_rfl, hs₁⟩ hs hs.1, hmono hs ⟨hs₁, le_rfl⟩ hs.2⟩
  have hpos : ∀ s ∈ Ioc 0 s₁, τ s ∈ Ioo 0 τmax := fun s hs =>
    ⟨by rw [← hτ0]; exact h.ch.strictMonoOn_tau (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.1.le) hs.1,
      lt_of_le_of_lt (hrange s ⟨hs.1.le, hs.2⟩).2 hτm⟩
  have hIco : ∀ s ∈ Icc 0 s₁, τ s ∈ Ico 0 τmax := fun s hs =>
    ⟨(hrange s hs).1, lt_of_le_of_lt (hrange s hs).2 hτm⟩
  obtain ⟨M₀, hM₀⟩ := hsol.bounded (τ s₁) (hIco s₁ ⟨hs₁, le_rfl⟩)
  -- `Λ = Ae^L = λ²`
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ → ℝ, Λ = fun s => A s * Real.exp (tL ρ β K s) := ⟨_, rfl⟩
  have hΛ0 : ∀ s ∈ Icc 0 s₁, 0 ≤ Λ s := fun s hs => by
    rw [hΛ]; exact mul_nonneg (h.A0 hs.1).le (Real.exp_pos _).le
  have hΛle : ∀ s ∈ Icc 0 s₁, Λ s ≤ 2 * Real.exp (tL ρ β K 0) := fun s hs => by
    rw [hΛ]
    exact mul_le_mul (h.ch.A_bounds s hs.1).2
      (Real.exp_le_exp.mpr (h.anti_L (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.1) hs.1))
      (Real.exp_pos _).le (by norm_num)
  have hdτ : ∀ s ∈ Ioc 0 s₁, HasDerivAt τ (Λ s) s := fun s hs => by
    rw [hΛ]; exact h.hasDerivAt_tau hs.1
  have hmap : ContinuousOn (fun p : ℝ × ℝ => (τ p.1, p.2))
      {p : ℝ × ℝ | p.1 ∈ Icc 0 s₁ ∧ R' ≤ p.2} :=
    (hτc.comp continuous_fst.continuousOn
      (fun (p : ℝ × ℝ) (hp : p ∈ {p : ℝ × ℝ | p.1 ∈ Icc 0 s₁ ∧ R' ≤ p.2}) => hp.1)).prodMk
      continuous_snd.continuousOn
  have hcF : ContinuousOn (Function.uncurry fun s X => F (τ s) X)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 s₁ ∧ R' ≤ p.2} :=
    hsol.cont_F.comp hmap fun p hp => ⟨hIco p.1 hp.1, mem_univ _⟩
  have hcT : ContinuousOn (Function.uncurry fun s X => T (τ s) X)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 s₁ ∧ R' ≤ p.2} :=
    hsol.cont_T.comp hmap fun p hp => ⟨hIco p.1 hp.1, mem_univ _⟩
  have hcb : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 s₁) →
      ContinuousOn (Function.uncurry fun s (_ : ℝ) => f s) {p : ℝ × ℝ | p.1 ∈ Icc 0 s₁ ∧ R' ≤ p.2} :=
    fun f hf => hf.comp continuous_fst.continuousOn
      (fun (p : ℝ × ℝ) (hp : p ∈ {p : ℝ × ℝ | p.1 ∈ Icc 0 s₁ ∧ R' ≤ p.2}) => hp.1)
  have hconst : ∀ c X : ℝ, deriv (fun _ : ℝ => c) X = 0 := fun c X => deriv_const X c
  have hconst2 : ∀ c X : ℝ, deriv (deriv fun _ : ℝ => c) X = 0 := fun c X => by
    have : deriv (fun _ : ℝ => c) = fun _ => 0 := by funext Y; exact deriv_const Y c
    rw [this]; exact deriv_const X 0
  -- the fuel
  have hF : ∀ s ∈ Icc 0 s₁, ∀ X, R' ≤ X → F (τ s) X ≤ tF ρ β K s := by
    refine semilinear_comparison_halfline (t₀ := 0) (t₁ := s₁) (L := 0)
      (D := ν * (2 * Real.exp (tL ρ β K 0))) (B := 0) (ℓ := fun _ => R') continuous_const
      (w₁ := fun s X => F (τ s) X) (w₂ := fun s _ => tF ρ β K s) (d := fun s _ => ν * Λ s)
      (b := fun _ _ => 0) (f := fun _ _ _ => 0) hcF (hcb _ (h.cont_F.mono hsub)) ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨M₀, fun s hs X _ => (le_abs_self _).trans (hM₀ (τ s) (hrange s hs) X).1⟩
    · exact ⟨0, fun s hs X _ => (h.F_pos hs.1).le⟩
    · intro s hs X _
      exact (((hsol.diffTime_F (τ s) (hpos s hs) X).hasDerivAt).comp s (hdτ s hs)).differentiableAt
    · intro s hs X _
      obtain ⟨F', hF', -⟩ := h.dF_nonneg hs.1 (hg s ⟨hs.1.le, hs.2⟩)
      exact hF'.differentiableAt
    · intro s hs X _
      exact (differentiable_and_deriv_of_contDiff_two (hsol.contDiffSpace_F (τ s) (hpos s hs))).1 X
    · intro s hs X _; exact differentiableAt_const _
    · intro s hs X _
      exact (differentiable_and_deriv_of_contDiff_two (hsol.contDiffSpace_F (τ s) (hpos s hs))).2 X
    · intro s hs X _
      have : deriv (fun _ : ℝ => tF ρ β K s) = fun _ => 0 := by funext Y; exact deriv_const Y _
      rw [this]; exact differentiableAt_const _
    · intro s hs X _
      have hs' : s ∈ Icc 0 s₁ := ⟨hs.1.le, hs.2⟩
      exact ⟨mul_nonneg hν (hΛ0 s hs'), mul_le_mul_of_nonneg_left (hΛle s hs') hν⟩
    · intro s _ X _; simp
    · intro s hs X _
      have hs' : s ∈ Icc 0 s₁ := ⟨hs.1.le, hs.2⟩
      have hd := (((hsol.diffTime_F (τ s) (hpos s hs) X).hasDerivAt).comp s (hdτ s hs)).deriv
      have hd' : deriv (fun s => F (τ s) X) s = dTime F (τ s) X * Λ s := hd
      have hp := hsol.pde_F (τ s) (hpos s hs) X
      rw [hd', hp]
      unfold dSpace2
      have h1 : 0 ≤ F (τ s) X * expPow ρ (T (τ s) X) * Λ s :=
        mul_nonneg (mul_nonneg (hFn _ (hIco s hs') X) (expPow_pos _ _).le) (hΛ0 s hs')
      simp only [zero_mul, add_zero]
      linarith
    · intro s hs X _
      obtain ⟨F', hF', hF'0⟩ := h.dF_nonneg hs.1 (hg s ⟨hs.1.le, hs.2⟩)
      have h1 : deriv (fun s => tF ρ β K s) s = F' := hF'.deriv
      rw [h1, hconst2]
      simp only [mul_zero, sub_zero, zero_mul, add_zero]
      exact hF'0
    · intro s _ X _ _; simp
    · intro X hX
      rw [hτ0, hsol.initial_F, hF₀ X hX]
      exact (h.F_pos le_rfl).le
    · intro s hs; exact hbF s hs
  -- the temperature
  have hTc := h.cont_T.mono hsub
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hTc
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.cont_F.mono hsub)
  have hMF0 : 0 ≤ MF := (norm_nonneg _).trans (hMF 0 ⟨le_rfl, hs₁⟩)
  set M : ℝ := max M₀ Mb with hMdef
  have hM0 : 0 ≤ M := ((norm_nonneg _).trans (hMb 0 ⟨le_rfl, hs₁⟩)).trans (le_max_right _ _)
  obtain ⟨Kl, hKl⟩ : ∃ Kl : ℝ, Kl = ρ * M ^ (ρ - 1) * Real.exp (M ^ ρ) := ⟨_, rfl⟩
  have hKl0 : 0 ≤ Kl := by rw [hKl]; positivity
  have hT : ∀ s ∈ Icc 0 s₁, ∀ X, R' ≤ X → T (τ s) X ≤ tT ρ β K s := by
    refine semilinear_comparison_halfline (t₀ := 0) (t₁ := s₁)
      (L := 2 * Real.exp (tL ρ β K 0) * MF * Kl)
      (D := 2 * Real.exp (tL ρ β K 0)) (B := 0) (ℓ := fun _ => R') continuous_const
      (w₁ := fun s X => T (τ s) X) (w₂ := fun s _ => tT ρ β K s) (d := fun s _ => Λ s)
      (b := fun _ _ => 0) (f := fun s X y => Λ s * F (τ s) X * expPow ρ y) hcT (hcb _ hTc)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨M₀, fun s hs X _ => (le_abs_self _).trans (hM₀ (τ s) (hrange s hs) X).2⟩
    · exact ⟨0, fun s hs X _ => h.T_nonneg hs.1⟩
    · intro s hs X _
      exact (((hsol.diffTime_T (τ s) (hpos s hs) X).hasDerivAt).comp s (hdτ s hs)).differentiableAt
    · intro s hs X _; exact (h.hasDerivAt_T hs.1).differentiableAt
    · intro s hs X _
      exact (differentiable_and_deriv_of_contDiff_two (hsol.contDiffSpace_T (τ s) (hpos s hs))).1 X
    · intro s hs X _; exact differentiableAt_const _
    · intro s hs X _
      exact (differentiable_and_deriv_of_contDiff_two (hsol.contDiffSpace_T (τ s) (hpos s hs))).2 X
    · intro s hs X _
      have : deriv (fun _ : ℝ => tT ρ β K s) = fun _ => 0 := by funext Y; exact deriv_const Y _
      rw [this]; exact differentiableAt_const _
    · intro s hs X _
      have hs' : s ∈ Icc 0 s₁ := ⟨hs.1.le, hs.2⟩
      exact ⟨hΛ0 s hs', hΛle s hs'⟩
    · intro s _ X _; simp
    · intro s hs X _
      have hd := (((hsol.diffTime_T (τ s) (hpos s hs) X).hasDerivAt).comp s (hdτ s hs)).deriv
      have hd' : deriv (fun s => T (τ s) X) s = dTime T (τ s) X * Λ s := hd
      have hp := hsol.pde_T (τ s) (hpos s hs) X
      rw [hd', hp]
      unfold dSpace2
      simp only [zero_mul, add_zero]
      linarith
    · intro s hs X hX
      have hs' : s ∈ Icc 0 s₁ := ⟨hs.1.le, hs.2⟩
      have hgs := hg s hs'
      have h1 : deriv (fun s => tT ρ β K s) s = _ := (h.hasDerivAt_T hs.1).deriv
      have h2 := h.dT_ge hs.1.le hgs
      have hq := h.q0 hs.1.le
      rw [h1, hconst2]
      simp only [mul_zero, sub_zero, zero_mul, add_zero]
      refine le_trans ?_ h2
      have h3 := hF s hs' X (le_of_lt hX)
      have hE := expPow_pos ρ (tT ρ β K s)
      have h4 : Λ s * F (τ s) X * expPow ρ (tT ρ β K s) ≤
          Λ s * tF ρ β K s * expPow ρ (tT ρ β K s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (hΛ0 s hs')) hE.le
      refine h4.trans ?_
      have h5 : Λ s * tF ρ β K s * expPow ρ (tT ρ β K s) = A s / 8 * (tq β K s)⁻¹ := by
        rw [hΛ]
        unfold tF expPow
        have e1 : Real.exp (-(tL ρ β K s) - tT ρ β K s ^ ρ) =
            (Real.exp (tL ρ β K s))⁻¹ * (Real.exp (tT ρ β K s ^ ρ))⁻¹ := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg]
        rw [e1]
        field_simp
      rw [h5]
      have h6 : a s / (4 * tq β K s) = a s / 4 * (tq β K s)⁻¹ := by field_simp
      rw [h6]
      apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr hq).le
      linarith [(h.ch.A_bounds s hs.1.le).2, h.a1 hs.1.le]
    · intro s hs X hX _
      have hs' : s ∈ Icc 0 s₁ := ⟨hs.1.le, hs.2⟩
      have hTM : |T (τ s) X| ≤ M := ((hM₀ (τ s) (hrange s hs') X).2).trans (le_max_left _ _)
      have hbM : |tT ρ β K s| ≤ M := (hMb s hs').trans (le_max_right _ _)
      have hlip := expPow_lipschitz ρ hTM hbM
      rw [← hKl] at hlip
      have hF0 := hFn _ (hIco s hs') X
      have hF1 : F (τ s) X ≤ MF := (hF s hs' X hX.le).trans ((le_abs_self _).trans (hMF s hs'))
      have hcoef : Λ s * F (τ s) X ≤ 2 * Real.exp (tL ρ β K 0) * MF :=
        mul_le_mul (hΛle s hs') hF1 hF0 (by positivity)
      have hcoef0 : 0 ≤ Λ s * F (τ s) X := mul_nonneg (hΛ0 s hs') hF0
      have h2 : Λ s * F (τ s) X * (expPow ρ (T (τ s) X) - expPow ρ (tT ρ β K s)) ≤
          2 * Real.exp (tL ρ β K 0) * MF * (Kl * |T (τ s) X - tT ρ β K s|) :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) hcoef0).trans
          (mul_le_mul hcoef hlip (abs_nonneg _) (by positivity))
      have h3 : |T (τ s) X - tT ρ β K s| = T (τ s) X - tT ρ β K s := abs_of_nonneg (by linarith)
      rw [h3] at h2
      show Λ s * F (τ s) X * expPow ρ (T (τ s) X) - Λ s * F (τ s) X * expPow ρ (tT ρ β K s) ≤ _
      linarith
    · intro X hX
      rw [hτ0, hsol.initial_T, hT₀ X hX]
      exact h.T_nonneg le_rfl
    · intro s hs; exact hbT s hs
  exact fun s hs X hX => ⟨hF s hs X hX, hT s hs X hX⟩

end Exterior

/-! ### The clock and the exterior source budget -/

section Late

variable (h : TChart ρ β K A a μ τ K₀)
include h

/-- **The time lag.** If `a ≥ a₀ > 0` on `[s, ∞)` and `τ → τ_∞`, then
`τ_∞ - τ(s) ≤ e^{L(s)}/(2a₀)`. -/
theorem clock_lag {τinf s a₀ : ℝ} (hs : 0 ≤ s) (ha₀ : 0 < a₀) (ha : ∀ t ≥ s, a₀ ≤ a t)
    (hτ : Tendsto τ atTop (𝓝 τinf)) : τinf - τ s ≤ Real.exp (tL ρ β K s) / (2 * a₀) := by
  have hsub : Ici s ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr hs
  have hanti : AntitoneOn (fun t => τ t + Real.exp (tL ρ β K t) / (2 * a₀)) (Ici s) := by
    have hd : ∀ t > s, HasDerivAt (fun t => τ t + Real.exp (tL ρ β K t) / (2 * a₀))
        (A t * Real.exp (tL ρ β K t) +
          Real.exp (tL ρ β K t) * (-(2 * a t * A t)) / (2 * a₀)) t := fun t ht =>
      (h.hasDerivAt_tau (hs.trans_lt ht)).fun_add
        (((h.hasDerivAt_L (hs.trans_lt ht)).exp).div_const _)
    refine antitoneOn_of_deriv_nonpos (convex_Ici s)
      ((h.ch.cont_τ.mono hsub).add ((h.cont_L.mono hsub).rexp.div_const _)) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t ht).deriv]
      have h1 := ha t (le_of_lt ht)
      have h2 := mul_pos (h.A0 (hs.trans (le_of_lt ht))) (Real.exp_pos (tL ρ β K t))
      have h3 : Real.exp (tL ρ β K t) * (-(2 * a t * A t)) / (2 * a₀) =
          -(A t * Real.exp (tL ρ β K t)) * (a t / a₀) := by field_simp
      rw [h3]
      have h4 : 1 ≤ a t / a₀ := (one_le_div ha₀).mpr h1
      nlinarith
  have hle : ∀ t ≥ s, τ t ≤ τ s + Real.exp (tL ρ β K s) / (2 * a₀) := fun t ht => by
    have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    simp only at h1
    have h2 : 0 ≤ Real.exp (tL ρ β K t) / (2 * a₀) := by positivity
    linarith
  have := le_of_tendsto hτ (eventually_atTop.mpr ⟨s, hle⟩)
  linarith

/-- The exterior source budget `E₂(s) = (4F_*·2ρ)e^{-B/(4ρ)}`: if `𝒲 ≤ B/(4ρ)` then
`2F_*e^{L + tT^ρ} ≤ -E₂'`. -/
theorem ext_budget {Fs s : ℝ} (hFs : 0 ≤ Fs) (hs : 0 < s) (hg : TGood ρ β K s)
    (hW : calW (β s) ≤ tB ρ β K s / (4 * (ρ : ℝ))) :
    ∃ E', HasDerivAt (fun t => 8 * ρ * Fs * Real.exp (-(tB ρ β K t / (4 * (ρ : ℝ))))) E' s ∧
      2 * Fs * Real.exp (tL ρ β K s + tT ρ β K s ^ ρ) ≤ -E' := by
  have hρ2 := h.rho2
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hd := (((h.hasDerivAt_B hs).div_const (4 * (ρ : ℝ))).fun_neg.exp).const_mul (8 * ρ * Fs)
  refine ⟨_, hd, ?_⟩
  have h1 := (h.T_pow_le hs.le hg).2
  have hB' : 1 ≤ tB' ρ β K A a μ s := (h.a1 hs.le).trans (h.dB_ge hs.le)
  have hB := h.B0 hs.le
  have e1 : (1 - 1 / (2 * (ρ : ℝ))) * tB ρ β K s =
      tB ρ β K s - 2 * (tB ρ β K s / (4 * (ρ : ℝ))) := by field_simp; ring
  have h2 : Real.exp (tL ρ β K s + tT ρ β K s ^ ρ) ≤ Real.exp (-(tB ρ β K s / (4 * (ρ : ℝ)))) := by
    apply Real.exp_le_exp.mpr
    unfold tL
    linarith
  have h3 : -(8 * ρ * Fs * (Real.exp (-(tB ρ β K s / (4 * (ρ : ℝ)))) *
      -(tB' ρ β K A a μ s / (4 * (ρ : ℝ))))) =
      2 * Fs * (Real.exp (-(tB ρ β K s / (4 * (ρ : ℝ)))) * tB' ρ β K A a μ s) := by
    field_simp; ring
  rw [h3]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact h2.trans (le_mul_of_one_le_right (Real.exp_pos _).le hB')

/-- `M(s) = e^{(L(s) - L(σ))/4}` satisfies `aM ≤ -4M'`. -/
theorem near_budget {c σ s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    ∃ E', HasDerivAt (fun t => 4 * c * Real.exp ((tL ρ β K t - tL ρ β K σ) / 4)) E' s ∧
      c * a s * Real.exp ((tL ρ β K s - tL ρ β K σ) / 4) ≤ -E' := by
  have hd := ((((h.hasDerivAt_L hs).sub_const (tL ρ β K σ)).div_const 4).exp).const_mul (4 * c)
  refine ⟨_, hd, ?_⟩
  have hA := (h.ch.A_bounds s hs.le).1
  have ha := h.a1 hs.le
  have hE := Real.exp_pos ((tL ρ β K s - tL ρ β K σ) / 4)
  have h1 : -(4 * c * (Real.exp ((tL ρ β K s - tL ρ β K σ) / 4) * (-(2 * a s * A s) / 4))) =
      c * Real.exp ((tL ρ β K s - tL ρ β K σ) / 4) * (2 * a s * A s) := by ring
  rw [h1]
  have h2 : a s ≤ 2 * a s * A s := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc hE.le)
  linarith

end Late

end TChart

end ThermoBlowup.Terminal
