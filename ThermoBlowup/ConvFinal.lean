import ThermoBlowup.ConvInst
import Batteries.Tactic.OpenPrivate

/-!
# Theorem `trajsourcev6:theorem`, Corollaries `reactbridgev5:convolution`, `trajsourcev6:difference`

Frozen convolutions of actual trajectory sources for the kernels of the paper: the reduced and the full artificial frozen
filtered kernel with every rate `ϖ ≍ P_s`, `ϖ ≥ 2a_s`, their field components, and the conditional boosted observations.
-/

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup.Conv

open ThermoBlowup.Dyn ThermoBlowup.Actual

open private posPoly_le_const_oneAddPow from ThermoBlowup.DynVI_5

/-! ### The frozen kernels of the statements -/

/-- **The frozen filtered kernels** `K_s` with values in `𝒴_s = Y₀ × ℂ²` at the profile `β` and the rate `ϖ`: the reduced kernel,
its full artificial extension, and their conditional boosted observations, in which the fuel observation `a^{-1/4}√E W_u` is
replaced by `w W_u` for a multiplier `w` with `|w| ≤ K(1 + a)^m√E + P^{-3}`. The actual multiplier `ω_*` of Theorem
`depthobsv4:upgrade` is of this kind when the scalar hypotheses `(depthobsv4:assumptions)` hold (`omegaStar_out`). -/
inductive OutKernel (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ K_up m_up : ℝ) :
    (ℝ → X2Space (refA ν β) →L[ℂ] YSpace (refA ν β) (Dyn.refP ν β) M) → Prop
  | reduced : OutKernel ν β M ω ϖ K_up m_up (Kord canonK canonK' ν β M ω ϖ)
  | full : OutKernel ν β M ω ϖ K_up m_up (KordFull canonK canonK' ν β M ω ϖ)
  | boostReduced {w : ℝ → ℝ} {Kw : ℝ} (hwm : Measurable w) (hKw : 0 ≤ Kw) (hwb : ∀ x, |w x| ≤ Kw)
      (hup : ∀ x, |w x| ≤ K_up * (1 + refA ν β) ^ m_up * √((Actual.prof canonK canonK' ν β).E x) +
        Dyn.refP ν β ^ (-(3 : ℝ))) :
      OutKernel ν β M ω ϖ K_up m_up
        (fun τ => boostK (mulOp w hwm hKw hwb) (Kord canonK canonK' ν β M ω ϖ τ) (KW canonK canonK' ν β M ω ϖ τ))
  | boostFull {w : ℝ → ℝ} {Kw : ℝ} (hwm : Measurable w) (hKw : 0 ≤ Kw) (hwb : ∀ x, |w x| ≤ Kw)
      (hup : ∀ x, |w x| ≤ K_up * (1 + refA ν β) ^ m_up * √((Actual.prof canonK canonK' ν β).E x) +
        Dyn.refP ν β ^ (-(3 : ℝ))) :
      OutKernel ν β M ω ϖ K_up m_up
        (fun τ => boostK (mulOp w hwm hKw hwb) (KordFull canonK canonK' ν β M ω ϖ τ) (KWFull canonK canonK' ν β M ω ϖ τ))

/-- **The field components** `K_s^W` of the frozen filtered kernels, with values in `X_s²`. -/
inductive FieldKernel (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) : (ℝ → X2Space (refA ν β) →L[ℂ] X2Space (refA ν β)) → Prop
  | reduced : FieldKernel ν β M ω ϖ (KW canonK canonK' ν β M ω ϖ)
  | full : FieldKernel ν β M ω ϖ (KWFull canonK canonK' ν β M ω ϖ)

/-- The moments of all kernels of the statements. -/
theorem all_kernels {M H J c₁ c₂ : ℝ} {ω : ℝ → ℝ} (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ → ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
      ∀ {Kg K_up m_up : ℝ}, 0 ≤ Kg → 0 ≤ K_up → ∃ (c : ℝ) (Cq : ℕ → ℝ) (Dk : ℕ) (a₁ : ℝ), 0 < c ∧ (∀ q, 0 < Cq q) ∧ 100 ≤ a₁ ∧
        ∀ x, a₁ ≤ x → refA ν (betaOfA canonK canonK' ν x) = x ∧ 2 * x ≤ Pstar x ∧
          ∀ ϖ : ℝ, 2 * x ≤ ϖ → c₁ * Pstar x ≤ ϖ → ϖ ≤ c₂ * Pstar x →
            (∀ Ks, OutKernel ν (betaOfA canonK canonK' ν x) M ω ϖ K_up m_up Ks →
              YMoments H J Kg c (burnOp canonK canonK' ν (betaOfA canonK canonK' ν x)) (fun q => Cq q * (1 + x) ^ Dk) Ks) ∧
            (∀ Ks, FieldKernel ν (betaOfA canonK canonK' ν x) M ω ϖ Ks →
              XMoments H J Kg c (burnOp canonK canonK' ν (betaOfA canonK canonK' ν x)) (fun q => Cq q * (1 + x) ^ Dk) Ks) := by
  obtain ⟨ε₀, hε₀, h⟩ := frozen_kernels canonColdFamily hM0 hH6 hJ0 hc₁ hc₁₂ hω hωs hd₀
  refine ⟨ε₀, hε₀, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, h1⟩ := h hL1 hL2
  refine ⟨hν1, hν2, fun {Kg K_up m_up} hKg hKup => ?_⟩
  obtain ⟨c, Cq, Dk, β₀, hc, hCq, h2⟩ := h1 (m_up := m_up) hKg hKup
  obtain ⟨A₁, hA₁, -, hbl⟩ := beta_large hν1 hν2.le β₀
  refine ⟨c, Cq, Dk, A₁, hc, hCq, hA₁, fun x hx => ?_⟩
  obtain ⟨g1, g2⟩ := hbl x hx
  have g2' : Actual.famA canonK canonK' ν (betaOfA canonK canonK' ν x) = x := g2
  obtain ⟨-, h3, h4⟩ := h2 _ g1
  have h3' : 2 * x ≤ Pstar x := by rw [g2'] at h3; exact h3
  refine ⟨g2, h3', fun ϖ w1 w2 w3 => ?_⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := h4 ϖ (by rw [g2']; exact w1) (by rw [g2']; exact w2) (by rw [g2']; exact w3)
  have e : (fun q => Cq q * (1 + x) ^ Dk) =
      fun q => Cq q * (1 + Actual.famA canonK canonK' ν (betaOfA canonK canonK' ν x)) ^ Dk := by rw [g2']
  rw [e]
  constructor
  · intro Ks hKs
    cases hKs with
    | reduced => exact k1
    | full => exact k2
    | boostReduced hwm hKw hwb hup => exact (k5 hwm hKw hwb hup).1
    | boostFull hwm hKw hwb hup => exact (k5 hwm hKw hwb hup).2
  · intro Ks hKs
    cases hKs with
    | reduced => exact k3
    | full => exact k4

/-! ### Powers of `P` -/

lemma rpow_far {P J' : ℝ} (hP : 1 ≤ P) : P ^ (-(J' + 2)) * P ≤ (P ^ J')⁻¹ := by
  have hP0 : 0 < P := by linarith
  have e : P ^ (-(J' + 2)) * P = P ^ (-(J' + 1)) := by
    rw [show -(J' + 1) = -(J' + 2) + 1 by ring, Real.rpow_add hP0, Real.rpow_one]
  rw [e, ← Real.rpow_neg hP0.le]
  exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)

lemma rpow_far_one {P J' : ℝ} (hP : 1 ≤ P) (hJ' : 0 < J') : P ^ (-(J' + 2)) * P ≤ P⁻¹ := by
  have hP0 : 0 < P := by linarith
  have e : P ^ (-(J' + 2)) * P = P ^ (-(J' + 1)) := by
    rw [show -(J' + 1) = -(J' + 2) + 1 by ring, Real.rpow_add hP0, Real.rpow_one]
  rw [e, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)

/-- The separated part of all estimates. -/
lemma far_fin {C C' X Y 𝒜 N N' P J' b : ℝ} (hP : 1 ≤ P) (hb : 0 < b) (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hA : 0 ≤ 𝒜)
    (hN : 0 ≤ N) (hCC : C * N ≤ C' * N') :
    C * X * 𝒜 * (P ^ (-(J' + 2)) * (N * Y * P / b)) ≤ C' * N' * (X * Y) * 𝒜 / (P ^ J' * b) := by
  have hP0 : 0 < P := by linarith
  have h1 := rpow_far (J' := J') hP
  have h2 : 0 < P ^ J' := Real.rpow_pos_of_pos hP0 _
  calc C * X * 𝒜 * (P ^ (-(J' + 2)) * (N * Y * P / b)) = C * N * (X * Y * 𝒜 / b) * (P ^ (-(J' + 2)) * P) := by ring
    _ ≤ C' * N' * (X * Y * 𝒜 / b) * (P ^ J')⁻¹ := by
        have h3 : 0 ≤ C' * N' := (mul_nonneg hC hN).trans hCC
        have h4 : 0 ≤ X * Y * 𝒜 / b := by positivity
        have h5 : 0 ≤ P ^ (-(J' + 2)) * P := mul_nonneg (Real.rpow_nonneg hP0.le _) hP0.le
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCC h4) h1 h5 (mul_nonneg h3 h4)
    _ = _ := by field_simp

/-- The whole integral for prepared sources and kernels into `𝒴`. -/
lemma totY_fin {C C' X Y 𝒜 N N' P J' b : ℝ} (hP : 1 ≤ P) (hJ' : 0 < J') (hb : 0 < b) (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hA : 0 ≤ 𝒜) (hN : 0 ≤ N) (hCC : 2 * (C * N) ≤ C' * N') :
    C * X * 𝒜 * (N * Y / (P * b) + P ^ (-(J' + 2)) * (N * Y * P / b)) ≤ C' * N' * (X * Y) * 𝒜 / (P * b) := by
  have hP0 : 0 < P := by linarith
  have h1 := rpow_far_one hP hJ'
  calc C * X * 𝒜 * (N * Y / (P * b) + P ^ (-(J' + 2)) * (N * Y * P / b))
      = C * N * (X * Y * 𝒜 / b) * (P⁻¹ + P ^ (-(J' + 2)) * P) := by field_simp
    _ ≤ C * N * (X * Y * 𝒜 / b) * (P⁻¹ + P⁻¹) := by gcongr
    _ = 2 * (C * N) * (X * Y * 𝒜 / b) * P⁻¹ := by ring
    _ ≤ C' * N' * (X * Y * 𝒜 / b) * P⁻¹ := by gcongr
    _ = _ := by field_simp

/-- The whole integral when the kernel has no gain. -/
lemma totX_fin {C C' X Y 𝒜 N N' P J' b : ℝ} (hP : 1 ≤ P) (hJ' : 0 < J') (hb : 0 < b) (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hA : 0 ≤ 𝒜) (hN : 0 ≤ N) (hCC : 2 * (C * N) ≤ C' * N') :
    C * X * 𝒜 * (N * Y / b + P ^ (-(J' + 2)) * (N * Y * P / b)) ≤ C' * N' * (X * Y) * 𝒜 / b := by
  have hP0 : 0 < P := by linarith
  have h1 : P ^ (-(J' + 2)) * P ≤ 1 := (rpow_far_one hP hJ').trans (inv_le_one_of_one_le₀ hP)
  calc C * X * 𝒜 * (N * Y / b + P ^ (-(J' + 2)) * (N * Y * P / b))
      = C * N * (X * Y * 𝒜 / b) * (1 + P ^ (-(J' + 2)) * P) := by field_simp
    _ ≤ C * N * (X * Y * 𝒜 / b) * (1 + 1) := by gcongr
    _ = 2 * (C * N) * (X * Y * 𝒜 / b) := by ring
    _ ≤ C' * N' * (X * Y * 𝒜 / b) := by gcongr
    _ = _ := by ring

lemma poly_up {K X X' 𝒜 d : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ 𝒜) (hd : 0 ≤ d) (h : X ≤ X') : K * X * 𝒜 / d ≤ K * X' * 𝒜 / d :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hK) hA) hd

/-! ### The sum of two outputs -/

/-- The bounds of the paper for the sum of the norms of two outputs. -/
def FrozenBoundSum {𝒳 𝒴 𝒵 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳] [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
    [NormedAddCommGroup 𝒵] [NormedSpace ℂ 𝒵] (Ks : ℝ → 𝒳 →L[ℂ] 𝒴) (Ks' : ℝ → 𝒳 →L[ℂ] 𝒵) (g : ℝ → 𝒳) (a : ℝ → ℝ) (s : ℝ)
    (E : Set ℝ) (cs : ℝ) (Tot Far : ℕ → ℝ) : Prop :=
  IntegrableOn (fun t => Ks (s - t) (g t)) E ∧ IntegrableOn (fun t => Ks' (s - t) (g t)) E ∧
  ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ ≤ cs →
    IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * (‖Ks (s - t) (g t)‖ + ‖Ks' (s - t) (g t)‖)) E ∧
    (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|}, |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
      (‖Ks (s - t) (g t)‖ + ‖Ks' (s - t) (g t)‖)) ≤ Far q ∧
    (∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * (‖Ks (s - t) (g t)‖ + ‖Ks' (s - t) (g t)‖)) ≤ Tot q

lemma FrozenBound.sum {𝒳 𝒴 𝒵 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳] [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
    [NormedAddCommGroup 𝒵] [NormedSpace ℂ 𝒵] {Ks : ℝ → 𝒳 →L[ℂ] 𝒴} {Ks' : ℝ → 𝒳 →L[ℂ] 𝒵} {g : ℝ → 𝒳} {a : ℝ → ℝ} {s : ℝ}
    {E : Set ℝ} {cs : ℝ} {Tot Far Tot' Far' : ℕ → ℝ} (h : FrozenBound Ks g a s E cs Tot Far)
    (h' : FrozenBound Ks' g a s E cs Tot' Far') :
    FrozenBoundSum Ks Ks' g a s E cs (fun q => Tot q + Tot' q) (fun q => Far q + Far' q) := by
  refine ⟨h.1, h'.1, fun q σ h0 h1 => ?_⟩
  obtain ⟨i1, f1, t1⟩ := h.2 q σ h0 h1
  obtain ⟨i2, f2, t2⟩ := h'.2 q σ h0 h1
  have e : (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * (‖Ks (s - t) (g t)‖ + ‖Ks' (s - t) (g t)‖)) =
      fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖ +
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks' (s - t) (g t)‖ := by funext t; ring
  rw [e]
  refine ⟨i1.add i2, ?_, ?_⟩
  · rw [integral_add (i1.mono_set inter_subset_left) (i2.mono_set inter_subset_left)]; exact add_le_add f1 f2
  · rw [integral_add i1 i2]; exact add_le_add t1 t2

lemma FrozenBoundSum.mono {𝒳 𝒴 𝒵 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳] [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
    [NormedAddCommGroup 𝒵] [NormedSpace ℂ 𝒵] {Ks : ℝ → 𝒳 →L[ℂ] 𝒴} {Ks' : ℝ → 𝒳 →L[ℂ] 𝒵} {g : ℝ → 𝒳} {a : ℝ → ℝ} {s : ℝ}
    {E : Set ℝ} {cs : ℝ} {Tot Far Tot' Far' : ℕ → ℝ} (h : FrozenBoundSum Ks Ks' g a s E cs Tot Far)
    (hT : ∀ q, Tot q ≤ Tot' q) (hF : ∀ q, Far q ≤ Far' q) : FrozenBoundSum Ks Ks' g a s E cs Tot' Far' :=
  ⟨h.1, h.2.1, fun q σ h0 h1 => ⟨(h.2.2 q σ h0 h1).1, (h.2.2 q σ h0 h1).2.1.trans (hF q), (h.2.2 q σ h0 h1).2.2.trans (hT q)⟩⟩

/-! ### Theorem `trajsourcev6:theorem` -/

set_option maxHeartbeats 1600000 in
/-- **Theorem `trajsourcev6:theorem`** (prepared and burning inputs with physical envelopes), for the frozen kernels of the
paper: `K_s` is the reduced or the full artificial frozen filtered kernel with any rate `ϖ ≥ 2a_s`, `c₁P_s ≤ ϖ ≤ c₂P_s`, or a
conditional boosted observation of one of them (`OutKernel`); `K_s^W` is its field component (`FieldKernel`).

The path satisfies `(allpairv4:speed)` with `p > 1`, the amplitude `𝒜 > 0` has a bounded logarithmic derivative, the inputs
are jointly measurable, and `N(a) = K₀(1 + a)^{n₀}` in the hypotheses.
* Prepared inputs `(trajsourcev6:preparedinputs)`, source cut `K_in`: `∫|s−t|^q e^{σa_s|s−t|}‖K_s(s−t)G_t‖_𝒴 ≤ N_q𝒜(a_s)/(P_s a_s^q)`,
  `∫|s−t|^q e^{σa_s|s−t|}‖K_s^W(s−t)G_t‖ ≤ N_q𝒜(a_s)/a_s^q`.
* Burning inputs `(trajsourcev6:burninputs)`: `∫|s−t|^q e^{σa_s|s−t|}(‖K_s(s−t)C_{r,t}h_t‖_𝒴 + ‖K_s^W(s−t)C_{r,t}h_t‖) ≤ N_q𝒜(a_s)/a_s^q`.
* The separated part `|a_t − a_s| > 1` of each integral is at most `N_q𝒜(a_s)/(P_s^{J'}a_s^q)` for every fixed `J' > 0`.

All integrals are over an arbitrary measurable subset `E` of the time interval, `N_q(a) = N_q(1 + a)^{D}`, and
`0 ≤ σ ≤ c_*`; the constants do not depend on the path, the amplitude, the inputs or the time interval. -/
theorem trajsourcev6_theorem_final {M H J c₁ c₂ : ℝ} {ω : ℝ → ℝ} (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ →
      ∀ {p k Cv C_A Mexp K₀ Kin K_up m_up : ℝ} {m n₀ : ℕ}, 1 < p → 0 ≤ k → 0 < Cv → 0 ≤ C_A → 0 ≤ Mexp → 0 ≤ K₀ → 0 < Kin →
        0 ≤ K_up →
      ∃ (cs : ℝ) (Nq : ℕ → ℝ) (D : ℕ), 0 < cs ∧ (∀ q, 0 < Nq q) ∧ ∀ J' : ℝ, 0 < J' → ∃ a₁ : ℝ, 100 ≤ a₁ ∧ ∀ a₀ : ℝ, a₁ ≤ a₀ →
        ∀ 𝒜 : ℝ → ℝ, Amplitude C_A a₀ 𝒜 → ∀ (I E : Set ℝ) (a : ℝ → ℝ), SlowPath p k Cv a₀ I a → MeasurableSet E → E ⊆ I →
        ∀ s ∈ I, ∀ ϖ : ℝ, 2 * a s ≤ ϖ → c₁ * Pstar (a s) ≤ ϖ → ϖ ≤ c₂ * Pstar (a s) →
          -- prepared inputs
          (∀ Gu Gv : ℝ → ℝ → ℝ, Measurable (Function.uncurry Gu) → Measurable (Function.uncurry Gv) →
            (∀ t ∈ E, PreparedBound (a t) (Pstar (a t)) innerC0 H J Kin (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t)) (Gu t) (Gv t)) →
            (∀ t ∈ E, ∀ x, 0 ≤ x →
              |Gu t x| + |Gv t x| ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ Mexp * (1 + x) ^ m) →
            (∀ Ks, OutKernel ν (betaOfA canonK canonK' ν (a s)) M ω ϖ K_up m_up Ks →
              FrozenBound Ks (fun t => pairToX2 (refA ν (betaOfA canonK canonK' ν (a s))) (Gu t) (Gv t)) a s E cs
                (fun q => Nq q * (1 + a s) ^ D * 𝒜 (a s) / (Pstar (a s) * a s ^ q))
                (fun q => Nq q * (1 + a s) ^ D * 𝒜 (a s) / (Pstar (a s) ^ J' * a s ^ q))) ∧
            (∀ KsW, FieldKernel ν (betaOfA canonK canonK' ν (a s)) M ω ϖ KsW →
              FrozenBound KsW (fun t => pairToX2 (refA ν (betaOfA canonK canonK' ν (a s))) (Gu t) (Gv t)) a s E cs
                (fun q => Nq q * (1 + a s) ^ D * 𝒜 (a s) / a s ^ q)
                (fun q => Nq q * (1 + a s) ^ D * 𝒜 (a s) / (Pstar (a s) ^ J' * a s ^ q)))) ∧
          -- burning inputs
          (∀ h : ℝ → ℝ → ℝ, Measurable (Function.uncurry h) →
            (∀ t ∈ E, xNorm (a t) (h t) ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t)) →
            (∀ t ∈ E, ∀ x, 0 ≤ x → |h t x| ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ Mexp * (1 + x) ^ m) →
            ∀ Ks KsW, OutKernel ν (betaOfA canonK canonK' ν (a s)) M ω ϖ K_up m_up Ks →
              FieldKernel ν (betaOfA canonK canonK' ν (a s)) M ω ϖ KsW →
              FrozenBoundSum Ks KsW (fun t => burnCol ν (a t) (refA ν (betaOfA canonK canonK' ν (a s))) (h t)) a s E cs
                (fun q => Nq q * (1 + a s) ^ D * 𝒜 (a s) / a s ^ q)
                (fun q => Nq q * (1 + a s) ^ D * 𝒜 (a s) / (Pstar (a s) ^ J' * a s ^ q))) := by
  obtain ⟨ε₀, hε₀, hker⟩ := all_kernels hM0 hH6 hJ0 hc₁ hc₁₂ hω hωs hd₀
  refine ⟨ε₀, hε₀, fun {ν} hL1 hL2 {p k Cv C_A Mexp K₀ Kin K_up m_up m n₀} hp hk hCv hCA hB hK₀ hKin hKup => ?_⟩
  obtain ⟨hν1, hν2, hker1⟩ := hker hL1 hL2
  have hKg : 0 ≤ 8 * (Kin + |innerC0| + 1) := by positivity
  obtain ⟨c, Cq, Dk, a₂, hc, hCq, ha₂, hker2⟩ := hker1 (m_up := m_up) hKg hKup
  have hp0 : 0 < p := by linarith
  obtain ⟨Cp, np, hCp, hprep⟩ := prep_conv (p := p) (k := k) (Cv := Cv) (C_A := C_A) (c := c) (B := Mexp) (K₀ := K₀) (H := H) (J := J)
    (Kin := Kin) (Kout := 8 * (Kin + |innerC0| + 1)) (m := m) (n₀ := n₀) (i := 0) hp0 hk hCv hCA hc hB hK₀ (by linarith) hJ0 hKin
    le_rfl
  obtain ⟨Cb, nb, hCb, hburn⟩ := burn_conv hν1 hν2 (p := p) (k := k) (Cv := Cv) (C_A := C_A) (c := c) (B := Mexp) (K₀ := K₀)
    (m := m) (n₀ := n₀) hp hk hCv hCA hc hB hK₀
  refine ⟨c / 2, fun q => 4 * (Cp + Cb) * Cq q, np + nb + Dk, by linarith, fun q => by have := hCq q; positivity, fun J' hJ' => ?_⟩
  obtain ⟨a₃, ha₃, hprep1⟩ := hprep (J' + 2) (by linarith)
  obtain ⟨a₄, ha₄, hburn1⟩ := hburn (J' + 2) (by linarith)
  refine ⟨max a₂ (max a₃ a₄), ha₂.trans (le_max_left _ _), fun a₀ ha₀ 𝒜 h𝒜 I E a hpath hE hEI s hs ϖ hϖ1 hϖ2 hϖ3 => ?_⟩
  have g2 : a₂ ≤ a₀ := (le_max_left _ _).trans ha₀
  have g3 : a₃ ≤ a₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ha₀
  have g4 : a₄ ≤ a₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ha₀
  have hlow := hpath.low s hs
  have has100 : 100 ≤ a s := (ha₂.trans g2).trans hlow
  obtain ⟨hsA, h2a, hk1⟩ := hker2 (a s) (g2.trans hlow)
  obtain ⟨hY, hX⟩ := hk1 ϖ hϖ1 hϖ2 hϖ3
  have hP1 : 1 ≤ Pstar (a s) := by linarith
  have hAs : 0 ≤ 𝒜 (a s) := (h𝒜.pos _ hlow).le
  have hb0 : ∀ q : ℕ, 0 < a s ^ q := fun q => by positivity
  have hx1 : 1 ≤ 1 + a s := by linarith
  have hXp : (0 : ℝ) ≤ (1 + a s) ^ np := by positivity
  have hXb : (0 : ℝ) ≤ (1 + a s) ^ nb := by positivity
  have hYk : (0 : ℝ) ≤ (1 + a s) ^ Dk := by positivity
  have hpw1 : (1 + a s) ^ np * (1 + a s) ^ Dk ≤ (1 + a s) ^ (np + nb + Dk) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hx1 (by omega)
  have hpw2 : (1 + a s) ^ nb * (1 + a s) ^ Dk ≤ (1 + a s) ^ (np + nb + Dk) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hx1 (by omega)
  have hsA' : Actual.famA canonK canonK' ν (betaOfA canonK canonK' ν (a s)) = a s := hsA
  have hC4 : ∀ q, 0 ≤ 4 * (Cp + Cb) * Cq q := fun q => by have := hCq q; positivity
  have hPJ : ∀ q, 0 ≤ Pstar (a s) ^ J' * a s ^ q := fun q => mul_nonneg (Real.rpow_nonneg (by linarith) _) (hb0 q).le
  have hPq : ∀ q, 0 ≤ Pstar (a s) * a s ^ q := fun q => mul_nonneg (by linarith) (hb0 q).le
  refine ⟨fun Gu Gv hGu hGv hpb henv => ⟨fun Ks hKs => ?_, fun Ks hKs => ?_⟩, fun h hh hhx henv Ks KsW hKs hKsW => ?_⟩
  · have h1 := hprep1 a₀ g3 𝒜 h𝒜 I E a hpath hE hEI s hs (fun _ => 1) Gu Gv aestronglyMeasurable_const (fun t _ _ => by simp)
      (fun t _ => by simp) hGu hGv hpb henv _ hsA Ks _ _ _ _ (hY Ks hKs)
    refine (h1.congr hE fun t ht => by simp).mono le_rfl (fun q => ?_) fun q => ?_
    · dsimp only
      rw [hsA', pow_zero, one_mul, add_zero]
      refine (totY_fin (C' := 4 * (Cp + Cb)) (N' := Cq q) hP1 hJ' (hb0 q) hCp.le hXp hYk hAs (hCq q).le ?_).trans
        (poly_up (hC4 q) hAs (hPq q) hpw1)
      have := hCq q; nlinarith [mul_pos hCb this]
    · dsimp only
      rw [hsA']
      refine (far_fin (C' := 4 * (Cp + Cb)) (N' := Cq q) hP1 (hb0 q) hCp.le hXp hYk hAs (hCq q).le ?_).trans
        (poly_up (hC4 q) hAs (hPJ q) hpw1)
      have := hCq q; nlinarith [mul_pos hCb this, mul_pos hCp this]
  · have h1 := hprep1 a₀ g3 𝒜 h𝒜 I E a hpath hE hEI s hs (fun _ => 1) Gu Gv aestronglyMeasurable_const (fun t _ _ => by simp)
      (fun t _ => by simp) hGu hGv hpb henv _ hsA Ks _ _ _ _ (hX Ks hKs)
    refine (h1.congr hE fun t ht => by simp).mono le_rfl (fun q => ?_) fun q => ?_
    · dsimp only
      rw [hsA', pow_zero, one_mul, add_zero]
      refine (totX_fin (C' := 4 * (Cp + Cb)) (N' := Cq q) hP1 hJ' (hb0 q) hCp.le hXp hYk hAs (hCq q).le ?_).trans
        (poly_up (hC4 q) hAs (hb0 q).le hpw1)
      have := hCq q; nlinarith [mul_pos hCb this]
    · dsimp only
      rw [hsA']
      refine (far_fin (C' := 4 * (Cp + Cb)) (N' := Cq q) hP1 (hb0 q) hCp.le hXp hYk hAs (hCq q).le ?_).trans
        (poly_up (hC4 q) hAs (hPJ q) hpw1)
      have := hCq q; nlinarith [mul_pos hCb this, mul_pos hCp this]
  · have h1 := hburn1 a₀ g4 𝒜 h𝒜 I E a hpath hE hEI s hs h hh hhx henv Ks _ _ _ _ _ _ (hY Ks hKs)
    have h2 := hburn1 a₀ g4 𝒜 h𝒜 I E a hpath hE hEI s hs h hh hhx henv KsW _ _ _ _ _ _ (hX KsW hKsW)
    have hT : ∀ q, Cb * (1 + a s) ^ nb * 𝒜 (a s) * (Cq q * (1 + a s) ^ Dk / a s ^ q +
        Pstar (a s) ^ (-(J' + 2)) * (Cq q * (1 + a s) ^ Dk * Pstar (a s) / a s ^ q)) ≤
        2 * Cb * Cq q * (1 + a s) ^ (np + nb + Dk) * 𝒜 (a s) / a s ^ q := fun q => by
      refine (totX_fin (C' := 2 * Cb) (N' := Cq q) hP1 hJ' (hb0 q) hCb.le hXb hYk hAs (hCq q).le (by linarith)).trans
        (poly_up (by have := hCq q; positivity) hAs (hb0 q).le hpw2)
    have hFr : ∀ q, Cb * (1 + a s) ^ nb * 𝒜 (a s) *
        (Pstar (a s) ^ (-(J' + 2)) * (Cq q * (1 + a s) ^ Dk * Pstar (a s) / a s ^ q)) ≤
        2 * Cb * Cq q * (1 + a s) ^ (np + nb + Dk) * 𝒜 (a s) / (Pstar (a s) ^ J' * a s ^ q) := fun q => by
      refine (far_fin (C' := 2 * Cb) (N' := Cq q) hP1 (hb0 q) hCb.le hXb hYk hAs (hCq q).le ?_).trans
        (poly_up (by have := hCq q; positivity) hAs (hPJ q) hpw2)
      have := hCq q; nlinarith [mul_pos hCb this]
    have hle : ∀ q d, 0 ≤ d → 2 * Cb * Cq q * (1 + a s) ^ (np + nb + Dk) * 𝒜 (a s) / d +
        2 * Cb * Cq q * (1 + a s) ^ (np + nb + Dk) * 𝒜 (a s) / d ≤
        4 * (Cp + Cb) * Cq q * (1 + a s) ^ (np + nb + Dk) * 𝒜 (a s) / d := fun q d hd => by
      have h3 := hCq q
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hd
      have h4 : 0 ≤ Cp * Cq q * (1 + a s) ^ (np + nb + Dk) * 𝒜 (a s) := by positivity
      nlinarith
    refine (h1.sum h2).mono (fun q => ?_) fun q => ?_
    · dsimp only
      rw [hsA']
      exact (add_le_add (hT q) (hT q)).trans (hle q _ (hb0 q).le)
    · dsimp only
      rw [hsA']
      exact (add_le_add (hFr q) (hFr q)).trans (hle q _ (hPJ q))

/-! ### Corollary `reactbridgev5:convolution` -/

/-- The powers of the separated parts: with `v = P^{-(J' + p + 3)}` and `A ≤ P`. -/
lemma rpow_far_two {P A p J' : ℝ} (hP : 1 ≤ P) (hAP : A ≤ P) (hp : 0 ≤ p) (hJ' : 0 ≤ J') :
    P ^ (-(J' + p + 3)) * P * P * A ≤ P ^ (-p) ∧ P ^ (-(J' + p + 3)) * P * P ≤ (P ^ J')⁻¹ := by
  have hP0 : 0 < P := by linarith
  have e1 : P ^ (-(J' + p + 3)) * P * P = P ^ (-(J' + p + 1)) := by
    rw [show -(J' + p + 1) = -(J' + p + 3) + 1 + 1 by ring, Real.rpow_add hP0, Real.rpow_add hP0, Real.rpow_one]
  have e2 : P ^ (-(J' + p + 1)) * P = P ^ (-(J' + p)) := by
    rw [show -(J' + p) = -(J' + p + 1) + 1 by ring, Real.rpow_add hP0, Real.rpow_one]
  rw [e1]
  constructor
  · calc P ^ (-(J' + p + 1)) * A ≤ P ^ (-(J' + p + 1)) * P := mul_le_mul_of_nonneg_left hAP (Real.rpow_nonneg hP0.le _)
      _ = P ^ (-(J' + p)) := e2
      _ ≤ P ^ (-p) := Real.rpow_le_rpow_of_exponent_le hP (by linarith)
  · rw [← Real.rpow_neg hP0.le]
    exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)

/-- The separated part, with the power `r ≤ 2` of `P`. -/
lemma farR_fin {C C' S N N' P p J' b w : ℝ} (hP : 1 ≤ P) (hp : 0 ≤ p) (hJ' : 0 ≤ J') (hb : 0 < b) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hN : 0 ≤ N) (hw0 : 0 ≤ w) (hw : w ≤ P * P) (hCC : C * N ≤ C' * N') :
    C * S * (P ^ (-(J' + p + 3)) * w * (N / b)) ≤ C' * N' * S / (P ^ J' * b) := by
  have hP0 : 0 < P := by linarith
  have h1 := (rpow_far_two (A := 1) hP hP hp hJ').2
  have h2 : 0 < P ^ J' := Real.rpow_pos_of_pos hP0 _
  have h3 : 0 ≤ C' * N' := (mul_nonneg hC hN).trans hCC
  have h4 : 0 ≤ S / b := by positivity
  have h5 : 0 ≤ P ^ (-(J' + p + 3)) := Real.rpow_nonneg hP0.le _
  have h6 : P ^ (-(J' + p + 3)) * w ≤ (P ^ J')⁻¹ :=
    (mul_le_mul_of_nonneg_left hw h5).trans (by rw [← mul_assoc]; exact h1)
  calc C * S * (P ^ (-(J' + p + 3)) * w * (N / b)) = C * N * (S / b) * (P ^ (-(J' + p + 3)) * w) := by ring
    _ ≤ C' * N' * (S / b) * (P ^ J')⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hCC h4) h6 (mul_nonneg h5 hw0) (mul_nonneg h3 h4)
    _ = _ := by field_simp

/-- The contribution of the separated part to the whole integral. -/
lemma farT_fin {S N P A p J' w : ℝ} {q : ℕ} (hP : 1 ≤ P) (hA : 0 < A) (hAP : A ≤ P) (hp : 0 ≤ p) (hJ' : 0 ≤ J') (hS : 0 ≤ S)
    (hN : 0 ≤ N) (hw0 : 0 ≤ w) (hw : w ≤ P * P) :
    S * (P ^ (-(J' + p + 3)) * w * (N / A ^ q)) ≤ N * S / A ^ (q + 1) * P ^ (-p) := by
  have hP0 : 0 < P := by linarith
  have h1 := (rpow_far_two hP hAP hp hJ').1
  have h5 : 0 ≤ P ^ (-(J' + p + 3)) := Real.rpow_nonneg hP0.le _
  have h6 : P ^ (-(J' + p + 3)) * w * A ≤ P ^ (-p) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw h5) hA.le).trans (by rw [← mul_assoc]; exact h1)
  have h7 : 0 < A ^ q := by positivity
  calc S * (P ^ (-(J' + p + 3)) * w * (N / A ^ q)) = N * S / A ^ (q + 1) * (P ^ (-(J' + p + 3)) * w * A) := by
        rw [pow_succ]; field_simp
    _ ≤ N * S / A ^ (q + 1) * P ^ (-p) := mul_le_mul_of_nonneg_left h6 (by positivity)

set_option maxHeartbeats 1600000 in
/-- **Corollary `reactbridgev5:convolution`** (conditional all-pair reaction feedback): for the reduced and the full artificial
frozen filtered kernels with any rate `ϖ ≥ 2a_s`, `c₁P_s ≤ ϖ ≤ c₂P_s`, and for their conditional boosted observations.

Along a path with `(allpairv4:speed)`, `p > 1`, let the jointly measurable field `W = (W_u, W_v)` satisfy, for a fixed strip
width `K ≥ K₁`, `|W_v| ≤ N(a_t)𝒜(a_t)` on `I_{K,t}`, `‖√E_t W_u‖_{X_t} ≤ N(a_t)𝒜(a_t)` and
`|W(t, x)| ≤ N(a_t)𝒜(a_t)P_t^{B₀}(1 + x)^m`. Then the reaction difference column
`𝒟^reac_{t,s}W = (−1, L)[(E_t − E_s)W_u + (E_tf_t − E_sf_s)W_v]` satisfies
`∫|s−t|^q e^{σa_s|s−t|}‖K_s(s−t)𝒟^reac_{t,s}W(t)‖_𝒴 dt ≤ N_q(a_s)𝒜(a_s)/(P_s^p a_s^{q+1})`, and the separated part is at most
`N_q(a_s)𝒜(a_s)/(P_s^{J'}a_s^q)` for every fixed `J' > 0`. The same bounds hold for the field components of the kernels. -/
theorem reactbridgev5_convolution_final {M H J c₁ c₂ : ℝ} {ω : ℝ → ℝ} (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ →
      ∀ {p k Cv C_A B₀ K₀ K_up m_up : ℝ} {m n₀ : ℕ}, 1 < p → 0 ≤ k → 0 < Cv → 0 ≤ C_A → 0 ≤ B₀ → 0 ≤ K₀ → 0 ≤ K_up →
      ∃ (K₁ cs : ℝ) (Nq : ℕ → ℝ) (D : ℕ), 0 < K₁ ∧ 0 < cs ∧ (∀ q, 0 < Nq q) ∧ ∀ J' : ℝ, 0 < J' → ∃ a₁ : ℝ, 100 ≤ a₁ ∧
        ∀ a₀ : ℝ, a₁ ≤ a₀ → ∀ 𝒜 : ℝ → ℝ, Amplitude C_A a₀ 𝒜 → ∀ (I E : Set ℝ) (a : ℝ → ℝ), SlowPath p k Cv a₀ I a →
        MeasurableSet E → E ⊆ I → ∀ s ∈ I, ∀ ϖ : ℝ, 2 * a s ≤ ϖ → c₁ * Pstar (a s) ≤ ϖ → ϖ ≤ c₂ * Pstar (a s) →
        ∀ (K : ℝ) (Wu Wv : ℝ → ℝ → ℝ), K₁ ≤ K → Measurable (Function.uncurry Wu) → Measurable (Function.uncurry Wv) →
          (∀ t ∈ E, ∀ x ∈ stripSet (Pstar (a t)) K, |Wv t x| ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t)) →
          (∀ t ∈ E, xNorm (a t) (fun x => √(profEvalE ν (betaOfA canonK canonK' ν (a t)) x) * Wu t x) ≤
            K₀ * (1 + a t) ^ n₀ * 𝒜 (a t)) →
          (∀ t ∈ E, ∀ x, 0 ≤ x → |Wu t x| + |Wv t x| ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B₀ * (1 + x) ^ m) →
          (∀ Ks, OutKernel ν (betaOfA canonK canonK' ν (a s)) M ω ϖ K_up m_up Ks →
            FrozenBound Ks (fun t => reactCol ν (a s) (a t) (refA ν (betaOfA canonK canonK' ν (a s))) (Wu t) (Wv t)) a s E cs
              (fun q => Nq q * (1 + a s) ^ D * 𝒜 (a s) / (Pstar (a s) ^ p * a s ^ (q + 1)))
              (fun q => Nq q * (1 + a s) ^ D * 𝒜 (a s) / (Pstar (a s) ^ J' * a s ^ q))) ∧
          (∀ KsW, FieldKernel ν (betaOfA canonK canonK' ν (a s)) M ω ϖ KsW →
            FrozenBound KsW (fun t => reactCol ν (a s) (a t) (refA ν (betaOfA canonK canonK' ν (a s))) (Wu t) (Wv t)) a s E cs
              (fun q => Nq q * (1 + a s) ^ D * 𝒜 (a s) / (Pstar (a s) ^ p * a s ^ (q + 1)))
              (fun q => Nq q * (1 + a s) ^ D * 𝒜 (a s) / (Pstar (a s) ^ J' * a s ^ q))) := by
  obtain ⟨ε₀, hε₀, hker⟩ := all_kernels hM0 hH6 hJ0 hc₁ hc₁₂ hω hωs hd₀
  refine ⟨ε₀, hε₀, fun {ν} hL1 hL2 {p k Cv C_A B₀ K₀ K_up m_up m n₀} hp hk hCv hCA hB hK₀ hKup => ?_⟩
  obtain ⟨hν1, hν2, hker1⟩ := hker hL1 hL2
  obtain ⟨c, Cq, Dk, a₂, hc, hCq, ha₂, hker2⟩ := hker1 (m_up := m_up) le_rfl hKup
  have hp0 : 0 < p := by linarith
  obtain ⟨K₁, C, n, hK₁, hC, hreact⟩ := react_conv hν1 hν2 (p := p) (k := k) (Cv := Cv) (C_A := C_A) (c := c) (B := B₀) (K₀ := K₀)
    (m := m) (n₀ := n₀) hp hk hCv hCA hc hB hK₀
  refine ⟨K₁, c / 2, fun q => C * (Cq (q + 1) + Cq q), n + Dk, hK₁, by linarith,
    fun q => by have := hCq q; have := hCq (q + 1); positivity, fun J' hJ' => ?_⟩
  obtain ⟨a₃, ha₃, hreact1⟩ := hreact (J' + p + 3) (by linarith)
  refine ⟨max a₂ a₃, ha₂.trans (le_max_left _ _), fun a₀ ha₀ 𝒜 h𝒜 I E a hpath hE hEI s hs ϖ hϖ1 hϖ2 hϖ3 K Wu Wv hK hWu hWv
    h1 h2 h3 => ?_⟩
  have g2 : a₂ ≤ a₀ := (le_max_left _ _).trans ha₀
  have g3 : a₃ ≤ a₀ := (le_max_right _ _).trans ha₀
  have hlow := hpath.low s hs
  have has100 : 100 ≤ a s := (ha₂.trans g2).trans hlow
  obtain ⟨hsA, h2a, hk1⟩ := hker2 (a s) (g2.trans hlow)
  have hsA' : Actual.famA canonK canonK' ν (betaOfA canonK canonK' ν (a s)) = a s := hsA
  obtain ⟨hY, hX⟩ := hk1 ϖ hϖ1 hϖ2 hϖ3
  have hP1 : 1 ≤ Pstar (a s) := by linarith
  have hP0 : 0 < Pstar (a s) := by linarith
  have hAP : a s ≤ Pstar (a s) := by linarith
  have ha0 : 0 < a s := by linarith
  have hAs : 0 ≤ 𝒜 (a s) := (h𝒜.pos _ hlow).le
  have hS : 0 ≤ (1 + a s) ^ (n + Dk) * 𝒜 (a s) := by positivity
  have hPp : Pstar (a s) ^ (-p) = (Pstar (a s) ^ p)⁻¹ := Real.rpow_neg hP0.le _
  have hPpp : 0 < Pstar (a s) ^ p := Real.rpow_pos_of_pos hP0 _
  have hPw : Pstar (a s) ≤ Pstar (a s) * Pstar (a s) := le_mul_of_one_le_left hP0.le hP1
  have hT : ∀ q, C * (1 + a s) ^ n * 𝒜 (a s) * (Pstar (a s) ^ (-p) * (Cq (q + 1) * (1 + a s) ^ Dk / a s ^ (q + 1)) +
      Pstar (a s) ^ (-(J' + p + 3)) * (Cq q * (1 + a s) ^ Dk * Pstar (a s) / a s ^ q)) ≤
      C * (Cq (q + 1) + Cq q) * (1 + a s) ^ (n + Dk) * 𝒜 (a s) / (Pstar (a s) ^ p * a s ^ (q + 1)) := fun q => by
    have e1 := farT_fin (q := q) (p := p) (J' := J') hP1 ha0 hAP hp0.le hJ'.le hS (hCq q).le hP0.le hPw
    have e2 := mul_le_mul_of_nonneg_left e1 hC.le
    calc C * (1 + a s) ^ n * 𝒜 (a s) * (Pstar (a s) ^ (-p) * (Cq (q + 1) * (1 + a s) ^ Dk / a s ^ (q + 1)) +
          Pstar (a s) ^ (-(J' + p + 3)) * (Cq q * (1 + a s) ^ Dk * Pstar (a s) / a s ^ q))
        = C * Cq (q + 1) * ((1 + a s) ^ (n + Dk) * 𝒜 (a s)) / a s ^ (q + 1) * Pstar (a s) ^ (-p) +
          C * ((1 + a s) ^ (n + Dk) * 𝒜 (a s) * (Pstar (a s) ^ (-(J' + p + 3)) * Pstar (a s) * (Cq q / a s ^ q))) := by
          rw [pow_add]; ring
      _ ≤ C * Cq (q + 1) * ((1 + a s) ^ (n + Dk) * 𝒜 (a s)) / a s ^ (q + 1) * Pstar (a s) ^ (-p) +
          C * (Cq q * ((1 + a s) ^ (n + Dk) * 𝒜 (a s)) / a s ^ (q + 1) * Pstar (a s) ^ (-p)) := add_le_add le_rfl e2
      _ = _ := by rw [hPp]; field_simp
  have hF : ∀ q, C * (1 + a s) ^ n * 𝒜 (a s) *
      (Pstar (a s) ^ (-(J' + p + 3)) * (Cq q * (1 + a s) ^ Dk * Pstar (a s) / a s ^ q)) ≤
      C * (Cq (q + 1) + Cq q) * (1 + a s) ^ (n + Dk) * 𝒜 (a s) / (Pstar (a s) ^ J' * a s ^ q) := fun q => by
    have e1 := farR_fin (C := C) (C' := C) (N' := Cq (q + 1) + Cq q) (b := a s ^ q) hP1 hp0.le hJ'.le (by positivity) hC.le hS (hCq q).le hP0.le hPw
      (mul_le_mul_of_nonneg_left (by linarith [hCq (q + 1)]) hC.le)
    calc C * (1 + a s) ^ n * 𝒜 (a s) *
          (Pstar (a s) ^ (-(J' + p + 3)) * (Cq q * (1 + a s) ^ Dk * Pstar (a s) / a s ^ q))
        = C * ((1 + a s) ^ (n + Dk) * 𝒜 (a s)) * (Pstar (a s) ^ (-(J' + p + 3)) * Pstar (a s) * (Cq q / a s ^ q)) := by
          rw [pow_add]; ring
      _ ≤ _ := e1
      _ = _ := by ring
  refine ⟨fun Ks hKs => ?_, fun Ks hKs => ?_⟩
  · refine (hreact1 a₀ g3 𝒜 h𝒜 I E a hpath hE hEI s hs K Wu Wv hK hWu hWv h1 h2 h3 Ks _ _ _ _ _ _ (hY Ks hKs)).mono le_rfl
      (fun q => ?_) fun q => ?_
    · dsimp only; rw [hsA']; exact hT q
    · dsimp only; rw [hsA']; exact hF q
  · refine (hreact1 a₀ g3 𝒜 h𝒜 I E a hpath hE hEI s hs K Wu Wv hK hWu hWv h1 h2 h3 Ks _ _ _ _ _ _ (hX Ks hKs)).mono le_rfl
      (fun q => ?_) fun q => ?_
    · dsimp only; rw [hsA']; exact hT q
    · dsimp only; rw [hsA']; exact hF q

/-! ### Corollary `trajsourcev6:difference` -/

/-- **The principal physical operator difference** `(𝓛_t − 𝓛_s)W` for the parameters `b = a_t`, `b' = a_s`, as a vector of the
space of the parameter `A`; `linOpPtU`, `linOpPtV` are the components of `𝓛_β W`. -/
noncomputable def opDiffCol (ν b' b A : ℝ) (Wu Wv : ℝ → ℝ) : X2Space A :=
  pairToX2 A
    (fun x => linOpPtU ν (betaOfA canonK canonK' ν b) Wu Wv x - linOpPtU ν (betaOfA canonK canonK' ν b') Wu Wv x)
    (fun x => linOpPtV ν (betaOfA canonK canonK' ν b) Wu Wv x - linOpPtV ν (betaOfA canonK canonK' ν b') Wu Wv x)

/-- **The exact splitting of the operator difference**: `(a_t − a_s)DW + (μ_t − μ_s)E₁₁W + 𝒟^reac_{t,s}W`, `D = −x∂_x`. -/
lemma linOp_diff (ν βs βt : ℝ) (Wu Wv : ℝ → ℝ) (x : ℝ) :
    linOpPtU ν βt Wu Wv x - linOpPtU ν βs Wu Wv x = (refA ν βt - refA ν βs) * Dyn.dilOp Wu x +
        (refMu ν βt - refMu ν βs) * Wu x + -(reactDiff ν βs βt Wu Wv x) ∧
      linOpPtV ν βt Wu Wv x - linOpPtV ν βs Wu Wv x = (refA ν βt - refA ν βs) * Dyn.dilOp Wv x +
        ν⁻¹ * reactDiff ν βs βt Wu Wv x := by
  unfold linOpPtU linOpPtV Dyn.dilOp reactDiff
  constructor <;> ring

/-- The class of a sum. -/
lemma pairToX2_add {A : ℝ} {gu gv hu hv : ℝ → ℝ} (h1 : MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure A))
    (h2 : MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure A)) (h3 : MemLp (fun x => (hu x : ℂ)) 2 (ouMeasure A))
    (h4 : MemLp (fun x => (hv x : ℂ)) 2 (ouMeasure A)) :
    pairToX2 A (fun x => gu x + hu x) (fun x => gv x + hv x) = pairToX2 A gu gv + pairToX2 A hu hv := by
  have key : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure A) → MemLp (fun x => (g x : ℂ)) 2 (ouMeasure A) →
      R10.toLpOU A (fun x => ((f x + g x : ℝ) : ℂ)) = R10.toLpOU A (fun x => (f x : ℂ)) + R10.toLpOU A (fun x => (g x : ℂ)) :=
    fun {f g} hf hg => by
      have e1 : (fun x => ((f x + g x : ℝ) : ℂ)) = (fun x => (f x : ℂ)) + (fun x => (g x : ℂ)) := by funext x; simp
      have hfg : MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure A) := by rw [e1]; exact hf.add hg
      rw [R10.toLpOU_eq_of_memLp hf, R10.toLpOU_eq_of_memLp hg, R10.toLpOU_eq_of_memLp hfg]
      refine Lp.ext ?_
      filter_upwards [MeasureTheory.MemLp.coeFn_toLp hfg, Lp.coeFn_add (hf.toLp _) (hg.toLp _),
        MeasureTheory.MemLp.coeFn_toLp hf, MeasureTheory.MemLp.coeFn_toLp hg] with x k1 k2 k3 k4
      rw [k1, k2, Pi.add_apply, k3, k4, Complex.ofReal_add]
  exact Prod.ext (key h1 h3) (key h2 h4)

/-- The mass coefficient along the parameter: continuity, the nearby bound, and `0 < μ ≤ 1`. -/
lemma mu_props {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    ∃ A₁ : ℝ, 100 ≤ A₁ ∧ ContinuousOn (fun x => refMu ν (betaOfA canonK canonK' ν x)) (Ici A₁) ∧
      (∀ x y, A₁ ≤ x → A₁ ≤ y → |y - x| ≤ 1 →
        |refMu ν (betaOfA canonK canonK' ν y) - refMu ν (betaOfA canonK canonK' ν x)| ≤
          25 / 9 * Real.exp (25 / 9) * refMu ν (betaOfA canonK canonK' ν x) * |y - x|) ∧
      ∀ x, A₁ ≤ x → 0 < refMu ν (betaOfA canonK canonK' ν x) ∧ refMu ν (betaOfA canonK canonK' ν x) ≤ 1 := by
  obtain ⟨βi, -, -, -, -, -, -, -, -, hnear, hpos⟩ := betaOfA_family_props canonColdFamily hν1 hν2
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = max 100 (Actual.famA canonK canonK' ν βi) := ⟨_, rfl⟩
  have h1 : ∀ x, A₁ ≤ x → Actual.famA canonK canonK' ν βi ≤ x := fun x hx =>
    (le_max_right _ _).trans (hA₁.symm.le.trans hx)
  have hn : ∀ x y, A₁ ≤ x → A₁ ≤ y → |y - x| ≤ 1 →
      |refMu ν (betaOfA canonK canonK' ν y) - refMu ν (betaOfA canonK canonK' ν x)| ≤
        25 / 9 * Real.exp (25 / 9) * refMu ν (betaOfA canonK canonK' ν x) * |y - x| := fun x y hx hy hd =>
    hnear x y (h1 x hx) (h1 y hy) hd
  refine ⟨A₁, by rw [hA₁]; exact le_max_left _ _, fun x hx => ?_, hn, fun x hx => hpos x (h1 x hx)⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 25 / 9 * Real.exp (25 / 9) * refMu ν (betaOfA canonK canonK' ν x) := ⟨_, rfl⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hL0 : 0 < L := by rw [hL]; have := (hpos x (h1 x hx)).1; exact mul_pos (by positivity) this
  refine ⟨min 1 (ε / (2 * L)), by positivity, fun {y} hy hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have h2 := hn x y hx hy (hd.le.trans (min_le_left _ _))
  rw [← hL] at h2
  refine h2.trans_lt ?_
  calc L * |y - x| ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_left (hd.le.trans (min_le_right _ _)) hL0.le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- The scale `P_*` as a factor of an amplitude. -/
lemma Amplitude.mul_Pstar {C_A a₀ : ℝ} {𝒜 : ℝ → ℝ} (h : Amplitude C_A a₀ 𝒜) (ha₀ : 100 ≤ a₀) :
    Amplitude (C_A + 1) a₀ (fun x => Pstar x * 𝒜 x) := by
  refine ⟨fun x hx => mul_pos (Pstar_pos (by linarith)) (h.pos x hx), fun x hx => ?_⟩
  obtain ⟨d, hd1, hd2⟩ := h.logDeriv x hx
  have hx0 : 0 < x := by linarith
  have hP := Pstar_pos hx0
  have hA := h.pos x hx
  refine ⟨_, ((hasDerivAt_Pstar hx0).hasDerivWithinAt).mul hd1, ?_⟩
  have hP2 : 2 ≤ Pstar x / 2 := by
    have h1 := (Pstar_scale (a := x) (by linarith)).1
    have h2 := Real.add_one_le_exp (x / 2)
    linarith
  have e : ((Pstar x * (1 / 2 + 1 / (2 * x)) + 1) * 𝒜 x + Pstar x * d) / (Pstar x * 𝒜 x) =
      (1 / 2 + 1 / (2 * x) + (Pstar x)⁻¹) + d / 𝒜 x := by field_simp
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h3 : |1 / 2 + 1 / (2 * x) + (Pstar x)⁻¹| ≤ 1 := by
    have h4 : 1 / (2 * x) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h5 : (Pstar x)⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ hP (by norm_num)]; norm_num; linarith
    have h6 : 0 ≤ 1 / (2 * x) := by positivity
    have h7 : 0 ≤ (Pstar x)⁻¹ := by positivity
    rw [abs_of_nonneg (by linarith)]; linarith
  linarith

/-- **The factors in braces tend to zero** when `p > 1` and `L = ν⁻¹ > 1`, also with a polynomial factor `(1 + a)^n`. -/
lemma braces_tendsto {ν p : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hp : 1 < p) (n : ℕ) :
    Tendsto (fun x => (1 + x) ^ n * (Pstar x ^ (1 - p) + refMu ν (betaOfA canonK canonK' ν x) * Pstar x ^ (2 - p)))
        atTop (𝓝 0) ∧
      Tendsto (fun x => (1 + x) ^ n * (Pstar x ^ (-p) + refMu ν (betaOfA canonK canonK' ν x) * Pstar x ^ (2 - p)))
        atTop (𝓝 0) := by
  have hν0 : 0 < ν := by linarith
  have hL : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact hν2
  obtain ⟨N, β₁, hH1⟩ := PF.canon_profile_H1 PF.canonCutsData
  obtain ⟨CN, hCN, hNle⟩ := posPoly_le_const_oneAddPow N
  obtain ⟨A₁, hA₁, -, hbl⟩ := beta_large hν1 hν2.le β₁
  obtain ⟨A₂, hA₂, -, -, hμ⟩ := mu_props hν1 hν2.le
  -- the small function
  have h0 : ∀ r : ℝ, 0 < r → ∀ (C : ℝ) (j : ℕ), 0 ≤ C → Tendsto (fun x => C * (1 + x) ^ j * Pstar x ^ (-r)) atTop (𝓝 0) :=
    fun r hr C j hC => by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨a₁, ha₁, h⟩ := poly_Pstar_small j hC hr (half_pos hε)
      refine ⟨a₁, fun x hx => ?_⟩
      have hx100 : 100 ≤ x := ha₁.trans hx
      have h1 : 0 ≤ C * (1 + x) ^ j * Pstar x ^ (-r) :=
        mul_nonneg (mul_nonneg hC (pow_nonneg (by linarith) _)) (Real.rpow_nonneg (Pstar_pos (by linarith)).le _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]
      linarith [h x hx]
  have hb : ∀ x, max A₁ A₂ ≤ x → refMu ν (betaOfA canonK canonK' ν x) * Pstar x ^ (2 - p) ≤
      CN * (1 + x) ^ N.deg * Pstar x ^ (-(ν⁻¹ - 1)) := fun x hx => by
    obtain ⟨g1, g2⟩ := hbl x ((le_max_left _ _).trans hx)
    have hx100 : 100 ≤ x := hA₁.trans ((le_max_left _ _).trans hx)
    obtain ⟨-, -, -, h1, -⟩ := hH1 _ g1 ν ⟨hν1, hν2.le⟩
    have eP : Dyn.refP ν (betaOfA canonK canonK' ν x) = Pstar x := by unfold Dyn.refP; rw [g2]
    rw [eP, g2] at h1
    have hP0 : 0 < Pstar x := Pstar_pos (by linarith)
    have hP1 : 1 ≤ Pstar x := by
      have h7 := (Pstar_scale (a := x) (by linarith)).1
      rw [one_mul] at h7
      exact (Real.one_le_exp (by linarith)).trans h7
    calc refMu ν (betaOfA canonK canonK' ν x) * Pstar x ^ (2 - p)
        ≤ (CN * (1 + x) ^ N.deg * Pstar x ^ (-ν⁻¹)) * Pstar x ^ (2 - p) := by
          refine mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right (hNle x (by linarith)) ?_)) ?_ <;>
            exact Real.rpow_nonneg hP0.le _
      _ = CN * (1 + x) ^ N.deg * Pstar x ^ (-ν⁻¹ + (2 - p)) := by rw [mul_assoc, ← Real.rpow_add hP0]
      _ ≤ CN * (1 + x) ^ N.deg * Pstar x ^ (-(ν⁻¹ - 1)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)) ?_
          exact mul_nonneg hCN.le (pow_nonneg (by linarith) _)
  have hsum : Tendsto (fun x => 1 * (1 + x) ^ n * Pstar x ^ (-(p - 1)) + CN * (1 + x) ^ (n + N.deg) * Pstar x ^ (-(ν⁻¹ - 1)))
      atTop (𝓝 0) := by
    have := (h0 (p - 1) (by linarith) 1 n zero_le_one).add (h0 (ν⁻¹ - 1) (by linarith) CN (n + N.deg) hCN.le)
    rwa [add_zero] at this
  have hdom : ∀ e : ℝ, e ≤ 1 - p → Tendsto (fun x => (1 + x) ^ n * (Pstar x ^ e +
      refMu ν (betaOfA canonK canonK' ν x) * Pstar x ^ (2 - p))) atTop (𝓝 0) := fun e he => by
    refine squeeze_zero' ?_ ?_ hsum
    · filter_upwards [eventually_ge_atTop (max A₁ A₂)] with x hx
      have hx100 : 100 ≤ x := hA₁.trans ((le_max_left _ _).trans hx)
      have hP0 : 0 < Pstar x := Pstar_pos (by linarith)
      have h1 := (hμ x ((le_max_right _ _).trans hx)).1
      have h2 : 0 ≤ (1 + x) ^ n := pow_nonneg (by linarith) _
      have h3 : 0 ≤ Pstar x ^ e := Real.rpow_nonneg hP0.le _
      have h4 : 0 ≤ Pstar x ^ (2 - p) := Real.rpow_nonneg hP0.le _
      positivity
    · filter_upwards [eventually_ge_atTop (max A₁ A₂)] with x hx
      have hx100 : 100 ≤ x := hA₁.trans ((le_max_left _ _).trans hx)
      have hP1 : 1 ≤ Pstar x := by
        have h7 := (Pstar_scale (a := x) (by linarith)).1
        rw [one_mul] at h7
        exact (Real.one_le_exp (by linarith)).trans h7
      have h2 : 0 ≤ (1 + x) ^ n := pow_nonneg (by linarith) _
      have h3 : Pstar x ^ e ≤ Pstar x ^ (-(p - 1)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      calc (1 + x) ^ n * (Pstar x ^ e + refMu ν (betaOfA canonK canonK' ν x) * Pstar x ^ (2 - p))
          ≤ (1 + x) ^ n * (Pstar x ^ (-(p - 1)) + CN * (1 + x) ^ N.deg * Pstar x ^ (-(ν⁻¹ - 1))) :=
            mul_le_mul_of_nonneg_left (add_le_add h3 (hb x hx)) h2
        _ = _ := by rw [pow_add]; ring
  exact ⟨hdom _ le_rfl, hdom _ (by linarith)⟩

/-- The three contributions to the whole integral. -/
lemma diff_tot {C₁ C₂ C₃ Cμ X₁ X₂ X₃ X Y Δ N₁ N₀ P A p J' μ G B : ℝ} {q : ℕ} (hP : 1 ≤ P) (hA : 0 < A) (hAP : A ≤ P)
    (hp : 0 ≤ p) (hJ' : 0 ≤ J') (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCμ : 0 ≤ Cμ) (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂)
    (hX₃ : 0 ≤ X₃) (h1 : X₁ * Y ≤ X) (h2 : X₂ * Y ≤ X) (h3 : X₃ * Y ≤ X) (hY : 0 ≤ Y) (hΔ : 0 ≤ Δ) (hN₁ : 0 ≤ N₁) (hN₀ : 0 ≤ N₀)
    (hμ : 0 ≤ μ) (hG : P * G ≤ B) (hB1 : P ^ (-p) ≤ B) (hB2 : μ * P ^ (2 - p) ≤ B) (hG0 : 0 ≤ G) :
    C₁ * X₁ * (P * Δ) * (G * (N₁ * Y / A ^ (q + 1)) + P ^ (-(J' + p + 3)) * (N₀ * Y * P / A ^ q)) +
      C₂ * X₂ * Δ * (Cμ * μ * (P ^ (-p)) ^ 1 * P ^ (1 : ℝ) * (N₁ * Y * P / A ^ (q + 1)) +
        P ^ (-(J' + p + 3)) * (N₀ * Y * P / A ^ q)) +
      C₃ * X₃ * Δ * (P ^ (-p) * (N₁ * Y / A ^ (q + 1)) + P ^ (-(J' + p + 3)) * (N₀ * Y * P / A ^ q)) ≤
    (C₁ + C₂ + C₃) * (1 + Cμ) * (N₁ + N₀) * X * Δ / A ^ (q + 1) * B := by
  have hP0 : 0 < P := by linarith
  have hPw : P ≤ P * P := le_mul_of_one_le_left hP0.le hP
  have hB : 0 ≤ B := (Real.rpow_nonneg hP0.le _).trans hB1
  have hAq : 0 < A ^ (q + 1) := by positivity
  have e2 : P ^ (-p) * P * P = P ^ (2 - p) := by
    rw [show 2 - p = -p + 1 + 1 by ring, Real.rpow_add hP0, Real.rpow_add hP0, Real.rpow_one]
  -- the separated contribution
  have hf : ∀ {X' w : ℝ}, 0 ≤ X' → X' * Y ≤ X → 0 ≤ w → w ≤ P * P →
      X' * Y * Δ * (P ^ (-(J' + p + 3)) * w * (N₀ / A ^ q)) ≤ N₀ * (X * Δ) / A ^ (q + 1) * B := fun {X' w} h4 h5 h6 h7 => by
    have h8 : 0 ≤ X' * Y * Δ := by positivity
    refine (farT_fin (q := q) hP hA hAP hp hJ' h8 hN₀ h6 h7).trans ?_
    have h9 : N₀ * (X' * Y * Δ) / A ^ (q + 1) ≤ N₀ * (X * Δ) / A ^ (q + 1) := by gcongr
    exact mul_le_mul h9 hB1 (Real.rpow_nonneg hP0.le _) ((div_nonneg (by positivity) hAq.le).trans h9)
  -- the nearby contribution
  have hn : ∀ {X' r : ℝ}, 0 ≤ X' → X' * Y ≤ X → 0 ≤ r → r ≤ B → X' * Y * Δ * (r * (N₁ / A ^ (q + 1))) ≤
      N₁ * (X * Δ) / A ^ (q + 1) * B := fun {X' r} h4 h5 h6 h7 => by
    have h9 : N₁ * (X' * Y * Δ) / A ^ (q + 1) ≤ N₁ * (X * Δ) / A ^ (q + 1) := by gcongr
    calc X' * Y * Δ * (r * (N₁ / A ^ (q + 1))) = N₁ * (X' * Y * Δ) / A ^ (q + 1) * r := by ring
      _ ≤ _ := mul_le_mul h9 h7 h6 ((div_nonneg (by positivity) hAq.le).trans h9)
  have a1 := hn hX₁ h1 (mul_nonneg hP0.le hG0) hG
  have a2 := hf hX₁ h1 (mul_nonneg hP0.le hP0.le) le_rfl
  have b1 := hn hX₂ h2 (mul_nonneg hμ (Real.rpow_nonneg hP0.le (2 - p))) hB2
  have b2 := hf hX₂ h2 hP0.le hPw
  have d1 := hn hX₃ h3 (Real.rpow_nonneg hP0.le (-p)) hB1
  have d2 := hf hX₃ h3 hP0.le hPw
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁, Z₁ = N₁ * (X * Δ) / A ^ (q + 1) * B := ⟨_, rfl⟩
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀, Z₀ = N₀ * (X * Δ) / A ^ (q + 1) * B := ⟨_, rfl⟩
  rw [← hZ₁] at a1 b1 d1
  rw [← hZ₀] at a2 b2 d2
  have hX0 : 0 ≤ X := (mul_nonneg hX₁ hY).trans h1
  have hZ₁0 : 0 ≤ Z₁ := by rw [hZ₁]; positivity
  have hZ₀0 : 0 ≤ Z₀ := by rw [hZ₀]; positivity
  calc _ = C₁ * (X₁ * Y * Δ * (P * G * (N₁ / A ^ (q + 1))) + X₁ * Y * Δ * (P ^ (-(J' + p + 3)) * (P * P) * (N₀ / A ^ q))) +
        C₂ * (Cμ * (X₂ * Y * Δ * (μ * P ^ (2 - p) * (N₁ / A ^ (q + 1)))) +
          X₂ * Y * Δ * (P ^ (-(J' + p + 3)) * P * (N₀ / A ^ q))) +
        C₃ * (X₃ * Y * Δ * (P ^ (-p) * (N₁ / A ^ (q + 1))) + X₃ * Y * Δ * (P ^ (-(J' + p + 3)) * P * (N₀ / A ^ q))) := by
        rw [← e2, Real.rpow_one, pow_one]; ring
    _ ≤ C₁ * (Z₁ + Z₀) + C₂ * (Cμ * Z₁ + Z₀) + C₃ * (Z₁ + Z₀) := by gcongr
    _ ≤ (C₁ + C₂ + C₃) * (1 + Cμ) * (Z₁ + Z₀) := by
        nlinarith [mul_nonneg hC₁ hCμ, mul_nonneg hC₃ hCμ, mul_nonneg (mul_nonneg hC₁ hCμ) hZ₁0, mul_nonneg (mul_nonneg hC₁ hCμ) hZ₀0,
          mul_nonneg (mul_nonneg hC₃ hCμ) hZ₁0, mul_nonneg (mul_nonneg hC₃ hCμ) hZ₀0, mul_nonneg hC₂ hZ₁0,
          mul_nonneg (mul_nonneg hC₂ hCμ) hZ₀0]
    _ = _ := by rw [hZ₁, hZ₀]; ring

/-- The three separated contributions. -/
lemma diff_far {C₁ C₂ C₃ Cμ X₁ X₂ X₃ X Y Δ N₁ N₀ P p J' b : ℝ} (hP : 1 ≤ P) (hb : 0 < b)
    (hp : 0 ≤ p) (hJ' : 0 ≤ J') (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCμ : 0 ≤ Cμ) (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂)
    (hX₃ : 0 ≤ X₃) (h1 : X₁ * Y ≤ X) (h2 : X₂ * Y ≤ X) (h3 : X₃ * Y ≤ X) (hY : 0 ≤ Y) (hΔ : 0 ≤ Δ) (hN₁ : 0 ≤ N₁) (hN₀ : 0 ≤ N₀) :
    C₁ * X₁ * (P * Δ) * (P ^ (-(J' + p + 3)) * (N₀ * Y * P / b)) + C₂ * X₂ * Δ * (P ^ (-(J' + p + 3)) * (N₀ * Y * P / b)) +
      C₃ * X₃ * Δ * (P ^ (-(J' + p + 3)) * (N₀ * Y * P / b)) ≤
    (C₁ + C₂ + C₃) * (1 + Cμ) * (N₁ + N₀) * X * Δ / (P ^ J' * b) := by
  have hP0 : 0 < P := by linarith
  have hPw : P ≤ P * P := le_mul_of_one_le_left hP0.le hP
  have hPJ : 0 < P ^ J' * b := mul_pos (Real.rpow_pos_of_pos hP0 _) hb
  have hf : ∀ {C X' w : ℝ}, 0 ≤ C → 0 ≤ X' → X' * Y ≤ X → 0 ≤ w → w ≤ P * P →
      C * (X' * Y * Δ) * (P ^ (-(J' + p + 3)) * w * (N₀ / b)) ≤ C * (N₀ * (X * Δ) / (P ^ J' * b)) := fun {C X' w} h0 h4 h5 h6 h7 => by
    have h8 : 0 ≤ X' * Y * Δ := by positivity
    refine (farR_fin (C' := C) (N' := N₀) hP hp hJ' hb h0 h8 hN₀ h6 h7 le_rfl).trans ?_
    rw [mul_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h0
    gcongr
  have a1 := hf hC₁ hX₁ h1 (mul_nonneg hP0.le hP0.le) le_rfl
  have a2 := hf hC₂ hX₂ h2 hP0.le hPw
  have a3 := hf hC₃ hX₃ h3 hP0.le hPw
  have hX0 : 0 ≤ X := (mul_nonneg hX₁ hY).trans h1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X * Δ / (P ^ J' * b) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have e : N₀ * (X * Δ) / (P ^ J' * b) = N₀ * Z := by rw [hZ]; ring
  rw [e] at a1 a2 a3
  calc _ = C₁ * (X₁ * Y * Δ) * (P ^ (-(J' + p + 3)) * (P * P) * (N₀ / b)) + C₂ * (X₂ * Y * Δ) * (P ^ (-(J' + p + 3)) * P * (N₀ / b)) +
        C₃ * (X₃ * Y * Δ) * (P ^ (-(J' + p + 3)) * P * (N₀ / b)) := by ring
    _ ≤ C₁ * (N₀ * Z) + C₂ * (N₀ * Z) + C₃ * (N₀ * Z) := add_le_add (add_le_add a1 a2) a3
    _ = (C₁ + C₂ + C₃) * 1 * N₀ * Z := by ring
    _ ≤ (C₁ + C₂ + C₃) * (1 + Cμ) * (N₁ + N₀) * Z := by
        gcongr <;> linarith
    _ = _ := by rw [hZ]; ring

lemma memLp_rmul {A r : ℝ} {f : ℝ → ℝ} (h : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure A)) :
    MemLp (fun x => ((r * f x : ℝ) : ℂ)) 2 (ouMeasure A) := by
  have e : (fun x => ((r * f x : ℝ) : ℂ)) = (r : ℂ) • (fun x => (f x : ℂ)) := by funext x; simp
  rw [e]; exact h.const_smul _

lemma memLp_radd {A : ℝ} {f g : ℝ → ℝ} (h : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure A))
    (h' : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure A)) : MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure A) := by
  have e : (fun x => ((f x + g x : ℝ) : ℂ)) = (fun x => (f x : ℂ)) + (fun x => (g x : ℂ)) := by funext x; simp
  rw [e]; exact h.add h'

/-- The reaction difference of a field with a polynomial envelope is square integrable. -/
lemma react_memLp {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (m : ℕ) : ∃ β₁ : ℝ, ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt → ∀ {A L : ℝ},
    1 ≤ A → 0 ≤ L → ∀ {Wu Wv : ℝ → ℝ}, Measurable Wu → Measurable Wv →
      (∀ x, 0 ≤ x → |Wu x| + |Wv x| ≤ L * (1 + x) ^ m) →
      MemLp (fun x => (reactDiff ν βs βt Wu Wv x : ℂ)) 2 (ouMeasure A) := by
  obtain ⟨β₁, h1⟩ := react_far hν
  obtain ⟨β₂, -, h2⟩ := measurable_reactDiff
  obtain ⟨Cm, hCm, hEnv⟩ := ord_env (m + 1)
  refine ⟨max β₁ β₂, fun βs βt hs ht A L hA hL Wu Wv hu hv henv => ?_⟩
  have hm := h2 ν hν βs βt ((le_max_right _ _).trans hs) ((le_max_right _ _).trans ht) Wu Wv hu hv
  obtain ⟨M, hM⟩ : ∃ M, M = max (refA ν βs) (refA ν βt) := ⟨_, rfl⟩
  refine memLp_of_sq hm (hEnv (gv := fun _ => 0) hA (by positivity : 0 ≤ 2 * Real.exp (4 * M) * L) hm measurable_const
    fun x hx => ?_).1
  rw [abs_zero, add_zero]
  have h3 := h1 βs βt ((le_max_left _ _).trans hs) ((le_max_left _ _).trans ht) M (by rw [hM]; exact le_max_left _ _)
    (by rw [hM]; exact le_max_right _ _) Wu Wv x hx
  refine h3.trans ((mul_le_mul_of_nonneg_left (henv x hx) (by positivity)).trans (le_of_eq ?_))
  rw [pow_succ]; ring

set_option maxHeartbeats 4000000 in
/-- **Corollary `trajsourcev6:difference`** (the principal operator difference on a controlled field), for the reduced and the
full artificial frozen filtered kernels `K_s` with any rate `ϖ ≥ 2a_s`, `c₁P_s ≤ ϖ ≤ c₂P_s`, their conditional boosted
observations, and their field components `K_s^W`.

Along a path with `(allpairv4:speed)`, `p > 1`, and for a positive amplitude `Δ` with bounded logarithmic derivative, let `W_t`
be a jointly measurable field with jointly measurable `DW_t`, `D = −x∂_x`, such that for a fixed strip width `K ≥ K₁` and a
fixed source cut `K_in`
* `(trajsourcev6:Wobservation)`: `|(W_t)_v| ≤ N(a_t)Δ_t` on `I_{K,t}`, `‖√E_t(W_t)_u‖_{X_t} ≤ N(a_t)Δ_t`;
* `(trajsourcev6:Wenvelope)`: `|W_t(x)| ≤ N(a_t)P_tΔ_t(1 + x)²`;
* `(trajsourcev6:Wderivative)`: `‖DW_t/(P_tΔ_t)‖_{𝒢_t} ≤ N(a_t)`, `|DW_t(x)| ≤ N(a_t)P_tΔ_t(1 + x)⁴`.

Then `∫|s−t|^q e^{σa_s|s−t|}‖K_s(s−t)(𝓛_t − 𝓛_s)W_t‖_𝒴 dt ≤ (N_q(a_s)Δ_s/a_s^{q+1}){P_s^{-p} + μ_sP_s^{2−p}}` and
`∫|s−t|^q e^{σa_s|s−t|}‖K_s^W(s−t)(𝓛_t − 𝓛_s)W_t‖ dt ≤ (N_q(a_s)Δ_s/a_s^{q+1}){P_s^{1−p} + μ_sP_s^{2−p}}`; the separated parts
are at most `N_q(a_s)Δ_s/(P_s^{J'}a_s^q)`. The factors in braces tend to zero, also with a polynomial factor. -/
theorem trajsourcev6_difference_final {M H J c₁ c₂ : ℝ} {ω : ℝ → ℝ} (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ →
      ∀ {p k Cv C_A K₀ Kin K_up m_up : ℝ} {n₀ : ℕ}, 1 < p → 0 ≤ k → 0 < Cv → 0 ≤ C_A → 0 ≤ K₀ → 0 < Kin → 0 ≤ K_up →
      (∃ (K₁ cs : ℝ) (Nq : ℕ → ℝ) (D : ℕ), 0 < K₁ ∧ 0 < cs ∧ (∀ q, 0 < Nq q) ∧ ∀ J' : ℝ, 0 < J' → ∃ a₁ : ℝ, 100 ≤ a₁ ∧
        ∀ a₀ : ℝ, a₁ ≤ a₀ → ∀ Δ : ℝ → ℝ, Amplitude C_A a₀ Δ → ∀ (I E : Set ℝ) (a : ℝ → ℝ), SlowPath p k Cv a₀ I a →
        MeasurableSet E → E ⊆ I → ∀ s ∈ I, ∀ ϖ : ℝ, 2 * a s ≤ ϖ → c₁ * Pstar (a s) ≤ ϖ → ϖ ≤ c₂ * Pstar (a s) →
        ∀ (K : ℝ) (Wu Wv : ℝ → ℝ → ℝ), K₁ ≤ K → Measurable (Function.uncurry Wu) → Measurable (Function.uncurry Wv) →
          Measurable (Function.uncurry fun t => Dyn.dilOp (Wu t)) → Measurable (Function.uncurry fun t => Dyn.dilOp (Wv t)) →
          (∀ t ∈ E, ∀ x ∈ stripSet (Pstar (a t)) K, |Wv t x| ≤ K₀ * (1 + a t) ^ n₀ * Δ (a t)) →
          (∀ t ∈ E, xNorm (a t) (fun x => √(profEvalE ν (betaOfA canonK canonK' ν (a t)) x) * Wu t x) ≤
            K₀ * (1 + a t) ^ n₀ * Δ (a t)) →
          (∀ t ∈ E, ∀ x, 0 ≤ x → |Wu t x| + |Wv t x| ≤ K₀ * (1 + a t) ^ n₀ * (Pstar (a t) * Δ (a t)) * (1 + x) ^ 2) →
          (∀ t ∈ E, PreparedBound (a t) (Pstar (a t)) innerC0 H J Kin (K₀ * (1 + a t) ^ n₀)
            (fun x => Dyn.dilOp (Wu t) x / (Pstar (a t) * Δ (a t))) (fun x => Dyn.dilOp (Wv t) x / (Pstar (a t) * Δ (a t)))) →
          (∀ t ∈ E, ∀ x, 0 ≤ x →
            |Dyn.dilOp (Wu t) x| + |Dyn.dilOp (Wv t) x| ≤ K₀ * (1 + a t) ^ n₀ * (Pstar (a t) * Δ (a t)) * (1 + x) ^ 4) →
          (∀ Ks, OutKernel ν (betaOfA canonK canonK' ν (a s)) M ω ϖ K_up m_up Ks →
            FrozenBound Ks (fun t => opDiffCol ν (a s) (a t) (refA ν (betaOfA canonK canonK' ν (a s))) (Wu t) (Wv t)) a s E cs
              (fun q => Nq q * (1 + a s) ^ D * Δ (a s) / a s ^ (q + 1) *
                (Pstar (a s) ^ (-p) + refMu ν (betaOfA canonK canonK' ν (a s)) * Pstar (a s) ^ (2 - p)))
              (fun q => Nq q * (1 + a s) ^ D * Δ (a s) / (Pstar (a s) ^ J' * a s ^ q))) ∧
          (∀ KsW, FieldKernel ν (betaOfA canonK canonK' ν (a s)) M ω ϖ KsW →
            FrozenBound KsW (fun t => opDiffCol ν (a s) (a t) (refA ν (betaOfA canonK canonK' ν (a s))) (Wu t) (Wv t)) a s E cs
              (fun q => Nq q * (1 + a s) ^ D * Δ (a s) / a s ^ (q + 1) *
                (Pstar (a s) ^ (1 - p) + refMu ν (betaOfA canonK canonK' ν (a s)) * Pstar (a s) ^ (2 - p)))
              (fun q => Nq q * (1 + a s) ^ D * Δ (a s) / (Pstar (a s) ^ J' * a s ^ q)))) ∧
      -- the factors in braces tend to zero
      (∀ n : ℕ, Tendsto (fun x => (1 + x) ^ n *
          (Pstar x ^ (1 - p) + refMu ν (betaOfA canonK canonK' ν x) * Pstar x ^ (2 - p))) atTop (𝓝 0) ∧
        Tendsto (fun x => (1 + x) ^ n *
          (Pstar x ^ (-p) + refMu ν (betaOfA canonK canonK' ν x) * Pstar x ^ (2 - p))) atTop (𝓝 0)) := by
  obtain ⟨ε₀, hε₀, hker⟩ := all_kernels hM0 hH6 hJ0 hc₁ hc₁₂ hω hωs hd₀
  refine ⟨ε₀, hε₀, fun {ν} hL1 hL2 {p k Cv C_A K₀ Kin K_up m_up n₀} hp hk hCv hCA hK₀ hKin hKup => ?_⟩
  obtain ⟨hν1, hν2, hker1⟩ := hker hL1 hL2
  refine ⟨?_, fun n => braces_tendsto hν1 hν2 hp n⟩
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hKg : 0 ≤ 8 * (Kin + |innerC0| + 1) := by positivity
  obtain ⟨c, Cq, Dk, a₂, hc, hCq, ha₂, hker2⟩ := hker1 (m_up := m_up) hKg hKup
  have hp0 : 0 < p := by linarith
  obtain ⟨C₁, n₁, hC₁, hprep⟩ := prep_conv (p := p) (k := k) (Cv := Cv) (C_A := C_A + 1) (c := c) (B := 0) (K₀ := K₀) (H := H)
    (J := J) (Kin := Kin) (Kout := 8 * (Kin + |innerC0| + 1)) (m := 4) (n₀ := n₀) (i := 1) hp0 hk hCv (by linarith) hc le_rfl hK₀
    (by linarith) hJ0 hKin le_rfl
  obtain ⟨C₂, n₂, hC₂, hordc⟩ := ord_conv (p := p) (k := k) (Cv := Cv) (C_A := C_A) (c := c) (B := 1) (K₀ := K₀) (m := 2)
    (n₀ := n₀) (i := 1) hp0 hk hCv hCA hc zero_le_one hK₀
  obtain ⟨K₁, C₃, n₃, hK₁, hC₃, hreact⟩ := react_conv hν1 hν2 (p := p) (k := k) (Cv := Cv) (C_A := C_A) (c := c) (B := 1)
    (K₀ := K₀) (m := 2) (n₀ := n₀) hp hk hCv hCA hc zero_le_one hK₀
  obtain ⟨A₄, hA₄, hμc, hμn, hμ1⟩ := mu_props hν1 hν2.le
  obtain ⟨β₅, hrm⟩ := react_memLp hν 2
  obtain ⟨A₅, hA₅, -, hbl⟩ := beta_large hν1 hν2.le β₅
  obtain ⟨Cm4, hCm4, hE4⟩ := ord_env 4
  obtain ⟨Cm2, hCm2, hE2⟩ := ord_env 2
  obtain ⟨Cμ, hCμ⟩ : ∃ Cμ : ℝ, Cμ = 25 / 9 * Real.exp (25 / 9) := ⟨_, rfl⟩
  have hCμ0 : 0 < Cμ := by rw [hCμ]; positivity
  refine ⟨K₁, c / 2, fun q => (C₁ + C₂ + C₃) * (1 + Cμ) * (Cq (q + 1) + Cq q), n₁ + n₂ + n₃ + Dk, hK₁, by linarith,
    fun q => by have := hCq q; have := hCq (q + 1); positivity, fun J' hJ' => ?_⟩
  have hJJ : 0 < J' + p + 3 := by linarith
  obtain ⟨a₆, ha₆, hprep1⟩ := hprep _ hJJ
  obtain ⟨a₇, ha₇, hord1⟩ := hordc _ hJJ
  obtain ⟨a₈, ha₈, hreact1⟩ := hreact _ hJJ
  refine ⟨max (max a₂ (max A₄ A₅)) (max a₆ (max a₇ a₈)), ha₂.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun a₀ ha₀ Δ hΔ I E a hpath hE hEI s hs ϖ hϖ1 hϖ2 hϖ3 K Wu Wv hK hWu hWv hDu hDv h1 h2 h3 h4 h5 => ?_⟩
  simp only [max_le_iff] at ha₀
  obtain ⟨⟨g2, g4, g5⟩, g6, g7, g8⟩ := ha₀
  have hlow := hpath.low s hs
  have ha0100 : 100 ≤ a₀ := ha₂.trans g2
  have has100 : 100 ≤ a s := ha0100.trans hlow
  obtain ⟨hsA, h2a, hk1⟩ := hker2 (a s) (g2.trans hlow)
  have hsA' : Actual.famA canonK canonK' ν (betaOfA canonK canonK' ν (a s)) = a s := hsA
  obtain ⟨hY, hX⟩ := hk1 ϖ hϖ1 hϖ2 hϖ3
  have hP1 : 1 ≤ Pstar (a s) := by linarith
  have hP0 : 0 < Pstar (a s) := by linarith
  have hAP : a s ≤ Pstar (a s) := by linarith
  have ha0 : 0 < a s := by linarith
  have hΔs : 0 < Δ (a s) := hΔ.pos _ hlow
  have hΔ' := hΔ.mul_Pstar ha0100
  have hlowt : ∀ t ∈ E, a₀ ≤ a t := fun t ht => hpath.low t (hEI ht)
  have hPt : ∀ t ∈ E, 0 < Pstar (a t) := fun t ht => Pstar_pos (by linarith [hlowt t ht])
  have hΔt : ∀ t ∈ E, 0 < Δ (a t) := fun t ht => hΔ.pos _ (hlowt t ht)
  obtain ⟨μs, hμs⟩ : ∃ μs, μs = refMu ν (betaOfA canonK canonK' ν (a s)) := ⟨_, rfl⟩
  have hμs0 : 0 < μs := by rw [hμs]; exact (hμ1 _ (g4.trans hlow)).1
  -- the three scalar factors
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : ℝ → ℝ, φ₁ = fun t => a t - a s := ⟨_, rfl⟩
  obtain ⟨φ₂, hφ₂⟩ : ∃ φ₂ : ℝ → ℝ, φ₂ = fun t => refMu ν (betaOfA canonK canonK' ν (a t)) - μs := ⟨_, rfl⟩
  have hφ₁m : AEStronglyMeasurable φ₁ (volume.restrict E) := by
    rw [hφ₁]; exact ((hpath.cont.mono hEI).sub continuousOn_const).aestronglyMeasurable hE
  have hφ₂m : AEStronglyMeasurable φ₂ (volume.restrict E) := by
    rw [hφ₂]
    exact ((hμc.comp (hpath.cont.mono hEI) fun t ht => g4.trans (hlowt t ht)).sub continuousOn_const).aestronglyMeasurable hE
  have hmaxl : ∀ t, |a t - a s| ≤ 1 + max (a s) (a t) → |a t - a s| ≤ (1 + max (a s) (a t)) ^ 1 := fun t h => by rwa [pow_one]
  have hφ₁n : ∀ t ∈ E, |a t - a s| ≤ 1 → |φ₁ t| ≤ |a t - a s| ^ 1 := fun t _ _ => by rw [hφ₁, pow_one]
  have hφ₁f : ∀ t ∈ E, |φ₁ t| ≤ (1 + max (a s) (a t)) ^ 1 := fun t ht => by
    rw [hφ₁]
    refine hmaxl t ?_
    have h7 := hlowt t ht
    rw [abs_le]
    constructor
    · linarith [le_max_left (a s) (a t)]
    · linarith [le_max_right (a s) (a t)]
  have hφ₂n : ∀ t ∈ E, |a t - a s| ≤ 1 → |φ₂ t| ≤ Cμ * μs * |a t - a s| ^ 1 := fun t ht hd => by
    rw [hφ₂, pow_one, hCμ, hμs]
    exact hμn (a s) (a t) (g4.trans hlow) (g4.trans (hlowt t ht)) hd
  have hφ₂f : ∀ t ∈ E, |φ₂ t| ≤ (1 + max (a s) (a t)) ^ 1 := fun t ht => by
    have h7 := hμ1 _ (g4.trans (hlowt t ht))
    have h8 := hμ1 _ (g4.trans hlow)
    rw [← hμs] at h8
    rw [hφ₂, pow_one]
    refine (abs_le.mpr ⟨?_, ?_⟩ : _ ≤ (1 : ℝ)).trans ?_
    · linarith
    · linarith
    · linarith [le_max_left (a s) (a t)]
  -- the inputs
  have hpb : ∀ t ∈ E, PreparedBound (a t) (Pstar (a t)) innerC0 H J Kin (K₀ * (1 + a t) ^ n₀ * (Pstar (a t) * Δ (a t)))
      (Dyn.dilOp (Wu t)) (Dyn.dilOp (Wv t)) := fun t ht => by
    have h6 : 0 < Pstar (a t) * Δ (a t) := mul_pos (hPt t ht) (hΔt t ht)
    have h7 := PreparedBound.smul h6.le (h4 t ht)
    have e1 : ∀ f : ℝ → ℝ, (fun x => Pstar (a t) * Δ (a t) * (f x / (Pstar (a t) * Δ (a t)))) = f := fun f =>
      funext fun x => mul_div_cancel₀ _ h6.ne'
    rw [e1, e1, mul_comm] at h7
    exact h7
  have henv4 : ∀ t ∈ E, ∀ x, 0 ≤ x → |Dyn.dilOp (Wu t) x| + |Dyn.dilOp (Wv t) x| ≤
      K₀ * (1 + a t) ^ n₀ * (Pstar (a t) * Δ (a t)) * Pstar (a t) ^ (0 : ℝ) * (1 + x) ^ 4 := fun t ht x hx => by
    rw [Real.rpow_zero, mul_one]; exact h5 t ht x hx
  have henv3 : ∀ t ∈ E, ∀ x, 0 ≤ x → |Wu t x| + |Wv t x| ≤
      K₀ * (1 + a t) ^ n₀ * Δ (a t) * Pstar (a t) ^ (1 : ℝ) * (1 + x) ^ 2 := fun t ht x hx => by
    rw [Real.rpow_one]
    exact (h3 t ht x hx).trans (le_of_eq (by ring))
  have henv2 : ∀ t ∈ E, ∀ x, 0 ≤ x → |Wu t x| + |(fun _ _ => (0 : ℝ)) t x| ≤
      K₀ * (1 + a t) ^ n₀ * Δ (a t) * Pstar (a t) ^ (1 : ℝ) * (1 + x) ^ 2 := fun t ht x hx => by
    have h6 := henv3 t ht x hx
    show |Wu t x| + |(0 : ℝ)| ≤ _
    rw [abs_zero]
    linarith [abs_nonneg (Wv t x)]
  -- the splitting of the source
  have hA1 : 1 ≤ refA ν (betaOfA canonK canonK' ν (a s)) := by rw [hsA]; linarith
  have hsplit : ∀ t ∈ E, ((φ₁ t : ℂ) • pairToX2 (refA ν (betaOfA canonK canonK' ν (a s))) (Dyn.dilOp (Wu t)) (Dyn.dilOp (Wv t)) +
      (φ₂ t : ℂ) • pairToX2 (refA ν (betaOfA canonK canonK' ν (a s))) (Wu t) ((fun _ _ => (0 : ℝ)) t)) +
      reactCol ν (a s) (a t) (refA ν (betaOfA canonK canonK' ν (a s))) (Wu t) (Wv t) =
      opDiffCol ν (a s) (a t) (refA ν (betaOfA canonK canonK' ν (a s))) (Wu t) (Wv t) := fun t ht => by
    have hat := hlowt t ht
    have hatA : refA ν (betaOfA canonK canonK' ν (a t)) = a t := (hbl _ (g5.trans hat)).2
    have mDu : Measurable (Dyn.dilOp (Wu t)) := hDu.comp measurable_prodMk_left
    have mDv : Measurable (Dyn.dilOp (Wv t)) := hDv.comp measurable_prodMk_left
    have mWu : Measurable (Wu t) := hWu.comp measurable_prodMk_left
    have mWv : Measurable (Wv t) := hWv.comp measurable_prodMk_left
    have hL0 : 0 ≤ K₀ * (1 + a t) ^ n₀ * (Pstar (a t) * Δ (a t)) :=
      mul_nonneg (mul_nonneg hK₀ (pow_nonneg (by linarith) _)) (mul_pos (hPt t ht) (hΔt t ht)).le
    obtain ⟨i1, i2, -⟩ := hE4 hA1 hL0 mDu mDv (h5 t ht)
    obtain ⟨i3, -, -⟩ := hE2 (gv := fun _ => 0) hA1 hL0 mWu measurable_const fun x hx => by
      have := h3 t ht x hx
      rw [abs_zero]; linarith [abs_nonneg (Wv t x)]
    have l1 := memLp_of_sq mDu i1
    have l2 := memLp_of_sq mDv i2
    have l3 := memLp_of_sq mWu i3
    have l4 : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure (refA ν (betaOfA canonK canonK' ν (a s)))) := by
      simpa using (MemLp.zero : MemLp (fun _ : ℝ => (0 : ℂ)) 2 (ouMeasure (refA ν (betaOfA canonK canonK' ν (a s)))))
    have l5 := hrm _ _ (hbl _ (g5.trans hlow)).1 (hbl _ (g5.trans hat)).1 hA1 hL0 mWu mWv (h3 t ht)
    have l6 : MemLp (fun x => ((-(reactDiff ν (betaOfA canonK canonK' ν (a s)) (betaOfA canonK canonK' ν (a t)) (Wu t) (Wv t) x) : ℝ) : ℂ))
        2 (ouMeasure (refA ν (betaOfA canonK canonK' ν (a s)))) := by
      have := memLp_rmul (r := -1) l5
      simpa only [neg_one_mul] using this
    rw [← pairToX2_smul l1 l2, ← pairToX2_smul l3 l4, ← pairToX2_add (memLp_rmul l1) (memLp_rmul l2) (memLp_rmul l3) (memLp_rmul l4)]
    unfold reactCol opDiffCol
    rw [← pairToX2_add (memLp_radd (memLp_rmul l1) (memLp_rmul l3)) (memLp_radd (memLp_rmul l2) (memLp_rmul l4)) l6 (memLp_rmul l5)]
    congr 1
    · funext x
      rw [(linOp_diff ν _ _ (Wu t) (Wv t) x).1, hatA, hsA, hφ₁, hφ₂, hμs]
    · funext x
      rw [(linOp_diff ν _ _ (Wu t) (Wv t) x).2, hatA, hsA, hφ₁]
      ring
  -- the sum of the three estimates, for every kernel with moments
  have key : ∀ {𝒴 : Type} [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
      (Ks : ℝ → X2Space (refA ν (betaOfA canonK canonK' ν (a s))) →L[ℂ] 𝒴) (Np Nb No : ℕ → ℝ),
      FrozenMoments H J (8 * (Kin + |innerC0| + 1)) c (burnOp canonK canonK' ν (betaOfA canonK canonK' ν (a s))) Np Nb No Ks →
      FrozenBound Ks (fun t => opDiffCol ν (a s) (a t) (refA ν (betaOfA canonK canonK' ν (a s))) (Wu t) (Wv t)) a s E (c / 2)
        (fun q => C₁ * (1 + a s) ^ n₁ * (Pstar (a s) * Δ (a s)) *
              ((Pstar (a s) ^ (-p)) ^ 1 * Np (q + 1) + Pstar (a s) ^ (-(J' + p + 3)) * No q) +
            C₂ * (1 + a s) ^ n₂ * Δ (a s) * (Cμ * μs * (Pstar (a s) ^ (-p)) ^ 1 * Pstar (a s) ^ (1 : ℝ) * No (q + 1) +
              Pstar (a s) ^ (-(J' + p + 3)) * No q) +
            C₃ * (1 + a s) ^ n₃ * Δ (a s) * (Pstar (a s) ^ (-p) * Nb (q + 1) + Pstar (a s) ^ (-(J' + p + 3)) * No q))
        (fun q => C₁ * (1 + a s) ^ n₁ * (Pstar (a s) * Δ (a s)) * (Pstar (a s) ^ (-(J' + p + 3)) * No q) +
            C₂ * (1 + a s) ^ n₂ * Δ (a s) * (Pstar (a s) ^ (-(J' + p + 3)) * No q) +
            C₃ * (1 + a s) ^ n₃ * Δ (a s) * (Pstar (a s) ^ (-(J' + p + 3)) * No q)) := fun {𝒴} _ _ Ks Np Nb No hKs => by
    have f1 := hprep1 a₀ g6 _ hΔ' I E a hpath hE hEI s hs φ₁ (fun t => Dyn.dilOp (Wu t)) (fun t => Dyn.dilOp (Wv t)) hφ₁m hφ₁n hφ₁f
      hDu hDv hpb henv4 _ hsA Ks _ Np Nb No hKs
    have f2 := hord1 a₀ g7 Δ hΔ I E a hpath hE hEI s hs φ₂ (Cμ * μs) Wu (fun _ _ => 0) (by positivity) hφ₂m hφ₂n hφ₂f
      hWu measurable_const henv2 _ hsA Ks No hKs.meas hKs.ord
    have f3 := hreact1 a₀ g8 Δ hΔ I E a hpath hE hEI s hs K Wu Wv hK hWu hWv h1 h2 henv3 Ks H J (8 * (Kin + |innerC0| + 1)) Np Nb No hKs
    exact ((f1.add f2).add f3).congr hE hsplit
  have hx1 : 1 ≤ 1 + a s := by linarith
  have w1 : (1 + a s) ^ n₁ * (1 + a s) ^ Dk ≤ (1 + a s) ^ (n₁ + n₂ + n₃ + Dk) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hx1 (by omega)
  have w2 : (1 + a s) ^ n₂ * (1 + a s) ^ Dk ≤ (1 + a s) ^ (n₁ + n₂ + n₃ + Dk) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hx1 (by omega)
  have w3 : (1 + a s) ^ n₃ * (1 + a s) ^ Dk ≤ (1 + a s) ^ (n₁ + n₂ + n₃ + Dk) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hx1 (by omega)
  have v1 : 0 ≤ Pstar (a s) ^ (-p) := Real.rpow_nonneg hP0.le _
  have v2 : 0 ≤ μs * Pstar (a s) ^ (2 - p) := mul_nonneg hμs0.le (Real.rpow_nonneg hP0.le _)
  have v3 : Pstar (a s) * Pstar (a s) ^ (-p) = Pstar (a s) ^ (1 - p) := by
    rw [show 1 - p = 1 + -p by ring, Real.rpow_add hP0, Real.rpow_one]
  have v4 : Pstar (a s) ^ (-p) ≤ Pstar (a s) ^ (1 - p) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hfar : ∀ q, C₁ * (1 + a s) ^ n₁ * (Pstar (a s) * Δ (a s)) *
        (Pstar (a s) ^ (-(J' + p + 3)) * (Cq q * (1 + a s) ^ Dk * Pstar (a s) / a s ^ q)) +
      C₂ * (1 + a s) ^ n₂ * Δ (a s) * (Pstar (a s) ^ (-(J' + p + 3)) * (Cq q * (1 + a s) ^ Dk * Pstar (a s) / a s ^ q)) +
      C₃ * (1 + a s) ^ n₃ * Δ (a s) * (Pstar (a s) ^ (-(J' + p + 3)) * (Cq q * (1 + a s) ^ Dk * Pstar (a s) / a s ^ q)) ≤
      (C₁ + C₂ + C₃) * (1 + Cμ) * (Cq (q + 1) + Cq q) * (1 + a s) ^ (n₁ + n₂ + n₃ + Dk) * Δ (a s) /
        (Pstar (a s) ^ J' * a s ^ q) := fun q =>
    diff_far hP1 (by positivity) hp0.le hJ'.le hC₁.le hC₂.le hC₃.le hCμ0.le (by positivity) (by positivity) (by positivity) w1 w2 w3
      (by positivity) hΔs.le (hCq (q + 1)).le (hCq q).le
  refine ⟨fun Ks hKs => (key Ks _ _ _ (hY Ks hKs)).mono le_rfl (fun q => ?_) fun q => ?_,
    fun Ks hKs => (key Ks _ _ _ (hX Ks hKs)).mono le_rfl (fun q => ?_) fun q => ?_⟩
  · dsimp only
    rw [hsA', ← hμs]
    refine le_trans (le_of_eq ?_) (diff_tot (q := q) (G := Pstar (a s) ^ (-p) * (Pstar (a s))⁻¹) (μ := μs)
      (B := Pstar (a s) ^ (-p) + μs * Pstar (a s) ^ (2 - p)) hP1 ha0 hAP hp0.le hJ'.le hC₁.le hC₂.le hC₃.le hCμ0.le
      (by positivity) (by positivity) (by positivity) w1 w2 w3 (by positivity) hΔs.le (hCq (q + 1)).le (hCq q).le hμs0.le ?_
      (by linarith) (by linarith) (by positivity))
    · rw [pow_one]
      have e1 : Pstar (a s) ^ (-p) * (Cq (q + 1) * (1 + a s) ^ Dk / (Pstar (a s) * a s ^ (q + 1))) =
          Pstar (a s) ^ (-p) * (Pstar (a s))⁻¹ * (Cq (q + 1) * (1 + a s) ^ Dk / a s ^ (q + 1)) := by
        rw [mul_assoc]; congr 1; field_simp
      rw [e1]
    · have e2 : Pstar (a s) * (Pstar (a s) ^ (-p) * (Pstar (a s))⁻¹) = Pstar (a s) ^ (-p) := by field_simp
      rw [e2]; linarith
  · dsimp only; rw [hsA']; exact hfar q
  · dsimp only
    rw [hsA', ← hμs]
    refine le_trans (le_of_eq ?_) (diff_tot (q := q) (G := Pstar (a s) ^ (-p)) (μ := μs)
      (B := Pstar (a s) ^ (1 - p) + μs * Pstar (a s) ^ (2 - p)) hP1 ha0 hAP hp0.le hJ'.le hC₁.le hC₂.le hC₃.le hCμ0.le
      (by positivity) (by positivity) (by positivity) w1 w2 w3 (by positivity) hΔs.le (hCq (q + 1)).le (hCq q).le hμs0.le
      (by rw [v3]; linarith) (by linarith) (by linarith) v1)
    rw [pow_one]
  · dsimp only; rw [hsA']; exact hfar q

end ThermoBlowup.Conv
