/-
Copyright (c) 2026. All rights reserved.

# Theorem `hotstripv5:comparison` (two boundaries and the initial transient)

On the moving strip `I(s) = [x_{k_L}(s), x_{k_R}(s)]`, `x_k = 1 + (k log P − c₀)/P`, the actual fuel
`𝓕 = f + u` of the raw chart satisfies `𝓕 ≤ 𝓑 + A₀e^{−γ𝓘(s, s₀)}`, where
`𝓑 = C_Fβ{e^{−σd_L} + e^{−σd_R}}`, `d_L = P(x − 1) − k_L log P + c₀`, `d_R = k_R log P − c₀ − P(x − 1)`,
`𝓘 = ∫_{s₀}^sP²`, `γ = c_A/4`, `c_A = e^{−1}c_E`, `νσ² ≤ c_A/8`, under the assumptions of the
section: the raw fuel equation `𝓕_s = ν𝓕_xx − a_effx𝓕_x + (ε − 𝒜)𝓕` with
`𝒜 = Ee^{v + Q_B(y_h + v)}`, the physical caps `0 ≤ 𝓕 ≤ C_Fβ` and `T ≥ 0`,
`(hotstripv5:E)` `E ≥ c_EP²`, `(hotstripv5:v)` `v ≥ −δ_strip`, `0 ≤ δ_strip ≤ 1`, and the slow bounds
`(hotstripv5:slow)` (`β_s = eβ`, `0 ≤ e`, `|(log P)_s| ≤ Ce`, `|a_eff| ≤ 2a`, `|ε| = o(1)`, `a = o(P)`),
the last three in the explicit forms `e ≤ 1`, `|ε| ≤ 1`, `|a_eff| ≤ 2√P`, after increasing the
initial threshold `P ≥ P₀`.
-/
import ThermoBlowup.HotStrip
import ThermoBlowup.StripAbsorption
import ThermoBlowup.ParabolicComparison
import ThermoBlowup.BurnDensity

open Real Set Filter Topology

namespace ThermoBlowup

/-- The left distance `d_L = P(x − 1) − k_L log P + c₀`. -/
noncomputable def stripDL (kL c0 P x : ℝ) : ℝ := P * (x - 1) - kL * log P + c0

/-- The right distance `d_R = k_R log P − c₀ − P(x − 1)`. -/
noncomputable def stripDR (kR c0 P x : ℝ) : ℝ := kR * log P - c0 - P * (x - 1)

/-- The cut `x_k = 1 + (k log P − c₀)/P`. -/
noncomputable def stripCut (k c0 P : ℝ) : ℝ := 1 + (k * log P - c0) / P

/-- The barrier `C_Fβ{e^{−σd_L} + e^{−σd_R}} + A₀e^{−γ𝓘}`. -/
noncomputable def stripW (CF σ γ kL kR c0 A0 : ℝ) (β P I : ℝ → ℝ) (t x : ℝ) : ℝ :=
  CF * β t * (Real.exp (-(σ * stripDL kL c0 (P t) x)) + Real.exp (-(σ * stripDR kR c0 (P t) x))) +
    A0 * Real.exp (-(γ * I t))

lemma stripDL_at_cut {kL c0 P : ℝ} (hP : P ≠ 0) : stripDL kL c0 P (stripCut kL c0 P) = 0 := by
  unfold stripDL stripCut; field_simp; ring

lemma stripDR_at_cut {kR c0 P : ℝ} (hP : P ≠ 0) : stripDR kR c0 P (stripCut kR c0 P) = 0 := by
  unfold stripDR stripCut; field_simp; ring

/-- The spatial derivatives of the barrier. -/
lemma stripW_x (CF σ γ kL kR c0 A0 : ℝ) (β P I : ℝ → ℝ) (t : ℝ) (x : ℝ) :
    HasDerivAt (stripW CF σ γ kL kR c0 A0 β P I t)
      (CF * β t * (-(σ * P t) * Real.exp (-(σ * stripDL kL c0 (P t) x)) +
        σ * P t * Real.exp (-(σ * stripDR kR c0 (P t) x)))) x := by
  have hL : HasDerivAt (fun x => -(σ * stripDL kL c0 (P t) x)) (-(σ * P t)) x := by
    have h := ((hasDerivAt_id x).const_mul (-(σ * P t))).add_const
      (σ * P t + σ * kL * log (P t) - σ * c0)
    convert h using 1
    · funext y; simp only [stripDL, id]; ring
    · ring
  have hR : HasDerivAt (fun x => -(σ * stripDR kR c0 (P t) x)) (σ * P t) x := by
    have h := ((hasDerivAt_id x).const_mul (σ * P t)).add_const
      (-(σ * P t) - σ * kR * log (P t) + σ * c0)
    convert h using 1
    · funext y; simp only [stripDR, id]; ring
    · ring
  have h := ((hL.exp.add hR.exp).const_mul (CF * β t)).add_const (A0 * Real.exp (-(γ * I t)))
  unfold stripW
  convert h using 1; ring

lemma stripW_xx (CF σ γ kL kR c0 A0 : ℝ) (β P I : ℝ → ℝ) (t : ℝ) (x : ℝ) :
    HasDerivAt (fun x => CF * β t * (-(σ * P t) * Real.exp (-(σ * stripDL kL c0 (P t) x)) +
        σ * P t * Real.exp (-(σ * stripDR kR c0 (P t) x))))
      (CF * β t * (σ ^ 2 * P t ^ 2) * (Real.exp (-(σ * stripDL kL c0 (P t) x)) +
        Real.exp (-(σ * stripDR kR c0 (P t) x)))) x := by
  have hL : HasDerivAt (fun x => -(σ * stripDL kL c0 (P t) x)) (-(σ * P t)) x := by
    have h := ((hasDerivAt_id x).const_mul (-(σ * P t))).add_const
      (σ * P t + σ * kL * log (P t) - σ * c0)
    convert h using 1
    · funext y; simp only [stripDL, id]; ring
    · ring
  have hR : HasDerivAt (fun x => -(σ * stripDR kR c0 (P t) x)) (σ * P t) x := by
    have h := ((hasDerivAt_id x).const_mul (σ * P t)).add_const
      (-(σ * P t) - σ * kR * log (P t) + σ * c0)
    convert h using 1
    · funext y; simp only [stripDR, id]; ring
    · ring
  have h := ((hL.exp.const_mul (-(σ * P t))).add (hR.exp.const_mul (σ * P t))).const_mul (CF * β t)
  convert h using 1; ring

/-- The time derivative of the barrier at fixed `x`. -/
lemma stripW_t {CF σ γ kL kR c0 A0 : ℝ} {β P I : ℝ → ℝ} {t x Pd e : ℝ}
    (hP : HasDerivAt P Pd t) (hP0 : 0 < P t) (hβ : HasDerivAt β (e * β t) t)
    (hI : HasDerivAt I (P t ^ 2) t) :
    HasDerivAt (fun s => stripW CF σ γ kL kR c0 A0 β P I s x)
      (CF * β t * (e - σ * (Pd / P t * (P t * (x - 1) - kL))) *
          Real.exp (-(σ * stripDL kL c0 (P t) x)) +
        CF * β t * (e - σ * (Pd / P t * (kR - P t * (x - 1)))) *
          Real.exp (-(σ * stripDR kR c0 (P t) x)) +
        A0 * (-(γ * P t ^ 2)) * Real.exp (-(γ * I t))) t := by
  have hlog := hP.log hP0.ne'
  have hL : HasDerivAt (fun s => -(σ * stripDL kL c0 (P s) x))
      (-(σ * (Pd / P t * (P t * (x - 1) - kL)))) t := by
    have h := (((hP.mul_const (x - 1)).sub (hlog.const_mul kL)).add_const c0).const_mul (-σ)
    convert h using 1
    · funext s; simp only [stripDL, Pi.sub_apply]; ring
    · field_simp
  have hR : HasDerivAt (fun s => -(σ * stripDR kR c0 (P s) x))
      (-(σ * (Pd / P t * (kR - P t * (x - 1))))) t := by
    have h := (((hlog.const_mul kR).sub_const c0).sub (hP.mul_const (x - 1))).const_mul (-σ)
    convert h using 1
    · funext s; simp only [stripDR, Pi.sub_apply]; ring
    · field_simp
  have hT : HasDerivAt (fun s => A0 * Real.exp (-(γ * I s))) (A0 * (-(γ * P t ^ 2)) *
      Real.exp (-(γ * I t))) t := by
    have h := ((hI.const_mul (-γ)).exp).const_mul A0
    convert h using 1
    · funext s; ring_nf
    · ring_nf
  have hβC := hβ.const_mul CF
  have h := (hβC.mul (hL.exp.add hR.exp)).add hT
  unfold stripW
  convert h using 1 <;>
    first
    | (funext s; simp only [Pi.add_apply, Pi.mul_apply]; ring)
    | (simp only [Pi.add_apply, Pi.mul_apply]; ring)

/-- **The supersolution inequality at a point of the strip.** With `𝒜 ≥ c_AP²`, `νσ² ≤ c_A/8`,
`γ = c_A/4`, `|adverse| ≤ (7/8)c_AP²` for both edges and `|ε| ≤ (3/4)c_AP²`:
`(ε − 𝒜)W ≤ W_s − νW_xx + a_effxW_x`. -/
lemma stripW_super {CF β e σ P Pd x aeff ε A ν γ cA A0 eL eR eT dLs dRs : ℝ}
    (hCFβ : 0 ≤ CF * β) (heL : 0 < eL) (heR : 0 < eR) (heT : 0 < eT) (hA0 : 0 ≤ A0)
    (hA : cA * P ^ 2 ≤ A) (hνσ : ν * σ ^ 2 ≤ cA / 8) (hγ : γ = cA / 4)
    (hadvL : |e - σ * dLs - σ * aeff * x * P - ε| ≤ 7 / 8 * cA * P ^ 2)
    (hadvR : |e - σ * dRs + σ * aeff * x * P - ε| ≤ 7 / 8 * cA * P ^ 2)
    (hε : |ε| ≤ 3 / 4 * cA * P ^ 2) :
    (ε - A) * (CF * β * (eL + eR) + A0 * eT) ≤
      (CF * β * (e - σ * dLs) * eL + CF * β * (e - σ * dRs) * eR + A0 * (-(γ * P ^ 2)) * eT) -
      ν * (CF * β * (σ ^ 2 * P ^ 2) * (eL + eR)) +
      aeff * x * (CF * β * (-(σ * P) * eL + σ * P * eR)) := by
  have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
  have h1 := (abs_le.mp hadvL).1
  have h2 := (abs_le.mp hadvR).1
  have h3 := (abs_le.mp hε).2
  -- the three brackets
  have bL : 0 ≤ e - σ * dLs - ν * (σ ^ 2 * P ^ 2) - σ * aeff * x * P + A - ε := by
    have : ν * (σ ^ 2 * P ^ 2) ≤ cA / 8 * P ^ 2 := by
      have := mul_le_mul_of_nonneg_right hνσ hP2
      linarith [show ν * σ ^ 2 * P ^ 2 = ν * (σ ^ 2 * P ^ 2) by ring]
    linarith
  have bR : 0 ≤ e - σ * dRs - ν * (σ ^ 2 * P ^ 2) + σ * aeff * x * P + A - ε := by
    have : ν * (σ ^ 2 * P ^ 2) ≤ cA / 8 * P ^ 2 := by
      have := mul_le_mul_of_nonneg_right hνσ hP2
      linarith [show ν * σ ^ 2 * P ^ 2 = ν * (σ ^ 2 * P ^ 2) by ring]
    linarith
  have bT : 0 ≤ -(γ * P ^ 2) + A - ε := by rw [hγ]; linarith
  have e1 : (CF * β * (e - σ * dLs) * eL + CF * β * (e - σ * dRs) * eR + A0 * (-(γ * P ^ 2)) * eT) -
      ν * (CF * β * (σ ^ 2 * P ^ 2) * (eL + eR)) +
      aeff * x * (CF * β * (-(σ * P) * eL + σ * P * eR)) - (ε - A) * (CF * β * (eL + eR) + A0 * eT) =
      CF * β * eL * (e - σ * dLs - ν * (σ ^ 2 * P ^ 2) - σ * aeff * x * P + A - ε) +
      CF * β * eR * (e - σ * dRs - ν * (σ ^ 2 * P ^ 2) + σ * aeff * x * P + A - ε) +
      A0 * eT * (-(γ * P ^ 2) + A - ε) := by ring
  have t1 : 0 ≤ CF * β * eL * (e - σ * dLs - ν * (σ ^ 2 * P ^ 2) - σ * aeff * x * P + A - ε) :=
    mul_nonneg (mul_nonneg hCFβ heL.le) bL
  have t2 : 0 ≤ CF * β * eR * (e - σ * dRs - ν * (σ ^ 2 * P ^ 2) + σ * aeff * x * P + A - ε) :=
    mul_nonneg (mul_nonneg hCFβ heR.le) bR
  have t3 : 0 ≤ A0 * eT * (-(γ * P ^ 2) + A - ε) := mul_nonneg (mul_nonneg hA0 heT.le) bT
  linarith

/-- **The adverse terms are small on the strip** once `√P ≥ K₀`. -/
lemma strip_adverse {σ Cl kL kR c0 cA P Pd e aeff ε x k : ℝ} (hσ : 0 < σ) (hCl : 0 ≤ Cl)
    (hkL : 0 ≤ kL) (hkLR : kL ≤ kR) (hcA : 0 < cA) (hP1 : 1 ≤ P)
    (hK0 : 2 + σ * Cl * (3 * kR + |c0|) + 4 * σ ≤ 7 / 8 * cA * √P)
    (hPd : |Pd / P| ≤ Cl * e) (he0 : 0 ≤ e) (he1 : e ≤ 1) (haeff : |aeff| ≤ 2 * √P)
    (hε : |ε| ≤ 1) (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (hk : k = kL ∨ k = kR)
    (hxL : kL * log P - c0 ≤ P * (x - 1)) (hxR : P * (x - 1) ≤ kR * log P - c0) :
    |e - σ * (Pd / P * (P * (x - 1) - k)) - σ * aeff * x * P - ε| ≤ 7 / 8 * cA * P ^ 2 ∧
    |e - σ * (Pd / P * (k - P * (x - 1))) + σ * aeff * x * P - ε| ≤ 7 / 8 * cA * P ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hsP : 1 ≤ √P := by rw [Real.one_le_sqrt]; exact hP1
  have hlog := log_le_two_sqrt hP0
  have hlog0 : 0 ≤ log P := Real.log_nonneg hP1
  have hk0 : 0 ≤ k ∧ k ≤ kR := by rcases hk with h | h <;> rw [h] <;> constructor <;> linarith
  -- `|P(x − 1) − k| ≤ 3k_R√P + |c₀|`
  have hd : |P * (x - 1) - k| ≤ 3 * kR * √P + |c0| := by
    have hc := abs_nonneg c0
    have hc' := le_abs_self c0
    have hc'' := neg_abs_le c0
    rw [abs_le]; constructor
    · nlinarith [mul_nonneg hkL hlog0]
    · nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ kR)]
  have hd' : |k - P * (x - 1)| ≤ 3 * kR * √P + |c0| := by rw [abs_sub_comm]; exact hd
  have hds : ∀ D : ℝ, |D| ≤ 3 * kR * √P + |c0| →
      |σ * (Pd / P * D)| ≤ σ * Cl * (3 * kR + |c0|) * √P := by
    intro D hD
    rw [abs_mul, abs_of_pos hσ, abs_mul]
    have h1 : |Pd / P| * |D| ≤ Cl * 1 * (3 * kR * √P + |c0|) :=
      mul_le_mul (hPd.trans (mul_le_mul_of_nonneg_left he1 hCl)) hD (abs_nonneg _) (by positivity)
    have h2 : 3 * kR * √P + |c0| ≤ (3 * kR + |c0|) * √P := by
      have := mul_le_mul_of_nonneg_left hsP (abs_nonneg c0)
      nlinarith
    have h3 : Cl * 1 * (3 * kR * √P + |c0|) ≤ Cl * ((3 * kR + |c0|) * √P) := by
      rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 hCl
    have := mul_le_mul_of_nonneg_left (h1.trans h3) hσ.le
    linarith [show σ * (Cl * ((3 * kR + |c0|) * √P)) = σ * Cl * (3 * kR + |c0|) * √P by ring]
  have hax : |σ * aeff * x * P| ≤ 4 * σ * (√P * P) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hσ, abs_of_nonneg hx0, abs_of_pos hP0]
    have := mul_le_mul haeff hx2 hx0 (by positivity)
    have h2 : σ * |aeff| * x * P ≤ σ * (2 * √P * 2) * P := by
      have := mul_le_mul_of_nonneg_left this hσ.le
      have := mul_le_mul_of_nonneg_right this hP0.le
      linarith [show σ * (|aeff| * x) * P = σ * |aeff| * x * P by ring]
    linarith [show σ * (2 * √P * 2) * P = 4 * σ * (√P * P) by ring]
  -- `√P ≤ √P · P` and `1 ≤ √P · P`
  have hsPP : √P ≤ √P * P := le_mul_of_one_le_right (by positivity) hP1
  have h1PP : 1 ≤ √P * P := le_trans hsP hsPP
  have hP2 : √P * P * (7 / 8 * cA * √P) = 7 / 8 * cA * P ^ 2 := by
    rw [show √P * P * (7 / 8 * cA * √P) = 7 / 8 * cA * (√P * √P) * P by ring,
      Real.mul_self_sqrt hP0.le]; ring
  have hbound : ∀ D : ℝ, |D| ≤ 3 * kR * √P + |c0| → ∀ sgn : ℝ, |sgn| ≤ 1 →
      |e - σ * (Pd / P * D) + sgn * (σ * aeff * x * P) - ε| ≤ 7 / 8 * cA * P ^ 2 := by
    intro D hD sgn hsg
    have hs := hds D hD
    have hs2 : |sgn * (σ * aeff * x * P)| ≤ 4 * σ * (√P * P) := by
      rw [abs_mul]
      calc |sgn| * |σ * aeff * x * P| ≤ 1 * (4 * σ * (√P * P)) :=
            mul_le_mul hsg hax (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have he : |e| ≤ 1 := by rw [abs_of_nonneg he0]; exact he1
    have htot : |e - σ * (Pd / P * D) + sgn * (σ * aeff * x * P) - ε| ≤
        1 + σ * Cl * (3 * kR + |c0|) * √P + 4 * σ * (√P * P) + 1 := by
      have h3 := abs_add_three (e - σ * (Pd / P * D)) (sgn * (σ * aeff * x * P)) (-ε)
      rw [abs_neg, ← sub_eq_add_neg] at h3
      have h4 := abs_sub e (σ * (Pd / P * D))
      linarith
    have h5 : 1 + σ * Cl * (3 * kR + |c0|) * √P + 4 * σ * (√P * P) + 1 ≤
        (2 + σ * Cl * (3 * kR + |c0|) + 4 * σ) * (√P * P) := by
      have hc : 0 ≤ σ * Cl * (3 * kR + |c0|) := by
        have : 0 ≤ 3 * kR + |c0| := by have := abs_nonneg c0; linarith
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hsPP hc]
    have h6 : (2 + σ * Cl * (3 * kR + |c0|) + 4 * σ) * (√P * P) ≤
        (7 / 8 * cA * √P) * (√P * P) := mul_le_mul_of_nonneg_right hK0 (by positivity)
    nlinarith
  constructor
  · have h7 := hbound (P * (x - 1) - k) hd (-1) (by norm_num)
    rwa [show e - σ * (Pd / P * (P * (x - 1) - k)) + -1 * (σ * aeff * x * P) - ε =
      e - σ * (Pd / P * (P * (x - 1) - k)) - σ * aeff * x * P - ε by ring] at h7
  · have h7 := hbound (k - P * (x - 1)) hd' 1 (by norm_num)
    rwa [show e - σ * (Pd / P * (k - P * (x - 1))) + 1 * (σ * aeff * x * P) - ε =
      e - σ * (Pd / P * (k - P * (x - 1))) + σ * aeff * x * P - ε by ring] at h7

set_option maxHeartbeats 8000000 in
/-- **Theorem `hotstripv5:comparison`.** Under the assumptions of the section (see the module
docstring), after increasing the initial threshold (`P ≥ P₀`),
`𝓕(s, x) ≤ 𝓑(s, x) + A₀e^{−γ𝓘(s, s₀)}` on the moving strip `x_{k_L}(s) ≤ x ≤ x_{k_R}(s)`,
`s₀ ≤ s ≤ s₁`, with `γ = c_A/4`, `c_A = e^{−1}c_E`, for every `A₀ ≥ 0` dominating the initial
excess (in particular for `A₀ = sup_{I(s₀)}[𝓕(s₀) − 𝓑(s₀)]₊`). `𝓘` is the antiderivative of `P²`
vanishing at `s₀`. The constants do not depend on the length of the time interval. -/
theorem hot_strip_comparison {ν CF cE σ kL kR c0 Cl ρ : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hCF : 0 ≤ CF) (hcE : 0 < cE) (hσ : 0 < σ) (hνσ : ν * σ ^ 2 ≤ Real.exp (-1) * cE / 8)
    (hkL : 0 < kL) (hkLR : kL < kR) (hCl : 0 ≤ Cl) (hρ : 1 ≤ ρ) :
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ {s0 s1 A0 : ℝ} {P Pd β e aeff ε I δs Bf : ℝ → ℝ}
      {F E v yh : ℝ → ℝ → ℝ},
      s0 ≤ s1 → 0 ≤ A0 →
      ContinuousOn P (Icc s0 s1) → (∀ t ∈ Icc s0 s1, P₀ ≤ P t) →
      (∀ t ∈ Ioc s0 s1, HasDerivAt P (Pd t) t ∧ |Pd t / P t| ≤ Cl * e t) →
      ContinuousOn β (Icc s0 s1) → (∀ t ∈ Icc s0 s1, 0 < β t) →
      (∀ t ∈ Ioc s0 s1, HasDerivAt β (e t * β t) t) →
      ContinuousOn I (Icc s0 s1) → I s0 = 0 → (∀ t ∈ Ioc s0 s1, HasDerivAt I (P t ^ 2) t) →
      (∀ t ∈ Ioc s0 s1, 0 ≤ e t ∧ e t ≤ 1 ∧ |aeff t| ≤ 2 * √(P t) ∧ |ε t| ≤ 1 ∧
        0 ≤ δs t ∧ δs t ≤ 1 ∧ 0 < Bf t) →
      ContinuousOn (Function.uncurry F)
        {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ stripCut kL c0 (P p.1) ≤ p.2 ∧
          p.2 ≤ stripCut kR c0 (P p.1)} →
      (∀ t ∈ Ioc s0 s1, ∀ x, stripCut kL c0 (P t) < x → x < stripCut kR c0 (P t) →
        DifferentiableAt ℝ (fun s => F s x) t ∧ DifferentiableAt ℝ (F t) x ∧
        DifferentiableAt ℝ (deriv (F t)) x ∧
        deriv (fun s => F s x) t = ν * deriv (deriv (F t)) x - aeff t * x * deriv (F t) x +
          (ε t - E t x * Real.exp (v t x + QBf ρ (Bf t) (yh t x + v t x))) * F t x ∧
        cE * P t ^ 2 ≤ E t x ∧ -δs t ≤ v t x ∧ 0 ≤ 1 + (yh t x + v t x) / (ρ * Bf t)) →
      (∀ t ∈ Icc s0 s1, ∀ x, stripCut kL c0 (P t) ≤ x → x ≤ stripCut kR c0 (P t) →
        0 ≤ F t x ∧ F t x ≤ CF * β t) →
      (∀ x, stripCut kL c0 (P s0) ≤ x → x ≤ stripCut kR c0 (P s0) →
        F s0 x ≤ CF * β s0 * (Real.exp (-(σ * stripDL kL c0 (P s0) x)) +
          Real.exp (-(σ * stripDR kR c0 (P s0) x))) + A0) →
      ∀ t ∈ Icc s0 s1, ∀ x, stripCut kL c0 (P t) ≤ x → x ≤ stripCut kR c0 (P t) →
        F t x ≤ CF * β t * (Real.exp (-(σ * stripDL kL c0 (P t) x)) +
          Real.exp (-(σ * stripDR kR c0 (P t) x))) +
          A0 * Real.exp (-(Real.exp (-1) * cE / 4 * I t)) := by
  set cA := Real.exp (-1) * cE with hcAdef
  have hcA : 0 < cA := by positivity
  set S₀ := 2 + σ * Cl * (3 * kR + |c0|) + 4 * σ with hS₀
  have hS₀2 : 2 ≤ S₀ := by
    have : 0 ≤ σ * Cl * (3 * kR + |c0|) := by
      have : 0 ≤ 3 * kR + |c0| := by have := abs_nonneg c0; linarith
      positivity
    linarith
  set K₀ := 1 + 8 * S₀ / (7 * cA) + 2 * kR + |c0| with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have : 0 ≤ 8 * S₀ / (7 * cA) := by positivity
    have := abs_nonneg c0
    linarith
  refine ⟨K₀ ^ 2, by nlinarith, ?_⟩
  intro s0 s1 A0 P Pd β e aeff ε I δs Bf F E v yh hs01 hA0 hPc hPbig hPd hβc hβ0 hβd hIc hI0 hId
    hslow hFc hFpde hFcap hFinit
  -- consequences of `P ≥ K₀²`
  have hPfacts : ∀ t ∈ Icc s0 s1, 1 ≤ P t ∧ K₀ ≤ √(P t) ∧
      S₀ ≤ 7 / 8 * cA * √(P t) ∧ 1 ≤ 3 / 4 * cA * P t ^ 2 := by
    intro t ht
    have h1 := hPbig t ht
    have hK2 : 1 ≤ K₀ ^ 2 := by nlinarith
    have hP1 : 1 ≤ P t := le_trans hK2 h1
    have hsq : K₀ ≤ √(P t) := by
      rw [show K₀ = √(K₀ ^ 2) by rw [Real.sqrt_sq (by linarith)]]
      exact Real.sqrt_le_sqrt h1
    have hS : S₀ ≤ 7 / 8 * cA * √(P t) := by
      have h2 : 8 * S₀ / (7 * cA) ≤ √(P t) := by
        have : 0 ≤ 2 * kR + |c0| := by have := abs_nonneg c0; linarith
        linarith
      rw [div_le_iff₀ (by positivity)] at h2
      linarith
    have hsP : √(P t) ≤ P t := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h3 : 1 ≤ 3 / 4 * cA * P t ^ 2 := by
      have h4 : 2 ≤ 7 / 8 * cA * P t := by
        have := mul_le_mul_of_nonneg_left hsP (by positivity : (0 : ℝ) ≤ 7 / 8 * cA)
        linarith
      have h5 : P t ≤ P t ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ cA)
      nlinarith
    exact ⟨hP1, hsq, hS, h3⟩
  -- the strip lies in `[0, 2]` and its points satisfy the distance bounds
  have hstrip : ∀ t ∈ Icc s0 s1, ∀ x, stripCut kL c0 (P t) ≤ x → x ≤ stripCut kR c0 (P t) →
      0 ≤ x ∧ x ≤ 2 ∧ kL * log (P t) - c0 ≤ P t * (x - 1) ∧ P t * (x - 1) ≤ kR * log (P t) - c0 := by
    intro t ht x hxl hxr
    obtain ⟨hP1, hsq, -, -⟩ := hPfacts t ht
    have hP0 : 0 < P t := by linarith
    have hlog0 : 0 ≤ log (P t) := Real.log_nonneg hP1
    have hlog := log_le_two_sqrt hP0
    have hc := abs_nonneg c0
    have h1 : kL * log (P t) - c0 ≤ P t * (x - 1) := by
      unfold stripCut at hxl
      have : (kL * log (P t) - c0) / P t ≤ x - 1 := by linarith
      rw [div_le_iff₀ hP0] at this
      linarith
    have h2 : P t * (x - 1) ≤ kR * log (P t) - c0 := by
      unfold stripCut at hxr
      have : x - 1 ≤ (kR * log (P t) - c0) / P t := by linarith
      rw [le_div_iff₀ hP0] at this
      linarith
    have hsqP : √(P t) * √(P t) = P t := Real.mul_self_sqrt hP0.le
    have hK8 : 0 ≤ 8 * S₀ / (7 * cA) := by positivity
    have h5 : 2 * kR + |c0| + 1 ≤ √(P t) := by linarith
    have h6 : 1 ≤ √(P t) := by linarith
    have hcP : |c0| ≤ P t := by
      have h7 : |c0| ≤ √(P t) := by linarith
      have h8 : √(P t) ≤ P t := by nlinarith
      linarith
    refine ⟨?_, ?_, h1, h2⟩
    · -- `P(x − 1) ≥ −|c₀| ≥ −P`
      have h9 : 0 ≤ kL * log (P t) := mul_nonneg hkL.le hlog0
      have h10 : -(P t) ≤ P t * (x - 1) := by linarith [le_abs_self c0]
      have h11 : 0 ≤ P t * x := by linarith
      exact nonneg_of_mul_nonneg_right h11 hP0
    · -- `P(x − 1) ≤ 2k_R√P + |c₀| ≤ P`
      have h3 : kR * log (P t) ≤ 2 * kR * √(P t) := by
        have := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ kR)
        linarith
      have h4 : 2 * kR * √(P t) + |c0| ≤ P t := by
        have h12 : (2 * kR + |c0| + 1) * √(P t) ≤ √(P t) * √(P t) :=
          mul_le_mul_of_nonneg_right h5 (by linarith)
        nlinarith [abs_nonneg c0]
      have h13 : P t * (x - 1) ≤ P t := by linarith [neg_abs_le c0]
      have h14 : P t * x ≤ P t * 2 := by linarith
      exact le_of_mul_le_mul_left h14 hP0
  -- the clamped scale and the moving cuts
  set cl : ℝ → ℝ := fun t => max s0 (min t s1) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclI : ∀ t, cl t ∈ Icc s0 s1 := fun t =>
    ⟨le_max_left _ _, max_le hs01 (min_le_right _ _)⟩
  have hclid : ∀ t ∈ Icc s0 s1, cl t = t := fun t ht => by
    simp only [hcl, min_eq_left ht.2, max_eq_right ht.1]
  set Pc : ℝ → ℝ := fun t => P (cl t) with hPcdef
  have hPcc : Continuous Pc := hPc.comp_continuous hclc hclI
  have hPcpos : ∀ t, 0 < Pc t := fun t => by
    have := (hPfacts (cl t) (hclI t)).1
    simp only [hPcdef]; linarith
  set ℓ : ℝ → ℝ := fun t => stripCut kL c0 (Pc t) with hℓdef
  set r : ℝ → ℝ := fun t => stripCut kR c0 (Pc t) with hrdef
  have hℓc : Continuous ℓ := by
    simp only [hℓdef, stripCut]
    exact continuous_const.add (((continuous_const.mul
      (hPcc.log fun t => (hPcpos t).ne')).sub continuous_const).div hPcc
        fun t => (hPcpos t).ne')
  have hrc : Continuous r := by
    simp only [hrdef, stripCut]
    exact continuous_const.add (((continuous_const.mul
      (hPcc.log fun t => (hPcpos t).ne')).sub continuous_const).div hPcc
        fun t => (hPcpos t).ne')
  have hℓeq : ∀ t ∈ Icc s0 s1, ℓ t = stripCut kL c0 (P t) := fun t ht => by
    simp only [hℓdef, hPcdef, hclid t ht]
  have hreq : ∀ t ∈ Icc s0 s1, r t = stripCut kR c0 (P t) := fun t ht => by
    simp only [hrdef, hPcdef, hclid t ht]
  have hIoc : ∀ t ∈ Ioc s0 s1, t ∈ Icc s0 s1 := fun t ht => ⟨ht.1.le, ht.2⟩
  -- the absorption
  set A : ℝ → ℝ → ℝ := fun t x => E t x * Real.exp (v t x + QBf ρ (Bf t) (yh t x + v t x))
    with hAdef
  have hAbs : ∀ t ∈ Ioc s0 s1, ∀ x, stripCut kL c0 (P t) < x → x < stripCut kR c0 (P t) →
      cA * P t ^ 2 ≤ A t x := by
    intro t ht x hx1 hx2
    obtain ⟨-, -, -, -, hEb, hvb, hcap⟩ := hFpde t ht x hx1 hx2
    obtain ⟨-, -, -, -, hδ0, hδ1, hB0⟩ := hslow t ht
    have hz : -(ρ * Bf t) ≤ yh t x + v t x := by
      have hρB : 0 < ρ * Bf t := mul_pos (by linarith) hB0
      have : -1 ≤ (yh t x + v t x) / (ρ * Bf t) := by linarith
      rwa [le_div_iff₀ hρB, neg_one_mul] at this
    have hQ := QBf_nonneg hρ hB0 hz
    have hexp : Real.exp (-1) ≤ Real.exp (v t x + QBf ρ (Bf t) (yh t x + v t x)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hE0 : 0 ≤ E t x := le_trans (by positivity) hEb
    calc cA * P t ^ 2 = cE * P t ^ 2 * Real.exp (-1) := by rw [hcAdef]; ring
      _ ≤ E t x * Real.exp (v t x + QBf ρ (Bf t) (yh t x + v t x)) :=
        mul_le_mul hEb hexp (Real.exp_pos _).le hE0
  -- the barrier
  set γ := cA / 4 with hγ
  set W := stripW CF σ γ kL kR c0 A0 β P I with hWdef
  -- the drift bound
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := s0) (b := s1)).exists_bound_of_continuousOn hPc
  have hbB : ∀ t ∈ Ioc s0 s1, ∀ x, ℓ t < x → x < r t → |aeff t * x| ≤ 4 * M := by
    intro t ht x hx1 hx2
    rw [hℓeq t (hIoc t ht)] at hx1
    rw [hreq t (hIoc t ht)] at hx2
    obtain ⟨hx0, hx2', -, -⟩ := hstrip t (hIoc t ht) x hx1.le hx2.le
    obtain ⟨-, -, ha, -⟩ := hslow t ht
    have hP1 := (hPfacts t (hIoc t ht)).1
    have hsP : √(P t) ≤ P t := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hPM : P t ≤ M := le_trans (le_abs_self _) (hM t (hIoc t ht))
    rw [abs_mul, abs_of_nonneg hx0]
    calc |aeff t| * x ≤ 2 * √(P t) * 2 := mul_le_mul ha hx2' hx0 (by positivity)
      _ ≤ 4 * M := by linarith
  -- continuity of the barrier on the closed strip
  have hWc : ContinuousOn (Function.uncurry W)
      {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1} := by
    have hS : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1},
        p.1 ∈ Icc s0 s1 := fun p hp => hp.1
    have hP' : ContinuousOn (fun p : ℝ × ℝ => P p.1)
        {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1} :=
      hPc.comp continuous_fst.continuousOn hS
    have hβ' : ContinuousOn (fun p : ℝ × ℝ => β p.1)
        {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1} :=
      hβc.comp continuous_fst.continuousOn hS
    have hI' : ContinuousOn (fun p : ℝ × ℝ => I p.1)
        {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1} :=
      hIc.comp continuous_fst.continuousOn hS
    have hlog' : ContinuousOn (fun p : ℝ × ℝ => log (P p.1))
        {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1} :=
      hP'.log fun p hp => (by have := (hPfacts p.1 hp.1).1; linarith : (0 : ℝ) < P p.1).ne'
    have hx' : ContinuousOn (fun p : ℝ × ℝ => p.2)
        {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1} :=
      continuous_snd.continuousOn
    have e : Function.uncurry W = fun p : ℝ × ℝ => CF * β p.1 *
        (Real.exp (-(σ * (P p.1 * (p.2 - 1) - kL * log (P p.1) + c0))) +
          Real.exp (-(σ * (kR * log (P p.1) - c0 - P p.1 * (p.2 - 1))))) +
        A0 * Real.exp (-(γ * I p.1)) := by
      funext p; simp only [Function.uncurry, hWdef, stripW, stripDL, stripDR]
    rw [e]
    exact ((continuousOn_const.mul hβ').mul
      (((((hP'.mul (hx'.sub continuousOn_const)).sub (continuousOn_const.mul hlog')).add
        continuousOn_const).const_smul σ |>.neg.rexp).add
        ((((continuousOn_const.mul hlog').sub continuousOn_const).sub
          (hP'.mul (hx'.sub continuousOn_const))).const_smul σ |>.neg.rexp))).add
      (continuousOn_const.mul ((hI'.const_smul γ).neg.rexp))
  -- the region with the clamped cuts is the strip
  have hreg : {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1} =
      {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ stripCut kL c0 (P p.1) ≤ p.2 ∧
        p.2 ≤ stripCut kR c0 (P p.1)} := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, hℓeq p.1 h1 ▸ h2, hreq p.1 h1 ▸ h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, (hℓeq p.1 h1).symm ▸ h2, (hreq p.1 h1).symm ▸ h3⟩
  -- the derivatives of the barrier
  have hWx : ∀ t y, HasDerivAt (W t) (CF * β t * (-(σ * P t) *
      Real.exp (-(σ * stripDL kL c0 (P t) y)) + σ * P t *
        Real.exp (-(σ * stripDR kR c0 (P t) y)))) y :=
    fun t y => stripW_x CF σ γ kL kR c0 A0 β P I t y
  have hWxfun : ∀ t, deriv (W t) = fun y => CF * β t * (-(σ * P t) *
      Real.exp (-(σ * stripDL kL c0 (P t) y)) + σ * P t *
        Real.exp (-(σ * stripDR kR c0 (P t) y))) := fun t => funext fun y => (hWx t y).deriv
  have hWxx : ∀ t y, HasDerivAt (deriv (W t)) (CF * β t * (σ ^ 2 * P t ^ 2) *
      (Real.exp (-(σ * stripDL kL c0 (P t) y)) + Real.exp (-(σ * stripDR kR c0 (P t) y)))) y := by
    intro t y; rw [hWxfun t]; exact stripW_xx CF σ γ kL kR c0 A0 β P I t y
  have hWt : ∀ t ∈ Ioc s0 s1, ∀ x, HasDerivAt (fun s => W s x)
      (CF * β t * (e t - σ * (Pd t / P t * (P t * (x - 1) - kL))) *
          Real.exp (-(σ * stripDL kL c0 (P t) x)) +
        CF * β t * (e t - σ * (Pd t / P t * (kR - P t * (x - 1)))) *
          Real.exp (-(σ * stripDR kR c0 (P t) x)) +
        A0 * (-(γ * P t ^ 2)) * Real.exp (-(γ * I t))) t := by
    intro t ht x
    have hP0 : 0 < P t := by have := (hPfacts t (hIoc t ht)).1; linarith
    exact stripW_t (hPd t ht).1 hP0 (hβd t ht) (hId t ht)
  -- the comparison
  have key := semilinear_comparison_interval (t₀ := s0) (t₁ := s1) (L := 1) (D := 1)
    (B := 4 * M) hℓc hrc (w₁ := F) (w₂ := W) (d := fun _ _ => ν) (b := fun t x => aeff t * x)
    (f := fun t x w => (ε t - A t x) * w) (hreg ▸ hFc) hWc
    (fun t ht x hx1 hx2 => (hFpde t ht x (hℓeq t (hIoc t ht) ▸ hx1)
      (hreq t (hIoc t ht) ▸ hx2)).1)
    (fun t ht x _ _ => (hWt t ht x).differentiableAt)
    (fun t ht x hx1 hx2 => (hFpde t ht x (hℓeq t (hIoc t ht) ▸ hx1)
      (hreq t (hIoc t ht) ▸ hx2)).2.1)
    (fun t _ x _ _ => (hWx t x).differentiableAt)
    (fun t ht x hx1 hx2 => (hFpde t ht x (hℓeq t (hIoc t ht) ▸ hx1)
      (hreq t (hIoc t ht) ▸ hx2)).2.2.1)
    (fun t _ x _ _ => (hWxx t x).differentiableAt)
    (fun t _ x _ _ => ⟨hν0.le, hν1⟩) hbB ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht x hx1 hx2
    exact key t ht x ((hℓeq t ht).symm ▸ hx1) ((hreq t ht).symm ▸ hx2)
  · -- the actual fuel is a solution
    intro t ht x hx1 hx2
    have h := (hFpde t ht x (hℓeq t (hIoc t ht) ▸ hx1) (hreq t (hIoc t ht) ▸ hx2)).2.2.2.1
    rw [h]
    linarith
  · -- the barrier is a supersolution
    intro t ht x hx1 hx2
    have hx1' : stripCut kL c0 (P t) < x := hℓeq t (hIoc t ht) ▸ hx1
    have hx2' : x < stripCut kR c0 (P t) := hreq t (hIoc t ht) ▸ hx2
    obtain ⟨hx0, hx2'', hxL, hxR⟩ := hstrip t (hIoc t ht) x hx1'.le hx2'.le
    obtain ⟨hP1, -, hS, hε34⟩ := hPfacts t (hIoc t ht)
    obtain ⟨he0, he1, ha, hε1, -, -, -⟩ := hslow t ht
    have hPdb := (hPd t ht).2
    have hadvL := (strip_adverse (k := kL) hσ hCl hkL.le hkLR.le hcA hP1 hS hPdb he0 he1 ha hε1
      hx0 hx2'' (Or.inl rfl) hxL hxR).1
    have hadvR := (strip_adverse (k := kR) hσ hCl hkL.le hkLR.le hcA hP1 hS hPdb he0 he1 ha hε1
      hx0 hx2'' (Or.inr rfl) hxL hxR).2
    have hε' : |ε t| ≤ 3 / 4 * cA * P t ^ 2 := le_trans hε1 hε34
    have hsup := stripW_super (CF := CF) (β := β t) (e := e t) (σ := σ) (P := P t) (Pd := Pd t)
      (x := x) (aeff := aeff t) (ε := ε t) (A := A t x) (ν := ν) (γ := γ) (cA := cA) (A0 := A0)
      (eL := Real.exp (-(σ * stripDL kL c0 (P t) x)))
      (eR := Real.exp (-(σ * stripDR kR c0 (P t) x)))
      (eT := Real.exp (-(γ * I t)))
      (dLs := Pd t / P t * (P t * (x - 1) - kL)) (dRs := Pd t / P t * (kR - P t * (x - 1)))
      (mul_nonneg hCF (hβ0 t (hIoc t ht)).le) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
      hA0 (hAbs t ht x hx1' hx2') (by rw [hcAdef]; exact hνσ) rfl hadvL hadvR hε'
    rw [(hWt t ht x).deriv, (hWxx t x).deriv, hWxfun t]
    have e1 : W t x = CF * β t * (Real.exp (-(σ * stripDL kL c0 (P t) x)) +
        Real.exp (-(σ * stripDR kR c0 (P t) x))) + A0 * Real.exp (-(γ * I t)) := rfl
    rw [e1]
    exact hsup
  · -- one-sided Lipschitz bound of the reaction
    intro t ht x hx1 hx2 hlt
    have hx1' : stripCut kL c0 (P t) < x := hℓeq t (hIoc t ht) ▸ hx1
    have hx2' : x < stripCut kR c0 (P t) := hreq t (hIoc t ht) ▸ hx2
    have hA0' : 0 ≤ A t x := le_trans (by positivity) (hAbs t ht x hx1' hx2')
    obtain ⟨-, -, -, hε1, -, -, -⟩ := hslow t ht
    have hd : 0 ≤ F t x - W t x := by linarith
    have h1 : (ε t - A t x) * (F t x - W t x) ≤ |ε t| * (F t x - W t x) := by
      apply mul_le_mul_of_nonneg_right _ hd
      linarith [le_abs_self (ε t)]
    have h2 : |ε t| * (F t x - W t x) ≤ 1 * (F t x - W t x) :=
      mul_le_mul_of_nonneg_right hε1 hd
    linarith [show (ε t - A t x) * F t x - (ε t - A t x) * W t x =
      (ε t - A t x) * (F t x - W t x) by ring]
  · -- the initial comparison
    intro x hx1 hx2
    have hs0 : s0 ∈ Icc s0 s1 := ⟨le_rfl, hs01⟩
    have h := hFinit x (hℓeq s0 hs0 ▸ hx1) (hreq s0 hs0 ▸ hx2)
    have e1 : W s0 x = CF * β s0 * (Real.exp (-(σ * stripDL kL c0 (P s0) x)) +
        Real.exp (-(σ * stripDR kR c0 (P s0) x))) + A0 * Real.exp (-(γ * I s0)) := rfl
    rw [e1, hI0, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact h
  · -- the left boundary: `d_L = 0`
    intro t ht hlr
    have hP0 : 0 < P t := by have := (hPfacts t ht).1; linarith
    rw [hℓeq t ht] at hlr ⊢
    rw [hreq t ht] at hlr
    have hcap := (hFcap t ht (stripCut kL c0 (P t)) le_rfl hlr).2
    have e1 : W t (stripCut kL c0 (P t)) = CF * β t *
        (Real.exp (-(σ * stripDL kL c0 (P t) (stripCut kL c0 (P t)))) +
          Real.exp (-(σ * stripDR kR c0 (P t) (stripCut kL c0 (P t))))) +
        A0 * Real.exp (-(γ * I t)) := rfl
    rw [e1, stripDL_at_cut hP0.ne', mul_zero, neg_zero, Real.exp_zero]
    have h1 : 0 ≤ CF * β t * Real.exp (-(σ * stripDR kR c0 (P t) (stripCut kL c0 (P t)))) :=
      mul_nonneg (mul_nonneg hCF (hβ0 t ht).le) (Real.exp_pos _).le
    have h2 : 0 ≤ A0 * Real.exp (-(γ * I t)) := mul_nonneg hA0 (Real.exp_pos _).le
    nlinarith
  · -- the right boundary: `d_R = 0`
    intro t ht hlr
    have hP0 : 0 < P t := by have := (hPfacts t ht).1; linarith
    rw [hreq t ht] at hlr ⊢
    rw [hℓeq t ht] at hlr
    have hcap := (hFcap t ht (stripCut kR c0 (P t)) hlr le_rfl).2
    have e1 : W t (stripCut kR c0 (P t)) = CF * β t *
        (Real.exp (-(σ * stripDL kL c0 (P t) (stripCut kR c0 (P t)))) +
          Real.exp (-(σ * stripDR kR c0 (P t) (stripCut kR c0 (P t))))) +
        A0 * Real.exp (-(γ * I t)) := rfl
    rw [e1, stripDR_at_cut hP0.ne', mul_zero, neg_zero, Real.exp_zero]
    have h1 : 0 ≤ CF * β t * Real.exp (-(σ * stripDL kL c0 (P t) (stripCut kR c0 (P t)))) :=
      mul_nonneg (mul_nonneg hCF (hβ0 t ht).le) (Real.exp_pos _).le
    have h2 : 0 ≤ A0 * Real.exp (-(γ * I t)) := mul_nonneg hA0 (Real.exp_pos _).le
    nlinarith

end ThermoBlowup
