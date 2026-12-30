/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Theorem `rawprepv5:theorem`: the abstract regional assembly

A fixed-time real-analysis lemma behind the proof of Theorem `rawprepv5:theorem` ("The actual cutoff
raw dilation is prepared").  Let `G = (G_u, G_v)` be measurable on `[0, ∞)` and suppose

* on the cold interval `[0, ζ]`: `|G| ≤ M P Δ` pointwise, and the three cold integral bounds
  (`‖G‖_{L²(m₁)} ≤ M√P Δ`, `∫ m_ν|G_u| ≤ M μ P Δ`, `‖G_u‖_{L²(m_ν)} ≤ M√μ P Δ`);
* on the strip and hot collar `(ζ, c]` (`1 ≤ c ≤ 3`): `|G| ≤ M P Δ`, with the endpoint weights
  `m₁(ζ) ≤ M/P`, `m_ν(ζ) ≤ Mμ`;
* on the hot region `(c, X]`: `|G_u| ≤ M Δ P^{−H−1}(1 + x)^{7/2}`, `|G_v| ≤ M Δ (1 + x)^{5/2}`;
* beyond the prepared cut `x_p`: the same fuel bound; and `G = 0` beyond `X`.

Then (`rawprep_assembly`) all the Gaussian integrals converge and, with a constant `C_q`
depending only on `q`: the bounds `(rawprepv5:ordinary)`, `(rawprepv5:natural)`, the envelope
`(rawprepv5:envelope)` and the fuel tail of the prepared norm for `g = G/(PΔ)`, and the weighted
common norm `‖(1 + x)^q g‖_{X²} ≤ C_q M²/√P`.

The proof splits `(0, ∞)` into `(0, ζ] ∪ (ζ, c] ∪ (c, ∞)` (`integral_three_regions`) and uses the
Gaussian tail moments `tail_poly_gw_le`.
-/
import ThermoBlowup.PreparedFamily
import ThermoBlowup.GeomVariation

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### The moment constants and the three-region integral bound -/

/-- The moment constant `∫₀^∞ (1 + x)^k e^{−x²/2} dx`. -/
noncomputable def momC (k : ℕ) : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ k * gw 1 x

lemma momC_nonneg (k : ℕ) : 0 ≤ momC k :=
  setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [show (0 : ℝ) < x from hx]) _) (gw_pos _ _).le

/-- `gw` is nonincreasing in `x ≥ 0`. -/
lemma gw_anti_of_nonneg {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hxy : x ≤ y) :
    gw a y ≤ gw a x := by
  unfold gw
  apply Real.exp_le_exp.mpr
  have h1 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  linarith

/-- For `y ≥ 1` and a real exponent `θ ≤ 4`, `y^θ ≤ y⁴`. -/
lemma rpow_le_pow_four {y θ : ℝ} (hy : 1 ≤ y) (hθ : θ ≤ 4) : y ^ θ ≤ y ^ 4 := by
  have h := Real.rpow_le_rpow_of_exponent_le hy hθ
  have e : y ^ (4 : ℝ) = y ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e] at h
  exact h

/-- `(y^{7/2})² = y⁷` for `y ≥ 0`. -/
lemma rpow_seven_halves_sq {y : ℝ} (hy : 0 ≤ y) : (y ^ (7 / 2 : ℝ)) ^ 2 = y ^ 7 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  rw [show (7 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `(y^{5/2})² = y⁵` for `y ≥ 0`. -/
lemma rpow_five_halves_sq {y : ℝ} (hy : 0 ≤ y) : (y ^ (5 / 2 : ℝ)) ^ 2 = y ^ 5 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  rw [show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **The three-region bound** for the integral over `(0, ∞)` of a nonnegative measurable
function: an integral bound on `[0, ζ]`, a pointwise bound on `(ζ, c]`, a dominating integrable
function on `(c, X]`, and zero beyond `X`. -/
lemma integral_three_regions {F φ : ℝ → ℝ} {ζ c X A₁ c₂ A₃ : ℝ} (hζ : 0 ≤ ζ) (hζc : ζ ≤ c)
    (hcX : c ≤ X) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (h1i : IntegrableOn F (Icc 0 ζ)) (h1 : ∫ x in Icc 0 ζ, F x ≤ A₁)
    (h2 : ∀ x ∈ Ioc ζ c, F x ≤ c₂)
    (h3 : ∀ x ∈ Ioc c X, F x ≤ φ x) (hφ0 : ∀ x, c < x → 0 ≤ φ x) (hφi : IntegrableOn φ (Ioi c))
    (hφ : ∫ x in Ioi c, φ x ≤ A₃) (h4 : ∀ x, X < x → F x = 0) :
    IntegrableOn F (Ioi 0) ∧ ∫ x in Ioi 0, F x ≤ A₁ + c₂ * (c - ζ) + A₃ := by
  have i1 : IntegrableOn F (Ioc 0 ζ) := h1i.mono_set Ioc_subset_Icc_self
  have i2 : IntegrableOn F (Ioc ζ c) := by
    refine Measure.integrableOn_of_bounded (M := c₂) (by simp [Real.volume_Ioc])
      hFm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]
    exact h2 x hx
  have i3 : IntegrableOn F (Ioc c X) := by
    refine Integrable.mono' (hφi.mono_set Ioc_subset_Ioi_self) hFm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]
    exact h3 x hx
  have i4 : IntegrableOn F (Ioi X) := by
    have h0 : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi X) := integrableOn_zero
    exact h0.congr_fun (fun x hx => (h4 x hx).symm) measurableSet_Ioi
  have i34 : IntegrableOn F (Ioi c) := by
    rw [← Ioc_union_Ioi_eq_Ioi hcX]; exact i3.union i4
  have i234 : IntegrableOn F (Ioi ζ) := by
    rw [← Ioc_union_Ioi_eq_Ioi hζc]; exact i2.union i34
  have i1234 : IntegrableOn F (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hζ]; exact i1.union i234
  refine ⟨i1234, ?_⟩
  have hdisj : ∀ p r : ℝ, Disjoint (Ioc p r) (Ioi r) := fun p r =>
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1.2 hx2
  have e1 : ∫ x in Ioi 0, F x = (∫ x in Ioc 0 ζ, F x) + ∫ x in Ioi ζ, F x := by
    rw [← Ioc_union_Ioi_eq_Ioi hζ]
    exact setIntegral_union (hdisj 0 ζ) measurableSet_Ioi i1 i234
  have e2 : ∫ x in Ioi ζ, F x = (∫ x in Ioc ζ c, F x) + ∫ x in Ioi c, F x := by
    rw [← Ioc_union_Ioi_eq_Ioi hζc]
    exact setIntegral_union (hdisj ζ c) measurableSet_Ioi i2 i34
  have e3 : ∫ x in Ioi c, F x = (∫ x in Ioc c X, F x) + ∫ x in Ioi X, F x := by
    rw [← Ioc_union_Ioi_eq_Ioi hcX]
    exact setIntegral_union (hdisj c X) measurableSet_Ioi i3 i4
  have b1 : ∫ x in Ioc 0 ζ, F x ≤ A₁ := by
    rw [← integral_Icc_eq_integral_Ioc]; exact h1
  have b2 : ∫ x in Ioc ζ c, F x ≤ c₂ * (c - ζ) := by
    have hc : IntegrableOn (fun _ : ℝ => c₂) (Ioc ζ c) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    have h := setIntegral_mono_on i2 hc measurableSet_Ioc h2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hζc, smul_eq_mul] at h
    linarith
  have b3 : ∫ x in Ioc c X, F x ≤ A₃ := by
    have h := setIntegral_mono_on i3 (hφi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc h3
    have h' : ∫ x in Ioc c X, φ x ≤ ∫ x in Ioi c, φ x :=
      setIntegral_mono_set hφi
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => hφ0 x hx))
        (Eventually.of_forall fun x hx => Ioc_subset_Ioi_self hx)
    linarith
  have b4 : ∫ x in Ioi X, F x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => h4 x hx
  rw [e1, e2, e3, b4]
  linarith

/-- The Gaussian tail moment beyond `c ≥ 1` in terms of `e^{−b/2}`. -/
lemma tail_moment_le {b c : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ c) (k : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ k * gw b x) (Ioi c) ∧
    ∫ x in Ioi c, (1 + x) ^ k * gw b x ≤ Real.exp (1 / 2) * Real.exp (-(b / 2)) * momC k := by
  obtain ⟨h1, h2⟩ := tail_poly_gw_le hb hc k
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [← Real.exp_add]
  unfold momC
  congr 2
  ring


/-! ### The regional bounds for the Gaussian integrals of the cut-off dilation field -/

/-- The constant of the weighted three-region bound. -/
noncomputable def rawK (k : ℕ) : ℝ :=
  4 ^ k + 6 * 16 ^ k + 2 * Real.exp (1 / 2) * momC (2 * k + 7)

lemma rawK_pos (k : ℕ) : 0 < rawK k := by
  unfold rawK
  have := momC_nonneg (2 * k + 7)
  positivity

lemma sq_le_of_abs_le {g b : ℝ} (h : |g| ≤ b) : g ^ 2 ≤ b ^ 2 := by
  have := pow_le_pow_left₀ (abs_nonneg g) h 2
  rwa [sq_abs] at this

lemma gw_le_one_of_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : gw a x ≤ 1 := by
  unfold gw
  apply Real.exp_le_one_iff.mpr
  have := mul_nonneg ha (sq_nonneg x)
  linarith

set_option maxHeartbeats 1600000 in
/-- **The weighted common Gaussian integral** of a field `(G_u, G_v)` with the regional bounds of
the cut-off raw dilation: `∫₀^∞ (1 + x)^{2k}(G_u² + G_v²)e^{−ax²/2} ≤ K_k M³PΔ²`. -/
lemma weighted_three_regions (k : ℕ) {a P Δ M ζ c X H : ℝ} {Gu Gv : ℝ → ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hΔ : 0 < Δ) (hM : 1 ≤ M) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hc1 : 1 ≤ c) (hc3 : c ≤ 3) (hcX : c ≤ X) (hH : 0 ≤ H)
    (hGum : Measurable Gu) (hGvm : Measurable Gv)
    (hcold : ∀ x ∈ Icc 0 ζ, |Gu x| ≤ M * P * Δ ∧ |Gv x| ≤ M * P * Δ)
    (hcoldI : (∫ x in Icc 0 ζ, (Gu x ^ 2 + Gv x ^ 2) * gw a x) ≤ (M * √P * Δ) ^ 2)
    (hmid : ∀ x ∈ Ioc ζ c, |Gu x| ≤ M * P * Δ ∧ |Gv x| ≤ M * P * Δ)
    (hgw : gw a ζ ≤ M / P)
    (hfar : ∀ x ∈ Ioc c X, |Gu x| ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) ∧
      |Gv x| ≤ M * Δ * (1 + x) ^ (5 / 2 : ℝ))
    (hzero : ∀ x, X < x → Gu x = 0 ∧ Gv x = 0)
    (hexp : Real.exp (-(a / 2)) ≤ M / P) :
    IntegrableOn (fun x => (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x) (Ioi 0) ∧
    ∫ x in Ioi 0, (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x ≤
      rawK k * M ^ 3 * P * Δ ^ 2 := by
  have ha0 : 0 ≤ a := by linarith
  have hP0 : 0 < P := by linarith
  have hM0 : 0 < M := by linarith
  have hB : 0 ≤ M * P * Δ := by positivity
  have hFm : Measurable (fun x => (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x) :=
    (((measurable_const.add measurable_id).pow_const _).mul
      ((hGum.pow_const 2).add (hGvm.pow_const 2))).mul (continuous_gw a).measurable
  have hpow0 : ∀ x : ℝ, 0 ≤ (1 + x) ^ (2 * k) := fun x => by rw [pow_mul]; positivity
  have hF0 : ∀ x, 0 ≤ (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x := fun x =>
    mul_nonneg (mul_nonneg (hpow0 x) (by positivity)) (gw_pos _ _).le
  have hG2 : Measurable (fun x => (Gu x ^ 2 + Gv x ^ 2) * gw a x) :=
    ((hGum.pow_const 2).add (hGvm.pow_const 2)).mul (continuous_gw a).measurable
  -- the cold region
  have hcoldint : IntegrableOn (fun x => (Gu x ^ 2 + Gv x ^ 2) * gw a x) (Icc 0 ζ) := by
    refine Measure.integrableOn_of_bounded (M := 2 * (M * P * Δ) ^ 2) (by simp [Real.volume_Icc])
      hG2.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx => ?_)
    obtain ⟨h1, h2⟩ := hcold x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (gw_pos _ _).le)]
    have h3 := sq_le_of_abs_le h1
    have h4 := sq_le_of_abs_le h2
    calc (Gu x ^ 2 + Gv x ^ 2) * gw a x ≤ (Gu x ^ 2 + Gv x ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (gw_le_one_of_nonneg ha0 x) (by positivity)
      _ ≤ 2 * (M * P * Δ) ^ 2 := by linarith
  have hFcold : ∀ x ∈ Icc 0 ζ, (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x ≤
      4 ^ k * ((Gu x ^ 2 + Gv x ^ 2) * gw a x) := by
    intro x hx
    have h1 : (1 + x) ^ (2 * k) ≤ 4 ^ k := by
      rw [pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [hx.1, hx.2]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity) (gw_pos _ _).le)
  have h1i : IntegrableOn (fun x => (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x)
      (Icc 0 ζ) := by
    refine Integrable.mono' (hcoldint.const_mul (4 ^ k)) hFm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]
    exact hFcold x hx
  have h1 : ∫ x in Icc 0 ζ, (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x ≤
      4 ^ k * (M * √P * Δ) ^ 2 := by
    have h := setIntegral_mono_on h1i (hcoldint.const_mul (4 ^ k)) measurableSet_Icc hFcold
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hcoldI (by positivity))
  -- the middle region
  have h2 : ∀ x ∈ Ioc ζ c, (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x ≤
      16 ^ k * (2 * (M * P * Δ) ^ 2) * (M / P) := by
    intro x hx
    obtain ⟨g1, g2⟩ := hmid x hx
    have hx0 : 0 ≤ x := le_trans hζ0 hx.1.le
    have h1 : (1 + x) ^ (2 * k) ≤ 16 ^ k := by
      rw [pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [hx.2]
    have h3 : gw a x ≤ M / P := (gw_anti_of_nonneg ha0 hζ0 hx.1.le).trans hgw
    have h4 : Gu x ^ 2 + Gv x ^ 2 ≤ 2 * (M * P * Δ) ^ 2 := by
      have := sq_le_of_abs_le g1
      have := sq_le_of_abs_le g2
      linarith
    exact mul_le_mul (mul_le_mul h1 h4 (by positivity) (by positivity)) h3 (gw_pos _ _).le
      (by positivity)
  -- the far region
  obtain ⟨ti, tb⟩ := tail_moment_le ha hc1 (2 * k + 7)
  have hφi : IntegrableOn (fun x => 2 * M ^ 2 * Δ ^ 2 * ((1 + x) ^ (2 * k + 7) * gw a x))
      (Ioi c) := ti.const_mul _
  have hφ0 : ∀ x, c < x → 0 ≤ 2 * M ^ 2 * Δ ^ 2 * ((1 + x) ^ (2 * k + 7) * gw a x) :=
    fun x hx => mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (by linarith) _) (gw_pos _ _).le)
  have h3 : ∀ x ∈ Ioc c X, (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x ≤
      2 * M ^ 2 * Δ ^ 2 * ((1 + x) ^ (2 * k + 7) * gw a x) := by
    intro x hx
    obtain ⟨g1, g2⟩ := hfar x hx
    have hx1 : 1 ≤ 1 + x := by linarith [hx.1]
    have hy0 : (0 : ℝ) ≤ 1 + x := by linarith
    have hPH : P ^ (-H - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
    have hPH0 : 0 ≤ P ^ (-H - 1) := Real.rpow_nonneg hP0.le _
    have h7 : 0 ≤ (1 + x) ^ (7 / 2 : ℝ) := Real.rpow_nonneg hy0 _
    have hu : Gu x ^ 2 ≤ M ^ 2 * Δ ^ 2 * (1 + x) ^ 7 := by
      have hb : |Gu x| ≤ M * Δ * (1 + x) ^ (7 / 2 : ℝ) := by
        refine g1.trans ?_
        have h8 : M * Δ * P ^ (-H - 1) ≤ M * Δ * 1 :=
          mul_le_mul_of_nonneg_left hPH (by positivity)
        have := mul_le_mul_of_nonneg_right h8 h7
        linarith
      calc Gu x ^ 2 ≤ (M * Δ * (1 + x) ^ (7 / 2 : ℝ)) ^ 2 := sq_le_of_abs_le hb
        _ = M ^ 2 * Δ ^ 2 * (1 + x) ^ 7 := by rw [mul_pow, mul_pow, rpow_seven_halves_sq hy0]
    have hv : Gv x ^ 2 ≤ M ^ 2 * Δ ^ 2 * (1 + x) ^ 7 := by
      calc Gv x ^ 2 ≤ (M * Δ * (1 + x) ^ (5 / 2 : ℝ)) ^ 2 := sq_le_of_abs_le g2
        _ = M ^ 2 * Δ ^ 2 * (1 + x) ^ 5 := by rw [mul_pow, mul_pow, rpow_five_halves_sq hy0]
        _ ≤ M ^ 2 * Δ ^ 2 * (1 + x) ^ 7 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by norm_num)) (by positivity)
    have h5 : (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) ≤
        (1 + x) ^ (2 * k) * (2 * (M ^ 2 * Δ ^ 2 * (1 + x) ^ 7)) :=
      mul_le_mul_of_nonneg_left (by linarith) (hpow0 x)
    calc (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x
        ≤ (1 + x) ^ (2 * k) * (2 * (M ^ 2 * Δ ^ 2 * (1 + x) ^ 7)) * gw a x :=
          mul_le_mul_of_nonneg_right h5 (gw_pos _ _).le
      _ = 2 * M ^ 2 * Δ ^ 2 * ((1 + x) ^ (2 * k + 7) * gw a x) := by rw [pow_add]; ring
  have hφb : ∫ x in Ioi c, 2 * M ^ 2 * Δ ^ 2 * ((1 + x) ^ (2 * k + 7) * gw a x) ≤
      2 * M ^ 2 * Δ ^ 2 * (Real.exp (1 / 2) * (M / P) * momC (2 * k + 7)) := by
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine tb.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le) (momC_nonneg _)
  have h4 : ∀ x, X < x → (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x = 0 := fun x hx => by
    obtain ⟨z1, z2⟩ := hzero x hx
    rw [z1, z2]; ring
  obtain ⟨hint, hbound⟩ := integral_three_regions hζ0 (hζ1.trans hc1) hcX hFm hF0 h1i h1 h2 h3
    hφ0 hφi hφb h4
  refine ⟨hint, hbound.trans ?_⟩
  have hsqP : (M * √P * Δ) ^ 2 = M ^ 2 * P * Δ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hP0.le]
  have hcz : c - ζ ≤ 3 := by linarith
  have e2 : 16 ^ k * (2 * (M * P * Δ) ^ 2) * (M / P) = 2 * 16 ^ k * (M ^ 3 * P * Δ ^ 2) := by
    field_simp
  have e3 : 2 * M ^ 2 * Δ ^ 2 * (Real.exp (1 / 2) * (M / P) * momC (2 * k + 7)) =
      2 * Real.exp (1 / 2) * momC (2 * k + 7) * (M ^ 3 * Δ ^ 2 / P) := by
    field_simp
  have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have hT : 0 ≤ M ^ 3 * P * Δ ^ 2 := by positivity
  have t1 : 4 ^ k * (M * √P * Δ) ^ 2 ≤ 4 ^ k * (M ^ 3 * P * Δ ^ 2) := by
    rw [hsqP]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM23 hP0.le) (by positivity)
  have t2 : 16 ^ k * (2 * (M * P * Δ) ^ 2) * (M / P) * (c - ζ) ≤
      6 * 16 ^ k * (M ^ 3 * P * Δ ^ 2) := by
    rw [e2]
    have := mul_le_mul_of_nonneg_left hcz
      (by positivity : (0 : ℝ) ≤ 2 * 16 ^ k * (M ^ 3 * P * Δ ^ 2))
    linarith
  have t3 : 2 * M ^ 2 * Δ ^ 2 * (Real.exp (1 / 2) * (M / P) * momC (2 * k + 7)) ≤
      2 * Real.exp (1 / 2) * momC (2 * k + 7) * (M ^ 3 * P * Δ ^ 2) := by
    rw [e3]
    have hmc := momC_nonneg (2 * k + 7)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ hP0]
    have h9 : M ^ 3 * Δ ^ 2 * 1 ≤ M ^ 3 * Δ ^ 2 * (P * P) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have eK : rawK k * M ^ 3 * P * Δ ^ 2 = 4 ^ k * (M ^ 3 * P * Δ ^ 2) +
      6 * 16 ^ k * (M ^ 3 * P * Δ ^ 2) +
      2 * Real.exp (1 / 2) * momC (2 * k + 7) * (M ^ 3 * P * Δ ^ 2) := by
    unfold rawK; ring
  rw [eK]
  linarith

set_option maxHeartbeats 1600000 in
/-- **The natural mass and the natural `L²` integral** of the fuel component with the regional
bounds of the cut-off raw dilation. -/
lemma natural_three_regions {a P Δ μ ν M ζ c X H : ℝ} {Gu : ℝ → ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hΔ : 0 < Δ) (hμ : 0 < μ) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hM : 1 ≤ M)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hc1 : 1 ≤ c) (hc3 : c ≤ 3) (hcX : c ≤ X) (hH : 0 ≤ H)
    (hGum : Measurable Gu)
    (hcold : ∀ x ∈ Icc 0 ζ, |Gu x| ≤ M * P * Δ)
    (hcoldI2 : (∫ x in Icc 0 ζ, |Gu x| * gw (a / ν) x) ≤ M * μ * P * Δ)
    (hcoldI3 : (∫ x in Icc 0 ζ, Gu x ^ 2 * gw (a / ν) x) ≤ (M * √μ * P * Δ) ^ 2)
    (hmid : ∀ x ∈ Ioc ζ c, |Gu x| ≤ M * P * Δ)
    (hgwν : gw (a / ν) ζ ≤ M * μ)
    (hfar : ∀ x ∈ Ioc c X, |Gu x| ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ))
    (hzero : ∀ x, X < x → Gu x = 0)
    (hexpν : Real.exp (-(a / (2 * ν))) ≤ μ) :
    (IntegrableOn (fun x => |Gu x| * gw (a / ν) x) (Ioi 0) ∧
      ∫ x in Ioi 0, |Gu x| * gw (a / ν) x ≤
        (4 + Real.exp (1 / 2) * momC 4) * M ^ 2 * μ * P * Δ) ∧
    (IntegrableOn (fun x => Gu x ^ 2 * gw (a / ν) x) (Ioi 0) ∧
      ∫ x in Ioi 0, Gu x ^ 2 * gw (a / ν) x ≤
        (4 + Real.exp (1 / 2) * momC 7) * M ^ 3 * μ * P ^ 2 * Δ ^ 2) := by
  have ha0 : 0 ≤ a := by linarith
  have hP0 : 0 < P := by linarith
  have hM0 : 0 < M := by linarith
  have hB : 0 ≤ M * P * Δ := by positivity
  have haν0 : 0 ≤ a / ν := by positivity
  have haν1 : 1 ≤ a / ν := by
    rw [le_div_iff₀ hν0]; linarith
  have hexpν' : Real.exp (-(a / ν / 2)) ≤ μ := by
    have e : -(a / ν / 2) = -(a / (2 * ν)) := by field_simp
    rw [e]; exact hexpν
  have hcz : c - ζ ≤ 3 := by linarith
  have hcz0 : 0 ≤ c - ζ := by linarith
  have hM12 : M ≤ M ^ 2 := by nlinarith
  have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have hfar' : ∀ x ∈ Ioc c X, |Gu x| ≤ M * Δ * (1 + x) ^ (7 / 2 : ℝ) := by
    intro x hx
    have hy0 : (0 : ℝ) ≤ 1 + x := by linarith [hx.1]
    have hPH : P ^ (-H - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
    have h7 : 0 ≤ (1 + x) ^ (7 / 2 : ℝ) := Real.rpow_nonneg hy0 _
    refine (hfar x hx).trans ?_
    have h8 : M * Δ * P ^ (-H - 1) ≤ M * Δ * 1 := mul_le_mul_of_nonneg_left hPH (by positivity)
    have := mul_le_mul_of_nonneg_right h8 h7
    linarith
  constructor
  · -- the mass
    have hFm : Measurable (fun x => |Gu x| * gw (a / ν) x) :=
      (continuous_abs.measurable.comp hGum).mul (continuous_gw _).measurable
    have hF0 : ∀ x, 0 ≤ |Gu x| * gw (a / ν) x := fun x =>
      mul_nonneg (abs_nonneg _) (gw_pos _ _).le
    have h1i : IntegrableOn (fun x => |Gu x| * gw (a / ν) x) (Icc 0 ζ) := by
      refine Measure.integrableOn_of_bounded (M := M * P * Δ) (by simp [Real.volume_Icc])
        hFm.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]
      calc |Gu x| * gw (a / ν) x ≤ M * P * Δ * 1 :=
            mul_le_mul (hcold x hx) (gw_le_one_of_nonneg haν0 x) (gw_pos _ _).le hB
        _ = M * P * Δ := mul_one _
    have h2 : ∀ x ∈ Ioc ζ c, |Gu x| * gw (a / ν) x ≤ M * P * Δ * (M * μ) := fun x hx =>
      mul_le_mul (hmid x hx) ((gw_anti_of_nonneg haν0 hζ0 hx.1.le).trans hgwν) (gw_pos _ _).le hB
    obtain ⟨ti, tb⟩ := tail_moment_le haν1 hc1 4
    have hφi : IntegrableOn (fun x => M * Δ * ((1 + x) ^ 4 * gw (a / ν) x)) (Ioi c) :=
      ti.const_mul _
    have hφ0 : ∀ x, c < x → 0 ≤ M * Δ * ((1 + x) ^ 4 * gw (a / ν) x) := fun x _ =>
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (gw_pos _ _).le)
    have h3 : ∀ x ∈ Ioc c X, |Gu x| * gw (a / ν) x ≤ M * Δ * ((1 + x) ^ 4 * gw (a / ν) x) := by
      intro x hx
      have hx1 : 1 ≤ 1 + x := by linarith [hx.1]
      have h4 : (1 + x) ^ (7 / 2 : ℝ) ≤ (1 + x) ^ 4 := rpow_le_pow_four hx1 (by norm_num)
      have h5 : |Gu x| ≤ M * Δ * (1 + x) ^ 4 :=
        (hfar' x hx).trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      calc |Gu x| * gw (a / ν) x ≤ M * Δ * (1 + x) ^ 4 * gw (a / ν) x :=
            mul_le_mul_of_nonneg_right h5 (gw_pos _ _).le
        _ = M * Δ * ((1 + x) ^ 4 * gw (a / ν) x) := by ring
    have hφb : ∫ x in Ioi c, M * Δ * ((1 + x) ^ 4 * gw (a / ν) x) ≤
        M * Δ * (Real.exp (1 / 2) * μ * momC 4) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine tb.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexpν' (Real.exp_pos _).le) (momC_nonneg _)
    have h4 : ∀ x, X < x → |Gu x| * gw (a / ν) x = 0 := fun x hx => by
      rw [hzero x hx]; simp
    obtain ⟨hint, hbound⟩ := integral_three_regions hζ0 (hζ1.trans hc1) hcX hFm hF0 h1i hcoldI2
      h2 h3 hφ0 hφi hφb h4
    refine ⟨hint, hbound.trans ?_⟩
    have hT : 0 ≤ μ * P * Δ := by positivity
    have t1 : M * μ * P * Δ ≤ M ^ 2 * (μ * P * Δ) := by
      have := mul_le_mul_of_nonneg_right hM12 hT
      linarith
    have t2 : M * P * Δ * (M * μ) * (c - ζ) ≤ 3 * (M ^ 2 * (μ * P * Δ)) := by
      have e : M * P * Δ * (M * μ) = M ^ 2 * (μ * P * Δ) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hcz (by positivity : (0 : ℝ) ≤ M ^ 2 * (μ * P * Δ))
      linarith
    have t3 : M * Δ * (Real.exp (1 / 2) * μ * momC 4) ≤
        Real.exp (1 / 2) * momC 4 * (M ^ 2 * (μ * P * Δ)) := by
      have hmc := momC_nonneg 4
      have e : M * Δ * (Real.exp (1 / 2) * μ * momC 4) =
          Real.exp (1 / 2) * momC 4 * (M * (μ * Δ)) := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h5 : μ * Δ ≤ μ * P * Δ := by
        have : μ * 1 ≤ μ * P := mul_le_mul_of_nonneg_left hP hμ.le
        nlinarith
      exact mul_le_mul hM12 h5 (by positivity) (by positivity)
    have eK : (4 + Real.exp (1 / 2) * momC 4) * M ^ 2 * μ * P * Δ =
        M ^ 2 * (μ * P * Δ) + 3 * (M ^ 2 * (μ * P * Δ)) +
          Real.exp (1 / 2) * momC 4 * (M ^ 2 * (μ * P * Δ)) := by ring
    rw [eK]
    linarith
  · -- the square
    have hFm : Measurable (fun x => Gu x ^ 2 * gw (a / ν) x) :=
      (hGum.pow_const 2).mul (continuous_gw _).measurable
    have hF0 : ∀ x, 0 ≤ Gu x ^ 2 * gw (a / ν) x := fun x =>
      mul_nonneg (sq_nonneg _) (gw_pos _ _).le
    have h1i : IntegrableOn (fun x => Gu x ^ 2 * gw (a / ν) x) (Icc 0 ζ) := by
      refine Measure.integrableOn_of_bounded (M := (M * P * Δ) ^ 2) (by simp [Real.volume_Icc])
        hFm.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]
      calc Gu x ^ 2 * gw (a / ν) x ≤ (M * P * Δ) ^ 2 * 1 :=
            mul_le_mul (sq_le_of_abs_le (hcold x hx)) (gw_le_one_of_nonneg haν0 x)
              (gw_pos _ _).le (by positivity)
        _ = (M * P * Δ) ^ 2 := mul_one _
    have h2 : ∀ x ∈ Ioc ζ c, Gu x ^ 2 * gw (a / ν) x ≤ (M * P * Δ) ^ 2 * (M * μ) := fun x hx =>
      mul_le_mul (sq_le_of_abs_le (hmid x hx))
        ((gw_anti_of_nonneg haν0 hζ0 hx.1.le).trans hgwν) (gw_pos _ _).le (by positivity)
    obtain ⟨ti, tb⟩ := tail_moment_le haν1 hc1 7
    have hφi : IntegrableOn (fun x => M ^ 2 * Δ ^ 2 * ((1 + x) ^ 7 * gw (a / ν) x)) (Ioi c) :=
      ti.const_mul _
    have hφ0 : ∀ x, c < x → 0 ≤ M ^ 2 * Δ ^ 2 * ((1 + x) ^ 7 * gw (a / ν) x) := fun x hx =>
      mul_nonneg (by positivity)
        (mul_nonneg (pow_nonneg (by linarith) _) (gw_pos _ _).le)
    have h3 : ∀ x ∈ Ioc c X, Gu x ^ 2 * gw (a / ν) x ≤
        M ^ 2 * Δ ^ 2 * ((1 + x) ^ 7 * gw (a / ν) x) := by
      intro x hx
      have hy0 : (0 : ℝ) ≤ 1 + x := by linarith [hx.1]
      have hu : Gu x ^ 2 ≤ M ^ 2 * Δ ^ 2 * (1 + x) ^ 7 := by
        calc Gu x ^ 2 ≤ (M * Δ * (1 + x) ^ (7 / 2 : ℝ)) ^ 2 := sq_le_of_abs_le (hfar' x hx)
          _ = M ^ 2 * Δ ^ 2 * (1 + x) ^ 7 := by rw [mul_pow, mul_pow, rpow_seven_halves_sq hy0]
      calc Gu x ^ 2 * gw (a / ν) x ≤ M ^ 2 * Δ ^ 2 * (1 + x) ^ 7 * gw (a / ν) x :=
            mul_le_mul_of_nonneg_right hu (gw_pos _ _).le
        _ = M ^ 2 * Δ ^ 2 * ((1 + x) ^ 7 * gw (a / ν) x) := by ring
    have hφb : ∫ x in Ioi c, M ^ 2 * Δ ^ 2 * ((1 + x) ^ 7 * gw (a / ν) x) ≤
        M ^ 2 * Δ ^ 2 * (Real.exp (1 / 2) * μ * momC 7) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine tb.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexpν' (Real.exp_pos _).le) (momC_nonneg _)
    have h4 : ∀ x, X < x → Gu x ^ 2 * gw (a / ν) x = 0 := fun x hx => by
      rw [hzero x hx]; simp
    obtain ⟨hint, hbound⟩ := integral_three_regions hζ0 (hζ1.trans hc1) hcX hFm hF0 h1i hcoldI3
      h2 h3 hφ0 hφi hφb h4
    refine ⟨hint, hbound.trans ?_⟩
    have hsq : (M * √μ * P * Δ) ^ 2 = M ^ 2 * (μ * P ^ 2 * Δ ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hμ.le]; ring
    have hT : 0 ≤ μ * P ^ 2 * Δ ^ 2 := by positivity
    have t1 : (M * √μ * P * Δ) ^ 2 ≤ M ^ 3 * (μ * P ^ 2 * Δ ^ 2) := by
      rw [hsq]; exact mul_le_mul_of_nonneg_right hM23 hT
    have t2 : (M * P * Δ) ^ 2 * (M * μ) * (c - ζ) ≤ 3 * (M ^ 3 * (μ * P ^ 2 * Δ ^ 2)) := by
      have e : (M * P * Δ) ^ 2 * (M * μ) = M ^ 3 * (μ * P ^ 2 * Δ ^ 2) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hcz (by positivity : (0 : ℝ) ≤ M ^ 3 * (μ * P ^ 2 * Δ ^ 2))
      linarith
    have t3 : M ^ 2 * Δ ^ 2 * (Real.exp (1 / 2) * μ * momC 7) ≤
        Real.exp (1 / 2) * momC 7 * (M ^ 3 * (μ * P ^ 2 * Δ ^ 2)) := by
      have hmc := momC_nonneg 7
      have e : M ^ 2 * Δ ^ 2 * (Real.exp (1 / 2) * μ * momC 7) =
          Real.exp (1 / 2) * momC 7 * (M ^ 2 * (μ * Δ ^ 2)) := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h5 : μ * Δ ^ 2 ≤ μ * P ^ 2 * Δ ^ 2 := by
        have h6 : (1 : ℝ) ≤ P ^ 2 := by nlinarith
        have : μ * 1 ≤ μ * P ^ 2 := mul_le_mul_of_nonneg_left h6 hμ.le
        nlinarith [sq_nonneg Δ]
      exact mul_le_mul hM23 h5 (by positivity) (by positivity)
    have eK : (4 + Real.exp (1 / 2) * momC 7) * M ^ 3 * μ * P ^ 2 * Δ ^ 2 =
        M ^ 3 * (μ * P ^ 2 * Δ ^ 2) + 3 * (M ^ 3 * (μ * P ^ 2 * Δ ^ 2)) +
          Real.exp (1 / 2) * momC 7 * (M ^ 3 * (μ * P ^ 2 * Δ ^ 2)) := by ring
    rw [eK]
    linarith


/-! ### The assembly of the regional bounds -/

set_option maxHeartbeats 6400000 in
/-- **The assembly of the prepared estimates from regional bounds.** Let `G = (G_u, G_v)` be a
measurable field on `[0, ∞)` (the cut-off raw dilation `DU^χ` at a fixed time) with

* on the cold interval `[0, ζ]`: `|G| ≤ MPΔ` and the three Gaussian integral bounds
  `‖G‖_{X²} ≤ M√PΔ`, `∫m_ν|G_u| ≤ MμPΔ`, `‖G_u‖_{L²(m_ν)} ≤ M√μPΔ`;
* on the middle interval `(ζ, c]` (`ζ ≤ 1 ≤ c ≤ 3`): `|G| ≤ MPΔ`, with `m₁(ζ) ≤ M/P`,
  `m_ν(ζ) ≤ Mμ`;
* on the far interval `(c, X]`: `|G_u| ≤ MΔP^{−H−1}(1 + x)^{7/2}`, `|G_v| ≤ MΔ(1 + x)^{5/2}`;
* `|G_u| ≤ MΔP^{−H−1}(1 + x)^{7/2}` on `[x_p, X]`, and `G = 0` beyond `X`;
* `e^{−a/2} ≤ M/P` and `e^{−a/(2ν)} ≤ μ`.

Then, with a constant `C_q` depending only on `q`, all Gaussian integrands are integrable and,
for `g = G/(PΔ)`: `‖G‖_{X²} ≤ C_qM²√PΔ`, `sup_{[0,3]}|G| ≤ C_qM²PΔ`, `∫m_ν|G_u| ≤ C_qM²μPΔ`,
`‖G_u‖_{L²(m_ν)} ≤ C_qM²√μPΔ`, `|g| ≤ C_qM²(1 + x)⁴`,
`P^H(1 + x)^{−J_sp}|g_u| ≤ C_qM²` beyond `x_p`, `‖g‖_{X²} ≤ C_qM²/√P` and
`‖(1 + x)^qg‖_{X²} ≤ C_qM²/√P`. -/
theorem rawprep_assembly (q : ℕ) :
    ∃ Cq : ℝ, 1 ≤ Cq ∧ ∀ {a P Δ μ ν M ζ c X xp H Jsp : ℝ} {Gu Gv : ℝ → ℝ},
      1 ≤ a → 1 ≤ P → 0 < Δ → 0 < μ → 0 < ν → ν ≤ 1 → 1 ≤ M →
      0 ≤ ζ → ζ ≤ 1 → 1 ≤ c → c ≤ 3 → c ≤ X → 0 ≤ H → 7 / 2 ≤ Jsp →
      Measurable Gu → Measurable Gv →
      (∀ x ∈ Icc 0 ζ, |Gu x| ≤ M * P * Δ ∧ |Gv x| ≤ M * P * Δ) →
      (∫ x in Icc 0 ζ, (Gu x ^ 2 + Gv x ^ 2) * gw a x) ≤ (M * √P * Δ) ^ 2 →
      (∫ x in Icc 0 ζ, |Gu x| * gw (a / ν) x) ≤ M * μ * P * Δ →
      (∫ x in Icc 0 ζ, Gu x ^ 2 * gw (a / ν) x) ≤ (M * √μ * P * Δ) ^ 2 →
      (∀ x ∈ Ioc ζ c, |Gu x| ≤ M * P * Δ ∧ |Gv x| ≤ M * P * Δ) →
      gw a ζ ≤ M / P → gw (a / ν) ζ ≤ M * μ →
      (∀ x ∈ Ioc c X, |Gu x| ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) ∧
        |Gv x| ≤ M * Δ * (1 + x) ^ (5 / 2 : ℝ)) →
      (∀ x, xp ≤ x → x ≤ X → 0 ≤ x ∧ |Gu x| ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ)) →
      (∀ x, X < x → Gu x = 0 ∧ Gv x = 0) →
      Real.exp (-(a / 2)) ≤ M / P → Real.exp (-(a / (2 * ν))) ≤ μ →
      IntegrableOn (fun x => (Gu x ^ 2 + Gv x ^ 2) * gw a x) (Ioi 0) ∧
      IntegrableOn (fun x => |Gu x| * gw (a / ν) x) (Ioi 0) ∧
      IntegrableOn (fun x => Gu x ^ 2 * gw (a / ν) x) (Ioi 0) ∧
      IntegrableOn (fun x => ((Gu x / (P * Δ)) ^ 2 + (Gv x / (P * Δ)) ^ 2) * gw a x) (Ioi 0) ∧
      IntegrableOn (fun x => (((1 + x) ^ q * (Gu x / (P * Δ))) ^ 2 +
        ((1 + x) ^ q * (Gv x / (P * Δ))) ^ 2) * gw a x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (Gu x ^ 2 + Gv x ^ 2) * gw a x) ≤ Cq * M ^ 2 * √P * Δ ∧
      (∀ x ∈ Icc (0 : ℝ) 3, |Gu x| + |Gv x| ≤ Cq * M ^ 2 * P * Δ) ∧
      (∫ x in Ioi 0, |Gu x| * gw (a / ν) x) ≤ Cq * M ^ 2 * μ * P * Δ ∧
      √(∫ x in Ioi 0, Gu x ^ 2 * gw (a / ν) x) ≤ Cq * M ^ 2 * √μ * P * Δ ∧
      (∀ x, 0 ≤ x → |Gu x / (P * Δ)| + |Gv x / (P * Δ)| ≤ Cq * M ^ 2 * (1 + x) ^ 4) ∧
      (∀ x, xp ≤ x → P ^ H * ((1 + x) ^ (-Jsp) * |Gu x / (P * Δ)|) ≤ Cq * M ^ 2) ∧
      √(∫ x in Ioi 0, ((Gu x / (P * Δ)) ^ 2 + (Gv x / (P * Δ)) ^ 2) * gw a x) ≤
        Cq * M ^ 2 / √P ∧
      √(∫ x in Ioi 0, (((1 + x) ^ q * (Gu x / (P * Δ))) ^ 2 +
        ((1 + x) ^ q * (Gv x / (P * Δ))) ^ 2) * gw a x) ≤ Cq * M ^ 2 / √P := by
  have hk4 := momC_nonneg 4
  have hk7 := momC_nonneg 7
  have he := (Real.exp_pos (1 / 2)).le
  obtain ⟨Cq, hCqdef⟩ : ∃ C : ℝ, C = 512 + (4 + Real.exp (1 / 2) * momC 4) +
      √(4 + Real.exp (1 / 2) * momC 7) + √(rawK q) + √(rawK 0) := ⟨_, rfl⟩
  have hs7 := Real.sqrt_nonneg (4 + Real.exp (1 / 2) * momC 7)
  have hsq := Real.sqrt_nonneg (rawK q)
  have hs0 := Real.sqrt_nonneg (rawK 0)
  have hm4 : 0 ≤ Real.exp (1 / 2) * momC 4 := mul_nonneg he hk4
  have hC512 : 512 ≤ Cq := by rw [hCqdef]; linarith
  have hCm : 4 + Real.exp (1 / 2) * momC 4 ≤ Cq := by rw [hCqdef]; linarith
  have hCs : √(4 + Real.exp (1 / 2) * momC 7) ≤ Cq := by rw [hCqdef]; linarith
  have hCq' : √(rawK q) ≤ Cq := by rw [hCqdef]; linarith
  have hC0 : √(rawK 0) ≤ Cq := by rw [hCqdef]; linarith
  refine ⟨Cq, by linarith, ?_⟩
  intro a P Δ μ ν M ζ c X xp H Jsp Gu Gv ha hP hΔ hμ hν0 hν1 hM hζ0 hζ1 hc1 hc3 hcX hH hJsp
    hGum hGvm hcold hcoldI1 hcoldI2 hcoldI3 hmid hgw hgwν hfar htail hzero hexp hexpν
  have hP0 : 0 < P := by linarith
  have hM0 : 0 < M := by linarith
  have hPΔ : 0 < P * Δ := mul_pos hP0 hΔ
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hM21 : 1 ≤ M ^ 2 := by nlinarith
  have hCq0 : 0 ≤ Cq := by linarith
  obtain ⟨sP, hsP0, hsPdef⟩ : ∃ s : ℝ, 0 < s ∧ √P = s := ⟨√P, Real.sqrt_pos.mpr hP0, rfl⟩
  have hPss : P = sP * sP := by rw [← hsPdef]; exact (Real.mul_self_sqrt hP0.le).symm
  -- the weighted Gaussian bounds
  have hW : ∀ k : ℕ,
      IntegrableOn (fun x => (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x) ≤
        √(rawK k) * M ^ 2 * √P * Δ := by
    intro k
    obtain ⟨hi, hb⟩ := weighted_three_regions k ha hP hΔ hM hζ0 hζ1 hc1 hc3 hcX hH hGum hGvm
      hcold hcoldI1 hmid hgw hfar hzero hexp
    refine ⟨hi, ?_⟩
    have hK := (rawK_pos k).le
    have h1 : rawK k * M ^ 3 * P * Δ ^ 2 ≤ (√(rawK k) * M ^ 2 * √P * Δ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hP0.le]
      have h34 : M ^ 3 ≤ (M ^ 2) ^ 2 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hM (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h34 hK) hP0.le) (sq_nonneg _)
    calc √(∫ x in Ioi 0, (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x)
        ≤ √((√(rawK k) * M ^ 2 * √P * Δ) ^ 2) := Real.sqrt_le_sqrt (hb.trans h1)
      _ = √(rawK k) * M ^ 2 * √P * Δ := Real.sqrt_sq (by positivity)
  have hnorm : ∀ k : ℕ,
      IntegrableOn (fun x => (((1 + x) ^ k * (Gu x / (P * Δ))) ^ 2 +
        ((1 + x) ^ k * (Gv x / (P * Δ))) ^ 2) * gw a x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (((1 + x) ^ k * (Gu x / (P * Δ))) ^ 2 +
        ((1 + x) ^ k * (Gv x / (P * Δ))) ^ 2) * gw a x) ≤ √(rawK k) * M ^ 2 / √P := by
    intro k
    obtain ⟨hi, hb⟩ := hW k
    have hfun : (fun x => (((1 + x) ^ k * (Gu x / (P * Δ))) ^ 2 +
        ((1 + x) ^ k * (Gv x / (P * Δ))) ^ 2) * gw a x) =
        fun x => ((P * Δ) ^ 2)⁻¹ * ((1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x) := by
      funext x
      rw [pow_mul']
      field_simp
    rw [hfun]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hPΔ.le]
    calc (P * Δ)⁻¹ * √(∫ x in Ioi 0, (1 + x) ^ (2 * k) * (Gu x ^ 2 + Gv x ^ 2) * gw a x)
        ≤ (P * Δ)⁻¹ * (√(rawK k) * M ^ 2 * √P * Δ) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = √(rawK k) * M ^ 2 / √P := by
          rw [hsPdef, hPss]
          field_simp
  -- the natural bounds
  obtain ⟨⟨hmi, hmb⟩, ⟨hsi, hsb⟩⟩ := natural_three_regions ha hP hΔ hμ hν0 hν1 hM hζ0 hζ1 hc1 hc3
    hcX hH hGum (fun x hx => (hcold x hx).1) hcoldI2 hcoldI3 (fun x hx => (hmid x hx).1) hgwν
    (fun x hx => (hfar x hx).1) (fun x hx => (hzero x hx).1) hexpν
  -- the pointwise bound `|G| ≤ 256MΔ(1 + x)⁴`-type bounds in the far region
  have hfar4 : ∀ x ∈ Ioc c X, |Gu x| ≤ M * Δ * (1 + x) ^ 4 ∧ |Gv x| ≤ M * Δ * (1 + x) ^ 4 := by
    intro x hx
    obtain ⟨g1, g2⟩ := hfar x hx
    have hx1 : 1 ≤ 1 + x := by linarith [hx.1]
    have hy0 : (0 : ℝ) ≤ 1 + x := by linarith
    have hPH : P ^ (-H - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
    have h7 : (1 + x) ^ (7 / 2 : ℝ) ≤ (1 + x) ^ 4 := rpow_le_pow_four hx1 (by norm_num)
    have h5 : (1 + x) ^ (5 / 2 : ℝ) ≤ (1 + x) ^ 4 := rpow_le_pow_four hx1 (by norm_num)
    have h70 : 0 ≤ (1 + x) ^ (7 / 2 : ℝ) := Real.rpow_nonneg hy0 _
    constructor
    · refine g1.trans ?_
      have h8 : M * Δ * P ^ (-H - 1) ≤ M * Δ * 1 := mul_le_mul_of_nonneg_left hPH (by positivity)
      have h9 := mul_le_mul_of_nonneg_right h8 h70
      have h10 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ M * Δ)
      linarith
    · exact g2.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  have hT : 0 ≤ M ^ 2 * P * Δ := by positivity
  refine ⟨?_, hmi, hsi, ?_, (hnorm q).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- integrability of the common integrand
    have h := (hW 0).1
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp
  · have h := (hnorm 0).1
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp
  · -- the common norm
    have h := (hW 0).2
    have hfun : (fun x => (1 + x) ^ (2 * 0) * (Gu x ^ 2 + Gv x ^ 2) * gw a x) =
        fun x => (Gu x ^ 2 + Gv x ^ 2) * gw a x := by
      funext x; simp
    rw [hfun] at h
    refine h.trans ?_
    have h2 : √(rawK 0) * M ^ 2 ≤ Cq * M ^ 2 := mul_le_mul_of_nonneg_right hC0 (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)) hΔ.le
  · -- the compact supremum
    intro x hx
    have hb2 : 2 * (M * P * Δ) ≤ Cq * M ^ 2 * P * Δ := by
      have h1 : 2 * M ≤ Cq * M ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h1 hPΔ.le
      nlinarith
    rcases le_or_gt x ζ with h1 | h1
    · obtain ⟨g1, g2⟩ := hcold x ⟨hx.1, h1⟩
      linarith
    rcases le_or_gt x c with h2 | h2
    · obtain ⟨g1, g2⟩ := hmid x ⟨h1, h2⟩
      linarith
    rcases le_or_gt x X with h3 | h3
    · obtain ⟨g1, g2⟩ := hfar4 x ⟨h2, h3⟩
      have hx4 : (1 + x) ^ 4 ≤ 256 := by
        have h4 : 1 + x ≤ 4 := by linarith [hx.2]
        have := pow_le_pow_left₀ (by linarith [hx.1] : (0 : ℝ) ≤ 1 + x) h4 4
        norm_num at this
        linarith
      have h5 : M * Δ * (1 + x) ^ 4 ≤ M * Δ * 256 :=
        mul_le_mul_of_nonneg_left hx4 (by positivity)
      have h6 : 512 * (M * Δ) ≤ Cq * M ^ 2 * P * Δ := by
        have h7 : 512 * M ≤ Cq * M ^ 2 := by nlinarith
        have h8 : M * Δ ≤ M * (P * Δ) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hΔ.le hP) hM0.le
        have h9 := mul_le_mul_of_nonneg_right h7 hPΔ.le
        nlinarith
      linarith
    · obtain ⟨z1, z2⟩ := hzero x h3
      rw [z1, z2]
      simp
      positivity
  · -- the natural mass
    refine hmb.trans ?_
    have h1 : (4 + Real.exp (1 / 2) * momC 4) * M ^ 2 ≤ Cq * M ^ 2 :=
      mul_le_mul_of_nonneg_right hCm (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 hμ.le) hP0.le) hΔ.le
  · -- the natural norm
    have hK7 : 0 ≤ 4 + Real.exp (1 / 2) * momC 7 := by
      have := mul_nonneg he hk7
      linarith
    have h1 : (4 + Real.exp (1 / 2) * momC 7) * M ^ 3 * μ * P ^ 2 * Δ ^ 2 ≤
        (√(4 + Real.exp (1 / 2) * momC 7) * M ^ 2 * √μ * P * Δ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK7, Real.sq_sqrt hμ.le]
      have h34 : M ^ 3 ≤ (M ^ 2) ^ 2 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hM (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h34 hK7) hμ.le) (sq_nonneg _)) (sq_nonneg _)
    calc √(∫ x in Ioi 0, Gu x ^ 2 * gw (a / ν) x)
        ≤ √((√(4 + Real.exp (1 / 2) * momC 7) * M ^ 2 * √μ * P * Δ) ^ 2) :=
          Real.sqrt_le_sqrt (hsb.trans h1)
      _ = √(4 + Real.exp (1 / 2) * momC 7) * M ^ 2 * √μ * P * Δ := Real.sqrt_sq (by positivity)
      _ ≤ Cq * M ^ 2 * √μ * P * Δ := by
          have h2 : √(4 + Real.exp (1 / 2) * momC 7) * M ^ 2 ≤ Cq * M ^ 2 :=
            mul_le_mul_of_nonneg_right hCs (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)) hP0.le) hΔ.le
  · -- the envelope
    intro x hx0
    have h14 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
    rw [abs_div, abs_div, abs_of_pos hPΔ, ← add_div, div_le_iff₀ hPΔ]
    have hgoal : 2 * M * (P * Δ) ≤ Cq * M ^ 2 * (1 + x) ^ 4 * (P * Δ) := by
      have h1 : 2 * M ≤ Cq * M ^ 2 := by nlinarith
      have h2 : Cq * M ^ 2 * 1 ≤ Cq * M ^ 2 * (1 + x) ^ 4 :=
        mul_le_mul_of_nonneg_left h14 (by positivity)
      have h3 : 2 * M ≤ Cq * M ^ 2 * (1 + x) ^ 4 := by linarith
      exact mul_le_mul_of_nonneg_right h3 hPΔ.le
    rcases le_or_gt x ζ with h1 | h1
    · obtain ⟨g1, g2⟩ := hcold x ⟨hx0, h1⟩
      nlinarith
    rcases le_or_gt x c with h2 | h2
    · obtain ⟨g1, g2⟩ := hmid x ⟨h1, h2⟩
      nlinarith
    rcases le_or_gt x X with h3 | h3
    · obtain ⟨g1, g2⟩ := hfar4 x ⟨h2, h3⟩
      have h40 : 0 ≤ (1 + x) ^ 4 := by positivity
      have h5 : 2 * (M * Δ * (1 + x) ^ 4) ≤ Cq * M ^ 2 * (1 + x) ^ 4 * (P * Δ) := by
        have h6 : 2 * M ≤ Cq * M ^ 2 := by nlinarith
        have h7 : Δ ≤ P * Δ := le_mul_of_one_le_left hΔ.le hP
        have h8 : 2 * M * Δ ≤ Cq * M ^ 2 * (P * Δ) :=
          mul_le_mul h6 h7 hΔ.le (by positivity)
        have := mul_le_mul_of_nonneg_right h8 h40
        nlinarith
      linarith
    · obtain ⟨z1, z2⟩ := hzero x h3
      rw [z1, z2]
      simp
      positivity
  · -- the fuel tail
    intro x hx
    rcases le_or_gt x X with h3 | h3
    · obtain ⟨hx0, g1⟩ := htail x hx h3
      have hy0 : (0 : ℝ) < 1 + x := by linarith
      have hy1 : (1 : ℝ) ≤ 1 + x := by linarith
      rw [abs_div, abs_of_pos hPΔ]
      have hAB : P ^ H * P ^ (-H - 1) = P⁻¹ := by
        rw [← Real.rpow_add hP0, show H + (-H - 1) = -1 by ring, Real.rpow_neg_one]
      have hE : (1 + x) ^ (-Jsp) * (1 + x) ^ (7 / 2 : ℝ) ≤ 1 := by
        rw [← Real.rpow_add hy0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
      have hE0 : 0 ≤ (1 + x) ^ (-Jsp) := Real.rpow_nonneg hy0.le _
      have hPH0 : 0 ≤ P ^ H := Real.rpow_nonneg hP0.le _
      have h1 : |Gu x| / (P * Δ) ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) / (P * Δ) :=
        div_le_div_of_nonneg_right g1 hPΔ.le
      have h2 : P ^ H * ((1 + x) ^ (-Jsp) * (|Gu x| / (P * Δ))) ≤
          P ^ H * ((1 + x) ^ (-Jsp) *
            (M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) / (P * Δ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hE0) hPH0
      have e : P ^ H * ((1 + x) ^ (-Jsp) *
            (M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) / (P * Δ))) =
          M * (P ^ H * P ^ (-H - 1)) * ((1 + x) ^ (-Jsp) * (1 + x) ^ (7 / 2 : ℝ)) / P := by
        field_simp
      rw [e, hAB] at h2
      refine h2.trans ?_
      have hE' : 0 ≤ (1 + x) ^ (-Jsp) * (1 + x) ^ (7 / 2 : ℝ) :=
        mul_nonneg hE0 (Real.rpow_nonneg hy0.le _)
      have hPinv : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP
      have hPinv0 : 0 ≤ P⁻¹ := by positivity
      have h3' : M * P⁻¹ * ((1 + x) ^ (-Jsp) * (1 + x) ^ (7 / 2 : ℝ)) ≤ M * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPinv hM0.le) hE hE' (by positivity)
      have h4 : M * P⁻¹ * ((1 + x) ^ (-Jsp) * (1 + x) ^ (7 / 2 : ℝ)) / P ≤
          M * P⁻¹ * ((1 + x) ^ (-Jsp) * (1 + x) ^ (7 / 2 : ℝ)) :=
        div_le_self (by positivity) hP
      nlinarith
    · obtain ⟨z1, -⟩ := hzero x h3
      rw [z1]
      simp
      positivity
  · have h := (hnorm 0).2
    have hfun : (fun x => (((1 + x) ^ 0 * (Gu x / (P * Δ))) ^ 2 +
        ((1 + x) ^ 0 * (Gv x / (P * Δ))) ^ 2) * gw a x) =
        fun x => ((Gu x / (P * Δ)) ^ 2 + (Gv x / (P * Δ)) ^ 2) * gw a x := by
      funext x; simp
    rw [hfun] at h
    refine h.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC0 (by positivity))
      (Real.sqrt_nonneg _)
  · refine (hnorm q).2.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCq' (by positivity))
      (Real.sqrt_nonneg _)

end ThermoBlowup
