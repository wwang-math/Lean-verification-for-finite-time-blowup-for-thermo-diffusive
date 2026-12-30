/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Theorem `cutresv6:small` along the chart of the physical solution

"Cutoff error in the actual Gaussian source spaces": the full residual `𝓘_cut` of the localized
equation (`cutResPaperU`, `cutResPaperV` of `DynCutIdentity.lean`) vanishes on `(0, Ξ)`, is
polynomially bounded beyond `Ξ = R/λ`, and therefore
`‖(1 + x)^j 𝓘_cut‖_{X̃²} ≤ e^{B − aΞ²/16} ≤ P^{−H}`.

* `tail_supported_bound`, `cut_tail_component`, `cut_tail_norm`: Gaussian norms of a field
  supported beyond `Ξ` with a polynomial bound there;
* `physCutoff_derivs_inner`, `physCutoff_derivs_outer`, `physCutoff_deriv2_bounded`: the first
  two derivatives of a physical cutoff;
* `cutres_annulus_real`, `cutres_fixed_time`: the residual at a fixed time, for abstract values
  of the raw field and of the reference columns (measurability on `(0, ∞)`, vanishing on
  `(0, Ξ)`, the bound `M(1 + x)⁴` beyond `Ξ`);
* `barrier_le_sq`, `fuel_grad_le_poly`, `temp_grad_le_poly`, `temp_value_abs`,
  `far_reference_real`, `cut_const_le_exp`, `cut_gauss_final`: the scalar estimates;
* `exists_measurable_param_deriv`: the parameter derivatives `ḟ`, `ẇ₀` agree beyond `Ξ` with
  measurable functions;
* `hot_potential_chart_cut`: `Ee^{θv + Q_B(y_h + θv)} ≤ C_pP²` for `θ ∈ [0, 1]`;
* `ref_far_envelopes`: the hot envelopes of the reference columns `f`, `F_a`, `Ṡ`, `w₀ − 𝒲`;
* `chart_scalar_facts`: bounds of the chart scalars;
* `cutresv6_small_chart`: **the theorem**, under the hot hypotheses of Theorem
  `rawprepv5:theorem` only.
-/
import ThermoBlowup.DynRawPrep
import ThermoBlowup.DynCutIdentity
import ThermoBlowup.SteadySmooth

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-! ### Gaussian tails beyond the cutoff radius -/

/-- `e^{−ax²/4} = m_{a/2}(x)`. -/
lemma gwHalf_eq_gw (a x : ℝ) : gwHalf a x = gw (a / 2) x := by
  unfold gwHalf gw; congr 1; ring

/-- Beyond `Ξ`: `e^{−ax²/4} ≤ e^{−aΞ²/8} e^{−ax²/8}`. -/
lemma gwHalf_tail_le {a Ξ x : ℝ} (ha : 0 ≤ a) (hΞ : 0 ≤ Ξ) (hx : Ξ ≤ x) :
    gwHalf a x ≤ Real.exp (-(a * Ξ ^ 2) / 8) * gw (a / 4) x := by
  unfold gwHalf gw
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : Ξ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hΞ hx 2
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  linarith

/-- `m_a ≤ e^{−ax²/4}`. -/
lemma gw_le_gwHalf {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : gw a x ≤ gwHalf a x := by
  unfold gwHalf gw
  apply Real.exp_le_exp.mpr
  have := mul_nonneg ha (sq_nonneg x)
  linarith

/-- A nonnegative integrand which vanishes on `(0, Ξ)` and has a polynomial–Gaussian bound
beyond `Ξ`: it is integrable and its integral is `O(e^{−aΞ²/8})`. -/
lemma tail_supported_bound {a Ξ A : ℝ} {k : ℕ} {φ : ℝ → ℝ} (ha : 4 ≤ a) (hΞ : 1 ≤ Ξ)
    (hA : 0 ≤ A) (hmeas : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (hnn : ∀ x, 0 < x → 0 ≤ φ x) (h0 : ∀ x, 0 < x → x < Ξ → φ x = 0)
    (h1 : ∀ x, Ξ ≤ x → φ x ≤ A * ((1 + x) ^ k * gwHalf a x)) :
    IntegrableOn φ (Ioi 0) ∧
      ∫ x in Ioi 0, φ x ≤ A * (Real.exp (1 / 2) * momC k) * Real.exp (-(a * Ξ ^ 2) / 8) := by
  have ha0 : 0 ≤ a := by linarith
  have hΞ0 : 0 ≤ Ξ := by linarith
  have hG : IntegrableOn (fun x : ℝ => A * ((1 + x) ^ k * gwHalf a x)) (Ioi 0) := by
    have h := integrableOn_poly_gw' (r := (k : ℝ)) (b := a / 2) (by positivity) (by linarith)
    have h' : IntegrableOn (fun x : ℝ => (1 + x) ^ k * gwHalf a x) (Ioi 0) := by
      refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only
      rw [Real.rpow_natCast, gwHalf_eq_gw]
    exact h'.const_mul A
  have hdom : ∀ x ∈ Ioi (0 : ℝ), φ x ≤ A * ((1 + x) ^ k * gwHalf a x) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    rcases lt_or_ge x Ξ with h | h
    · rw [h0 x hx0 h]
      have : 0 ≤ (1 + x) ^ k * gwHalf a x :=
        mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
      exact mul_nonneg hA this
    · exact h1 x h
  have hint : IntegrableOn φ (Ioi 0) := by
    refine Integrable.mono' hG hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun x hx => ?_
    rw [Real.norm_of_nonneg (hnn x hx)]
    exact hdom x hx
  refine ⟨hint, ?_⟩
  have hsplit : Ioc (0 : ℝ) Ξ ∪ Ioi Ξ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hΞ0
  have hd : Disjoint (Ioc (0 : ℝ) Ξ) (Ioi Ξ) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact absurd hx2 (not_lt.mpr hx1.2)
  have hi1 : IntegrableOn φ (Ioc 0 Ξ) := hint.mono_set Ioc_subset_Ioi_self
  have hi2 : IntegrableOn φ (Ioi Ξ) := hint.mono_set (Ioi_subset_Ioi hΞ0)
  have e1 : ∫ x in Ioi 0, φ x = (∫ x in Ioc 0 Ξ, φ x) + ∫ x in Ioi Ξ, φ x := by
    rw [← hsplit]
    exact setIntegral_union hd measurableSet_Ioi hi1 hi2
  have e2 : ∫ x in Ioc 0 Ξ, φ x = 0 := by
    rw [integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => h0 x hx.1 hx.2
  obtain ⟨hG2i, hG2⟩ := tail_moment_le (b := a / 4) (c := Ξ) (by linarith) hΞ k
  have e3 : ∫ x in Ioi Ξ, φ x ≤
      ∫ x in Ioi Ξ, A * (Real.exp (-(a * Ξ ^ 2) / 8) * ((1 + x) ^ k * gw (a / 4) x)) := by
    refine setIntegral_mono_on hi2 ((hG2i.const_mul _).const_mul _) measurableSet_Ioi
      fun x hx => ?_
    have hx' : Ξ ≤ x := le_of_lt hx
    have hx0 : 0 ≤ 1 + x := by linarith
    have h3 := h1 x hx'
    have h4 := gwHalf_tail_le ha0 hΞ0 hx'
    have h5 : (1 + x) ^ k * gwHalf a x ≤
        (1 + x) ^ k * (Real.exp (-(a * Ξ ^ 2) / 8) * gw (a / 4) x) :=
      mul_le_mul_of_nonneg_left h4 (pow_nonneg hx0 _)
    have h6 := mul_le_mul_of_nonneg_left h5 hA
    calc φ x ≤ A * ((1 + x) ^ k * gwHalf a x) := h3
      _ ≤ A * ((1 + x) ^ k * (Real.exp (-(a * Ξ ^ 2) / 8) * gw (a / 4) x)) := h6
      _ = A * (Real.exp (-(a * Ξ ^ 2) / 8) * ((1 + x) ^ k * gw (a / 4) x)) := by ring
  have e4 : ∫ x in Ioi Ξ, A * (Real.exp (-(a * Ξ ^ 2) / 8) * ((1 + x) ^ k * gw (a / 4) x)) =
      A * (Real.exp (-(a * Ξ ^ 2) / 8) * ∫ x in Ioi Ξ, (1 + x) ^ k * gw (a / 4) x) := by
    rw [integral_const_mul, integral_const_mul]
  have hexp8 : Real.exp (-(a / 4 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hm0 := momC_nonneg k
  calc ∫ x in Ioi 0, φ x = ∫ x in Ioi Ξ, φ x := by rw [e1, e2, zero_add]
    _ ≤ A * (Real.exp (-(a * Ξ ^ 2) / 8) * ∫ x in Ioi Ξ, (1 + x) ^ k * gw (a / 4) x) :=
        e3.trans (le_of_eq e4)
    _ ≤ A * (Real.exp (-(a * Ξ ^ 2) / 8) *
          (Real.exp (1 / 2) * Real.exp (-(a / 4 / 2)) * momC k)) := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact mul_le_mul_of_nonneg_left hG2 (Real.exp_pos _).le
    _ ≤ A * (Real.exp (-(a * Ξ ^ 2) / 8) * (Real.exp (1 / 2) * 1 * momC k)) := by
        apply mul_le_mul_of_nonneg_left _ hA
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_right _ hm0
        exact mul_le_mul_of_nonneg_left hexp8 (Real.exp_pos _).le
    _ = A * (Real.exp (1 / 2) * momC k) * Real.exp (-(a * Ξ ^ 2) / 8) := by ring

/-- One component of a field supported beyond `Ξ` with a polynomial bound there. -/
lemma cut_tail_component (j m : ℕ) {a Ξ M : ℝ} {I : ℝ → ℝ} (ha : 4 ≤ a) (hΞ : 1 ≤ Ξ)
    (hmeas : AEStronglyMeasurable I (volume.restrict (Ioi 0)))
    (h0 : ∀ x, 0 < x → x < Ξ → I x = 0) (h1 : ∀ x, Ξ ≤ x → |I x| ≤ M * (1 + x) ^ m) :
    IntegrableOn (fun x => ((1 + x) ^ j * I x) ^ 2 * gwHalf a x) (Ioi 0) ∧
    IntegrableOn (fun x => ((1 + x) ^ j * I x) ^ 2 * gw a x) (Ioi 0) ∧
    xTildeNorm a (fun x => (1 + x) ^ j * I x) ^ 2 ≤
      M ^ 2 * (Real.exp (1 / 2) * momC (2 * j + 2 * m)) * Real.exp (-(a * Ξ ^ 2) / 8) ∧
    xNorm a (fun x => (1 + x) ^ j * I x) ^ 2 ≤
      M ^ 2 * (Real.exp (1 / 2) * momC (2 * j + 2 * m)) * Real.exp (-(a * Ξ ^ 2) / 8) := by
  have ha0 : 0 ≤ a := by linarith
  have hp : AEStronglyMeasurable (fun x : ℝ => (1 + x) ^ j) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous fun x : ℝ => (1 + x) ^ j).aestronglyMeasurable
  have hgh : AEStronglyMeasurable (fun x : ℝ => gwHalf a x) (volume.restrict (Ioi 0)) :=
    (by unfold gwHalf; fun_prop : Continuous fun x : ℝ => gwHalf a x).aestronglyMeasurable
  have hg : AEStronglyMeasurable (fun x : ℝ => gw a x) (volume.restrict (Ioi 0)) :=
    (by unfold gw; fun_prop : Continuous fun x : ℝ => gw a x).aestronglyMeasurable
  have hsq : AEStronglyMeasurable (fun x : ℝ => ((1 + x) ^ j * I x) ^ 2)
      (volume.restrict (Ioi 0)) := (hp.mul hmeas).pow 2
  have hbound : ∀ x, Ξ ≤ x → ((1 + x) ^ j * I x) ^ 2 ≤ M ^ 2 * (1 + x) ^ (2 * j + 2 * m) := by
    intro x hx
    have hx0 : 0 ≤ 1 + x := by linarith
    have h := h1 x hx
    have h2 : I x ^ 2 ≤ (M * (1 + x) ^ m) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    calc ((1 + x) ^ j * I x) ^ 2 = ((1 + x) ^ j) ^ 2 * I x ^ 2 := by ring
      _ ≤ ((1 + x) ^ j) ^ 2 * (M * (1 + x) ^ m) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = M ^ 2 * (1 + x) ^ (2 * j + 2 * m) := by ring
  obtain ⟨i1, b1⟩ := tail_supported_bound (a := a) (Ξ := Ξ) (A := M ^ 2) (k := 2 * j + 2 * m)
    (φ := fun x => ((1 + x) ^ j * I x) ^ 2 * gwHalf a x) ha hΞ (sq_nonneg M) (hsq.mul hgh)
    (fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (fun x hx0 hx => by simp only [h0 x hx0 hx, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul])
    (fun x hx => by
      have := mul_le_mul_of_nonneg_right (hbound x hx) (Real.exp_pos (-(a * x ^ 2) / 4)).le
      calc ((1 + x) ^ j * I x) ^ 2 * gwHalf a x
          ≤ M ^ 2 * (1 + x) ^ (2 * j + 2 * m) * gwHalf a x := this
        _ = M ^ 2 * ((1 + x) ^ (2 * j + 2 * m) * gwHalf a x) := by ring)
  have hle : ∀ x ∈ Ioi (0 : ℝ), ((1 + x) ^ j * I x) ^ 2 * gw a x ≤
      ((1 + x) ^ j * I x) ^ 2 * gwHalf a x := fun x _ =>
    mul_le_mul_of_nonneg_left (gw_le_gwHalf ha0 x) (sq_nonneg _)
  have i2 : IntegrableOn (fun x => ((1 + x) ^ j * I x) ^ 2 * gw a x) (Ioi 0) := by
    refine Integrable.mono' i1 (hsq.mul hg) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun x hx => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
    exact hle x hx
  have b2 : ∫ x in Ioi 0, ((1 + x) ^ j * I x) ^ 2 * gw a x ≤
      ∫ x in Ioi 0, ((1 + x) ^ j * I x) ^ 2 * gwHalf a x :=
    setIntegral_mono_on i2 i1 measurableSet_Ioi hle
  have n1 : 0 ≤ ∫ x in Ioi 0, ((1 + x) ^ j * I x) ^ 2 * gwHalf a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have n2 : 0 ≤ ∫ x in Ioi 0, ((1 + x) ^ j * I x) ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
  refine ⟨i1, i2, ?_, ?_⟩
  · unfold xTildeNorm
    rw [Real.sq_sqrt n1]
    exact b1
  · unfold xNorm
    rw [Real.sq_sqrt n2]
    exact b2.trans b1

/-- **Gaussian norms of a field supported beyond `Ξ`.** If `I = (I_u, I_v)` vanishes on
`(0, Ξ)` and `|I_u| + |I_v| ≤ M(1 + x)^m` beyond `Ξ ≥ 1`, then for `a ≥ 4` the weighted wide and
common Gaussian norms of `(1 + x)^j I` are at most `C_{j,m} M e^{−aΞ²/16}`. -/
theorem cut_tail_norm (j m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a Ξ M : ℝ} {Iu Iv : ℝ → ℝ}, 4 ≤ a → 1 ≤ Ξ → 0 ≤ M →
      AEStronglyMeasurable Iu (volume.restrict (Ioi 0)) →
      AEStronglyMeasurable Iv (volume.restrict (Ioi 0)) →
      (∀ x, 0 < x → x < Ξ → Iu x = 0 ∧ Iv x = 0) →
      (∀ x, Ξ ≤ x → |Iu x| + |Iv x| ≤ M * (1 + x) ^ m) →
      IntegrableOn (fun x => ((1 + x) ^ j * Iu x) ^ 2 * gwHalf a x) (Ioi 0) ∧
      IntegrableOn (fun x => ((1 + x) ^ j * Iv x) ^ 2 * gwHalf a x) (Ioi 0) ∧
      IntegrableOn (fun x => ((1 + x) ^ j * Iu x) ^ 2 * gw a x) (Ioi 0) ∧
      IntegrableOn (fun x => ((1 + x) ^ j * Iv x) ^ 2 * gw a x) (Ioi 0) ∧
      √(xTildeNorm a (fun x => (1 + x) ^ j * Iu x) ^ 2 +
          xTildeNorm a (fun x => (1 + x) ^ j * Iv x) ^ 2) ≤
        C * M * Real.exp (-(a * Ξ ^ 2) / 16) ∧
      √(xNorm a (fun x => (1 + x) ^ j * Iu x) ^ 2 +
          xNorm a (fun x => (1 + x) ^ j * Iv x) ^ 2) ≤
        C * M * Real.exp (-(a * Ξ ^ 2) / 16) := by
  have hK0 : 0 ≤ Real.exp (1 / 2) * momC (2 * j + 2 * m) :=
    mul_nonneg (Real.exp_pos _).le (momC_nonneg _)
  refine ⟨√(2 * (Real.exp (1 / 2) * momC (2 * j + 2 * m))), Real.sqrt_nonneg _, ?_⟩
  intro a Ξ M Iu Iv ha hΞ hM hmu hmv h0 h1
  obtain ⟨iu1, iu2, bu1, bu2⟩ := cut_tail_component j m (M := M) ha hΞ hmu
    (fun x hx0 hx => (h0 x hx0 hx).1)
    (fun x hx => by linarith [h1 x hx, abs_nonneg (Iv x)])
  obtain ⟨iv1, iv2, bv1, bv2⟩ := cut_tail_component j m (M := M) ha hΞ hmv
    (fun x hx0 hx => (h0 x hx0 hx).2)
    (fun x hx => by linarith [h1 x hx, abs_nonneg (Iu x)])
  have hsq : (√(2 * (Real.exp (1 / 2) * momC (2 * j + 2 * m))) * M *
      Real.exp (-(a * Ξ ^ 2) / 16)) ^ 2 =
      2 * (M ^ 2 * (Real.exp (1 / 2) * momC (2 * j + 2 * m)) *
        Real.exp (-(a * Ξ ^ 2) / 8)) := by
    have e1 : Real.exp (-(a * Ξ ^ 2) / 16) ^ 2 = Real.exp (-(a * Ξ ^ 2) / 8) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), e1]
    ring
  have hrhs0 : 0 ≤ √(2 * (Real.exp (1 / 2) * momC (2 * j + 2 * m))) * M *
      Real.exp (-(a * Ξ ^ 2) / 16) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) (Real.exp_pos _).le
  refine ⟨iu1, iv1, iu2, iv2, ?_, ?_⟩
  · rw [Real.sqrt_le_iff]
    refine ⟨hrhs0, ?_⟩
    rw [hsq]; linarith
  · rw [Real.sqrt_le_iff]
    refine ⟨hrhs0, ?_⟩
    rw [hsq]; linarith


/-! ### Derivatives of a physical cutoff -/

/-- On the plateau `|X| < R` the cutoff is `1` and its first two derivatives vanish. -/
lemma physCutoff_derivs_inner {R : ℝ} {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) {X : ℝ}
    (hX : |X| < R) : χ X = 1 ∧ deriv χ X = 0 ∧ deriv (deriv χ) X = 0 := by
  obtain ⟨-, -, -, hone, -⟩ := hχ
  have hopen : IsOpen {Y : ℝ | |Y| < R} := isOpen_lt continuous_abs continuous_const
  have hev : ∀ Y : ℝ, |Y| < R → χ =ᶠ[𝓝 Y] fun _ => (1 : ℝ) := by
    intro Y hY
    filter_upwards [hopen.mem_nhds hY] with Z hZ
    exact hone Z (le_of_lt hZ)
  have hev1 : deriv χ =ᶠ[𝓝 X] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hX] with Y hY
    rw [(hev Y hY).deriv_eq]
    simp
  refine ⟨hone X hX.le, ?_, ?_⟩
  · rw [(hev X hX).deriv_eq]
    simp
  · rw [hev1.deriv_eq]
    simp

/-- Beyond the support `|X| > 2R` the cutoff and its first two derivatives vanish. -/
lemma physCutoff_derivs_outer {R : ℝ} {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) {X : ℝ}
    (hX : 2 * R < |X|) : χ X = 0 ∧ deriv χ X = 0 ∧ deriv (deriv χ) X = 0 := by
  obtain ⟨-, -, -, -, hzero⟩ := hχ
  have hopen : IsOpen {Y : ℝ | 2 * R < |Y|} := isOpen_lt continuous_const continuous_abs
  have hev : ∀ Y : ℝ, 2 * R < |Y| → χ =ᶠ[𝓝 Y] fun _ => (0 : ℝ) := by
    intro Y hY
    filter_upwards [hopen.mem_nhds hY] with Z hZ
    exact hzero Z (le_of_lt hZ)
  have hev1 : deriv χ =ᶠ[𝓝 X] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hX] with Y hY
    rw [(hev Y hY).deriv_eq]
    simp
  refine ⟨hzero X hX.le, ?_, ?_⟩
  · rw [(hev X hX).deriv_eq]
    simp
  · rw [hev1.deriv_eq]
    simp

/-- The second derivative of a physical cutoff is continuous and bounded. -/
lemma physCutoff_deriv2_bounded {R : ℝ} {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    Continuous (deriv (deriv χ)) ∧ ∃ S : ℝ, 0 ≤ S ∧ ∀ X, |deriv (deriv χ) X| ≤ S := by
  have hsm := hχ.1
  have hc : Continuous (deriv (deriv χ)) :=
    (contDiff_infty_iff_deriv.mp hsm).2.continuous_deriv (by simp)
  refine ⟨hc, ?_⟩
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := -(2 * |R| + 1)) (b := 2 * |R| + 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max S 0, le_max_right _ _, fun X => ?_⟩
  by_cases hX : |X| ≤ 2 * |R| + 1
  · have := hS X (abs_le.mp hX)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [not_le] at hX
    have hX' : 2 * R < |X| := by
      have : R ≤ |R| := le_abs_self R
      linarith
    rw [(physCutoff_derivs_outer hχ hX').2.2]
    simp

/-! ### Elementary bounds -/

lemma exp_sub_one_sub_abs_le {t : ℝ} (ht : t ≤ 2) : |Real.exp t - 1 - t| ≤ 9 + |t| := by
  have h1 : Real.exp t ≤ 8 := (Real.exp_le_exp.mpr ht).trans exp_two_le_eight
  have h0 : 0 < Real.exp t := Real.exp_pos t
  rw [abs_le]
  constructor
  · linarith [neg_abs_le t, le_abs_self t]
  · linarith [neg_abs_le t, le_abs_self t]

lemma exp_sub_one_abs_le {t : ℝ} (ht : t ≤ 2) : |Real.exp t - 1| ≤ 9 := by
  have h1 : Real.exp t ≤ 8 := (Real.exp_le_exp.mpr ht).trans exp_two_le_eight
  have h0 : 0 < Real.exp t := Real.exp_pos t
  rw [abs_le]
  constructor <;> linarith

lemma five_term_abs {a t1 n2 t3 t4 t5 A n l m : ℝ} (ha : |a| ≤ A) (h1 : |t1| ≤ n)
    (h2 : |n2| ≤ n) (h3 : 0 ≤ t3) (h3' : t3 ≤ l) (h4 : 0 ≤ t4) (h4' : t4 ≤ l)
    (h5 : |t5| ≤ m) : |-a + (t1 - n2) + (t3 - t4) - t5| ≤ A + 2 * n + l + m := by
  obtain ⟨a1, a2⟩ := abs_le.mp ha
  obtain ⟨b1, b2⟩ := abs_le.mp h1
  obtain ⟨c1, c2⟩ := abs_le.mp h2
  obtain ⟨d1, d2⟩ := abs_le.mp h5
  rw [abs_le]
  constructor <;> linarith

/-! ### The cutoff residual at one point of the annulus -/

set_option maxHeartbeats 1600000 in
/-- The two components of the cutoff residual at one point `x ≥ 1` of the annulus, in terms of
the values there: the diffusion commutator, the two nonlinear differences and the far reference
term are bounded by `M(1 + x)⁴`. -/
lemma cutres_annulus_real {ν lam L θ ξ1 ξ2 zu zv dzu dzv E f q1 q2 Φu Φv x P S₁ S₂ Kf Kv Ku Kw
    Cp Mu Mv : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hlam0 : 0 ≤ lam) (hlamL : lam ≤ L)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hξ1 : |ξ1| ≤ S₁) (hξ2 : |ξ2| ≤ S₂) (hx : 1 ≤ x)
    (hKf : 0 ≤ Kf) (hKv : 0 ≤ Kv) (hKu : 0 ≤ Ku) (hKw : 0 ≤ Kw) (hCp : 0 ≤ Cp)
    (hu : |zu| ≤ Kf * x ^ 2) (hf0 : 0 ≤ f) (hf : f ≤ Kf * x ^ 2)
    (hF0 : 0 ≤ f + zu) (hF : f + zu ≤ Kf * x ^ 2)
    (hv2 : zv ≤ 2) (hv : |zv| ≤ Kv * (1 + x))
    (hdu : |dzu| ≤ Ku * (1 + x) ^ 4) (hdv : |dzv| ≤ Kw * (1 + x) ^ 4)
    (hE0 : 0 ≤ E) (hE : E ≤ 6 * P ^ 2)
    (hp1 : E * Real.exp (zv + q1) ≤ Cp * P ^ 2) (hp2 : E * Real.exp (θ * zv + q2) ≤ Cp * P ^ 2)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hΦu : |Φu| ≤ Mu * (1 + x) ^ 4) (hΦv : |Φv| ≤ Mv * (1 + x) ^ 4) :
    |-(ν * (lam ^ 2 * ξ2 * zu + 2 * lam * ξ1 * dzu)) +
        (θ * (-(E * (f * (Real.exp zv - 1 - zv) + zu * (Real.exp zv - 1)))) -
          (-(E * (f * (Real.exp (θ * zv) - 1 - θ * zv) +
            θ * zu * (Real.exp (θ * zv) - 1))))) +
        θ * (-(E * (f + zu) * Real.exp zv * (Real.exp q1 - 1)) -
          -(E * (f + θ * zu) * Real.exp (θ * zv) * (Real.exp q2 - 1))) -
        (1 - θ) * Φu| +
      |-(lam ^ 2 * ξ2 * zv + 2 * lam * ξ1 * dzv) +
        (θ * (ν⁻¹ * (E * (f * (Real.exp zv - 1 - zv) + zu * (Real.exp zv - 1)))) -
          ν⁻¹ * (E * (f * (Real.exp (θ * zv) - 1 - θ * zv) +
            θ * zu * (Real.exp (θ * zv) - 1)))) +
        θ * (ν⁻¹ * (E * (f + zu) * Real.exp zv * (Real.exp q1 - 1)) -
          ν⁻¹ * (E * (f + θ * zu) * Real.exp (θ * zv) * (Real.exp q2 - 1))) -
        (1 - θ) * Φv| ≤
      (L ^ 2 * S₂ * (Kf + Kv) + 2 * L * S₁ * (Ku + Kw) + 36 * P ^ 2 * Kf * (18 + Kv) +
        3 * Kf * Cp * P ^ 2 + Mu + Mv) * (1 + x) ^ 4 := by
  have hx0 : 0 ≤ x := by linarith
  have h1x : 1 ≤ 1 + x := by linarith
  have hS₁ : 0 ≤ S₁ := le_trans (abs_nonneg _) hξ1
  have hS₂ : 0 ≤ S₂ := le_trans (abs_nonneg _) hξ2
  have hL0 : 0 ≤ L := le_trans hlam0 hlamL
  have hν0 : 0 < ν := by linarith
  have hνi0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
  have hνi2 : ν⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hν0 (by norm_num)]
    have : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    linarith
  have hp40 : (0 : ℝ) ≤ (1 + x) ^ 4 := by positivity
  have hx2 : x ^ 2 ≤ (1 + x) ^ 4 := by
    have h1 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
    have h2 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
    linarith
  have hx1 : 1 + x ≤ (1 + x) ^ 4 := by
    have := pow_le_pow_right₀ h1x (show 1 ≤ 4 by norm_num)
    simpa using this
  have hx3 : x ^ 2 * (1 + x) ≤ (1 + x) ^ 4 := by
    have h1 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
    have h2 : x ^ 2 * (1 + x) ≤ (1 + x) ^ 2 * (1 + x) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : (1 + x) ^ 2 * (1 + x) = (1 + x) ^ 3 := by ring
    have h4 : (1 + x) ^ 3 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
    linarith
  have hlam2 : lam ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlam0 hlamL 2
  -- the commutators
  have hcom : ∀ z dz Kz Kd : ℝ, 0 ≤ Kz → 0 ≤ Kd → |z| ≤ Kz * (1 + x) ^ 4 →
      |dz| ≤ Kd * (1 + x) ^ 4 →
      |lam ^ 2 * ξ2 * z + 2 * lam * ξ1 * dz| ≤ (L ^ 2 * S₂ * Kz + 2 * L * S₁ * Kd) *
        (1 + x) ^ 4 := by
    intro z dz Kz Kd hKz hKd hz hdz
    have h1 : |lam ^ 2 * ξ2 * z| ≤ L ^ 2 * S₂ * (Kz * (1 + x) ^ 4) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam)]
      exact mul_le_mul (mul_le_mul hlam2 hξ2 (abs_nonneg _) (sq_nonneg L)) hz (abs_nonneg _)
        (mul_nonneg (sq_nonneg L) hS₂)
    have h2 : |2 * lam * ξ1 * dz| ≤ 2 * L * S₁ * (Kd * (1 + x) ^ 4) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * lam)]
      exact mul_le_mul (mul_le_mul (by linarith) hξ1 (abs_nonneg _) (by positivity)) hdz
        (abs_nonneg _) (by positivity)
    have h3 := (abs_add_le (lam ^ 2 * ξ2 * z) (2 * lam * ξ1 * dz)).trans (add_le_add h1 h2)
    linarith
  have hzu4 : |zu| ≤ Kf * (1 + x) ^ 4 := hu.trans (mul_le_mul_of_nonneg_left hx2 hKf)
  have hzv4 : |zv| ≤ Kv * (1 + x) ^ 4 := hv.trans (mul_le_mul_of_nonneg_left hx1 hKv)
  have hau0 := hcom zu dzu Kf Ku hKf hKu hzu4 hdu
  have hau : |ν * (lam ^ 2 * ξ2 * zu + 2 * lam * ξ1 * dzu)| ≤
      (L ^ 2 * S₂ * Kf + 2 * L * S₁ * Ku) * (1 + x) ^ 4 := by
    rw [abs_mul, abs_of_pos hν0]
    have := mul_le_mul hν2 hau0 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hav := hcom zv dzv Kv Kw hKv hKw hzv4 hdv
  -- the exponential nonlinearity
  have hN : ∀ w u' : ℝ, w ≤ 2 → |w| ≤ |zv| → |u'| ≤ |zu| →
      |E * (f * (Real.exp w - 1 - w) + u' * (Real.exp w - 1))| ≤
        6 * P ^ 2 * Kf * (18 + Kv) * (1 + x) ^ 4 := by
    intro w u' hw2 hw hu'
    have e1 := exp_sub_one_sub_abs_le hw2
    have e2 := exp_sub_one_abs_le hw2
    have h1 : |f * (Real.exp w - 1 - w)| ≤ Kf * x ^ 2 * (9 + Kv * (1 + x)) := by
      rw [abs_mul, abs_of_nonneg hf0]
      exact mul_le_mul hf (e1.trans (by linarith)) (abs_nonneg _) (by positivity)
    have h2 : |u' * (Real.exp w - 1)| ≤ Kf * x ^ 2 * 9 := by
      rw [abs_mul]
      exact mul_le_mul (hu'.trans hu) e2 (abs_nonneg _) (by positivity)
    have h3 := (abs_add_le (f * (Real.exp w - 1 - w)) (u' * (Real.exp w - 1))).trans
      (add_le_add h1 h2)
    rw [abs_mul, abs_of_nonneg hE0]
    have h4 := mul_le_mul hE h3 (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 6 * P ^ 2)
    have h5 : Kf * x ^ 2 * (9 + Kv * (1 + x)) + Kf * x ^ 2 * 9 ≤
        Kf * (18 + Kv) * (1 + x) ^ 4 := by
      have e : Kf * x ^ 2 * (9 + Kv * (1 + x)) + Kf * x ^ 2 * 9 =
          Kf * (18 * x ^ 2 + Kv * (x ^ 2 * (1 + x))) := by ring
      rw [e]
      have h6 : 18 * x ^ 2 + Kv * (x ^ 2 * (1 + x)) ≤ 18 * (1 + x) ^ 4 + Kv * (1 + x) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hx3 hKv
        linarith
      have := mul_le_mul_of_nonneg_left h6 hKf
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 6 * P ^ 2)
    linarith
  have hθv2 : θ * zv ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hv2 hθ0
    linarith
  have hθv : |θ * zv| ≤ |zv| := by
    rw [abs_mul, abs_of_nonneg hθ0]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ1
  have hθu : |θ * zu| ≤ |zu| := by
    rw [abs_mul, abs_of_nonneg hθ0]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ1
  have hN1 := hN zv zu hv2 le_rfl le_rfl
  have hN2 := hN (θ * zv) (θ * zu) hθv2 hθv hθu
  -- the law correction
  have hLaw : ∀ g w q : ℝ, 0 ≤ g → g ≤ Kf * x ^ 2 → 0 ≤ q →
      E * Real.exp (w + q) ≤ Cp * P ^ 2 →
      0 ≤ E * g * Real.exp w * (Real.exp q - 1) ∧
        E * g * Real.exp w * (Real.exp q - 1) ≤ Kf * Cp * P ^ 2 * (1 + x) ^ 4 := by
    intro g w q hg0 hg hq hp
    have hq1' : 0 ≤ Real.exp q - 1 := by linarith [Real.one_le_exp hq]
    have hw0 : 0 < Real.exp w := Real.exp_pos w
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg hE0 hg0) hw0.le) hq1', ?_⟩
    have h1 : Real.exp w * (Real.exp q - 1) ≤ Real.exp (w + q) := by
      rw [Real.exp_add]
      have : Real.exp w * (Real.exp q - 1) = Real.exp w * Real.exp q - Real.exp w := by ring
      linarith
    have h2 : E * g * Real.exp w * (Real.exp q - 1) =
        g * (E * (Real.exp w * (Real.exp q - 1))) := by ring
    rw [h2]
    have h3 : E * (Real.exp w * (Real.exp q - 1)) ≤ Cp * P ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 hE0).trans hp
    have h4 : 0 ≤ E * (Real.exp w * (Real.exp q - 1)) :=
      mul_nonneg hE0 (mul_nonneg hw0.le hq1')
    have h5 := mul_le_mul hg h3 h4 (by positivity : (0 : ℝ) ≤ Kf * x ^ 2)
    have h6 : Kf * x ^ 2 * (Cp * P ^ 2) ≤ Kf * (1 + x) ^ 4 * (Cp * P ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hx2 hKf
    linarith
  have hg0 : 0 ≤ f + θ * zu := by
    have h1 := mul_nonneg (sub_nonneg.mpr hθ1) hf0
    have h2 := mul_nonneg hθ0 hF0
    linarith
  have hg1 : f + θ * zu ≤ Kf * x ^ 2 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hf)
    have h2 := mul_nonneg hθ0 (sub_nonneg.mpr hF)
    linarith
  obtain ⟨hL1a, hL1b⟩ := hLaw (f + zu) zv q1 hF0 hF hq1 hp1
  obtain ⟨hL2a, hL2b⟩ := hLaw (f + θ * zu) (θ * zv) q2 hg0 hg1 hq2 hp2
  -- names for the pieces
  obtain ⟨N1, hN1d⟩ : ∃ N1 : ℝ, N1 = E * (f * (Real.exp zv - 1 - zv) +
      zu * (Real.exp zv - 1)) := ⟨_, rfl⟩
  obtain ⟨N2, hN2d⟩ : ∃ N2 : ℝ, N2 = E * (f * (Real.exp (θ * zv) - 1 - θ * zv) +
      θ * zu * (Real.exp (θ * zv) - 1)) := ⟨_, rfl⟩
  obtain ⟨L1, hL1d⟩ : ∃ L1 : ℝ, L1 = E * (f + zu) * Real.exp zv * (Real.exp q1 - 1) :=
    ⟨_, rfl⟩
  obtain ⟨L2, hL2d⟩ : ∃ L2 : ℝ, L2 = E * (f + θ * zu) * Real.exp (θ * zv) *
      (Real.exp q2 - 1) := ⟨_, rfl⟩
  rw [← hN1d] at hN1
  rw [← hN2d] at hN2
  rw [← hL1d] at hL1a hL1b
  rw [← hL2d] at hL2a hL2b
  rw [← hN1d, ← hN2d, ← hL1d, ← hL2d]
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 6 * P ^ 2 * Kf * (18 + Kv) * (1 + x) ^ 4 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Kf * Cp * P ^ 2 * (1 + x) ^ 4 := ⟨_, rfl⟩
  rw [← hn] at hN1 hN2
  rw [← hl] at hL1b hL2b
  have hn0 : 0 ≤ n := le_trans (abs_nonneg _) hN1
  have hl0 : 0 ≤ l := le_trans hL1a hL1b
  have hθ1' : |1 - θ| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  -- the fuel component
  have hU : |-(ν * (lam ^ 2 * ξ2 * zu + 2 * lam * ξ1 * dzu)) + (θ * (-N1) - (-N2)) +
      θ * (-L1 - -L2) - (1 - θ) * Φu| ≤
      (L ^ 2 * S₂ * Kf + 2 * L * S₁ * Ku) * (1 + x) ^ 4 + 2 * n + l + Mu * (1 + x) ^ 4 := by
    have e : -(ν * (lam ^ 2 * ξ2 * zu + 2 * lam * ξ1 * dzu)) + (θ * (-N1) - (-N2)) +
        θ * (-L1 - -L2) - (1 - θ) * Φu =
        -(ν * (lam ^ 2 * ξ2 * zu + 2 * lam * ξ1 * dzu)) + (θ * (-N1) - (-N2)) +
        (θ * L2 - θ * L1) - (1 - θ) * Φu := by ring
    rw [e]
    refine five_term_abs hau ?_ ?_ (mul_nonneg hθ0 hL2a) ?_ (mul_nonneg hθ0 hL1a) ?_ ?_
    · rw [abs_mul, abs_neg, abs_of_nonneg hθ0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans hN1
    · rw [abs_neg]; exact hN2
    · exact (mul_le_of_le_one_left hL2a hθ1).trans hL2b
    · exact (mul_le_of_le_one_left hL1a hθ1).trans hL1b
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ1').trans hΦu
  -- the temperature component
  have hV : |-(lam ^ 2 * ξ2 * zv + 2 * lam * ξ1 * dzv) + (θ * (ν⁻¹ * N1) - ν⁻¹ * N2) +
      θ * (ν⁻¹ * L1 - ν⁻¹ * L2) - (1 - θ) * Φv| ≤
      (L ^ 2 * S₂ * Kv + 2 * L * S₁ * Kw) * (1 + x) ^ 4 + 2 * (2 * n) + 2 * l +
        Mv * (1 + x) ^ 4 := by
    have e : -(lam ^ 2 * ξ2 * zv + 2 * lam * ξ1 * dzv) + (θ * (ν⁻¹ * N1) - ν⁻¹ * N2) +
        θ * (ν⁻¹ * L1 - ν⁻¹ * L2) - (1 - θ) * Φv =
        -(lam ^ 2 * ξ2 * zv + 2 * lam * ξ1 * dzv) + (θ * (ν⁻¹ * N1) - ν⁻¹ * N2) +
        (θ * (ν⁻¹ * L1) - θ * (ν⁻¹ * L2)) - (1 - θ) * Φv := by ring
    rw [e]
    have hi1 : |ν⁻¹ * N1| ≤ 2 * n := by
      rw [abs_mul, abs_of_nonneg hνi0]
      exact mul_le_mul hνi2 hN1 (abs_nonneg _) (by norm_num)
    have hi2 : |ν⁻¹ * N2| ≤ 2 * n := by
      rw [abs_mul, abs_of_nonneg hνi0]
      exact mul_le_mul hνi2 hN2 (abs_nonneg _) (by norm_num)
    have hj1 : ν⁻¹ * L1 ≤ 2 * l := mul_le_mul hνi2 hL1b hL1a (by norm_num)
    have hj2 : ν⁻¹ * L2 ≤ 2 * l := mul_le_mul hνi2 hL2b hL2a (by norm_num)
    refine five_term_abs hav ?_ hi2 (mul_nonneg hθ0 (mul_nonneg hνi0 hL1a)) ?_
      (mul_nonneg hθ0 (mul_nonneg hνi0 hL2a)) ?_ ?_
    · rw [abs_mul, abs_of_nonneg hθ0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans hi1
    · exact (mul_le_of_le_one_left (mul_nonneg hνi0 hL1a) hθ1).trans hj1
    · exact (mul_le_of_le_one_left (mul_nonneg hνi0 hL2a) hθ1).trans hj2
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ1').trans hΦv
  have hfin : (L ^ 2 * S₂ * Kf + 2 * L * S₁ * Ku) * (1 + x) ^ 4 + 2 * n + l +
      Mu * (1 + x) ^ 4 + ((L ^ 2 * S₂ * Kv + 2 * L * S₁ * Kw) * (1 + x) ^ 4 + 2 * (2 * n) +
        2 * l + Mv * (1 + x) ^ 4) =
      (L ^ 2 * S₂ * (Kf + Kv) + 2 * L * S₁ * (Ku + Kw) + 36 * P ^ 2 * Kf * (18 + Kv) +
        3 * Kf * Cp * P ^ 2 + Mu + Mv) * (1 + x) ^ 4 := by
    rw [hn, hl]; ring
  linarith [add_le_add hU hV]

/-! ### The cutoff residual at a fixed time -/

set_option maxHeartbeats 3200000 in
/-- **The cutoff residual at a fixed time.** For abstract values of the raw field `Z`, the
reference columns and the cutoff, the two components of the residual `(cutresv6:residual)`
(in the form of `cutResPaperU`, `cutResPaperV`) are measurable on `(0, ∞)`, vanish on `(0, Ξ)`
and are bounded by `M(1 + x)⁴` beyond `Ξ = R/λ`, given the value, gradient and potential bounds
on the annulus `Ξ ≤ x ≤ 2Ξ` and the polynomial bound of the far reference term on `x ≥ Ξ`. -/
theorem cutres_fixed_time {ν lam R L Ξ P c μ b e ε h S₁ S₂ Kf Kv Ku Kw Cp Mu Mv : ℝ}
    {χ χ1 χ2 Zu Zv DZu DZv E f yh Q FaU FaV F0V SdU SdV Wc : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hR : 0 < R) (hlam : 0 < lam) (hlamL : lam ≤ L)
    (hΞ : Ξ = R / lam) (hΞ4 : 4 ≤ Ξ)
    (hKf : 0 ≤ Kf) (hKv : 0 ≤ Kv) (hKu : 0 ≤ Ku) (hKw : 0 ≤ Kw) (hCp : 0 ≤ Cp)
    (hχ01 : ∀ X, 0 ≤ χ X ∧ χ X ≤ 1)
    (hχin : ∀ X, |X| < R → χ X = 1 ∧ χ1 X = 0 ∧ χ2 X = 0)
    (hχout : ∀ X, 2 * R < |X| → χ X = 0 ∧ χ1 X = 0 ∧ χ2 X = 0)
    (hχ1 : ∀ X, |χ1 X| ≤ S₁) (hχ2 : ∀ X, |χ2 X| ≤ S₂)
    (mχ : Measurable χ) (mχ1 : Measurable χ1) (mχ2 : Measurable χ2) (mZu : Measurable Zu)
    (mZv : Measurable Zv) (mDZu : Measurable DZu) (mDZv : Measurable DZv) (mE : Measurable E)
    (mf : Measurable f) (myh : Measurable yh) (mQ : Measurable Q) (mFaU : Measurable FaU)
    (mFaV : Measurable FaV) (mF0V : Measurable F0V) (mWc : Measurable Wc)
    (hSdU : ∃ S' : ℝ → ℝ, Measurable S' ∧ ∀ x, Ξ ≤ x → S' x = SdU x)
    (hSdV : ∃ S' : ℝ → ℝ, Measurable S' ∧ ∀ x, Ξ ≤ x → S' x = SdV x)
    (hann : ∀ x ∈ Icc Ξ (2 * Ξ),
      |Zu x| ≤ Kf * x ^ 2 ∧ 0 ≤ f x ∧ f x ≤ Kf * x ^ 2 ∧ 0 ≤ f x + Zu x ∧
      f x + Zu x ≤ Kf * x ^ 2 ∧ Zv x ≤ 2 ∧ |Zv x| ≤ Kv * (1 + x) ∧
      |DZu x| ≤ Ku * (1 + x) ^ 4 ∧ |DZv x| ≤ Kw * (1 + x) ^ 4 ∧
      0 ≤ E x ∧ E x ≤ 6 * P ^ 2 ∧
      E x * Real.exp (Zv x + Q (yh x + Zv x)) ≤ Cp * P ^ 2 ∧
      E x * Real.exp (χ (lam * x) * Zv x + Q (yh x + χ (lam * x) * Zv x)) ≤ Cp * P ^ 2 ∧
      0 ≤ Q (yh x + Zv x) ∧ 0 ≤ Q (yh x + χ (lam * x) * Zv x))
    (hfar : ∀ x, Ξ ≤ x →
      |c * FaU x + 2 * μ * b * f x + (e * f x - e * SdU x)| ≤ Mu * (1 + x) ^ 4 ∧
      |c * FaV x + (e * F0V x + ε * Wc x - e * SdV x) - 2 * ε * h| ≤ Mv * (1 + x) ^ 4) :
    AEStronglyMeasurable (fun x => -(ν * (lam ^ 2 * χ2 (lam * x) * Zu x + 2 * lam * χ1 (lam * x) * DZu x)) +
        (χ (lam * x) * (-(E x * (f x * (Real.exp (Zv x) - 1 - Zv x) +
            Zu x * (Real.exp (Zv x) - 1)))) -
          (-(E x * (f x * (Real.exp (χ (lam * x) * Zv x) - 1 - χ (lam * x) * Zv x) +
            χ (lam * x) * Zu x * (Real.exp (χ (lam * x) * Zv x) - 1))))) +
        χ (lam * x) *
          (-(E x * (f x + Zu x) * Real.exp (Zv x) * (Real.exp (Q (yh x + Zv x)) - 1)) -
            -(E x * (f x + χ (lam * x) * Zu x) * Real.exp (χ (lam * x) * Zv x) *
              (Real.exp (Q (yh x + χ (lam * x) * Zv x)) - 1))) -
        (1 - χ (lam * x)) * (c * FaU x + 2 * μ * b * f x + (e * f x - e * SdU x))) (volume.restrict (Ioi 0)) ∧
    AEStronglyMeasurable (fun x => -(lam ^ 2 * χ2 (lam * x) * Zv x + 2 * lam * χ1 (lam * x) * DZv x) +
        (χ (lam * x) * (ν⁻¹ * (E x * (f x * (Real.exp (Zv x) - 1 - Zv x) +
            Zu x * (Real.exp (Zv x) - 1)))) -
          ν⁻¹ * (E x * (f x * (Real.exp (χ (lam * x) * Zv x) - 1 - χ (lam * x) * Zv x) +
            χ (lam * x) * Zu x * (Real.exp (χ (lam * x) * Zv x) - 1)))) +
        χ (lam * x) *
          (ν⁻¹ * (E x * (f x + Zu x) * Real.exp (Zv x) * (Real.exp (Q (yh x + Zv x)) - 1)) -
            ν⁻¹ * (E x * (f x + χ (lam * x) * Zu x) * Real.exp (χ (lam * x) * Zv x) *
              (Real.exp (Q (yh x + χ (lam * x) * Zv x)) - 1))) -
        (1 - χ (lam * x)) * (c * FaV x + (e * F0V x + ε * Wc x - e * SdV x) - 2 * ε * h)) (volume.restrict (Ioi 0)) ∧
    (∀ x, 0 < x → x < Ξ → (-(ν * (lam ^ 2 * χ2 (lam * x) * Zu x + 2 * lam * χ1 (lam * x) * DZu x)) +
        (χ (lam * x) * (-(E x * (f x * (Real.exp (Zv x) - 1 - Zv x) +
            Zu x * (Real.exp (Zv x) - 1)))) -
          (-(E x * (f x * (Real.exp (χ (lam * x) * Zv x) - 1 - χ (lam * x) * Zv x) +
            χ (lam * x) * Zu x * (Real.exp (χ (lam * x) * Zv x) - 1))))) +
        χ (lam * x) *
          (-(E x * (f x + Zu x) * Real.exp (Zv x) * (Real.exp (Q (yh x + Zv x)) - 1)) -
            -(E x * (f x + χ (lam * x) * Zu x) * Real.exp (χ (lam * x) * Zv x) *
              (Real.exp (Q (yh x + χ (lam * x) * Zv x)) - 1))) -
        (1 - χ (lam * x)) * (c * FaU x + 2 * μ * b * f x + (e * f x - e * SdU x))) = 0 ∧ (-(lam ^ 2 * χ2 (lam * x) * Zv x + 2 * lam * χ1 (lam * x) * DZv x) +
        (χ (lam * x) * (ν⁻¹ * (E x * (f x * (Real.exp (Zv x) - 1 - Zv x) +
            Zu x * (Real.exp (Zv x) - 1)))) -
          ν⁻¹ * (E x * (f x * (Real.exp (χ (lam * x) * Zv x) - 1 - χ (lam * x) * Zv x) +
            χ (lam * x) * Zu x * (Real.exp (χ (lam * x) * Zv x) - 1)))) +
        χ (lam * x) *
          (ν⁻¹ * (E x * (f x + Zu x) * Real.exp (Zv x) * (Real.exp (Q (yh x + Zv x)) - 1)) -
            ν⁻¹ * (E x * (f x + χ (lam * x) * Zu x) * Real.exp (χ (lam * x) * Zv x) *
              (Real.exp (Q (yh x + χ (lam * x) * Zv x)) - 1))) -
        (1 - χ (lam * x)) * (c * FaV x + (e * F0V x + ε * Wc x - e * SdV x) - 2 * ε * h)) = 0) ∧
    (∀ x, Ξ ≤ x → |-(ν * (lam ^ 2 * χ2 (lam * x) * Zu x + 2 * lam * χ1 (lam * x) * DZu x)) +
        (χ (lam * x) * (-(E x * (f x * (Real.exp (Zv x) - 1 - Zv x) +
            Zu x * (Real.exp (Zv x) - 1)))) -
          (-(E x * (f x * (Real.exp (χ (lam * x) * Zv x) - 1 - χ (lam * x) * Zv x) +
            χ (lam * x) * Zu x * (Real.exp (χ (lam * x) * Zv x) - 1))))) +
        χ (lam * x) *
          (-(E x * (f x + Zu x) * Real.exp (Zv x) * (Real.exp (Q (yh x + Zv x)) - 1)) -
            -(E x * (f x + χ (lam * x) * Zu x) * Real.exp (χ (lam * x) * Zv x) *
              (Real.exp (Q (yh x + χ (lam * x) * Zv x)) - 1))) -
        (1 - χ (lam * x)) * (c * FaU x + 2 * μ * b * f x + (e * f x - e * SdU x))| + |-(lam ^ 2 * χ2 (lam * x) * Zv x + 2 * lam * χ1 (lam * x) * DZv x) +
        (χ (lam * x) * (ν⁻¹ * (E x * (f x * (Real.exp (Zv x) - 1 - Zv x) +
            Zu x * (Real.exp (Zv x) - 1)))) -
          ν⁻¹ * (E x * (f x * (Real.exp (χ (lam * x) * Zv x) - 1 - χ (lam * x) * Zv x) +
            χ (lam * x) * Zu x * (Real.exp (χ (lam * x) * Zv x) - 1)))) +
        χ (lam * x) *
          (ν⁻¹ * (E x * (f x + Zu x) * Real.exp (Zv x) * (Real.exp (Q (yh x + Zv x)) - 1)) -
            ν⁻¹ * (E x * (f x + χ (lam * x) * Zu x) * Real.exp (χ (lam * x) * Zv x) *
              (Real.exp (Q (yh x + χ (lam * x) * Zv x)) - 1))) -
        (1 - χ (lam * x)) * (c * FaV x + (e * F0V x + ε * Wc x - e * SdV x) - 2 * ε * h)| ≤
      (L ^ 2 * S₂ * (Kf + Kv) + 2 * L * S₁ * (Ku + Kw) + 36 * P ^ 2 * Kf * (18 + Kv) +
        3 * Kf * Cp * P ^ 2 + Mu + Mv) * (1 + x) ^ 4) := by
  obtain ⟨SU, mSU, hSU⟩ := hSdU
  obtain ⟨SV, mSV, hSV⟩ := hSdV
  have elam : lam * Ξ = R := by rw [hΞ]; field_simp
  have hΞ0 : 0 < Ξ := by linarith
  have hS₁ : 0 ≤ S₁ := le_trans (abs_nonneg _) (hχ1 0)
  have hS₂ : 0 ≤ S₂ := le_trans (abs_nonneg _) (hχ2 0)
  have hL0 : 0 ≤ L := le_trans hlam.le hlamL
  have hin : ∀ x, 0 < x → x < Ξ → |lam * x| < R := by
    intro x hx0 hx
    rw [abs_of_nonneg (by positivity)]
    have : lam * x < lam * Ξ := mul_lt_mul_of_pos_left hx hlam
    linarith
  have hout : ∀ x, 2 * Ξ < x → 2 * R < |lam * x| := by
    intro x hx
    have hx0 : 0 < x := by linarith
    rw [abs_of_nonneg (by positivity)]
    have : lam * (2 * Ξ) < lam * x := mul_lt_mul_of_pos_left hx hlam
    have e2 : lam * (2 * Ξ) = 2 * R := by rw [← elam]; ring
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm : Measurable (fun x => -(ν * (lam ^ 2 * χ2 (lam * x) * Zu x + 2 * lam * χ1 (lam * x) * DZu x)) +
        (χ (lam * x) * (-(E x * (f x * (Real.exp (Zv x) - 1 - Zv x) +
            Zu x * (Real.exp (Zv x) - 1)))) -
          (-(E x * (f x * (Real.exp (χ (lam * x) * Zv x) - 1 - χ (lam * x) * Zv x) +
            χ (lam * x) * Zu x * (Real.exp (χ (lam * x) * Zv x) - 1))))) +
        χ (lam * x) *
          (-(E x * (f x + Zu x) * Real.exp (Zv x) * (Real.exp (Q (yh x + Zv x)) - 1)) -
            -(E x * (f x + χ (lam * x) * Zu x) * Real.exp (χ (lam * x) * Zv x) *
              (Real.exp (Q (yh x + χ (lam * x) * Zv x)) - 1))) -
        (1 - χ (lam * x)) * (c * FaU x + 2 * μ * b * f x + (e * f x - e * SU x))) := by fun_prop
    refine hm.aestronglyMeasurable.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    rcases lt_or_ge x Ξ with hlt | hge
    · have h1 := (hχin (lam * x) (hin x hx0 hlt)).1
      simp only [h1, sub_self, zero_mul]
    · rw [hSU x hge]
  · have hm : Measurable (fun x => -(lam ^ 2 * χ2 (lam * x) * Zv x + 2 * lam * χ1 (lam * x) * DZv x) +
        (χ (lam * x) * (ν⁻¹ * (E x * (f x * (Real.exp (Zv x) - 1 - Zv x) +
            Zu x * (Real.exp (Zv x) - 1)))) -
          ν⁻¹ * (E x * (f x * (Real.exp (χ (lam * x) * Zv x) - 1 - χ (lam * x) * Zv x) +
            χ (lam * x) * Zu x * (Real.exp (χ (lam * x) * Zv x) - 1)))) +
        χ (lam * x) *
          (ν⁻¹ * (E x * (f x + Zu x) * Real.exp (Zv x) * (Real.exp (Q (yh x + Zv x)) - 1)) -
            ν⁻¹ * (E x * (f x + χ (lam * x) * Zu x) * Real.exp (χ (lam * x) * Zv x) *
              (Real.exp (Q (yh x + χ (lam * x) * Zv x)) - 1))) -
        (1 - χ (lam * x)) * (c * FaV x + (e * F0V x + ε * Wc x - e * SV x) - 2 * ε * h)) := by fun_prop
    refine hm.aestronglyMeasurable.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    rcases lt_or_ge x Ξ with hlt | hge
    · have h1 := (hχin (lam * x) (hin x hx0 hlt)).1
      simp only [h1, sub_self, zero_mul]
    · rw [hSV x hge]
  · intro x hx0 hx
    obtain ⟨h1, h2, h3⟩ := hχin (lam * x) (hin x hx0 hx)
    constructor
    · rw [h1, h2, h3]
      simp only [one_mul, mul_zero, zero_mul, sub_self]
      ring
    · rw [h1, h2, h3]
      simp only [one_mul, mul_zero, zero_mul, sub_self]
      ring
  · intro x hx
    have hx4 : 4 ≤ x := hΞ4.trans hx
    have hx0 : 0 < x := by linarith
    obtain ⟨hfu, hfv⟩ := hfar x hx
    have hp40 : (0 : ℝ) ≤ (1 + x) ^ 4 := by positivity
    rcases le_or_gt x (2 * Ξ) with h2 | h2
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ :=
        hann x ⟨hx, h2⟩
      obtain ⟨c0, c1⟩ := hχ01 (lam * x)
      exact cutres_annulus_real (ν := ν) (lam := lam) (L := L) (θ := χ (lam * x))
        (ξ1 := χ1 (lam * x)) (ξ2 := χ2 (lam * x)) (zu := Zu x) (zv := Zv x) (dzu := DZu x)
        (dzv := DZv x) (E := E x) (f := f x) (q1 := Q (yh x + Zv x))
        (q2 := Q (yh x + χ (lam * x) * Zv x))
        (Φu := c * FaU x + 2 * μ * b * f x + (e * f x - e * SdU x))
        (Φv := c * FaV x + (e * F0V x + ε * Wc x - e * SdV x) - 2 * ε * h) (x := x) (P := P)
        hν1 hν2 hlam.le hlamL c0 c1 (hχ1 _) (hχ2 _) (by linarith) hKf hKv hKu hKw hCp
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 hfu hfv
    · obtain ⟨h1, h2', h3⟩ := hχout (lam * x) (hout x h2)
      have eU : (-(ν * (lam ^ 2 * χ2 (lam * x) * Zu x + 2 * lam * χ1 (lam * x) * DZu x)) +
        (χ (lam * x) * (-(E x * (f x * (Real.exp (Zv x) - 1 - Zv x) +
            Zu x * (Real.exp (Zv x) - 1)))) -
          (-(E x * (f x * (Real.exp (χ (lam * x) * Zv x) - 1 - χ (lam * x) * Zv x) +
            χ (lam * x) * Zu x * (Real.exp (χ (lam * x) * Zv x) - 1))))) +
        χ (lam * x) *
          (-(E x * (f x + Zu x) * Real.exp (Zv x) * (Real.exp (Q (yh x + Zv x)) - 1)) -
            -(E x * (f x + χ (lam * x) * Zu x) * Real.exp (χ (lam * x) * Zv x) *
              (Real.exp (Q (yh x + χ (lam * x) * Zv x)) - 1))) -
        (1 - χ (lam * x)) * (c * FaU x + 2 * μ * b * f x + (e * f x - e * SdU x))) = -(c * FaU x + 2 * μ * b * f x + (e * f x - e * SdU x)) := by
        rw [h1, h2', h3]
        simp only [zero_mul, mul_zero, Real.exp_zero]
        ring
      have eV : (-(lam ^ 2 * χ2 (lam * x) * Zv x + 2 * lam * χ1 (lam * x) * DZv x) +
        (χ (lam * x) * (ν⁻¹ * (E x * (f x * (Real.exp (Zv x) - 1 - Zv x) +
            Zu x * (Real.exp (Zv x) - 1)))) -
          ν⁻¹ * (E x * (f x * (Real.exp (χ (lam * x) * Zv x) - 1 - χ (lam * x) * Zv x) +
            χ (lam * x) * Zu x * (Real.exp (χ (lam * x) * Zv x) - 1)))) +
        χ (lam * x) *
          (ν⁻¹ * (E x * (f x + Zu x) * Real.exp (Zv x) * (Real.exp (Q (yh x + Zv x)) - 1)) -
            ν⁻¹ * (E x * (f x + χ (lam * x) * Zu x) * Real.exp (χ (lam * x) * Zv x) *
              (Real.exp (Q (yh x + χ (lam * x) * Zv x)) - 1))) -
        (1 - χ (lam * x)) * (c * FaV x + (e * F0V x + ε * Wc x - e * SdV x) - 2 * ε * h)) =
          -(c * FaV x + (e * F0V x + ε * Wc x - e * SdV x) - 2 * ε * h) := by
        rw [h1, h2', h3]
        simp only [zero_mul, mul_zero, Real.exp_zero]
        ring
      rw [eU, eV, abs_neg, abs_neg]
      have hrest : 0 ≤ L ^ 2 * S₂ * (Kf + Kv) + 2 * L * S₁ * (Ku + Kw) +
          36 * P ^ 2 * Kf * (18 + Kv) + 3 * Kf * Cp * P ^ 2 := by positivity
      have := mul_nonneg hrest hp40
      linarith [hfu, hfv]


/-! ### Scalar lemmas for the chart form -/

/-- The fuel barrier on the annulus is at most quadratic: from `E ≥ P²/(50x²)`, `Q_B ≥ 0`,
`δ ≤ 1`, `P ≥ 1`. -/
lemma barrier_le_sq {Cst a δ P Jf E Q bh x : ℝ} (hCst : 0 ≤ Cst) (ha : 0 ≤ a) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1) (hP : 1 ≤ P) (hJf : 0 ≤ Jf) (hQ : 0 ≤ Q) (hx : 0 < x)
    (hE : 1 / 50 * P ^ 2 / x ^ 2 ≤ E) (hbx : bh ≤ x) :
    Cst * a * δ ^ 2 * P ^ (-Jf) / (E * Real.exp Q) * √(bh / x) ≤ 50 * Cst * a * x ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hE0 : 0 < 1 / 50 * P ^ 2 / x ^ 2 := by positivity
  have hEpos : 0 < E := lt_of_lt_of_le hE0 hE
  have hexpQ : 1 ≤ Real.exp Q := Real.one_le_exp hQ
  have hden : 1 / 50 * P ^ 2 / x ^ 2 ≤ E * Real.exp Q := by
    calc 1 / 50 * P ^ 2 / x ^ 2 ≤ E := hE
      _ = E * 1 := (mul_one _).symm
      _ ≤ E * Real.exp Q := mul_le_mul_of_nonneg_left hexpQ hEpos.le
  have hsq1 : √(bh / x) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hx).mpr hbx)
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0 hδ
  have hPJ : P ^ (-Jf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
  have hPJ0 : 0 ≤ P ^ (-Jf) := Real.rpow_nonneg hP0.le _
  have hnum : Cst * a * δ ^ 2 * P ^ (-Jf) ≤ Cst * a := by
    have h1 : δ ^ 2 * P ^ (-Jf) ≤ 1 * 1 := mul_le_mul hδ2 hPJ hPJ0 (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCst ha)
    linarith
  have hnum0 : 0 ≤ Cst * a * δ ^ 2 * P ^ (-Jf) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCst ha) (sq_nonneg _)) hPJ0
  have h1 : Cst * a * δ ^ 2 * P ^ (-Jf) / (E * Real.exp Q) ≤
      Cst * a * δ ^ 2 * P ^ (-Jf) / (1 / 50 * P ^ 2 / x ^ 2) :=
    div_le_div_of_nonneg_left hnum0 hE0 hden
  have h2 : Cst * a * δ ^ 2 * P ^ (-Jf) / (1 / 50 * P ^ 2 / x ^ 2) ≤
      Cst * a / (1 / 50 * P ^ 2 / x ^ 2) := div_le_div_of_nonneg_right hnum hE0.le
  have h3 : Cst * a / (1 / 50 * P ^ 2 / x ^ 2) = 50 * Cst * a * x ^ 2 / P ^ 2 := by
    field_simp
  have h4 : 50 * Cst * a * x ^ 2 / P ^ 2 ≤ 50 * Cst * a * x ^ 2 :=
    div_le_self (by positivity) (one_le_pow₀ hP)
  have h5 : 0 ≤ Cst * a * δ ^ 2 * P ^ (-Jf) / (E * Real.exp Q) :=
    div_nonneg hnum0 (mul_nonneg hEpos.le (Real.exp_pos _).le)
  calc Cst * a * δ ^ 2 * P ^ (-Jf) / (E * Real.exp Q) * √(bh / x)
      ≤ Cst * a * δ ^ 2 * P ^ (-Jf) / (E * Real.exp Q) * 1 := mul_le_mul_of_nonneg_left hsq1 h5
    _ ≤ 50 * Cst * a * x ^ 2 := by rw [mul_one]; linarith

/-- The hot fuel gradient bound in the form `|u_x| ≤ 2n_f(1 + x)⁴`. -/
lemma fuel_grad_le_poly {nf δ P Jf a x d : ℝ} (hnf : 0 ≤ nf) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hP : 1 ≤ P) (hJf : 0 ≤ Jf) (ha0 : 0 ≤ a) (haP : a ≤ P) (hx : 1 ≤ x)
    (h : |-(x * d)| ≤ nf * δ ^ 2 * P ^ (-Jf - 1) *
      (x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ))) :
    |d| ≤ 2 * nf * (1 + x) ^ 4 := by
  have hP0 : 0 < P := by linarith
  have hx0 : 0 ≤ x := by linarith
  have h1x : (1 : ℝ) ≤ 1 + x := by linarith
  have hd : |d| ≤ |-(x * d)| := by
    rw [abs_neg, abs_mul, abs_of_nonneg hx0]
    exact le_mul_of_one_le_left (abs_nonneg _) hx
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0 hδ
  have hPJ : P ^ (-Jf - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
  have hPJ0 : 0 ≤ P ^ (-Jf - 1) := Real.rpow_nonneg hP0.le _
  have h72 : (1 + x) ^ (7 / 2 : ℝ) ≤ (1 + x) ^ 4 := rpow_le_pow_four h1x (by norm_num)
  have hx52 : x ^ (5 / 2 : ℝ) ≤ (1 + x) ^ 4 :=
    ((Real.rpow_le_rpow hx0 (by linarith) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num))).trans h72
  have hx72 : x ^ (7 / 2 : ℝ) ≤ (1 + x) ^ 4 :=
    (Real.rpow_le_rpow hx0 (by linarith) (by norm_num)).trans h72
  have hx72' : 0 ≤ x ^ (7 / 2 : ℝ) := Real.rpow_nonneg hx0 _
  have hx52' : 0 ≤ x ^ (5 / 2 : ℝ) := Real.rpow_nonneg hx0 _
  have haP1 : a / P ≤ 1 := by rw [div_le_one hP0]; exact haP
  have haP0 : 0 ≤ a / P := div_nonneg ha0 hP0.le
  have hsum : x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ) ≤ 2 * (1 + x) ^ 4 := by
    have : a / P * x ^ (7 / 2 : ℝ) ≤ 1 * x ^ (7 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right haP1 hx72'
    linarith
  have hsum0 : 0 ≤ x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ) :=
    add_nonneg hx52' (mul_nonneg haP0 hx72')
  have h2 : nf * δ ^ 2 * P ^ (-Jf - 1) ≤ nf := by
    have h3 : δ ^ 2 * P ^ (-Jf - 1) ≤ 1 * 1 := mul_le_mul hδ2 hPJ hPJ0 (by norm_num)
    have := mul_le_mul_of_nonneg_left h3 hnf
    linarith
  have h4 : nf * δ ^ 2 * P ^ (-Jf - 1) * (x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ)) ≤
      nf * (2 * (1 + x) ^ 4) := mul_le_mul h2 hsum hsum0 hnf
  linarith

/-- The hot temperature gradient bound in the form `|v_x| ≤ n_t(1 + x)⁴`. -/
lemma temp_grad_le_poly {nt δ x d : ℝ} (hnt : 0 ≤ nt) (hδ : δ ≤ 1) (hx : 1 ≤ x)
    (h : |-(x * d)| ≤ nt * δ * (1 + x) ^ (5 / 2 : ℝ)) : |d| ≤ nt * (1 + x) ^ 4 := by
  have hx0 : 0 ≤ x := by linarith
  have h1x : (1 : ℝ) ≤ 1 + x := by linarith
  have hd : |d| ≤ |-(x * d)| := by
    rw [abs_neg, abs_mul, abs_of_nonneg hx0]
    exact le_mul_of_one_le_left (abs_nonneg _) hx
  have h52 : (1 + x) ^ (5 / 2 : ℝ) ≤ (1 + x) ^ 4 := rpow_le_pow_four h1x (by norm_num)
  have h520 : 0 ≤ (1 + x) ^ (5 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h1 : nt * δ ≤ nt := by
    have := mul_le_mul_of_nonneg_left hδ hnt
    linarith
  have h2 : nt * δ * (1 + x) ^ (5 / 2 : ℝ) ≤ nt * (1 + x) ^ 4 :=
    mul_le_mul h1 h52 h520 hnt
  linarith

/-- The far reference term `cF_a + 2μbF₀ + R_geo − 2εhJ_T` beyond the hot cut, from the hot
envelopes of the reference columns and the bounds of the chart scalars. -/
lemma far_reference_real {c μ b e ε h a P f FaU FaV SdU SdV Wc x : ℝ} (hx : 2 ≤ x)
    (hc : |c| ≤ 1) (hb : |b| ≤ 1) (hh : |h| ≤ 1) (he0 : 0 ≤ e) (he : e ≤ 1) (hε : |ε| ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ a / 4) (haP : a ≤ P) (hP : 1 ≤ P)
    (hf0 : 0 ≤ f) (hPf : P * f ≤ (1 + x) ^ (1 / 4 : ℝ)) (hFaU : |FaU| ≤ 5 * (P * f))
    (hFaV : |FaV| ≤ 5) (hSdU : |SdU| ≤ 100000 * (1 + x) ^ (5 / 4 : ℝ)) (hSdV : |SdV| ≤ 450)
    (hWc : |Wc| ≤ 2 * Real.log x + 60) :
    |c * FaU + 2 * μ * b * f + (e * f - e * SdU)| ≤ 100010 * (1 + x) ^ 4 ∧
      |c * FaV + (e * 0 + ε * Wc - e * SdV) - 2 * ε * h| ≤ 600 * (1 + x) ^ 4 := by
  have hx0 : 0 < x := by linarith
  have h1x : (1 : ℝ) ≤ 1 + x := by linarith
  have h14 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ 4 := rpow_le_pow_four h1x (by norm_num)
  have h54 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ 4 := rpow_le_pow_four h1x (by norm_num)
  have hp4 : (1 : ℝ) + x ≤ (1 + x) ^ 4 := by
    have := pow_le_pow_right₀ h1x (show 1 ≤ 4 by norm_num)
    simpa using this
  have hf1 : f ≤ P * f := le_mul_of_one_le_left hf0 hP
  have hμf : μ * f ≤ P * f / 4 := by
    have h1 : μ * f ≤ a / 4 * f := mul_le_mul_of_nonneg_right hμ hf0
    have h2 : a / 4 * f ≤ P / 4 * f := mul_le_mul_of_nonneg_right (by linarith) hf0
    linarith
  have hlog : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  constructor
  · have t1 : |c * FaU| ≤ 5 * (P * f) := by
      rw [abs_mul]
      have := mul_le_mul hc hFaU (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    have t2 : |2 * μ * b * f| ≤ 2 * (μ * f) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * μ), abs_of_nonneg hf0]
      have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * μ)
      have h3 := mul_le_mul_of_nonneg_right this hf0
      linarith
    have t3 : |e * f| ≤ f := by
      rw [abs_mul, abs_of_nonneg he0, abs_of_nonneg hf0]
      exact mul_le_of_le_one_left hf0 he
    have t4 : |e * SdU| ≤ 100000 * (1 + x) ^ (5 / 4 : ℝ) := by
      rw [abs_mul, abs_of_nonneg he0]
      exact (mul_le_of_le_one_left (abs_nonneg _) he).trans hSdU
    have hsum : |c * FaU + 2 * μ * b * f + (e * f - e * SdU)| ≤
        |c * FaU| + |2 * μ * b * f| + (|e * f| + |e * SdU|) := by
      have h1 := abs_add_le (c * FaU + 2 * μ * b * f) (e * f - e * SdU)
      have h2 := abs_add_le (c * FaU) (2 * μ * b * f)
      have h3 := abs_sub (e * f) (e * SdU)
      linarith
    linarith
  · have t1 : |c * FaV| ≤ 5 := by
      rw [abs_mul]
      have := mul_le_mul hc hFaV (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    have t2 : |ε * Wc| ≤ 2 * Real.log x + 60 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hε).trans hWc
    have t3 : |e * SdV| ≤ 450 := by
      rw [abs_mul, abs_of_nonneg he0]
      exact (mul_le_of_le_one_left (abs_nonneg _) he).trans hSdV
    have t4 : |2 * ε * h| ≤ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have := mul_le_mul hε hh (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    have hsum : |c * FaV + (e * 0 + ε * Wc - e * SdV) - 2 * ε * h| ≤
        |c * FaV| + (|ε * Wc| + |e * SdV|) + |2 * ε * h| := by
      have e0 : c * FaV + (e * 0 + ε * Wc - e * SdV) - 2 * ε * h =
          c * FaV + (ε * Wc - e * SdV) - 2 * ε * h := by ring
      rw [e0]
      have h1 := abs_sub (c * FaV + (ε * Wc - e * SdV)) (2 * ε * h)
      have h2 := abs_add_le (c * FaV) (ε * Wc - e * SdV)
      have h3 := abs_sub (ε * Wc) (e * SdV)
      linarith
    linarith

/-- `K P² ≤ e^B` when `K ≤ β`, `P ≤ 2βa`, `a ≤ 3β` and `B ≥ 7β`. -/
lemma cut_const_le_exp {K P β a B : ℝ} (hK : K ≤ β) (hβ : 18 ≤ β)
    (ha : a ≤ 3 * β) (hP0 : 0 ≤ P) (hP : P ≤ 2 * β * a) (hB : 7 * β ≤ B) :
    K * P ^ 2 ≤ Real.exp B := by
  have hβ0 : 0 ≤ β := by linarith
  have hβe : β ≤ Real.exp β := by linarith [Real.add_one_le_exp β]
  have h36 : (36 : ℝ) ≤ Real.exp (2 * β) := by
    have := Real.add_one_le_exp (2 * β)
    linarith
  have e5 : Real.exp β ^ 5 = Real.exp (5 * β) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hβ5 : β ^ 5 ≤ Real.exp (5 * β) := by
    rw [← e5]; exact pow_le_pow_left₀ hβ0 hβe 5
  have hP6 : P ≤ 6 * β ^ 2 := by
    have : 2 * β * a ≤ 2 * β * (3 * β) := mul_le_mul_of_nonneg_left ha (by linarith)
    nlinarith
  have hP2 : P ^ 2 ≤ (6 * β ^ 2) ^ 2 := pow_le_pow_left₀ hP0 hP6 2
  have h1 : K * P ^ 2 ≤ β * (6 * β ^ 2) ^ 2 := mul_le_mul hK hP2 (sq_nonneg _) hβ0
  have e2 : β * (6 * β ^ 2) ^ 2 = 36 * β ^ 5 := by ring
  have h3 : 36 * β ^ 5 ≤ Real.exp (2 * β) * Real.exp (5 * β) :=
    mul_le_mul h36 hβ5 (by positivity) (Real.exp_pos _).le
  have e4 : Real.exp (2 * β) * Real.exp (5 * β) = Real.exp (7 * β) := by
    rw [← Real.exp_add]; congr 1; ring
  have h5 : Real.exp (7 * β) ≤ Real.exp B := Real.exp_le_exp.mpr hB
  linarith

/-- The Gaussian factor beats every power of `P`: `e^{B − aΞ²/16} ≤ P^{−H}` for
`Ξ = R/λ`, `λ = e^{(𝒲 − B)/2 + h}`, once `𝒲 + 2h ≤ B/2` and `B` is large. -/
lemma cut_gauss_final {a B W h R H P lamv Ξ : ℝ} (hR : 0 < R) (ha : 1 ≤ a) (hH : 0 ≤ H)
    (hP : 0 < P) (hlogP : Real.log P ≤ a) (hlam : lamv = Real.exp ((W - B) / 2 + h))
    (hΞ : Ξ = R / lamv) (hWB : W + 2 * h ≤ B / 2) (hB1 : 1 ≤ B) (hB2 : 256 / R ^ 2 ≤ B)
    (hB3 : 256 * H / R ^ 2 ≤ B) :
    Real.exp (B - a * Ξ ^ 2 / 16) ≤ P ^ (-H) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hB0 : 0 ≤ B := by linarith
  have eΞ : Ξ ^ 2 = R ^ 2 * Real.exp (B - W - 2 * h) := by
    rw [hΞ, hlam, div_pow, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    push_cast
    ring
  have h1 : Real.exp (B / 2) ≤ Real.exp (B - W - 2 * h) := Real.exp_le_exp.mpr (by linarith)
  have h2 : (B / 2) ^ 2 / 2 ≤ Real.exp (B / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ B / 2)
    linarith
  have h3 : R ^ 2 * (B ^ 2 / 8) ≤ Ξ ^ 2 := by
    rw [eΞ]
    apply mul_le_mul_of_nonneg_left _ hR2.le
    have e : B ^ 2 / 8 = (B / 2) ^ 2 / 2 := by ring
    rw [e]; linarith
  have hRB : 256 ≤ R ^ 2 * B := by
    rw [div_le_iff₀ hR2] at hB2
    linarith
  have hRH : 256 * H ≤ R ^ 2 * B := by
    rw [div_le_iff₀ hR2] at hB3
    linarith
  have h4 : 256 * B ≤ R ^ 2 * B ^ 2 := by
    have := mul_le_mul_of_nonneg_right hRB hB0
    calc 256 * B ≤ R ^ 2 * B * B := this
      _ = R ^ 2 * B ^ 2 := by ring
  have h5 : 256 * H ≤ R ^ 2 * B ^ 2 := by
    have h6 : R ^ 2 * B ≤ R ^ 2 * B * B := le_mul_of_one_le_right (by positivity) hB1
    calc 256 * H ≤ R ^ 2 * B := hRH
      _ ≤ R ^ 2 * B * B := h6
      _ = R ^ 2 * B ^ 2 := by ring
  have ha0 : 0 ≤ a := by linarith
  have h7 : a * (R ^ 2 * (B ^ 2 / 8)) ≤ a * Ξ ^ 2 := mul_le_mul_of_nonneg_left h3 ha0
  have h8 : B + H * a ≤ a * (R ^ 2 * (B ^ 2 / 8)) / 16 := by
    have e : a * (R ^ 2 * (B ^ 2 / 8)) / 16 = a * (R ^ 2 * B ^ 2) / 256 +
        a * (R ^ 2 * B ^ 2) / 256 := by ring
    rw [e]
    have h9 : B ≤ a * (R ^ 2 * B ^ 2) / 256 := by
      have h10 : 1 * (R ^ 2 * B ^ 2) ≤ a * (R ^ 2 * B ^ 2) :=
        mul_le_mul_of_nonneg_right ha (by positivity)
      linarith
    have h11 : H * a ≤ a * (R ^ 2 * B ^ 2) / 256 := by
      have := mul_le_mul_of_nonneg_left h5 ha0
      linarith
    linarith
  have h12 : H * Real.log P ≤ H * a := mul_le_mul_of_nonneg_left hlogP hH
  rw [Real.rpow_def_of_pos hP]
  apply Real.exp_le_exp.mpr
  linarith

/-! ### Measurability of a parameter derivative -/

/-- If `g(β', ·)` is continuous for the parameters `β` and `β + 1/(n+1)` and differentiable in
`β'` at `β` for every `x ≥ Ξ`, then `x ↦ β ∂_β g(β, x)` agrees beyond `Ξ` with a measurable
function (a pointwise limit of difference quotients). -/
lemma exists_measurable_param_deriv {g : ℝ → ℝ → ℝ} {β Ξ : ℝ}
    (hcont : ∀ n : ℕ, Continuous (fun x => g (β + 1 / ((n : ℝ) + 1)) x))
    (hcont0 : Continuous (fun x => g β x))
    (hder : ∀ x, Ξ ≤ x → ∃ d, HasDerivAt (fun β' => g β' x) d β) :
    ∃ S' : ℝ → ℝ, Measurable S' ∧ ∀ x, Ξ ≤ x → S' x = β * deriv (fun β' => g β' x) β := by
  refine ⟨fun x => if Ξ ≤ x then β * deriv (fun β' => g β' x) β else 0, ?_,
    fun x hx => by simp only [hx, ↓reduceIte]⟩
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (x : ℝ) => if Ξ ≤ x then
      β * ((1 / ((n : ℝ) + 1))⁻¹ * (g (β + 1 / ((n : ℝ) + 1)) x - g β x)) else 0)
    (fun n => ?_) ?_
  · refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact ((((hcont n).sub hcont0).measurable).const_mul _).const_mul _
  · rw [tendsto_pi_nhds]
    intro x
    by_cases hx : Ξ ≤ x
    · simp only [hx, ↓reduceIte]
      obtain ⟨d, hd⟩ := hder x hx
      rw [hd.deriv]
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hd
      have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ne_of_gt this
      exact (h1.comp hu).const_mul β
    · simp only [hx, ↓reduceIte]
      exact tendsto_const_nhds

/-! ### The potential bound for the cut-off temperature -/

set_option maxHeartbeats 3200000 in
/-- **The potential bound for the cut-off temperature.** In the setting of
`hot_potential_chart`, for every `θ ∈ [0, 1]` (in particular `θ = χ(λx)`): the temperature
`y_h + θv` lies on the physical branch, `Q_B(y_h + θv) ≥ 0`, and
`Ee^{θv + Q_B(y_h + θv)} ≤ C_pP_b²` (the temperature represented by `θv` is the convex
combination `(1 − θ)T_ref + θT`). -/
theorem hot_potential_chart_cut {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng : PosPoly) {Re Kh : ℝ} (hRe : 0 < Re) (hKh : 86 ≤ Kh) :
    ∃ (Cp βstar : ℝ), 0 ≤ Cp ∧ 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          (y.state s).rawZv ν ρ T x ≤ 2 →
          ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          0 ≤ lawQB ρ ((y.state s).B ρ)
            ((y.state s).yh ν x + θ * (y.state s).rawZv ν ρ T x) ∧
          profEvalE ν (y.β s) x * Real.exp (θ * (y.state s).rawZv ν ρ T x +
              lawQB ρ ((y.state s).B ρ)
                ((y.state s).yh ν x + θ * (y.state s).rawZv ν ρ T x)) ≤
            Cp * (y.state s).P ν ^ 2 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hρ1 : 1 ≤ ρ := le_trans (by norm_num) hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hKh0 : 0 < Kh := by linarith
  obtain ⟨βF, C₀, hC₀, hforce⟩ := hot_forcing_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨βC, hCFacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βB, hβB1, hBB⟩ := chartB_ge_seven hρ hKp
  obtain ⟨β5, hβ5, h5⟩ := posPoly_prod_small Ng M₀ 0 1 (by norm_num)
    (κ := pExp ρ - 1) (η := 1) (by linarith) (by norm_num)
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = |βC| + |βZ| + |βA| + |βB| + |β5| + |βF| + |Real.exp 1| + |8 * (ρ : ℝ) * Kplus| + |Real.exp (C₀ + |Real.log Re| + 1)| + |C₀ + 4| + 5 := ⟨_, rfl⟩
  have hs_C : βC ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βC), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_Z : βZ ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βZ), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_A : βA ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βA), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_B : βB ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βB), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_5 : β5 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β5), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_force : βF ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βF), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_E : Real.exp 1 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp 1), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_8K : 8 * (ρ : ℝ) * Kplus ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (8 * (ρ : ℝ) * Kplus), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_W : Real.exp (C₀ + |Real.log Re| + 1) ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_C0 : C₀ + 4 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (C₀ + 4), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_five : (5 : ℝ) ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  refine ⟨Real.exp (2 * C₀ + 7), βstar, (Real.exp_pos _).le, by linarith, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 s hs x hx hV
  have hH : ∀ s ∈ Icc s₀ s₁,
      Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧ 0 ≤ (y.state s).speedE ν ρ ∧
      (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) ∧
      |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) :=
    fun s hs => hH1 s hs
  have hβ₀pos : 0 < y.β s₀ := by linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH s hs).2.2.1)
  have hβt : βstar ≤ y.β s := hβs₀.trans (hmono s hs)
  obtain ⟨hK1, hK2, he0, he1, hbhc⟩ := hH s hs
  have Fc := hCFacts (y.β s) (hs_C.trans hβt) ν hνI
  have ha50 : (50000 : ℝ) ≤ refA ν (y.β s) := Fc.ha
  have ha1 : (1 : ℝ) ≤ refA ν (y.β s) := by linarith
  have halog : refA ν (y.β s) ≤ 3 * Real.log (y.β s) := Fc.halog
  have hβ5 : (5 : ℝ) ≤ y.β s := hs_five.trans hβt
  have hβ0 : 0 < y.β s := by linarith
  have hK0 : 0 < y.K s := by linarith
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β s) := Fc.hPb
  have hP0 : 0 < Dyn.refP ν (y.β s) := by
    have : (0 : ℝ) < 10 ^ 8 := by norm_num
    linarith
  have hPβ : y.β s ≤ Dyn.refP ν (y.β s) := Fc.hPβ
  have hlogP0 : 0 ≤ Real.log (Dyn.refP ν (y.β s)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith)
  have hlog6 : (10 : ℝ) ^ 6 ≤ Real.log (y.β s) := Fc.hlogβ
  have hlog1 : 1 ≤ Real.log (y.β s) := by
    have : (1 : ℝ) ≤ 10 ^ 6 := by norm_num
    linarith
  have hσ1 : Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) ≤
      1 := by
    have h := h5 (y.β s) (hs_5.trans hβt) _ ha1 halog
    have hexp : (y.β s) ^ (1 - pExp ρ) = (y.β s) ^ (-(pExp ρ - 1)) := by congr 1; ring
    rw [pow_zero] at h
    rw [hexp]; linarith
  have hh1 : |y.h s| ≤ 1 := by
    linarith [abs_nonneg (y.state s).b, abs_nonneg (y.cVel ν s)]
  obtain ⟨hhl, hhu⟩ := abs_le.mp hh1
  have hB7 : 7 * y.β s * Real.log (y.β s) ≤ chartB ρ (y.β s) (y.K s) :=
    hBB (y.β s) (hs_B.trans hβt) (y.K s) hK0 hK2
  have hβB : y.β s ≤ chartB ρ (y.β s) (y.K s) := by
    have h2 : y.β s ≤ y.β s * Real.log (y.β s) := le_mul_of_one_le_right hβ0.le hlog1
    linarith
  have hB0 : 0 < chartB ρ (y.β s) (y.K s) := by linarith
  have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  -- the cut lies beyond the cut of the forcing lemma
  obtain ⟨hy, hy0⟩ := hZ (y.β s) (hs_Z.trans hβt) ν hνI
  have Fa := hA (y.β s) (hs_A.trans hβt) ν hνI _ hy hy0
  have hηR : innerC0 + Dyn.refP ν (y.β s) * (aR (y.β s) (mZero canonK canonK' (y.β s) ν) - 1) =
      cutZ (y.β s) := Fa.hηR
  have haR : aR (y.β s) (mZero canonK canonK' (y.β s) ν) =
      1 + (cutZ (y.β s) - innerC0) / Dyn.refP ν (y.β s) := by
    have : Dyn.refP ν (y.β s) * (aR (y.β s) (mZero canonK canonK' (y.β s) ν) - 1) =
        cutZ (y.β s) - innerC0 := by linarith
    field_simp
    linarith
  have hcut80 : aR (y.β s) (mZero canonK canonK' (y.β s) ν) +
      80 * Real.log (Dyn.refP ν (y.β s)) / Dyn.refP ν (y.β s) ≤
      cutPoint Kh (Dyn.refP ν (y.β s)) := by
    rw [haR]
    show _ ≤ 1 + (Kh * Real.log (Dyn.refP ν (y.β s)) - innerC0) / Dyn.refP ν (y.β s)
    have hcutZ : cutZ (y.β s) = 6 * Real.log (y.β s) := rfl
    rw [hcutZ]
    have hlogβP : Real.log (y.β s) ≤ Real.log (Dyn.refP ν (y.β s)) := Real.log_le_log hβ0 hPβ
    have h1 : 86 * Real.log (Dyn.refP ν (y.β s)) ≤ Kh * Real.log (Dyn.refP ν (y.β s)) :=
      mul_le_mul_of_nonneg_right hKh hlogP0
    have h2 : 6 * Real.log (y.β s) - innerC0 + 80 * Real.log (Dyn.refP ν (y.β s)) ≤
        Kh * Real.log (Dyn.refP ν (y.β s)) - innerC0 := by linarith
    have e : 1 + (6 * Real.log (y.β s) - innerC0) / Dyn.refP ν (y.β s) +
        80 * Real.log (Dyn.refP ν (y.β s)) / Dyn.refP ν (y.β s) =
        1 + (6 * Real.log (y.β s) - innerC0 + 80 * Real.log (Dyn.refP ν (y.β s))) /
          Dyn.refP ν (y.β s) := by ring
    rw [e]
    have := div_le_div_of_nonneg_right h2 hP0.le
    linarith
  have hx1 : cutPoint Kh (Dyn.refP ν (y.β s)) ≤ x := hx.1
  have hx2 : x ≤ Re / (y.state s).lam ρ := hx.2
  have hR1 : 1 ≤ aR (y.β s) (mZero canonK canonK' (y.β s) ν) := Fa.hR1
  have hx80 : x ≥ aR (y.β s) (mZero canonK canonK' (y.β s) ν) +
      20 * ((1 : ℝ) + 3) * Real.log (Dyn.refP ν (y.β s)) / Dyn.refP ν (y.β s) := by
    have e : 20 * ((1 : ℝ) + 3) * Real.log (Dyn.refP ν (y.β s)) / Dyn.refP ν (y.β s) =
        80 * Real.log (Dyn.refP ν (y.β s)) / Dyn.refP ν (y.β s) := by ring
    rw [e]
    exact le_trans hcut80 hx1
  have hx1' : 1 ≤ x := by
    have : 0 ≤ 80 * Real.log (Dyn.refP ν (y.β s)) / Dyn.refP ν (y.β s) :=
      div_nonneg (mul_nonneg (by norm_num) hlogP0) hP0.le
    linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨⟨hyh, -, -, -, -⟩, -, -, -⟩ := hforce (y.β s) (hs_force.trans hβt) ν hνI
    (y.h s) 0 0 0 hh1 le_rfl le_rfl x hx80
  -- the shifted profile
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = (y.state s).yh ν x := ⟨_, rfl⟩
  have hYasm : Y = asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x -
      calW (y.β s) - 2 * y.h s := by
    rw [hYdef]
    show asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) |x| -
      (calW (y.β s) + 2 * y.h s) = _
    rw [abs_of_pos hx0]; ring
  have hY : |Y + 2 * Real.log x| ≤ C₀ := by rw [hYasm]; exact hyh
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1'
  have hYhi : Y ≤ C₀ := by linarith [(abs_le.mp hY).2]
  have hYlo : -(chartB ρ (y.β s) (y.K s)) ≤ Y := by
    have hyl : -C₀ - 2 * Real.log x ≤ Y := by linarith [(abs_le.mp hY).1]
    have hlogx : Real.log x ≤ Real.log Re -
        ((calW (y.β s) - chartB ρ (y.β s) (y.K s)) / 2 + y.h s) := by
      have h1 := Real.log_le_log hx0 hx2
      have h2 : Real.log (Re / (y.state s).lam ρ) = Real.log Re -
          Real.log ((y.state s).lam ρ) := Real.log_div hRe.ne' hlam0.ne'
      have h3 : Real.log ((y.state s).lam ρ) =
          (calW (y.β s) - chartB ρ (y.β s) (y.K s)) / 2 + y.h s := Real.log_exp _
      linarith
    have hWlow : 2 * Real.log (y.β s) ≤ calW (y.β s) := by
      unfold calW
      linarith [Real.log_nonneg hlog1]
    have hlogβ : C₀ + |Real.log Re| + 1 ≤ Real.log (y.β s) := by
      have := Real.log_le_log (Real.exp_pos _) (hs_W.trans hβt)
      rwa [Real.log_exp] at this
    have := le_abs_self (Real.log Re)
    linarith
  have hCB : C₀ + 2 ≤ chartB ρ (y.β s) (y.K s) := by
    have := hs_C0.trans hβt
    linarith
  -- physical nonnegativity
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (y.state s).rawZv ν ρ T x := ⟨_, rfl⟩
  have hV' : V ≤ 2 := by rw [hVdef]; exact hV
  obtain ⟨hΘ0, hqΘ', hΘB⟩ := theta_facts hρ hβ0 hK0
  have hq0 : 0 < (y.state s).q := div_pos hβ0 hK0
  have hqΘ : (y.state s).q * (y.state s).Theta ρ = ρ * chartB ρ (y.β s) (y.K s) := by
    show y.β s / y.K s * (y.β s / ((ρ : ℝ) * y.K s)) ^ (1 / ((ρ : ℝ) - 1)) = _
    rw [hqΘ', ← hΘB, mul_assoc, Real.rpow_sub_one hΘ0.ne']
    field_simp
  have hYV : Y + V = (y.state s).q *
      (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ) := by
    rw [hYdef, hVdef]
    show (profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s)) +
      ((y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ) -
        profW ν (y.β s) x + (calW (y.β s) + 2 * y.h s)) = _
    ring
  have hT0 : 0 ≤ T (y.τ s) ((y.state s).lam ρ * x) := hctx.nonneg_T _ (hctx.τ_mem s hs) _
  have hρB : 0 < (ρ : ℝ) * chartB ρ (y.β s) (y.K s) := mul_pos hρ0 hB0
  have hHv : 0 ≤ 1 + (Y + V) / ((ρ : ℝ) * chartB ρ (y.β s) (y.K s)) := by
    rw [hYV]
    have e1 : 1 + (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) -
          (y.state s).Theta ρ) / ((ρ : ℝ) * chartB ρ (y.β s) (y.K s)) =
        (y.state s).q * T (y.τ s) ((y.state s).lam ρ * x) /
          ((ρ : ℝ) * chartB ρ (y.β s) (y.K s)) := by
      rw [mul_sub, hqΘ]
      field_simp
      ring
    rw [e1]
    exact div_nonneg (mul_nonneg hq0.le hT0) hρB.le
  have hY1 : 0 ≤ 1 + Y / ((ρ : ℝ) * chartB ρ (y.β s) (y.K s)) := by
    have h1 : -(1 : ℝ) ≤ Y / ((ρ : ℝ) * chartB ρ (y.β s) (y.K s)) := by
      rw [le_div_iff₀ hρB]
      have : (1 : ℝ) * chartB ρ (y.β s) (y.K s) ≤ (ρ : ℝ) * chartB ρ (y.β s) (y.K s) :=
        mul_le_mul_of_nonneg_right (by linarith) hB0.le
      linarith
    linarith
  -- the anchor
  have hanc : |2 * Real.log (Dyn.refP ν (y.β s)) - calW (y.β s) - 2 * Real.log 2| ≤ 1 :=
    anchor_scale Fa
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hWh : calW (y.β s) + 2 * y.h s ≤ 2 * Real.log (Dyn.refP ν (y.β s)) + 3 := by
    linarith [(abs_le.mp hanc).1]
  have hE : profEvalE ν (y.β s) x = Real.exp (Y + (calW (y.β s) + 2 * y.h s)) := by
    rw [hYdef]
    show Real.exp (profW ν (y.β s) x) = Real.exp (profW ν (y.β s) x -
      (calW (y.β s) + 2 * y.h s) + (calW (y.β s) + 2 * y.h s))
    congr 1; ring
  intro θ hθ0 hθ1
  have hθV : θ * V ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hV' hθ0
    linarith
  have hHθ : 0 ≤ 1 + (Y + θ * V) / ((ρ : ℝ) * chartB ρ (y.β s) (y.K s)) := by
    have e : 1 + (Y + θ * V) / ((ρ : ℝ) * chartB ρ (y.β s) (y.K s)) =
        (1 - θ) * (1 + Y / ((ρ : ℝ) * chartB ρ (y.β s) (y.K s))) +
          θ * (1 + (Y + V) / ((ρ : ℝ) * chartB ρ (y.β s) (y.K s))) := by ring
    rw [e]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hY1) (mul_nonneg hθ0 hHv)
  have hcore := potential_core hρ1 hB0 hYlo hYhi hCB hC₀ hθV hHθ
  have hQθ : 0 ≤ lawQB ρ (chartB ρ (y.β s) (y.K s)) (Y + θ * V) :=
    lawQB_nonneg hB0 hρ1 hHθ
  refine ⟨by rw [← hVdef, ← hYdef]; exact hQθ, ?_⟩
  rw [← hVdef, ← hYdef, hE, ← Real.exp_add]
  have hexp : Y + (calW (y.β s) + 2 * y.h s) +
      (θ * V + lawQB ρ (chartB ρ (y.β s) (y.K s)) (Y + θ * V)) ≤
      2 * Real.log (Dyn.refP ν (y.β s)) + (2 * C₀ + 7) := by linarith
  refine (Real.exp_le_exp.mpr hexp).trans (le_of_eq ?_)
  rw [Real.exp_add, show 2 * Real.log (Dyn.refP ν (y.β s)) =
    Real.log (Dyn.refP ν (y.β s)) + Real.log (Dyn.refP ν (y.β s)) by ring, Real.exp_add,
    Real.exp_log hP0]
  show _ = Real.exp (2 * C₀ + 7) * Dyn.refP ν (y.β s) ^ 2
  ring


/-- The value bounds of the hot temperature comparison in the forms `v ≤ 2`,
`|v| ≤ (C_− + 2)(1 + x)`. -/
lemma temp_value_abs {Cm δ bh x v : ℝ} (hCm : 0 ≤ Cm) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hbh : 1 ≤ bh) (hx : 0 < x) (hlo : -(Cm * δ * √(x / bh)) ≤ v)
    (hhi : v ≤ δ * (2 - √(bh / x))) : v ≤ 2 ∧ |v| ≤ (Cm + 2) * (1 + x) := by
  have h1x : (0 : ℝ) ≤ 1 + x := by linarith
  have hsq0 : 0 ≤ √(bh / x) := Real.sqrt_nonneg _
  have hup : v ≤ 2 * δ := by linarith [mul_nonneg hδ0 hsq0]
  have hsx : √(x / bh) ≤ 1 + x := by
    have h1 : x / bh ≤ x := div_le_self hx.le hbh
    have h2 : √(x / bh) ≤ √x := Real.sqrt_le_sqrt h1
    have h3 : √x ≤ 1 + x := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by linarith [sq_nonneg x]⟩
    linarith
  have hlo' : -(Cm * (1 + x)) ≤ v := by
    have h1 : Cm * δ * √(x / bh) ≤ Cm * 1 * (1 + x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hδ hCm) hsx (Real.sqrt_nonneg _) (by linarith)
    linarith
  refine ⟨by linarith, ?_⟩
  rw [abs_le]
  constructor
  · linarith
  · linarith [mul_nonneg hCm h1x]

/-- A real power `(1 + x)^r` below a natural power `(1 + x)^j` in a weighted `L²` integral on
`(0, ∞)`: integrability and monotonicity. -/
lemma gauss_rpow_weight_le {w I : ℝ → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hI : AEStronglyMeasurable I (volume.restrict (Ioi 0))) {r : ℝ} {j : ℕ} (hrj : r ≤ j)
    (hint : IntegrableOn (fun x => ((1 + x) ^ j * I x) ^ 2 * w x) (Ioi 0)) :
    IntegrableOn (fun x => ((1 + x) ^ r * I x) ^ 2 * w x) (Ioi 0) ∧
      ∫ x in Ioi 0, ((1 + x) ^ r * I x) ^ 2 * w x ≤
        ∫ x in Ioi 0, ((1 + x) ^ j * I x) ^ 2 * w x := by
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ((1 + x) ^ r * I x) ^ 2 * w x ≤
      ((1 + x) ^ j * I x) ^ 2 * w x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have h1 : (1 + x) ^ r ≤ (1 + x) ^ j := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 1 + x) (by linarith) hrj
      rwa [Real.rpow_natCast] at this
    have h0 : 0 ≤ (1 + x) ^ r := Real.rpow_nonneg (by linarith) _
    have hsq : ((1 + x) ^ r) ^ 2 ≤ ((1 + x) ^ j) ^ 2 := pow_le_pow_left₀ h0 h1 2
    apply mul_le_mul_of_nonneg_right _ (hw0 x)
    calc ((1 + x) ^ r * I x) ^ 2 = ((1 + x) ^ r) ^ 2 * I x ^ 2 := by ring
      _ ≤ ((1 + x) ^ j) ^ 2 * I x ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = ((1 + x) ^ j * I x) ^ 2 := by ring
  have hp : AEStronglyMeasurable (fun x : ℝ => (1 + x) ^ r) (volume.restrict (Ioi 0)) :=
    ((measurable_const.add measurable_id).pow_const r).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x => ((1 + x) ^ r * I x) ^ 2 * w x)
      (volume.restrict (Ioi 0)) := ((hp.mul hI).pow 2).mul hw
  have hint' : IntegrableOn (fun x => ((1 + x) ^ r * I x) ^ 2 * w x) (Ioi 0) := by
    refine Integrable.mono' hint hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun x hx => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw0 x))]
    exact hpt x hx
  exact ⟨hint', setIntegral_mono_on hint' hint measurableSet_Ioi hpt⟩

/-- A polynomial envelope for the constant of the pointwise bound of the residual. -/
lemma cutres_envelope (Nf Nt : PosPoly) {R S₁ S₂ Cst Cm Cp : ℝ} (hR : 0 ≤ R) (hS₁ : 0 ≤ S₁)
    (hS₂ : 0 ≤ S₂) (hCm : 0 ≤ Cm) :
    ∃ Nres : PosPoly, ∀ a : ℝ, 1 ≤ a →
      (R / 4) ^ 2 * S₂ * (50 * Cst * a + (Cm + 2)) +
        2 * (R / 4) * S₁ * (2 * Nf.eval a + Nt.eval a) +
        36 * (50 * Cst * a) * (18 + (Cm + 2)) + 3 * (50 * Cst * a) * Cp + 100610 ≤
      Nres.eval a := by
  obtain ⟨N1, h1⟩ := exists_posPoly_ge ((R / 4) ^ 2 * S₂ * (50 * Cst + (Cm + 2)) +
    36 * (50 * Cst) * (18 + (Cm + 2)) + 3 * (50 * Cst) * Cp + 100610) 1
  obtain ⟨N2, h2⟩ := posPoly_scale_le (2 * (R / 4) * S₁ * 2) (by positivity) 0 Nf
  obtain ⟨N3, h3⟩ := posPoly_scale_le (2 * (R / 4) * S₁) (by positivity) 0 Nt
  obtain ⟨S1, g1⟩ := posPoly_sum_le N1 N2
  obtain ⟨S2, g2⟩ := posPoly_sum_le S1 N3
  refine ⟨S2, fun a ha => ?_⟩
  have ha0 : 0 ≤ a := by linarith
  have e1 := h1 a ha0
  have e2 := h2 a ha
  have e3 := h3 a ha
  rw [pow_one] at e1
  rw [pow_zero] at e2 e3
  have q1 := g1 a ha
  have q2 := g2 a ha
  have hc : (R / 4) ^ 2 * S₂ * (Cm + 2) ≤ (R / 4) ^ 2 * S₂ * (Cm + 2) * a :=
    le_mul_of_one_le_right (by positivity) ha
  have hd : (100610 : ℝ) ≤ 100610 * a := by linarith
  linarith

/-- The constant of the pointwise bound is at most `N(a)P²`. -/
lemma cutres_M_le {R S₁ S₂ Cst Cm Cp a nf nt P N : ℝ} (hR : 0 ≤ R) (hS₁ : 0 ≤ S₁)
    (hS₂ : 0 ≤ S₂) (hCst : 0 ≤ Cst) (hCm : 0 ≤ Cm) (hCp : 0 ≤ Cp) (ha : 0 ≤ a) (hnf : 0 ≤ nf)
    (hnt : 0 ≤ nt) (hP : 1 ≤ P)
    (hN : (R / 4) ^ 2 * S₂ * (50 * Cst * a + (Cm + 2)) + 2 * (R / 4) * S₁ * (2 * nf + nt) +
      36 * (50 * Cst * a) * (18 + (Cm + 2)) + 3 * (50 * Cst * a) * Cp + 100610 ≤ N) :
    (R / 4) ^ 2 * S₂ * (50 * Cst * a + (Cm + 2)) + 2 * (R / 4) * S₁ * (2 * nf + nt) +
      36 * P ^ 2 * (50 * Cst * a) * (18 + (Cm + 2)) + 3 * (50 * Cst * a) * Cp * P ^ 2 +
      100010 + 600 ≤ N * P ^ 2 := by
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hX : 0 ≤ (R / 4) ^ 2 * S₂ * (50 * Cst * a + (Cm + 2)) +
      2 * (R / 4) * S₁ * (2 * nf + nt) + 100610 := by positivity
  have hY : 0 ≤ 36 * (50 * Cst * a) * (18 + (Cm + 2)) + 3 * (50 * Cst * a) * Cp := by
    positivity
  have h1 := le_mul_of_one_le_right hX hP2
  have h2 : ((R / 4) ^ 2 * S₂ * (50 * Cst * a + (Cm + 2)) + 2 * (R / 4) * S₁ * (2 * nf + nt) +
      36 * (50 * Cst * a) * (18 + (Cm + 2)) + 3 * (50 * Cst * a) * Cp + 100610) * P ^ 2 ≤
      N * P ^ 2 := mul_le_mul_of_nonneg_right hN (by positivity)
  linarith

/-! ### The reference columns beyond the hot cut -/

set_option maxHeartbeats 1600000 in
/-- **The reference columns of the constructed family beyond the hot cut.** For all large `β`
and `ν ∈ [1/2, 1]`, on `x ≥ 2`: `0 < f`, `P_bf ≤ (1 + x)^{1/4}`, `|F_{a,u}| ≤ 5P_bf`,
`|F_{a,v}| ≤ 5`, the parameter derivatives `ḟ`, `ẇ₀` exist with `|ḟ| ≤ 10⁵(1 + x)^{5/4}`,
`|ẇ₀| ≤ 450`, `|w₀ − 𝒲| ≤ 2 log x + 60` and `E ≤ 6P_b²/x²`; and `0 < μ ≤ a/4`, `1 ≤ a ≤ P_b`. -/
theorem ref_far_envelopes :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      (0 < refMu ν β ∧ refMu ν β ≤ refA ν β / 4 ∧ refA ν β ≤ Dyn.refP ν β ∧
        1 ≤ Dyn.refP ν β ∧ 1 ≤ refA ν β) ∧
      ∀ x : ℝ, 2 ≤ x →
        0 < Dyn.profF ν β x ∧
        Dyn.refP ν β * Dyn.profF ν β x ≤ (1 + x) ^ (1 / 4 : ℝ) ∧
        |refFaU ν β x| ≤ 5 * (Dyn.refP ν β * Dyn.profF ν β x) ∧
        |refFaV ν β x| ≤ 5 ∧
        (∃ fd : ℝ, HasDerivAt (fun β' => Dyn.profF ν β' x) fd β ∧
          |β * fd| ≤ 100000 * (1 + x) ^ (5 / 4 : ℝ)) ∧
        (∃ wd : ℝ, HasDerivAt (fun β' => Dyn.profW ν β' x) wd β ∧ |β * wd| ≤ 450) ∧
        |Dyn.profW ν β x - calW β| ≤ 2 * Real.log x + 60 ∧
        profEvalE ν β x ≤ 6 * Dyn.refP ν β ^ 2 / x ^ 2 := by
  obtain ⟨βHF, hHF⟩ := hot_fuel_profile_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨βHP, hHP⟩ := hot_profile_family canonColdFamily (B := 1) one_pos
  obtain ⟨βFD, hFD⟩ := hot_fdot_family canonColdFamily (B := 1) one_pos
  obtain ⟨βC, hCFacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  refine ⟨max (max βHF βHP) (max (max βFD βC) (max βZ βA)), fun β hβ ν hν => ?_⟩
  have h1 : βHF ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have h2 : βHP ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have h3 : βFD ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have h4 : βC ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have h5 : βZ ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have h6 : βA ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have Fc := hCFacts β h4 ν hν
  have ha50 : (50000 : ℝ) ≤ refA ν β := Fc.ha
  have ha1 : (1 : ℝ) ≤ refA ν β := by linarith
  have ha0 : (0 : ℝ) < refA ν β := by linarith
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := Fc.hPb
  have hP1 : (1 : ℝ) ≤ Dyn.refP ν β := by
    have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hPβ : β ≤ Dyn.refP ν β := Fc.hPβ
  have hβ1 : 1 < β := Fc.hβ
  have hβ0 : 0 < β := by linarith
  have hlogP : Real.log (Dyn.refP ν β) ≤ refA ν β := Fc.hlogP
  have hlogP0 : 0 ≤ Real.log (Dyn.refP ν β) := Real.log_nonneg hP1
  have hP4 : refA ν β ^ 4 / 384 ≤ Dyn.refP ν β := Pstar_ge_pow4 (a := refA ν β) ha1
  have ha3 : (50000 : ℝ) ^ 3 ≤ refA ν β ^ 3 := pow_le_pow_left₀ (by norm_num) ha50 3
  have h7 : (50000 : ℝ) ^ 3 * refA ν β ≤ refA ν β ^ 3 * refA ν β :=
    mul_le_mul_of_nonneg_right ha3 ha0.le
  have e4 : refA ν β ^ 3 * refA ν β = refA ν β ^ 4 := by ring
  have e5 : (50000 : ℝ) ^ 3 = 125000000000000 := by norm_num
  rw [e4, e5] at h7
  have haP : refA ν β ≤ Dyn.refP ν β := by linarith
  obtain ⟨hy, hy0⟩ := hZ β h5 ν hν
  have Fa := hA β h6 ν hν _ hy hy0
  have hηR : innerC0 + Dyn.refP ν β * (aR β (mZero canonK canonK' β ν) - 1) = cutZ β :=
    Fa.hηR
  have haR : aR β (mZero canonK canonK' β ν) = 1 + (cutZ β - innerC0) / Dyn.refP ν β := by
    have : Dyn.refP ν β * (aR β (mZero canonK canonK' β ν) - 1) = cutZ β - innerC0 := by
      linarith
    field_simp
    linarith
  have hcut80 : aR β (mZero canonK canonK' β ν) +
      80 * Real.log (Dyn.refP ν β) / Dyn.refP ν β ≤ 2 := by
    rw [haR]
    have hcutZ : cutZ β = 6 * Real.log β := rfl
    rw [hcutZ]
    have hlogβP : Real.log β ≤ Real.log (Dyn.refP ν β) := Real.log_le_log hβ0 hPβ
    obtain ⟨hc1, hc2⟩ := innerC0_bounds
    have e : 1 + (6 * Real.log β - innerC0) / Dyn.refP ν β +
        80 * Real.log (Dyn.refP ν β) / Dyn.refP ν β =
        1 + (6 * Real.log β - innerC0 + 80 * Real.log (Dyn.refP ν β)) / Dyn.refP ν β := by
      ring
    rw [e]
    have hnum : 6 * Real.log β - innerC0 + 80 * Real.log (Dyn.refP ν β) ≤ Dyn.refP ν β := by
      linarith
    have := (div_le_one hP0).mpr hnum
    linarith
  obtain ⟨hμa0, hμa, hptHF⟩ := hHF β h1 ν hν
  have hμ0 : 0 < refMu ν β := Fc.hmu
  have hμ4 : refMu ν β ≤ refA ν β / 4 := by
    have h8 : refMu ν β / refA ν β ≤ 1 / 4 := hμa
    rw [div_le_iff₀ ha0] at h8
    linarith
  refine ⟨⟨hμ0, hμ4, haP, hP1, ha1⟩, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have h1x : (1 : ℝ) ≤ 1 + x := by linarith
  have hx80 : x ≥ aR β (mZero canonK canonK' β ν) +
      20 * ((1 : ℝ) + 3) * Real.log (Dyn.refP ν β) / Dyn.refP ν β := by
    have e : 20 * ((1 : ℝ) + 3) * Real.log (Dyn.refP ν β) / Dyn.refP ν β =
        80 * Real.log (Dyn.refP ν β) / Dyn.refP ν β := by ring
    rw [e]
    linarith
  have hx20 : x ≥ aR β (mZero canonK canonK' β ν) +
      20 * 1 * Real.log (Pstar (mZero canonK canonK' β ν).2.2.2.1) /
        Pstar (mZero canonK canonK' β ν).2.2.2.1 := by
    have h1' : 20 * 1 * Real.log (Dyn.refP ν β) / Dyn.refP ν β ≤
        80 * Real.log (Dyn.refP ν β) / Dyn.refP ν β :=
      div_le_div_of_nonneg_right (by linarith) hP0.le
    have h2' : aR β (mZero canonK canonK' β ν) +
        20 * 1 * Real.log (Dyn.refP ν β) / Dyn.refP ν β ≤ x := by linarith
    exact h2'
  obtain ⟨-, hE2, hWlog, ⟨wd, hwd, hwd1⟩, -, -, -, -, -, -, -⟩ := hptHF x hx80
  obtain ⟨hr0, hptHP⟩ := hHP β h2 ν hν
  obtain ⟨hfP, hfd, hxw3, -⟩ := hptHP x hx20
  obtain ⟨fd, hfdd, hfd1, -⟩ := hFD β h3 ν hν x hx20
  have hF : Dyn.profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    show asmF canonK canonK' β ν (mZero canonK canonK' β ν) |x| = _
    rw [abs_of_pos hx0]
  have hW : Dyn.profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    show asmW canonK canonK' β ν (mZero canonK canonK' β ν) |x| = _
    rw [abs_of_pos hx0]
  have hFd : (fun β' => Dyn.profF ν β' x) =
      fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
    funext β'
    show asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) |x| = _
    rw [abs_of_pos hx0]
  have hWd : (fun β' => Dyn.profW ν β' x) =
      fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
    funext β'
    show asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) |x| = _
    rw [abs_of_pos hx0]
  have hF' : Dyn.profF' ν β x = asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x :=
    oddExt_of_nonneg hx0.le
  have hW' : Dyn.profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x :=
    oddExt_of_nonneg hx0.le
  have hfpos : 0 < asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := Fa.fpos x hx0.le
  -- the exponent `μ/a ≤ 1/4`
  obtain ⟨r₀, hr₀⟩ : ∃ r : ℝ, r = mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1
      (mZero canonK canonK' β ν).2.2.1 / (mZero canonK canonK' β ν).2.2.2.1 := ⟨_, rfl⟩
  rw [← hr₀] at hr0 hfP hfd1
  have hpow14 : (1 + x) ^ r₀ ≤ (1 + x) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1x hr0
  have hpow54 : (1 + x) ^ (1 + r₀) ≤ (1 + x) ^ (5 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1x (by linarith)
  have hfP' : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤
      Dyn.refP ν β ^ (-(1 : ℝ)) * (1 + x) ^ r₀ := hfP
  have hPf : Dyn.refP ν β * Dyn.profF ν β x ≤ (1 + x) ^ (1 / 4 : ℝ) := by
    rw [hF]
    have h9 := mul_le_mul_of_nonneg_left hfP' hP0.le
    have e8 : Dyn.refP ν β * (Dyn.refP ν β ^ (-(1 : ℝ)) * (1 + x) ^ r₀) = (1 + x) ^ r₀ := by
      rw [Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul]
    linarith
  have hfd' : |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
      5 * Dyn.refP ν β * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := hfd
  have hfd1' : |β * fd| ≤ 100000 * Dyn.refP ν β ^ ((1 : ℝ) - 1) * (1 + x) ^ (1 + r₀) := hfd1
  have hWlog' : |asmW canonK canonK' β ν (mZero canonK canonK' β ν) x -
      (2 * Real.log (Dyn.refP ν β) - 2 * Real.log x)| ≤ Real.log 50 := hWlog
  have hanc : |2 * Real.log (Dyn.refP ν β) - calW β - 2 * Real.log 2| ≤ 1 := anchor_scale Fa
  have hE2' : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ≤
      6 * Dyn.refP ν β ^ 2 / x ^ 2 := hE2
  refine ⟨by rw [hF]; exact hfpos, hPf, ?_, ?_, ⟨fd, by rw [hFd]; exact hfdd, ?_⟩,
    ⟨wd, by rw [hWd]; exact hwd, hwd1⟩, ?_, ?_⟩
  · show |-(x * Dyn.profF' ν β x)| ≤ _
    rw [abs_neg, hF', hF]
    linarith
  · show |-(x * Dyn.profW' ν β x) - 2| ≤ 5
    rw [hW']
    obtain ⟨l1, l2⟩ := abs_le.mp hxw3
    rw [abs_le]
    constructor <;> linarith
  · have e9 : Dyn.refP ν β ^ ((1 : ℝ) - 1) = 1 := by rw [sub_self, Real.rpow_zero]
    rw [e9] at hfd1'
    have := mul_le_mul_of_nonneg_left hpow54 (by norm_num : (0 : ℝ) ≤ 100000)
    linarith
  · rw [hW]
    obtain ⟨l1, l2⟩ := abs_le.mp hWlog'
    obtain ⟨l3, l4⟩ := abs_le.mp hanc
    have hl50 : Real.log 50 ≤ 50 := Real.log_le_self (by norm_num)
    have hl2 : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
    have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [abs_le]
    constructor <;> linarith
  · show Real.exp (Dyn.profW ν β x) ≤ _
    rw [hW]
    exact hE2'

/-! ### Scalar facts along the chart -/

set_option maxHeartbeats 1600000 in
/-- **Chart scalars.** Along a chart trajectory satisfying the gauge `(H1)` with `β(s₀)` large:
`β ≥ D`, `β ≥ 18`, `log β ≥ 1`, `|h|, |b|, |c| ≤ 1`, `e ≥ 0`, `B ≥ 7β log β`,
`𝒲 ≤ 4 log β`, `a ≤ 3 log β`, `P_b ≤ 2βa`. -/
theorem chart_scalar_facts {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng : PosPoly) (D : ℝ) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁,
          D ≤ y.β s ∧ (18 : ℝ) ≤ y.β s ∧ 1 ≤ Real.log (y.β s) ∧
          |y.h s| ≤ 1 ∧ |(y.state s).b| ≤ 1 ∧ |y.cVel ν s| ≤ 1 ∧
          0 ≤ (y.state s).speedE ν ρ ∧
          7 * y.β s * Real.log (y.β s) ≤ (y.state s).B ρ ∧
          calW (y.β s) ≤ 4 * Real.log (y.β s) ∧
          refA ν (y.β s) ≤ 3 * Real.log (y.β s) ∧
          Dyn.refP ν (y.β s) ≤ 2 * y.β s * refA ν (y.β s) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKp : 0 < Kplus := by linarith
  obtain ⟨βC, hCFacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βB, hβB1, hBB⟩ := chartB_ge_seven hρ hKp
  obtain ⟨β7, hβ7, h7⟩ := posPoly_prod_small Ng M₀ 0 1 (by norm_num)
    (κ := pExp ρ - 1) (η := 1) (by linarith) (by norm_num)
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = |βC| + |βB| + |β7| + |D| + 18 := ⟨_, rfl⟩
  have hs_C : βC ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βC), abs_nonneg (βC), abs_nonneg (βB), abs_nonneg (β7), abs_nonneg (D)]
  have hs_B : βB ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βB), abs_nonneg (βC), abs_nonneg (βB), abs_nonneg (β7), abs_nonneg (D)]
  have hs_7 : β7 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β7), abs_nonneg (βC), abs_nonneg (βB), abs_nonneg (β7), abs_nonneg (D)]
  have hs_D : D ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (D), abs_nonneg (βC), abs_nonneg (βB), abs_nonneg (β7), abs_nonneg (D)]
  have hs_18 : (18 : ℝ) ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βC), abs_nonneg (βB), abs_nonneg (β7), abs_nonneg (D)]
  refine ⟨βstar, by linarith, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 s hs
  have hH : ∀ s ∈ Icc s₀ s₁,
      Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧ 0 ≤ (y.state s).speedE ν ρ ∧
      (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) ∧
      |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
    fun s hs => hH1 s hs
  have hβ₀pos : 0 < y.β s₀ := by linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH s hs).2.2.1)
  have hβs : βstar ≤ y.β s := hβs₀.trans (hmono s hs)
  obtain ⟨hK1, hK2, he0, he1, hbhc⟩ := hH s hs
  have Fc := hCFacts (y.β s) (hs_C.trans hβs) ν hνI
  have ha50 : (50000 : ℝ) ≤ refA ν (y.β s) := Fc.ha
  have ha1 : (1 : ℝ) ≤ refA ν (y.β s) := by linarith
  have halog : refA ν (y.β s) ≤ 3 * Real.log (y.β s) := Fc.halog
  have hb18 : (18 : ℝ) ≤ y.β s := hs_18.trans hβs
  have hb0 : 0 < y.β s := by linarith
  have hexp : (y.β s) ^ (1 - pExp ρ) = (y.β s) ^ (-(pExp ρ - 1)) := by congr 1; ring
  have hΔdef : deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) =
      M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ) := rfl
  have hσ1 : Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 := by
    have h := h7 (y.β s) (hs_7.trans hβs) _ ha1 halog
    rw [pow_zero] at h
    rw [hΔdef, hexp]; linarith
  have hK0 : 0 < y.K s := by linarith
  have hlog6 : (10 : ℝ) ^ 6 ≤ Real.log (y.β s) := Fc.hlogβ
  have hlog1 : 1 ≤ Real.log (y.β s) := by
    have : (1 : ℝ) ≤ 10 ^ 6 := by norm_num
    linarith
  have hh1 : |y.h s| ≤ 1 := by
    linarith [abs_nonneg (y.state s).b, abs_nonneg (y.cVel ν s)]
  have hb1 : |(y.state s).b| ≤ 1 := by
    linarith [abs_nonneg (y.h s), abs_nonneg (y.cVel ν s)]
  have hc1 : |y.cVel ν s| ≤ 1 := by
    linarith [abs_nonneg (y.h s), abs_nonneg (y.state s).b]
  have hB7 : 7 * y.β s * Real.log (y.β s) ≤ chartB ρ (y.β s) (y.K s) :=
    hBB (y.β s) (hs_B.trans hβs) (y.K s) hK0 hK2
  have hW4 : calW (y.β s) ≤ 4 * Real.log (y.β s) := by
    unfold calW
    have : Real.log (Real.log (y.β s)) ≤ Real.log (y.β s) :=
      Real.log_le_log (by linarith) (Real.log_le_self hb0.le)
    linarith
  exact ⟨hs_D.trans hβs, hb18, hlog1, hh1, hb1, hc1, he0, hB7, hW4, halog, Fc.hPβa⟩

/-! ### The theorem along the chart -/

set_option maxHeartbeats 6400000 in
/-- **Theorem `cutresv6:small` ("Cutoff error in the actual Gaussian source spaces") for the
chart of the physical solution.** Let `(F, T)` be an even nonnegative classical solution and `y` a
chart trajectory of it on `[s₀, s₁]` (`ChartCtx`) satisfying the gauge `(H1)`. Assume the hot
hypotheses of Theorem `rawprepv5:theorem`: the hot value comparisons
`−C_−δ(x/b_h)^{1/2} ≤ v ≤ δ{2 − (b_h/x)^{1/2}}` and `0 ≤ f + u ≤ \overline{𝓕}` on `[b_h, 4Ξ]`
and the initial derivative hypotheses of the hot temperature and hot fuel gradient theorems
(`K_h ≥ 20(J_f + 2p + 4) + 7`, `K_g > K_h`). Let `χ` be a physical cutoff and `𝓘_cut` the full
residual `(cutresv6:residual)` of the localized equation (`cutResPaperU`, `cutResPaperV`). Then for
every `j ∈ ℕ` and `H ≥ 0` there is a threshold such that, if `β(s₀)` is beyond it, at every time
of `[s₀, s₁]` (down to the initial time) the weighted residual is square integrable for the wide
and the common Gaussian weights and
`‖(1 + x)^j 𝓘_cut‖_{\widetilde X²} ≤ e^{B − aΞ²/16} ≤ P^{−H}` (`(cutresv6:smallbound)` with
`C_j = 1`, `c_j = 1/16`), the same bound holds in the common Gaussian space and for every real
power `(1 + x)^r`, `r ≤ j`, and `𝓘_cut = 0` on `(0, Ξ)`. The cold and strip hypotheses and the physical temperature cap are not needed: on the
annulus `v ≤ 2δ`, the nonlinear terms stay on the physical branch by convexity, and
`Ee^{v + Q_B(y_h + v)} ≤ C_pP²`. -/
theorem cutresv6_small_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ Nhin Nfin : PosPoly)
    {R Cm Cst Jf Kh Kg : ℝ} (hR : 0 < R) (hCm : 0 ≤ Cm) (hCst : 0 < Cst) (hJf : 0 ≤ Jf)
    (hKh : 20 * (Jf + 2 * pExp ρ + 4) + 7 ≤ Kh) (hKg : Kh < Kg)
    {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) (j : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          -(Cm * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) * √(x / cutPoint Kh ((y.state s).P ν))) ≤ (y.state s).rawZv ν ρ T x ∧
            (y.state s).rawZv ν ρ T x ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (2 - √(cutPoint Kh ((y.state s).P ν) / x))) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (cutPoint Kh ((y.state s₀).P ν) + 3 / (y.state s₀).a ν),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nhin.eval ((y.state s₀).a ν) * (y.state s₀).P ν * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀))) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν) + 1 / (y.state s₀).a ν) (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nhin.eval ((y.state s₀).a ν) * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) * (1 + x) ^ (3 / 2 : ℝ)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤ Nfin.eval ((y.state s₀).a ν) * ((y.state s₀).P ν + (y.state s₀).a ν * x) * (Cst * (y.state s₀).a ν * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 * (y.state s₀).P ν ^ (-Jf) / (profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x))) * √(cutPoint Kh ((y.state s₀).P ν) / x))) →
        ∀ s ∈ Icc s₀ s₁,
          IntegrableOn (fun x => ((1 + x) ^ j * cutResPaperU ν ρ χ F T y s x) ^ 2 * gwHalf ((y.state s).a ν) x) (Ioi 0) ∧
          IntegrableOn (fun x => ((1 + x) ^ j * cutResPaperV ν ρ χ F T y s x) ^ 2 * gwHalf ((y.state s).a ν) x) (Ioi 0) ∧
          IntegrableOn (fun x => ((1 + x) ^ j * cutResPaperU ν ρ χ F T y s x) ^ 2 * gw ((y.state s).a ν) x) (Ioi 0) ∧
          IntegrableOn (fun x => ((1 + x) ^ j * cutResPaperV ν ρ χ F T y s x) ^ 2 * gw ((y.state s).a ν) x) (Ioi 0) ∧
          √(xTildeNorm ((y.state s).a ν) (fun x => (1 + x) ^ j * cutResPaperU ν ρ χ F T y s x) ^ 2 +
              xTildeNorm ((y.state s).a ν) (fun x => (1 + x) ^ j * cutResPaperV ν ρ χ F T y s x) ^ 2) ≤
            Real.exp ((y.state s).B ρ - (y.state s).a ν * (y.state s).Xi ρ R ^ 2 / 16) ∧
          Real.exp ((y.state s).B ρ - (y.state s).a ν * (y.state s).Xi ρ R ^ 2 / 16) ≤ (y.state s).P ν ^ (-H) ∧
          √(xNorm ((y.state s).a ν) (fun x => (1 + x) ^ j * cutResPaperU ν ρ χ F T y s x) ^ 2 +
              xNorm ((y.state s).a ν) (fun x => (1 + x) ^ j * cutResPaperV ν ρ χ F T y s x) ^ 2) ≤
            Real.exp ((y.state s).B ρ - (y.state s).a ν * (y.state s).Xi ρ R ^ 2 / 16) ∧
          (∀ x, 0 < x → x < (y.state s).Xi ρ R → cutResPaperU ν ρ χ F T y s x = 0 ∧ cutResPaperV ν ρ χ F T y s x = 0) ∧
          (∀ r : ℝ, r ≤ j →
            IntegrableOn (fun x => ((1 + x) ^ r * cutResPaperU ν ρ χ F T y s x) ^ 2 * gwHalf ((y.state s).a ν) x) (Ioi 0) ∧
            IntegrableOn (fun x => ((1 + x) ^ r * cutResPaperV ν ρ χ F T y s x) ^ 2 * gwHalf ((y.state s).a ν) x) (Ioi 0) ∧
            √(xTildeNorm ((y.state s).a ν) (fun x => (1 + x) ^ r * cutResPaperU ν ρ χ F T y s x) ^ 2 +
                xTildeNorm ((y.state s).a ν) (fun x => (1 + x) ^ r * cutResPaperV ν ρ χ F T y s x) ^ 2) ≤
              Real.exp ((y.state s).B ρ - (y.state s).a ν * (y.state s).Xi ρ R ^ 2 / 16)) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKh127 : (127 : ℝ) ≤ Kh := by linarith
  have hKh66 : 66 + 20 * pExp ρ ≤ Kh := by linarith
  obtain ⟨Nt, Ntq, βt, hβt1, htemp⟩ := hottempgradv5_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nhin
    (R := R) (Kh := Kh) (Kg := Kg) (Cm := Cm) (CF := Cst) (J := Jf) (q := 0) hR hKh66 hKg hCm
    hCst.le hJf le_rfl
  obtain ⟨Cp, βp, hCp0, hβp1, hpot⟩ := hot_potential_chart_cut hν1 hν2 hρ hKm hKmp M₀ Ng
    (Re := 4 * R) (Kh := Kh) (by positivity) (by linarith)
  obtain ⟨Nf, βf, hβf1, hfuelg⟩ := hotfuelgradv5_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nfin
    (K₀ := Kh) (K₁ := Kg) (Rg := 2 * R) (Re := 4 * R) (Cst := Cst) (Cp := Cp) (J := Jf)
    hKh hKg (by positivity) (by linarith) hCst hCp0 hJf
  obtain ⟨βk, hβk1, hcore⟩ := hotfuel_chart_core hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nfin
    (K₀ := Kh) (K₁ := Kg) (Rg := 2 * R) (Re := 4 * R) (Cst := Cst) (Cp := Cp) (J := Jf)
    hKh hKg (by positivity) (by linarith) hCst hJf 0
  obtain ⟨CH, βb, hβb1, hbasic⟩ := chart_basic_facts hν1 hν2 hρ hKm hKmp M₀ Ng Nδ hR
    (Kc := 21) le_rfl (192 * Kg)
  obtain ⟨βe, hfarenv⟩ := ref_far_envelopes
  obtain ⟨βsm, hsmooth⟩ := refProfile_contDiff canonColdFamily
  obtain ⟨S₁, hS₁0, hSχ1⟩ := physCutoff_deriv_bounded hχ
  obtain ⟨hχ2c, S₂, hS₂0, hSχ2⟩ := physCutoff_deriv2_bounded hχ
  obtain ⟨Nres, hNres⟩ := cutres_envelope Nf Nt (R := R) (S₁ := S₁) (S₂ := S₂) (Cst := Cst)
    (Cm := Cm) (Cp := Cp) hR.le hS₁0 hS₂0 hCm
  obtain ⟨Ct, hCt0, htail⟩ := cut_tail_norm j 4
  obtain ⟨βn, hβn1, hsmall⟩ := posPoly_prod_small Nres (PosPoly.const 1 one_pos) 0 Ct hCt0
    (κ := 1) (η := 1) one_pos one_pos
  have hR2 : 0 < R ^ 2 := by positivity
  have hD1 : 0 ≤ 256 / R ^ 2 := by positivity
  have hD2 : 0 ≤ 256 * H / R ^ 2 := by positivity
  obtain ⟨βc, hβc1, hscal⟩ := chart_scalar_facts hν1 hν2 hρ hKm hKmp M₀ Ng
    (|βe| + |βsm| + |βn| + 256 / R ^ 2 + 256 * H / R ^ 2)
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = |βt| + |βp| + |βf| + |βk| + |βb| + |βc| + 18 := ⟨_, rfl⟩
  have hs_t : βt ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βt), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  have hs_p : βp ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βp), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  have hs_f : βf ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βf), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  have hs_k : βk ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βk), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  have hs_b : βb ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βb), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  have hs_c : βc ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βc), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  have hs_18 : (18 : ℝ) ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  refine ⟨βstar, by linarith, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hs01 hβs₀ hctx hH1 htv hfv hhin1 hhin2 hfin
  have hΞe : ∀ t : ℝ, 4 * R / (y.state t).lam ρ = 4 * (y.state t).Xi ρ R :=
    fun t => mul_div_assoc _ _ _
  have hΞe2 : ∀ t : ℝ, 2 * R / (y.state t).lam ρ = 2 * (y.state t).Xi ρ R :=
    fun t => mul_div_assoc _ _ _
  have hbas := hbasic F₀ T₀ F T τmax y s₀ s₁ (hs_b.trans hβs₀) hctx hH1
  have hscals := hscal F₀ T₀ F T τmax y s₀ s₁ (hs_c.trans hβs₀) hctx hH1
  have htempc := htemp F₀ T₀ F T τmax y s₀ s₁ (hs_t.trans hβs₀) hctx hH1 htv hfv hhin1 hhin2
  have hpotc := hpot F₀ T₀ F T τmax y s₀ s₁ (hs_p.trans hβs₀) hctx hH1
  have hv2 : ∀ t ∈ Icc s₀ s₁,
      ∀ x ∈ Icc (cutPoint Kh ((y.state t).P ν)) (4 * (y.state t).Xi ρ R),
      (y.state t).rawZv ν ρ T x ≤ 2 := by
    intro t ht x hx
    obtain ⟨Fc, hΔpos, -, hδ1, -, -, -, -, -⟩ := hbas t ht
    have h := (htv t ht x hx).2
    have hδ1' : Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ 1 := hδ1
    have hΔpos' : 0 < deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := hΔpos
    have h50 : (50000 : ℝ) ≤ (y.state t).a ν := Fc.cf.ha
    have hδ0 : 0 ≤ Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) :=
      mul_nonneg (Nδ.eval_nonneg (by linarith)) hΔpos'.le
    have hsq : 0 ≤ √(cutPoint Kh ((y.state t).P ν) / x) := Real.sqrt_nonneg _
    linarith [mul_nonneg hδ0 hsq]
  have hpot1 : ∀ t ∈ Icc s₀ s₁,
      ∀ x ∈ Icc (cutPoint Kh ((y.state t).P ν)) (4 * R / (y.state t).lam ρ),
      profEvalE ν (y.β t) x * Real.exp ((y.state t).rawZv ν ρ T x +
        lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) ≤
        Cp * (y.state t).P ν ^ 2 := by
    intro t ht x hx
    have h := (hpotc t ht x hx (hv2 t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩) 1 zero_le_one
      le_rfl).2
    rw [one_mul] at h
    exact h
  have hfuelc := hfuelg F₀ T₀ F T τmax y s₀ s₁ (hs_f.trans hβs₀) hctx hH1
    (fun t ht x hx => hfv t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩) hpot1
    (fun x hx => hfin x ⟨hx.1, hx.2.trans_eq (hΞe s₀)⟩)
  obtain ⟨-, -, -, -, -, heps, -, -, -, hrefs, -, hbar, hfacts⟩ :=
    hcore F₀ T₀ F T τmax y s₀ s₁ (hs_k.trans hβs₀) hctx hH1
      (fun t ht x hx => hfv t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩) hpot1
      (fun x hx => hfin x ⟨hx.1, hx.2.trans_eq (hΞe s₀)⟩)
  -- a fixed time
  intro s hs
  obtain ⟨Fc, hΔpos, hΔ1, hδ1, hlam0, hlam, hD, hprof, hdpos⟩ := hbas s hs
  obtain ⟨hDβ, hβ18, hlog1, hh1, hb1, hc1, he0, hB7, hW4, halog, hPβa⟩ := hscals s hs
  have hβ0 : 0 < y.β s := by linarith
  have ha50 : (50000 : ℝ) ≤ (y.state s).a ν := Fc.cf.ha
  have ha1 : (1 : ℝ) ≤ (y.state s).a ν := by linarith
  have ha0 : (0 : ℝ) ≤ (y.state s).a ν := by linarith
  have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := Fc.cf.hPb
  have hP1 : (1 : ℝ) ≤ (y.state s).P ν := by
    have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith
  have hP0 : 0 < (y.state s).P ν := by linarith
  have hlogP : Real.log ((y.state s).P ν) ≤ (y.state s).a ν := Fc.cf.hlogP
  have hP4 : ((y.state s).a ν) ^ 4 / 384 ≤ (y.state s).P ν := Pstar_ge_pow4 (a := (y.state s).a ν) ha1
  have hbigK : 768 * ((21 : ℝ) + 1) ≤ (y.state s).a ν := Fc.hbigK
  have hKga : 192 * Kg ≤ (y.state s).a ν := hD
  obtain ⟨-, -, hg2, haP⟩ := cut_scalar_facts (Kc := 21) (Kh := Kh) (Kg := Kg) ha50 hP4 hlogP
    (Real.log_nonneg hP1) (by norm_num) hbigK (by linarith) hKg.le hKga
  have hΔpos' : 0 < deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := hΔpos
  have hδ1' : Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 1 := hδ1
  have hδ0 : 0 ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := mul_nonneg (Nδ.eval_nonneg ha0) hΔpos'.le
  have hΞdef : (y.state s).Xi ρ R = R / (y.state s).lam ρ := rfl
  have hΞ4 : 4 ≤ (y.state s).Xi ρ R := by
    rw [hΞdef, le_div_iff₀ hlam0]; linarith
  obtain ⟨-, -, -, hbh1, hbhg⟩ := hfacts s hs
  have hbh1' : 1 ≤ cutPoint Kh ((y.state s).P ν) := hbh1
  have hbhg' : cutPoint Kh ((y.state s).P ν) ≤ cutPoint Kg ((y.state s).P ν) := hbhg
  obtain ⟨-, ht_far, -⟩ := htempc s hs
  have hKf0 : 0 ≤ 50 * Cst * ((y.state s).a ν) := by positivity
  have hKu0 : 0 ≤ 2 * Nf.eval ((y.state s).a ν) := mul_nonneg (by norm_num) (Nf.eval_nonneg ha0)
  have hKw0 : 0 ≤ Nt.eval ((y.state s).a ν) := Nt.eval_nonneg ha0
  -- the thresholds of the reference facts
  have hDsum : |βe| + |βsm| + |βn| + 256 / R ^ 2 + 256 * H / R ^ 2 ≤ y.β s := hDβ
  have hβe : βe ≤ y.β s := by
    linarith [le_abs_self βe, abs_nonneg βsm, abs_nonneg βn]
  have hβsm : βsm ≤ y.β s := by
    linarith [le_abs_self βsm, abs_nonneg βe, abs_nonneg βn]
  have hβn : βn ≤ y.β s := by
    linarith [le_abs_self βn, abs_nonneg βe, abs_nonneg βsm]
  obtain ⟨⟨hμ0, hμa, -, -, -⟩, hfar_pt⟩ := hfarenv (y.β s) hβe ν hνI
  obtain ⟨cF, cF', cW, cW'⟩ := hsmooth (y.β s) hβsm ν hνI
  have hcF : Continuous (Dyn.profF ν (y.β s)) := cF.continuous
  have hcF' : Continuous (Dyn.profF' ν (y.β s)) := cF'.continuous
  have hcW : Continuous (Dyn.profW ν (y.β s)) := cW.continuous
  have hcW' : Continuous (Dyn.profW' ν (y.β s)) := cW'.continuous
  -- continuity of the raw field in `x`
  have hτm := hctx.τ_mem s hs
  have hFc : Continuous (fun X => F (y.τ s) X) :=
    hctx.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
      (fun X => ⟨hτm, mem_univ _⟩)
  have hTc : Continuous (fun X => T (y.τ s) X) :=
    hctx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
      (fun X => ⟨hτm, mem_univ _⟩)
  have hZuc : Continuous ((y.state s).rawZu ν ρ F) :=
    (continuous_const.mul (hFc.comp (continuous_const.mul continuous_id))).sub hcF
  have hZvc : Continuous ((y.state s).rawZv ν ρ T) :=
    ((continuous_const.mul ((hTc.comp (continuous_const.mul continuous_id)).sub
      continuous_const)).sub hcW).add continuous_const
  have mQ : Measurable (fun z : ℝ => lawQB ρ ((y.state s).B ρ) z) := by
    unfold lawQB; fun_prop
  -- the parameter derivatives beyond `Ξ`
  have hSdU : ∃ S' : ℝ → ℝ, Measurable S' ∧
      ∀ x, (y.state s).Xi ρ R ≤ x → S' x = refSdotU ν (y.β s) x :=
    exists_measurable_param_deriv (g := fun β' x => Dyn.profF ν β' x) (β := y.β s)
      (fun n => (hsmooth (y.β s + 1 / ((n : ℝ) + 1)) (by
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith) ν hνI).1.continuous) hcF
      (fun x hx => by
        obtain ⟨-, -, -, -, ⟨fd, hfd, -⟩, -, -, -⟩ := hfar_pt x (by linarith)
        exact ⟨fd, hfd⟩)
  have hSdV : ∃ S' : ℝ → ℝ, Measurable S' ∧
      ∀ x, (y.state s).Xi ρ R ≤ x → S' x = refSdotV ν (y.β s) x :=
    exists_measurable_param_deriv (g := fun β' x => Dyn.profW ν β' x) (β := y.β s)
      (fun n => (hsmooth (y.β s + 1 / ((n : ℝ) + 1)) (by
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith) ν hνI).2.2.1.continuous) hcW
      (fun x hx => by
        obtain ⟨-, -, -, -, -, ⟨wd, hwd, -⟩, -, -⟩ := hfar_pt x (by linarith)
        exact ⟨wd, hwd⟩)
  -- the chart scalars
  have hεabs : |(y.state s).eps ν ρ| ≤ 1 := heps s hs
  have hεdef : (y.state s).eps ν ρ =
      (y.state s).speedE ν ρ + Real.exp (2 * y.h s) * refMu ν (y.β s) := rfl
  have he1 : (y.state s).speedE ν ρ ≤ 1 := by
    have h1 : 0 ≤ Real.exp (2 * y.h s) * refMu ν (y.β s) :=
      mul_nonneg (Real.exp_pos _).le hμ0.le
    have h2 := (abs_le.mp hεabs).2
    linarith
  have hμa' : refMu ν (y.β s) ≤ ((y.state s).a ν) / 4 := hμa
  -- the annulus
  have hfu : ∀ x ∈ Icc (cutPoint Kg ((y.state s).P ν)) (2 * (y.state s).Xi ρ R),
      |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| ≤ Nf.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf - 1) *
        (x ^ (5 / 2 : ℝ) + (y.state s).a ν / (y.state s).P ν * x ^ (7 / 2 : ℝ)) :=
    fun x hx => (hfuelc s hs x ⟨hx.1, hx.2.trans_eq (hΞe2 s).symm⟩).2.1
  have hann : ∀ x ∈ Icc ((y.state s).Xi ρ R) (2 * (y.state s).Xi ρ R),
      |(y.state s).rawZu ν ρ F x| ≤ 50 * Cst * ((y.state s).a ν) * x ^ 2 ∧ 0 ≤ Dyn.profF ν (y.β s) x ∧
      Dyn.profF ν (y.β s) x ≤ 50 * Cst * ((y.state s).a ν) * x ^ 2 ∧
      0 ≤ Dyn.profF ν (y.β s) x + (y.state s).rawZu ν ρ F x ∧
      Dyn.profF ν (y.β s) x + (y.state s).rawZu ν ρ F x ≤ 50 * Cst * ((y.state s).a ν) * x ^ 2 ∧
      (y.state s).rawZv ν ρ T x ≤ 2 ∧ |(y.state s).rawZv ν ρ T x| ≤ (Cm + 2) * (1 + x) ∧
      |deriv ((y.state s).rawZu ν ρ F) x| ≤ 2 * Nf.eval ((y.state s).a ν) * (1 + x) ^ 4 ∧
      |deriv ((y.state s).rawZv ν ρ T) x| ≤ Nt.eval ((y.state s).a ν) * (1 + x) ^ 4 ∧
      0 ≤ profEvalE ν (y.β s) x ∧ profEvalE ν (y.β s) x ≤ 6 * (y.state s).P ν ^ 2 ∧
      profEvalE ν (y.β s) x * Real.exp ((y.state s).rawZv ν ρ T x + lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) ≤
        Cp * (y.state s).P ν ^ 2 ∧
      profEvalE ν (y.β s) x * Real.exp (χ ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x +
        lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + χ ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x)) ≤ Cp * (y.state s).P ν ^ 2 ∧
      0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x) ∧
      0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + χ ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x) := by
    intro x hx
    have hx4 : 4 ≤ x := hΞ4.trans hx.1
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hxh : cutPoint Kh ((y.state s).P ν) ≤ x := by linarith
    have hxg : cutPoint Kg ((y.state s).P ν) ≤ x := by linarith
    have hx4Ξ : x ≤ 4 * (y.state s).Xi ρ R := by linarith [hx.2]
    have hmem4 : x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R) := ⟨hxh, hx4Ξ⟩
    have hmem4' : x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * R / (y.state s).lam ρ) := ⟨hxh, hx4Ξ.trans_eq (hΞe s).symm⟩
    obtain ⟨hF0, hFb⟩ := hfv s hs x hmem4
    obtain ⟨hvlo, hvhi⟩ := htv s hs x hmem4
    have hv2x := hv2 s hs x hmem4
    have hpotθ := hpotc s hs x hmem4' hv2x
    have hQ0 : 0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x) := by
      have h := (hpotθ 0 le_rfl zero_le_one).1
      rwa [zero_mul, add_zero] at h
    have hQ1 : 0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x) := by
      have h := (hpotθ 1 zero_le_one le_rfl).1
      rwa [one_mul] at h
    obtain ⟨c0, c1⟩ := hχ.2.2.1 ((y.state s).lam ρ * x)
    obtain ⟨hQ2, hP2⟩ := hpotθ (χ ((y.state s).lam ρ * x)) c0 c1
    have e3 : 2 * (y.state s).Xi ρ R = 2 * R * (1 / (y.state s).lam ρ) := by
      rw [hΞdef]; ring
    obtain ⟨-, hf0, hfb, -, hE⟩ := hrefs s hs x hxg (hx.2.trans_eq e3)
    have hfb' : refF canonK canonK' ν (y.β s) x ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x) := hfb.trans_eq (hbar s hs x hx0)
    have hE' : 1 / 50 * (y.state s).P ν ^ 2 / x ^ 2 ≤ profEvalE ν (y.β s) x := hE
    have hbarsq : Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x) ≤ 50 * Cst * ((y.state s).a ν) * x ^ 2 :=
      barrier_le_sq hCst.le ha0 hδ0 hδ1' hP1 hJf hQ0 hx0 hE' hxh
    have hf0' : 0 ≤ Dyn.profF ν (y.β s) x := hf0
    have hfb'' : Dyn.profF ν (y.β s) x ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x) := hfb'
    have hsum : Dyn.profF ν (y.β s) x + (y.state s).rawZu ν ρ F x = (y.state s).fullFuel ν ρ F x := fullFuel_eq ν ρ F y s x
    have hZuabs : |(y.state s).rawZu ν ρ F x| ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x) := by
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨-, hvabs⟩ := temp_value_abs hCm hδ0 hδ1' hbh1' hx0 hvlo hvhi
    have hdu : |deriv ((y.state s).rawZu ν ρ F) x| ≤ 2 * Nf.eval ((y.state s).a ν) * (1 + x) ^ 4 :=
      fuel_grad_le_poly (Nf.eval_nonneg ha0) hδ0 hδ1' hP1 hJf ha0 haP hx1
        (hfu x ⟨hxg, hx.2⟩)
    have hca : cutPoint Kh ((y.state s).P ν) + 2 / ((y.state s).a ν) ≤ x := by
      have : 2 / ((y.state s).a ν) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    have hdv : |deriv ((y.state s).rawZv ν ρ T) x| ≤ Nt.eval ((y.state s).a ν) * (1 + x) ^ 4 :=
      temp_grad_le_poly (Nt.eval_nonneg ha0) hδ1' hx1 (ht_far x ⟨hca, hx.2⟩)
    obtain ⟨-, -, -, -, -, -, -, hE6⟩ := hfar_pt x (by linarith)
    have hE6' : profEvalE ν (y.β s) x ≤ 6 * (y.state s).P ν ^ 2 := by
      have h1 : 6 * (y.state s).P ν ^ 2 / x ^ 2 ≤ 6 * (y.state s).P ν ^ 2 :=
        div_le_self (by positivity) (one_le_pow₀ hx1)
      exact hE6.trans h1
    have hpot1x := hpot1 s hs x hmem4'
    exact ⟨hZuabs.trans hbarsq, hf0', hfb''.trans hbarsq, by rw [hsum]; exact hF0,
      by rw [hsum]; exact hFb.trans hbarsq, hv2x, hvabs, hdu, hdv, (Real.exp_pos _).le, hE6',
      hpot1x, hP2, hQ1, hQ2⟩
  have hfarx : ∀ x, (y.state s).Xi ρ R ≤ x →
      |y.cVel ν s * refFaU ν (y.β s) x + 2 * refMu ν (y.β s) * (y.state s).b *
          Dyn.profF ν (y.β s) x + ((y.state s).speedE ν ρ * Dyn.profF ν (y.β s) x -
          (y.state s).speedE ν ρ * refSdotU ν (y.β s) x)| ≤ 100010 * (1 + x) ^ 4 ∧
      |y.cVel ν s * refFaV ν (y.β s) x + ((y.state s).speedE ν ρ * refF0V ν (y.β s) x +
          (y.state s).eps ν ρ * (Dyn.profW ν (y.β s) x - calW (y.β s)) -
          (y.state s).speedE ν ρ * refSdotV ν (y.β s) x) -
          2 * (y.state s).eps ν ρ * y.h s| ≤ 600 * (1 + x) ^ 4 := by
    intro x hx
    obtain ⟨hfpos, hPf, hFaU, hFaV, ⟨fd, hfd, hfdb⟩, ⟨wd, hwd, hwdb⟩, hWc, -⟩ :=
      hfar_pt x (by linarith)
    have hSU : refSdotU ν (y.β s) x = y.β s * fd := by
      show y.β s * deriv (fun β' => Dyn.profF ν β' x) (y.β s) = _
      rw [hfd.deriv]
    have hSV : refSdotV ν (y.β s) x = y.β s * wd := by
      show y.β s * deriv (fun β' => Dyn.profW ν β' x) (y.β s) = _
      rw [hwd.deriv]
    have hPf' : (y.state s).P ν * Dyn.profF ν (y.β s) x ≤ (1 + x) ^ (1 / 4 : ℝ) := hPf
    have hFaU' : |refFaU ν (y.β s) x| ≤ 5 * ((y.state s).P ν * Dyn.profF ν (y.β s) x) := hFaU
    exact far_reference_real (a := (y.state s).a ν) (P := (y.state s).P ν) (by linarith) hc1 hb1 hh1 he0 he1 hεabs
      hμ0.le hμa' haP hP1 hfpos.le hPf' hFaU' hFaV (by rw [hSU]; exact hfdb)
      (by rw [hSV]; exact hwdb) hWc
  obtain ⟨mU, mV, hzero, hbound⟩ := cutres_fixed_time (ν := ν) (lam := (y.state s).lam ρ) (R := R) (L := R / 4) (Ξ := (y.state s).Xi ρ R) (P := (y.state s).P ν)
    (c := y.cVel ν s) (μ := refMu ν (y.β s)) (b := (y.state s).b)
    (e := (y.state s).speedE ν ρ) (ε := (y.state s).eps ν ρ) (h := y.h s)
    (S₁ := S₁) (S₂ := S₂) (Kf := 50 * Cst * ((y.state s).a ν)) (Kv := Cm + 2) (Ku := 2 * Nf.eval ((y.state s).a ν))
    (Kw := Nt.eval ((y.state s).a ν)) (Cp := Cp) (Mu := 100010) (Mv := 600)
    (χ := χ) (χ1 := deriv χ) (χ2 := deriv (deriv χ)) (Zu := (y.state s).rawZu ν ρ F) (Zv := (y.state s).rawZv ν ρ T)
    (DZu := deriv ((y.state s).rawZu ν ρ F)) (DZv := deriv ((y.state s).rawZv ν ρ T)) (E := profEvalE ν (y.β s))
    (f := Dyn.profF ν (y.β s)) (yh := (y.state s).yh ν)
    (Q := fun z => lawQB ρ ((y.state s).B ρ) z) (FaU := refFaU ν (y.β s)) (FaV := refFaV ν (y.β s))
    (F0V := refF0V ν (y.β s)) (SdU := refSdotU ν (y.β s)) (SdV := refSdotV ν (y.β s))
    (Wc := fun x => Dyn.profW ν (y.β s) x - calW (y.β s))
    hν1 hν2.le hR hlam0 hlam hΞdef hΞ4 hKf0 (by linarith) hKu0 hKw0 hCp0
    hχ.2.2.1 (fun X hX => physCutoff_derivs_inner hχ hX)
    (fun X hX => physCutoff_derivs_outer hχ hX) hSχ1 hSχ2
    hχ.1.continuous.measurable (hχ.1.continuous_deriv (by simp)).measurable hχ2c.measurable
    hZuc.measurable hZvc.measurable (measurable_deriv _) (measurable_deriv _)
    (Real.continuous_exp.comp hcW).measurable hcF.measurable
    (hcW.sub continuous_const).measurable mQ (continuous_id.mul hcF').neg.measurable
    ((continuous_id.mul hcW').neg.sub continuous_const).measurable measurable_const
    (hcW.sub continuous_const).measurable hSdU hSdV hann hfarx
  have mU' : AEStronglyMeasurable (fun x => cutResPaperU ν ρ χ F T y s x) (volume.restrict (Ioi 0)) := mU
  have mV' : AEStronglyMeasurable (fun x => cutResPaperV ν ρ χ F T y s x) (volume.restrict (Ioi 0)) := mV
  have hzero' : ∀ x, 0 < x → x < (y.state s).Xi ρ R → cutResPaperU ν ρ χ F T y s x = 0 ∧ cutResPaperV ν ρ χ F T y s x = 0 := hzero
  have hbound' : ∀ x, (y.state s).Xi ρ R ≤ x → |cutResPaperU ν ρ χ F T y s x| + |cutResPaperV ν ρ χ F T y s x| ≤
      ((R / 4) ^ 2 * S₂ * (50 * Cst * ((y.state s).a ν) + (Cm + 2)) +
      2 * (R / 4) * S₁ * (2 * Nf.eval ((y.state s).a ν) + Nt.eval ((y.state s).a ν)) +
      36 * (y.state s).P ν ^ 2 * (50 * Cst * ((y.state s).a ν)) * (18 + (Cm + 2)) +
      3 * (50 * Cst * ((y.state s).a ν)) * Cp * (y.state s).P ν ^ 2 + 100010 + 600) * (1 + x) ^ 4 := hbound
  have hMle := cutres_M_le (R := R) (S₁ := S₁) (S₂ := S₂) (Cst := Cst) (Cm := Cm) (Cp := Cp)
    (a := (y.state s).a ν) (nf := Nf.eval ((y.state s).a ν)) (nt := Nt.eval ((y.state s).a ν)) (P := (y.state s).P ν) (N := Nres.eval ((y.state s).a ν))
    hR.le hS₁0 hS₂0 hCst.le hCm hCp0 ha0 (Nf.eval_nonneg ha0) (Nt.eval_nonneg ha0) hP1
    (hNres ((y.state s).a ν) ha1)
  have hMres0 : 0 ≤ ((R / 4) ^ 2 * S₂ * (50 * Cst * ((y.state s).a ν) + (Cm + 2)) +
      2 * (R / 4) * S₁ * (2 * Nf.eval ((y.state s).a ν) + Nt.eval ((y.state s).a ν)) +
      36 * (y.state s).P ν ^ 2 * (50 * Cst * ((y.state s).a ν)) * (18 + (Cm + 2)) +
      3 * (50 * Cst * ((y.state s).a ν)) * Cp * (y.state s).P ν ^ 2 + 100010 + 600) := by positivity
  obtain ⟨i1, i2, i3, i4, c5, c6⟩ := htail (a := (y.state s).a ν) (Ξ := (y.state s).Xi ρ R) (M := ((R / 4) ^ 2 * S₂ * (50 * Cst * ((y.state s).a ν) + (Cm + 2)) +
      2 * (R / 4) * S₁ * (2 * Nf.eval ((y.state s).a ν) + Nt.eval ((y.state s).a ν)) +
      36 * (y.state s).P ν ^ 2 * (50 * Cst * ((y.state s).a ν)) * (18 + (Cm + 2)) +
      3 * (50 * Cst * ((y.state s).a ν)) * Cp * (y.state s).P ν ^ 2 + 100010 + 600))
    (Iu := fun x => cutResPaperU ν ρ χ F T y s x) (Iv := fun x => cutResPaperV ν ρ χ F T y s x) (by linarith) (by linarith) hMres0
    mU' mV' hzero' hbound'
  -- the constant against `e^B`
  have hK : Ct * Nres.eval ((y.state s).a ν) ≤ y.β s := by
    have h := hsmall (y.β s) hβn ((y.state s).a ν) ha1 halog
    rw [PosPoly.eval_const, pow_zero, Real.rpow_neg_one] at h
    have h2 := mul_le_mul_of_nonneg_right h hβ0.le
    rw [inv_mul_cancel_right₀ hβ0.ne'] at h2
    linarith
  have hlogβ : Real.log (y.β s) ≤ y.β s := Real.log_le_self hβ0.le
  have hB7' : 7 * y.β s ≤ (y.state s).B ρ := by
    have h1 : y.β s * 1 ≤ y.β s * Real.log (y.β s) := mul_le_mul_of_nonneg_left hlog1 hβ0.le
    linarith
  have hKP : Ct * Nres.eval ((y.state s).a ν) * (y.state s).P ν ^ 2 ≤ Real.exp ((y.state s).B ρ) :=
    cut_const_le_exp hK hβ18 (by linarith) hP0.le hPβa hB7'
  have hCM : Ct * ((R / 4) ^ 2 * S₂ * (50 * Cst * ((y.state s).a ν) + (Cm + 2)) +
      2 * (R / 4) * S₁ * (2 * Nf.eval ((y.state s).a ν) + Nt.eval ((y.state s).a ν)) +
      36 * (y.state s).P ν ^ 2 * (50 * Cst * ((y.state s).a ν)) * (18 + (Cm + 2)) +
      3 * (50 * Cst * ((y.state s).a ν)) * Cp * (y.state s).P ν ^ 2 + 100010 + 600) ≤ Real.exp ((y.state s).B ρ) := by
    have h1 := mul_le_mul_of_nonneg_left hMle hCt0
    linarith
  have hexp0 : 0 ≤ Real.exp (-((y.state s).a ν * (y.state s).Xi ρ R ^ 2) / 16) := (Real.exp_pos _).le
  have hstep : Ct * ((R / 4) ^ 2 * S₂ * (50 * Cst * ((y.state s).a ν) + (Cm + 2)) +
      2 * (R / 4) * S₁ * (2 * Nf.eval ((y.state s).a ν) + Nt.eval ((y.state s).a ν)) +
      36 * (y.state s).P ν ^ 2 * (50 * Cst * ((y.state s).a ν)) * (18 + (Cm + 2)) +
      3 * (50 * Cst * ((y.state s).a ν)) * Cp * (y.state s).P ν ^ 2 + 100010 + 600) * Real.exp (-((y.state s).a ν * (y.state s).Xi ρ R ^ 2) / 16) ≤ Real.exp ((y.state s).B ρ - (y.state s).a ν * (y.state s).Xi ρ R ^ 2 / 16) := by
    have h1 := mul_le_mul_of_nonneg_right hCM hexp0
    have e : Real.exp ((y.state s).B ρ) * Real.exp (-((y.state s).a ν * (y.state s).Xi ρ R ^ 2) / 16) = Real.exp ((y.state s).B ρ - (y.state s).a ν * (y.state s).Xi ρ R ^ 2 / 16) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  -- the Gaussian factor against a negative power of `P`
  have hβL : 18 * Real.log (y.β s) ≤ y.β s * Real.log (y.β s) :=
    mul_le_mul_of_nonneg_right hβ18 (by linarith)
  have hβB : y.β s ≤ (y.state s).B ρ := by linarith
  have hfinal : Real.exp ((y.state s).B ρ - (y.state s).a ν * (y.state s).Xi ρ R ^ 2 / 16) ≤ (y.state s).P ν ^ (-H) :=
    cut_gauss_final (W := calW (y.β s)) (h := y.h s) (lamv := (y.state s).lam ρ) hR ha1 hH hP0 hlogP rfl
      hΞdef (by linarith [(abs_le.mp hh1).2]) (by linarith)
      (by linarith [abs_nonneg βe, abs_nonneg βsm, abs_nonneg βn])
      (by linarith [abs_nonneg βe, abs_nonneg βsm, abs_nonneg βn])
  refine ⟨i1, i2, i3, i4, c5.trans hstep, hfinal, c6.trans hstep, hzero', ?_⟩
  intro r hr
  have hgh : AEStronglyMeasurable (fun x : ℝ => gwHalf ((y.state s).a ν) x) (volume.restrict (Ioi 0)) :=
    (by unfold gwHalf; fun_prop : Continuous fun x : ℝ => gwHalf ((y.state s).a ν) x).aestronglyMeasurable
  have hgh0 : ∀ x : ℝ, 0 ≤ gwHalf ((y.state s).a ν) x := fun x => (Real.exp_pos _).le
  obtain ⟨ru1, ru2⟩ := gauss_rpow_weight_le hgh0 hgh mU' hr i1
  obtain ⟨rv1, rv2⟩ := gauss_rpow_weight_le hgh0 hgh mV' hr i2
  have sq_eq : ∀ u : ℝ → ℝ, xTildeNorm ((y.state s).a ν) u ^ 2 = ∫ x in Ioi 0, u x ^ 2 * gwHalf ((y.state s).a ν) x :=
    fun u => Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  refine ⟨ru1, rv1, ?_⟩
  refine (Real.sqrt_le_sqrt ?_).trans (c5.trans hstep)
  rw [sq_eq, sq_eq, sq_eq, sq_eq]
  exact add_le_add ru2 rv2

end ThermoBlowup.DynCold
