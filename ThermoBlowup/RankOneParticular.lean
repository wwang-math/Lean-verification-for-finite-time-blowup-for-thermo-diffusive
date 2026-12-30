/-
Copyright (c) 2026. All rights reserved.

# Lemma `outv4:rankone`, the "in particular" assertion

`rank_one_inversion` proves the main assertion of Lemma `outv4:rankone`. Here it is put in
operator form (`rank_one_unit`: `A_c = I - S₀ - c u⟨v, ·⟩` is a unit of `H →L[ℂ] H` with
`‖A_c⁻¹‖ ≤ C(1 + |c|⁻¹)`), and the "in particular" assertion is proved for the outer coefficient
`c_out` of Theorem `outv4:theorem` (`cOut`): on the part of the region of that theorem where
`|z - a| ≤ C₀a²`, `|c_out(z)|⁻¹ ≤ 108(1 + C₀)²a²` (`cOut_lower_outv4`, from the lower bound of
`(outv4:bound)`), and if `S = S₀ + c_out u⟨v, ·⟩ + E` with `‖E‖ = o(a⁻²)` uniformly there, then
`I - S` is invertible for large `a`, with inverse norm at most `Ca²` (`outv4_rankone_particular`;
the Neumann series applied to `A_{c_out} - E`, as in the paper).
-/
import ThermoBlowup.HilbertLemmas
import ThermoBlowup.OuterHolomorphy
import ThermoBlowup.PinColumns

open Real Set Filter Topology

namespace ThermoBlowup

/-! ### The lower bound for `c_out` on the region of Theorem `outv4:theorem` -/

section CoutLower

variable {a ν μ : ℝ}

/-- On the region of Theorem `outv4:theorem` (`λ = z - a` in the `1/96`-sector,
`(1 - ν)|λ| ≥ 248832a`), `c_out(z)` (`cOut`) is the quotient of the logarithmic derivatives of the
solutions of `outer_cout_exists`, so `|c_out(z)| ≥ (1 - ν)|λ|²/(108(a² + |λ|)²)`. -/
theorem cOut_lower_outv4 {z : ℂ} (ha : 200 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hsec96 : -(1 / 96 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re)
    (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖) :
    (1 - ν) * ‖z - (a : ℂ)‖ ^ 2 / (108 * (a ^ 2 + ‖z - (a : ℂ)‖) ^ 2) ≤ ‖cOut a ν μ z‖ := by
  obtain ⟨g, g1, g2, h, h1, h2, gm, gm1, gm2, ⟨hg, hg1, hodeg, hneug, hg0⟩,
    ⟨hh, hh1, hodeh, hneuh, hh0⟩, ⟨hm, hm1, hodem, hmnz, hmlim⟩, -, hlo, -⟩ :=
    outer_cout_exists (lam := z - (a : ℂ)) ha hν0 hν1 hμ0 hμ1 hsec96 hM
  have hl0 : z - (a : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero, mul_zero] at hM; linarith
  have hsec : -(1 / 48 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re := by
    linarith [norm_nonneg (z - (a : ℂ))]
  have hc1 : (z - (a : ℂ)).im ≠ 0 ∨ 0 < (z - (a : ℂ)).re :=
    sector_not_nonpos (s := 1 / 96) (by norm_num) hl0 hsec96
  have hlam : 248832 * a ≤ ‖z - (a : ℂ)‖ := by
    have := mul_le_mul_of_nonneg_right (show 1 - ν ≤ 1 by linarith) (norm_nonneg (z - (a : ℂ)))
    linarith
  have hcν : (z - (a : ℂ) - (μ : ℂ)).im ≠ 0 ∨ 0 < (z - (a : ℂ) - (μ : ℂ)).re := by
    by_cases him : (z - (a : ℂ)).im = 0
    · right
      have hre0 : 0 ≤ (z - (a : ℂ)).re := by
        rcases hc1 with h | h
        · exact absurd him h
        · exact h.le
      have hle : ‖z - (a : ℂ)‖ ≤ |(z - (a : ℂ)).re| + |(z - (a : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      rw [him, abs_zero, add_zero, abs_of_nonneg hre0] at hle
      rw [Complex.sub_re, Complex.ofReal_re]
      linarith
    · left
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact him
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hg1c : Continuous g1 := continuous_iff_continuousAt.2 fun x => (hg1 x).continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun x => (hh x).continuousAt
  have hh1c : Continuous h1 := continuous_iff_continuousAt.2 fun x => (hh1 x).continuousAt
  have hmc : Continuous gm := continuous_iff_continuousAt.2 fun x => (hm x).continuousAt
  have hm1c : Continuous gm1 := continuous_iff_continuousAt.2 fun x => (hm1 x).continuousAt
  have hg' := even_logDeriv_series (d := 1) one_pos hc1 hg hg1 hgc hg1c
    (fun x hx => by have := hodeg x hx; push_cast at this ⊢; linear_combination this) hneug hg0
  have hh' := even_logDeriv_series (d := ν) (by linarith) hcν hh hh1 hhc hh1c hodeh hneuh hh0
  have hmb := recessive_error_bound (x₁ := 1) one_pos le_rfl (by linarith) hsec hl0 hm hm1 hmc
    hm1c hodem (fun x _ => hmnz x) hmlim
  have hU := recU1_eq ha hsec hm hm1 hodem (fun x _ => hmnz x) hmb
  have heq : (h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1) = cOut a ν μ z := by
    unfold cOut
    rw [hg', hh', hU]
  rw [← heq]
  exact hlo

/-- On the part of the region of Theorem `outv4:theorem` where `|z - a| ≤ C₀a²`:
`|c_out(z)|⁻¹ ≤ 108(1 + C₀)²a²` (the "in particular" of `(outv4:bound)`, explicitly). -/
theorem cOut_inv_le_outv4 {z : ℂ} {cs C₀ : ℝ} (ha : 200 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hcs : cs ≤ 1 / 4) (hC₀ : 0 ≤ C₀)
    (hre : -(cs * a) ≤ z.re) (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖)
    (hC : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2) :
    cOut a ν μ z ≠ 0 ∧ ‖cOut a ν μ z‖⁻¹ ≤ 108 * (1 + C₀) ^ 2 * a ^ 2 := by
  set l := ‖z - (a : ℂ)‖ with hl
  have ha0 : 0 < a := by linarith
  have hlam : 248832 * a ≤ l := by
    have := mul_le_mul_of_nonneg_right (show 1 - ν ≤ 1 by linarith) (norm_nonneg (z - (a : ℂ)))
    linarith
  have hcs0 : -(cs * a) ≥ -(a / 4) := by
    have := mul_le_mul_of_nonneg_right hcs ha0.le
    linarith
  have hsec96 : -(1 / 96 * l) ≤ (z - (a : ℂ)).re := by
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hlo := cOut_lower_outv4 (μ := μ) ha hν0 hν1 hμ0 hμ1 hsec96 hM
  rw [← hl] at hlo
  -- `(1 - ν)l² ≥ a²` and `(a² + l)² ≤ (1 + C₀)²a⁴`
  have hnum : a ^ 2 ≤ (1 - ν) * l ^ 2 := by
    have h1 : (248832 * a) * (248832 * a) ≤ ((1 - ν) * l) * l :=
      mul_le_mul hM hlam (by positivity) (by have := norm_nonneg (z - (a : ℂ)); nlinarith)
    nlinarith
  have hden0 : 0 < 108 * (a ^ 2 + l) ^ 2 := by positivity
  have hden : 108 * (a ^ 2 + l) ^ 2 ≤ 108 * (1 + C₀) ^ 2 * a ^ 4 := by
    have h1 : a ^ 2 + l ≤ (1 + C₀) * a ^ 2 := by nlinarith
    have h2 : 0 ≤ a ^ 2 + l := by positivity
    have h3 : (a ^ 2 + l) ^ 2 ≤ ((1 + C₀) * a ^ 2) ^ 2 := pow_le_pow_left₀ h2 h1 2
    nlinarith
  have hK0 : 0 < 108 * (1 + C₀) ^ 2 * a ^ 2 := by positivity
  have hlow : 1 / (108 * (1 + C₀) ^ 2 * a ^ 2) ≤ ‖cOut a ν μ z‖ := by
    refine le_trans ?_ hlo
    rw [div_le_div_iff₀ hK0 hden0]
    have : 1 * (108 * (a ^ 2 + l) ^ 2) ≤ 108 * (1 + C₀) ^ 2 * a ^ 4 := by linarith
    calc 1 * (108 * (a ^ 2 + l) ^ 2) ≤ 108 * (1 + C₀) ^ 2 * a ^ 4 := this
      _ = a ^ 2 * (108 * (1 + C₀) ^ 2 * a ^ 2) := by ring
      _ ≤ (1 - ν) * l ^ 2 * (108 * (1 + C₀) ^ 2 * a ^ 2) :=
          mul_le_mul_of_nonneg_right hnum hK0.le
  have hpos : 0 < ‖cOut a ν μ z‖ := lt_of_lt_of_le (by positivity) hlow
  refine ⟨norm_pos_iff.mp hpos, ?_⟩
  rw [inv_le_comm₀ hpos hK0, ← one_div]
  exact hlow

end CoutLower

/-! ### The operator form and the "in particular" assertion -/

section Particular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The rank-one operator `x ↦ ⟨v, x⟩u`. -/
noncomputable def rankOneCLM (u v : H) : H →L[ℂ] H := (innerSL ℂ v).smulRight u

omit [CompleteSpace H] in
lemma rankOneCLM_apply (u v x : H) : rankOneCLM u v x = ⟪v, x⟫ • u := by
  simp [rankOneCLM]

/-- **Lemma `outv4:rankone`, operator form.** Under the hypotheses of `rank_one_inversion`, for
every `c ≠ 0` the operator `A_c = I - S₀ - c u⟨v, ·⟩` is a unit of `H →L[ℂ] H` with
`‖A_c⁻¹‖ ≤ C(1 + |c|⁻¹)`. -/
theorem rank_one_unit (S₀ T : H →L[ℂ] H) {e u v : H} (he : ‖e‖ = 1)
    (hSe : S₀ e = e) (hsa : ∀ x y, ⟪S₀ x, y⟫ = ⟪x, S₀ y⟫)
    (hT1 : ∀ y, ⟪e, y⟫ = 0 → T (y - S₀ y) = y)
    (hT2 : ∀ z, ⟪e, z⟫ = 0 → T z - S₀ (T z) = z ∧ ⟪e, T z⟫ = 0)
    (hue : ⟪e, u⟫ ≠ 0) (hve : ⟪v, e⟫ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℂ, c ≠ 0 → ∃ U : (H →L[ℂ] H)ˣ,
      (U : H →L[ℂ] H) = 1 - S₀ - c • rankOneCLM u v ∧
      ‖(↑U⁻¹ : H →L[ℂ] H)‖ ≤ C * (1 + ‖c‖⁻¹) := by
  obtain ⟨C, hC, h⟩ := rank_one_inversion S₀ T he hSe hsa hT1 hT2 hue hve
  refine ⟨C, hC, fun c hc => ?_⟩
  obtain ⟨hinj, hsurj⟩ := h c hc
  set A : H →L[ℂ] H := 1 - S₀ - c • rankOneCLM u v with hA
  have hAx : ∀ x, A x = rankOneOp S₀ u v c x := fun x => by
    simp [hA, rankOneOp, rankOneCLM_apply]
  have hAinj : Function.Injective A := by
    intro x y hxy
    have h0 : rankOneOp S₀ u v c (x - y) = 0 := by
      rw [← hAx, map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hinj _ h0)
  have hAsurj : Function.Surjective A := by
    intro b
    obtain ⟨x, hx, -⟩ := hsurj b
    exact ⟨x, by rw [hAx]; exact hx⟩
  obtain ⟨U, hU⟩ := ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hAinj, hAsurj⟩
  refine ⟨U, hU, ?_⟩
  have hinv : ∀ b, A ((↑U⁻¹ : H →L[ℂ] H) b) = b := fun b => by
    have := congrArg (fun f : H →L[ℂ] H => f b) (Units.mul_inv U)
    simp only [ContinuousLinearMap.mul_apply, hU] at this
    exact this
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  obtain ⟨x, hx, hxb⟩ := hsurj b
  have hxe : (↑U⁻¹ : H →L[ℂ] H) b = x := hAinj (by rw [hinv, hAx, hx])
  rw [hxe]
  exact hxb

/-- **Lemma `outv4:rankone`, the "in particular" assertion, as stated.** Let `S₀, T, e, u, v` be
as in Lemma `outv4:rankone` (on a complex Hilbert space), fix `ν ∈ [1/2, 1)`,
`c_strip ∈ [0, 1/4]` and `C₀ > 0`, let `μ(a) ∈ [0, 1]`, and let `c_out = cOut a ν μ(a)` be the
outer coefficient of Theorem `outv4:theorem`. On the part of the region of that theorem
(`Re z ≥ -c_strip a`, `|λ| ≥ Ma` with `M = 248832/(1 - ν)`, `λ = z - a`) where
`|z - a| ≤ C₀a²`, let `S = S₀ + c_out u⟨v, ·⟩ + E` with `‖E‖ = o(a⁻²)` uniformly. Then for large
`a`, `I - S` is invertible there, with inverse norm at most `Ca²`. -/
theorem outv4_rankone_particular (S₀ T : H →L[ℂ] H) {e u v : H} (he : ‖e‖ = 1)
    (hSe : S₀ e = e) (hsa : ∀ x y, ⟪S₀ x, y⟫ = ⟪x, S₀ y⟫)
    (hT1 : ∀ y, ⟪e, y⟫ = 0 → T (y - S₀ y) = y)
    (hT2 : ∀ z, ⟪e, z⟫ = 0 → T z - S₀ (T z) = z ∧ ⟪e, T z⟫ = 0)
    (hue : ⟪e, u⟫ ≠ 0) (hve : ⟪v, e⟫ ≠ 0)
    {ν cs C₀ : ℝ} (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hcs : cs ≤ 1 / 4) (hC₀ : 0 ≤ C₀)
    (μ : ℝ → ℝ) (hμ : ∀ a, 0 ≤ μ a ∧ μ a ≤ 1) (E : ℝ → ℂ → H →L[ℂ] H)
    (hE : ∀ ε > 0, ∃ a₁ : ℝ, ∀ a ≥ a₁, ∀ z : ℂ, -(cs * a) ≤ z.re →
      248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖ → ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2 →
        ‖E a z‖ ≤ ε / a ^ 2) :
    ∃ C a₀ : ℝ, 0 ≤ C ∧ ∀ a ≥ a₀, ∀ z : ℂ, -(cs * a) ≤ z.re →
      248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖ → ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2 →
        IsUnit (1 - (S₀ + cOut a ν (μ a) z • rankOneCLM u v + E a z)) ∧
        ‖Ring.inverse (1 - (S₀ + cOut a ν (μ a) z • rankOneCLM u v + E a z))‖ ≤
          C * a ^ 2 := by
  obtain ⟨K, hK, hunit⟩ := rank_one_unit S₀ T he hSe hsa hT1 hT2 hue hve
  set Kc : ℝ := 108 * (1 + C₀) ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set K' : ℝ := K * (1 + Kc) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set ε : ℝ := 1 / (4 * (K' + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨a₁, ha₁⟩ := hE ε hε0
  refine ⟨2 * K', max a₁ 200, by positivity, fun a ha z hre hM hC => ?_⟩
  have ha200 : 200 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  obtain ⟨hc0, hcinv⟩ := cOut_inv_le_outv4 (μ := μ a) ha200 hν0 hν1 (hμ a).1 (hμ a).2 hcs hC₀
    hre hM hC
  obtain ⟨U, hU, hUn⟩ := hunit _ hc0
  -- `‖A_c⁻¹‖ ≤ K'a²`
  have hUn' : ‖(↑U⁻¹ : H →L[ℂ] H)‖ ≤ K' * a ^ 2 := by
    refine hUn.trans ?_
    rw [hK']
    have : 1 + ‖cOut a ν (μ a) z‖⁻¹ ≤ (1 + Kc) * a ^ 2 := by nlinarith
    calc K * (1 + ‖cOut a ν (μ a) z‖⁻¹) ≤ K * ((1 + Kc) * a ^ 2) :=
          mul_le_mul_of_nonneg_left this hK
      _ = K * (1 + Kc) * a ^ 2 := by ring
  have hEn := ha₁ a (le_trans (le_max_left _ _) ha) z hre hM hC
  -- the Neumann series for `A_c - E`
  have hsmall : ‖(E a z - 0) * (↑U⁻¹ : H →L[ℂ] H)‖ < 1 / 2 := by
    rw [sub_zero]
    have ha2pos : 0 < a ^ 2 := by positivity
    calc ‖E a z * (↑U⁻¹ : H →L[ℂ] H)‖ ≤ ‖E a z‖ * ‖(↑U⁻¹ : H →L[ℂ] H)‖ := norm_mul_le _ _
      _ ≤ ε / a ^ 2 * (K' * a ^ 2) :=
          mul_le_mul hEn hUn' (norm_nonneg _) (by positivity)
      _ = ε * K' := by field_simp
      _ < 1 / 2 := by
          rw [hε, div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  obtain ⟨hunit', hinvn⟩ := perturbed_inverse_bound (L := E a z) (L0 := 0) U hsmall
  have hrw : (U : H →L[ℂ] H) - (E a z - 0) =
      1 - (S₀ + cOut a ν (μ a) z • rankOneCLM u v + E a z) := by
    rw [hU, sub_zero]; abel
  rw [hrw] at hunit' hinvn
  refine ⟨hunit', hinvn.trans ?_⟩
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc ‖(↑U⁻¹ : H →L[ℂ] H)‖ * (‖(1 : H →L[ℂ] H)‖ + 1) ≤ (K' * a ^ 2) * 2 :=
        mul_le_mul hUn' (by linarith) (by positivity) (by positivity)
    _ = 2 * K' * a ^ 2 := by ring

end Particular

end ThermoBlowup
