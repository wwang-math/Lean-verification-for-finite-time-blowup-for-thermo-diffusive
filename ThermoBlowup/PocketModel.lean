/-
Copyright (c) 2026. All rights reserved.

# The model inverse for a small outer coefficient (`pocketv4:two`)

For the threshold model `I - S₀ - c u⟨v, ·⟩` with the normalized two-sided threshold eigenvector
`e` (`S₀e = e`, `⟨e, S₀y⟩ = ⟨e, y⟩`, `⟨e, u⟩⟨v, e⟩ = 3/2`) and an invertible Schur block
`B₀ = Q(I - S₀)Q + P`, every operator `Š` within `ε` of the model is invertible as soon as the
coefficient `c ≠ 0` is small and `ε ≪ |c|`, with `‖(I - Š)⁻¹‖ ≤ K(1/|c| + 4M)`: the Schur block of
`I - Š` is a Neumann perturbation of `B₀`, and the Schur scalar is `-(3/2)c + O(ε + ‖Š - S₀‖²)`,
of modulus at least `|c|` (`model_inverse_small`). This gives the inverse bounds on the two pocket
circles, where `|c_out|` is of order `a⁻²` and `1/N₀`.
-/
import ThermoBlowup.LowSchur

open Complex Metric Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace ThermoBlowup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The inverse of a perturbed threshold model with a small coefficient**: with
`g = |c|N + ε ≥ ‖Š - S₀‖`, if `8Mg ≤ 1` and `16Mg² + ε ≤ |c|/2`, `c ≠ 0`, then `I - Š` is
invertible and `‖(I - Š)⁻¹‖ ≤ (1 + 4M(T + g))²(1/|c| + 4M)`. -/
theorem model_inverse_small {e u v : H} (he : ⟪e, e⟫_ℂ = 1) {S₀ : H →L[ℂ] H} (hS₀e : S₀ e = e)
    (hS₀l : ∀ y, ⟪e, S₀ y⟫_ℂ = ⟪e, y⟫_ℂ) (huv : ⟪e, u⟫_ℂ * ⟪v, e⟫_ℂ = 3 / 2)
    (hB₀ : IsUnit ((1 - projE e) * (1 - S₀) * (1 - projE e) + projE e)) {M N T : ℝ}
    (hM : ‖Ring.inverse ((1 - projE e) * (1 - S₀) * (1 - projE e) + projE e)‖ ≤ M)
    (hN : ‖u‖ * ‖v‖ ≤ N) (hTb : ‖(1 : H →L[ℂ] H) - S₀‖ ≤ T)
    {Š : H →L[ℂ] H} {c : ℂ} {ε : ℝ}
    (hred : ‖Š - S₀ - c • (innerSL ℂ v).smulRight u‖ ≤ ε) (hc0 : c ≠ 0)
    (hsmall : 8 * M * (‖c‖ * N + ε) ≤ 1)
    (hscal : 16 * M * (‖c‖ * N + ε) ^ 2 + ε ≤ ‖c‖ / 2) :
    IsUnit (1 - Š) ∧
      ‖Ring.inverse (1 - Š)‖ ≤ (1 + (T + (‖c‖ * N + ε)) * (4 * M)) ^ 2 * (1 / ‖c‖ + 4 * M) := by
  have hen := norm_eq_one_of_inner_self he
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hM
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) hred
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  set R₁ : H →L[ℂ] H := (innerSL ℂ v).smulRight u with hR₁
  have hR₁n : ‖R₁‖ = ‖v‖ * ‖u‖ := by
    rw [hR₁, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  set G : H →L[ℂ] H := Š - S₀ with hGdef
  set g : ℝ := ‖c‖ * N + ε with hgdef
  have hN0 : 0 ≤ N := le_trans (by positivity) hN
  have hg0 : 0 ≤ g := by positivity
  have hGn : ‖G‖ ≤ g := by
    have hdec : G = c • R₁ + (Š - S₀ - c • R₁) := by simp only [hGdef]; abel
    rw [hdec]
    calc ‖c • R₁ + (Š - S₀ - c • R₁)‖ ≤ ‖c‖ * ‖R₁‖ + ε := by
          refine (norm_add_le _ _).trans (add_le_add ?_ hred)
          rw [norm_smul]
      _ ≤ ‖c‖ * N + ε := by
          rw [hR₁n, mul_comm ‖v‖]
          exact add_le_add (mul_le_mul_of_nonneg_left hN (norm_nonneg _)) le_rfl
  -- the Schur block is a Neumann perturbation of `B₀`
  set P := projE e with hPdef
  set Q : H →L[ℂ] H := 1 - P with hQdef
  have hQn : ‖Q‖ ≤ 2 := norm_one_sub_projE_le he
  have hT' : (1 : H →L[ℂ] H) - Š = 1 - S₀ - G := by simp only [hGdef]; abel
  have hBeq : Q * (1 - Š) * Q + P = (Q * (1 - S₀) * Q + P) - Q * G * Q := by
    rw [hT']; noncomm_ring
  have hX : M * ‖Q * G * Q‖ ≤ 1 / 2 := by
    have h1 : ‖Q * G * Q‖ ≤ 2 * g * 2 := by
      calc ‖Q * G * Q‖ ≤ ‖Q * G‖ * ‖Q‖ := norm_mul_le _ _
        _ ≤ (‖Q‖ * ‖G‖) * ‖Q‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (2 * g) * 2 := by gcongr
    have := mul_le_mul_of_nonneg_left h1 hM0
    nlinarith
  obtain ⟨hBu, hBi⟩ := neumann_inverse_bound hB₀ hM hX
  rw [← hBeq] at hBu hBi
  -- the Schur scalar
  set Bi := Ring.inverse (Q * (1 - Š) * Q + P) with hBidef
  have hscal_eq := schur_scalar_eq he hS₀e hS₀l (G := G) Bi
  rw [← hT'] at hscal_eq
  have hGe : ⟪e, G e⟫_ℂ = 3 / 2 * c + ⟪e, (Š - S₀ - c • R₁) e⟫_ℂ := by
    have hdec : G = c • R₁ + (Š - S₀ - c • R₁) := by simp only [hGdef]; abel
    rw [hdec, ContinuousLinearMap.add_apply, inner_add_right, ContinuousLinearMap.smul_apply,
      hR₁, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
      inner_smul_right, ← huv]
    ring
  have hEre : ‖⟪e, (Š - S₀ - c • R₁) e⟫_ℂ‖ ≤ ε := by
    calc ‖⟪e, (Š - S₀ - c • R₁) e⟫_ℂ‖ ≤ ‖e‖ * ‖(Š - S₀ - c • R₁) e‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖Š - S₀ - c • R₁‖ * 1) := by
          rw [hen]; refine mul_le_mul_of_nonneg_left ?_ zero_le_one
          have := (Š - S₀ - c • R₁).le_opNorm e; rwa [hen] at this
      _ ≤ ε := by rw [one_mul, mul_one]; exact hred
  have hrem := schur_remainder_le he G Bi
  have hrem' : ‖⟪e, G (Bi ((1 - projE e) (G e)))⟫_ℂ‖ ≤ 4 * M * g ^ 2 := by
    refine hrem.trans ?_
    calc ‖G‖ * ‖Bi‖ * 2 * ‖G‖ ≤ g * (2 * M) * 2 * g := by gcongr
      _ = 4 * M * g ^ 2 := by ring
  set s : ℂ := ⟪e, (1 - Š) e⟫_ℂ - ⟪e, (1 - Š) (Bi ((1 - projE e) ((1 - Š) e)))⟫_ℂ with hsdef
  have hs : ‖c‖ ≤ ‖s‖ := by
    rw [hscal_eq, hGe]
    have e1 : -(3 / 2 * c + ⟪e, (Š - S₀ - c • R₁) e⟫_ℂ) - ⟪e, G (Bi ((1 - projE e) (G e)))⟫_ℂ =
        -(3 / 2 : ℂ) * c - (⟪e, (Š - S₀ - c • R₁) e⟫_ℂ + ⟪e, G (Bi ((1 - projE e) (G e)))⟫_ℂ) := by
      ring
    rw [e1]
    have h1 : ‖(3 / 2 : ℂ) * c‖ = 3 / 2 * ‖c‖ := by rw [norm_mul]; norm_num
    have h2 := norm_sub_norm_le (-(3 / 2 : ℂ) * c)
      (-(-(3 / 2 : ℂ) * c - (⟪e, (Š - S₀ - c • R₁) e⟫_ℂ +
        ⟪e, G (Bi ((1 - projE e) (G e)))⟫_ℂ)) + -(3 / 2 : ℂ) * c)
    have h3 : ‖-(3 / 2 : ℂ) * c‖ = 3 / 2 * ‖c‖ := by rw [neg_mul, norm_neg, h1]
    have h4 : ‖⟪e, (Š - S₀ - c • R₁) e⟫_ℂ + ⟪e, G (Bi ((1 - projE e) (G e)))⟫_ℂ‖ ≤
        ε + 4 * M * g ^ 2 := (norm_add_le _ _).trans (add_le_add hEre hrem')
    have h5 : ‖-(3 / 2 : ℂ) * c - (⟪e, (Š - S₀ - c • R₁) e⟫_ℂ +
        ⟪e, G (Bi ((1 - projE e) (G e)))⟫_ℂ)‖ ≥
        ‖-(3 / 2 : ℂ) * c‖ - ‖⟪e, (Š - S₀ - c • R₁) e⟫_ℂ +
          ⟪e, G (Bi ((1 - projE e) (G e)))⟫_ℂ‖ := norm_sub_norm_le _ _ |>.trans_eq' rfl |> fun h =>
      by have := norm_sub_norm_le (-(3 / 2 : ℂ) * c)
           (⟪e, (Š - S₀ - c • R₁) e⟫_ℂ + ⟪e, G (Bi ((1 - projE e) (G e)))⟫_ℂ); linarith
    have h6 : 16 * M * g ^ 2 + ε ≤ ‖c‖ / 2 := hscal
    have h7 : 0 ≤ M * g ^ 2 := by positivity
    rw [h3] at h5
    linarith
  have hs0 : s ≠ 0 := fun h => by rw [h, norm_zero] at hs; linarith
  obtain ⟨hU, hUi⟩ := schur_inverse_bound he hBu hs0
  refine ⟨hU, hUi.trans ?_⟩
  have hTn : ‖(1 : H →L[ℂ] H) - Š‖ ≤ T + g := by
    rw [hT']
    calc ‖(1 : H →L[ℂ] H) - S₀ - G‖ ≤ ‖(1 : H →L[ℂ] H) - S₀‖ + ‖G‖ := norm_sub_le _ _
      _ ≤ T + g := add_le_add hTb hGn
  have hBi2 : ‖Bi‖ ≤ 2 * M := hBi
  have hsinv : 1 / ‖s‖ ≤ 1 / ‖c‖ := one_div_le_one_div_of_le hcpos hs
  have hT0 : 0 ≤ T := le_trans (norm_nonneg _) hTb
  calc (1 + ‖(1 : H →L[ℂ] H) - Š‖ * (2 * ‖Bi‖)) ^ 2 * (1 / ‖s‖ + 2 * ‖Bi‖)
      ≤ (1 + (T + g) * (2 * (2 * M))) ^ 2 * (1 / ‖c‖ + 2 * (2 * M)) := by
        gcongr
    _ = (1 + (T + (‖c‖ * N + ε)) * (4 * M)) ^ 2 * (1 / ‖c‖ + 4 * M) := by
        rw [hgdef]; ring

/-! ### The smallness conditions on the two pocket circles -/

/-- **The conditions on the weak circle**: for `L/a² ≤ c ≤ 1/a²` and `ε = a⁻³`, the conditions of
`model_inverse_small` hold and the product of the inverse bound with `ε` is `< 1`, for large `a`. -/
theorem weak_circle_conditions {M N T L : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hT : 0 ≤ T) (hL : 0 < L) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ a, A ≤ a → ∀ c : ℝ, L / a ^ 2 ≤ c → c ≤ 1 / a ^ 2 →
      8 * M * (c * N + 1 / a ^ 3) ≤ 1 ∧
      16 * M * (c * N + 1 / a ^ 3) ^ 2 + 1 / a ^ 3 ≤ c / 2 ∧
      (1 + (T + (c * N + 1 / a ^ 3)) * (4 * M)) ^ 2 * (1 / c + 4 * M) * (1 / a ^ 3) < 1 := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (1 + (T + (N + 1)) * (4 * M)) ^ 2 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hK]; have : 0 ≤ (T + (N + 1)) * (4 * M) := by positivity
    nlinarith
  refine ⟨max 1 (max (16 * M * (N + 1) + 1) (max (2 * (16 * M * (N + 1) ^ 2 + 1) / L + 1)
    (2 * K * (1 / L + 4 * M) + 1))), le_max_left _ _, fun a ha c hc1 hc2 => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_left _ _) ha
  have haA : 16 * M * (N + 1) + 1 ≤ a :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have haB : 2 * (16 * M * (N + 1) ^ 2 + 1) / L + 1 ≤ a :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) ha
  have haC : 2 * K * (1 / L + 4 * M) + 1 ≤ a :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) ha
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc1
  have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
  have ha3 : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
  -- `g = cN + a⁻³ ≤ (N + 1)/a²`
  have hg : c * N + 1 / a ^ 3 ≤ (N + 1) / a ^ 2 := by
    have h1 : c * N ≤ N / a ^ 2 := by
      calc c * N ≤ 1 / a ^ 2 * N := mul_le_mul_of_nonneg_right hc2 hN
        _ = N / a ^ 2 := by ring
    have h2 : 1 / a ^ 3 ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (by positivity) ha3
    rw [add_div]; linarith
  have hg0 : 0 ≤ c * N + 1 / a ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc 8 * M * (c * N + 1 / a ^ 3) ≤ 8 * M * ((N + 1) / a ^ 2) := by gcongr
      _ ≤ 8 * M * ((N + 1) / a) := by
          gcongr; exact le_trans (by linarith) (le_self_pow₀ ha1 (by norm_num))
      _ ≤ 1 := by
          rw [mul_div_assoc', div_le_one ha0]; nlinarith
  · have h1 : 16 * M * (c * N + 1 / a ^ 3) ^ 2 ≤ 16 * M * (N + 1) ^ 2 / a ^ 4 := by
      calc 16 * M * (c * N + 1 / a ^ 3) ^ 2 ≤ 16 * M * ((N + 1) / a ^ 2) ^ 2 := by gcongr
        _ = 16 * M * (N + 1) ^ 2 / a ^ 4 := by ring
    have h2 : 16 * M * (N + 1) ^ 2 / a ^ 4 + 1 / a ^ 3 ≤ (16 * M * (N + 1) ^ 2 + 1) / a ^ 3 := by
      have : 16 * M * (N + 1) ^ 2 / a ^ 4 ≤ 16 * M * (N + 1) ^ 2 / a ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ ha1 (by norm_num))
      rw [add_div]; linarith
    have h3 : (16 * M * (N + 1) ^ 2 + 1) / a ^ 3 ≤ L / (2 * a ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hB : 2 * (16 * M * (N + 1) ^ 2 + 1) ≤ L * a := by
        have := haB
        rw [div_add_one hL.ne', div_le_iff₀ hL] at this
        nlinarith
      calc (16 * M * (N + 1) ^ 2 + 1) * (2 * a ^ 2) = (2 * (16 * M * (N + 1) ^ 2 + 1)) * a ^ 2 := by
            ring
        _ ≤ (L * a) * a ^ 2 := by gcongr
        _ = L * a ^ 3 := by ring
    have h4 : L / (2 * a ^ 2) ≤ c / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := hc1; rw [div_le_iff₀ (by positivity)] at this; nlinarith
    linarith
  · have hgN : c * N + 1 / a ^ 3 ≤ N + 1 := hg.trans (div_le_self (by positivity) ha2)
    have hX : (1 + (T + (c * N + 1 / a ^ 3)) * (4 * M)) ^ 2 ≤ K := by
      rw [hK]
      have h0 : 0 ≤ 1 + (T + (c * N + 1 / a ^ 3)) * (4 * M) := by positivity
      have : 1 + (T + (c * N + 1 / a ^ 3)) * (4 * M) ≤ 1 + (T + (N + 1)) * (4 * M) := by gcongr
      exact pow_le_pow_left₀ h0 this 2
    have hY : 1 / c + 4 * M ≤ a ^ 2 * (1 / L + 4 * M) := by
      have h1 : 1 / c ≤ a ^ 2 / L := by
        rw [div_le_div_iff₀ hc0 hL]; rw [div_le_iff₀ (by positivity)] at hc1; linarith
      have h2 : 4 * M ≤ a ^ 2 * (4 * M) := le_mul_of_one_le_left (by positivity) ha2
      calc 1 / c + 4 * M ≤ a ^ 2 / L + a ^ 2 * (4 * M) := add_le_add h1 h2
        _ = a ^ 2 * (1 / L + 4 * M) := by ring
    calc (1 + (T + (c * N + 1 / a ^ 3)) * (4 * M)) ^ 2 * (1 / c + 4 * M) * (1 / a ^ 3)
        ≤ K * (a ^ 2 * (1 / L + 4 * M)) * (1 / a ^ 3) := by gcongr
      _ = K * (1 / L + 4 * M) / a := by field_simp
      _ < 1 := by
          rw [div_lt_one ha0]; nlinarith [hL]

/-- **The conditions on the central pocket circle**: for `N₀ ≥ max(24MN, 576MN²) + 1`,
`1/(2N₀) ≤ c ≤ 3/(2N₀)` and `ε = a⁻³`, the conditions of `model_inverse_small` hold and the product
of the inverse bound with `ε` is `< 1`, for large `a`. -/
theorem pocket_circle_conditions {M N T N₀ : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (hN₀ : max 4 (max (24 * M * N + 1) (576 * M * N ^ 2 + 1)) ≤ N₀) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ a, A ≤ a → ∀ c : ℝ, 1 / (2 * N₀) ≤ c → c ≤ 3 / (2 * N₀) →
      8 * M * (c * N + 1 / a ^ 3) ≤ 1 ∧
      16 * M * (c * N + 1 / a ^ 3) ^ 2 + 1 / a ^ 3 ≤ c / 2 ∧
      (1 + (T + (c * N + 1 / a ^ 3)) * (4 * M)) ^ 2 * (1 / c + 4 * M) * (1 / a ^ 3) < 1 := by
  have hN₀4 : 4 ≤ N₀ := le_trans (le_max_left _ _) hN₀
  have hN₀a : 24 * M * N + 1 ≤ N₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN₀
  have hN₀b : 576 * M * N ^ 2 + 1 ≤ N₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN₀
  have hN₀0 : 0 < N₀ := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (1 + (T + (N + 1)) * (4 * M)) ^ 2 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hK]; have : 0 ≤ (T + (N + 1)) * (4 * M) := by positivity
    nlinarith
  refine ⟨max 1 (max (16 * M + 1) (max (512 * N₀ * (M + 1) + 1) (2 * K * (2 * N₀ + 4 * M) + 1))),
    le_max_left _ _, fun a ha c hc1 hc2 => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_left _ _) ha
  have haA : 16 * M + 1 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have haB : 512 * N₀ * (M + 1) + 1 ≤ a :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) ha
  have haC : 2 * K * (2 * N₀ + 4 * M) + 1 ≤ a :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) ha
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc1
  have ha3 : 1 ≤ a ^ 3 := one_le_pow₀ ha1
  have ha3' : a ≤ a ^ 3 := le_self_pow₀ ha1 (by norm_num)
  have hε : 1 / a ^ 3 ≤ 1 / a := one_div_le_one_div_of_le ha0 ha3'
  have hε0 : 0 ≤ 1 / a ^ 3 := by positivity
  have hcN : c * N ≤ 3 * N / (2 * N₀) := by
    calc c * N ≤ 3 / (2 * N₀) * N := mul_le_mul_of_nonneg_right hc2 hN
      _ = 3 * N / (2 * N₀) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 8 * M * (3 * N / (2 * N₀)) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have h2 : 8 * M * (1 / a ^ 3) ≤ 1 / 2 := by
      calc 8 * M * (1 / a ^ 3) ≤ 8 * M * (1 / a) := by gcongr
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ ha0]; linarith
    nlinarith
  · -- `16M(cN + ε)² ≤ 32M(cN)² + 32Mε²`
    have hsq : (c * N + 1 / a ^ 3) ^ 2 ≤ 2 * (c * N) ^ 2 + 2 * (1 / a ^ 3) ^ 2 := by
      nlinarith [sq_nonneg (c * N - 1 / a ^ 3)]
    have h1 : 32 * M * (c * N) ^ 2 ≤ c / 8 := by
      -- `32 M c N² ≤ 32 M N² · 3/(2N₀) ≤ 1/8`
      have hcn : c * N ^ 2 ≤ 3 * N ^ 2 / (2 * N₀) := by
        calc c * N ^ 2 ≤ 3 / (2 * N₀) * N ^ 2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
          _ = 3 * N ^ 2 / (2 * N₀) := by ring
      have h2 : 32 * M * (3 * N ^ 2 / (2 * N₀)) ≤ 1 / 8 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      calc 32 * M * (c * N) ^ 2 = c * (32 * M * (c * N ^ 2)) := by ring
        _ ≤ c * (32 * M * (3 * N ^ 2 / (2 * N₀))) := by gcongr
        _ ≤ c * (1 / 8) := by gcongr
        _ = c / 8 := by ring
    have h3 : 32 * M * (1 / a ^ 3) ^ 2 + 1 / a ^ 3 ≤ c / 8 := by
      have h4 : (1 / a ^ 3) ^ 2 ≤ 1 / a ^ 3 := by
        rw [sq]; exact mul_le_of_le_one_left hε0 (by rw [div_le_one (by positivity)]; exact ha3)
      have h5 : (32 * M + 1) * (1 / a ^ 3) ≤ c / 8 := by
        calc (32 * M + 1) * (1 / a ^ 3) ≤ (32 * M + 1) * (1 / a) := by gcongr
          _ ≤ 1 / (16 * N₀) := by
              rw [mul_one_div, div_le_div_iff₀ ha0 (by positivity)]; nlinarith
          _ ≤ c / 8 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have := hc1; rw [div_le_iff₀ (by positivity)] at this; nlinarith
      nlinarith
    nlinarith
  · have hgN : c * N + 1 / a ^ 3 ≤ N + 1 := by
      have h1 : 3 * N / (2 * N₀) ≤ N := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h2 : 1 / a ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact ha3
      linarith
    have hX : (1 + (T + (c * N + 1 / a ^ 3)) * (4 * M)) ^ 2 ≤ K := by
      rw [hK]
      have h0 : 0 ≤ 1 + (T + (c * N + 1 / a ^ 3)) * (4 * M) := by positivity
      have : 1 + (T + (c * N + 1 / a ^ 3)) * (4 * M) ≤ 1 + (T + (N + 1)) * (4 * M) := by gcongr
      exact pow_le_pow_left₀ h0 this 2
    have hY : 1 / c ≤ 2 * N₀ := (one_div_le hc0 (by positivity)).mpr hc1
    calc (1 + (T + (c * N + 1 / a ^ 3)) * (4 * M)) ^ 2 * (1 / c + 4 * M) * (1 / a ^ 3)
        ≤ K * (2 * N₀ + 4 * M) * (1 / a) := by gcongr
      _ = K * (2 * N₀ + 4 * M) / a := by ring
      _ < 1 := by rw [div_lt_one ha0]; linarith

end ThermoBlowup
