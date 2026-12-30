/-
Copyright (c) 2026. All rights reserved.

# The hot piece of Theorem `directv4:thm:B`(a)

On `[ξ₊, ∞)`, with `0 ≤ E ≤ νP²/2`, a decreasing weight `m` with `m(ξ)e^{-2c₁P(2-ξ)} ≤ m(2)` on
`[ξ₊, 2]`, and the pointwise bounds `(directv4:eq:hot1)`, `(directv4:eq:hot2)` of Lemma
`directv4:lem:hot`, the hot piece obeys
`∫_{ξ₊}^∞ mEς² ≤ (3νP²/2)[A₊²m(ξ₊)/(2c₁P) + (A₊ + 3⁵K_h)²m(2)(2 - ξ₊)
  + K_h²∫_{ξ₊}^∞m(1+ξ)^{10}] + νP²A₊²∫_2^∞m` (`thmB_hot_piece`), hence
`≤ C(ν, c₁)N₀(A₊² + K_h²P)` under the scale relations `Pm(ξ₊) ≤ N₀`, `P²m(2)(2 - ξ₊) ≤ N₀`,
`P²∫_2^∞m ≤ N₀`, `P∫_{ξ₊}^∞m(1+ξ)^{10} ≤ N₀` (`thmB_hot_piece_scaled`), the bound
`Ih ≤ N(A₊² + (K_h√P)²)` used by `thmB_a`.
-/
import ThermoBlowup.TheoremB

open Real MeasureTheory Set Filter

namespace ThermoBlowup

/-- `∫_{ξ₊}^2 e^{-k(ξ - ξ₊)} ≤ 1/k`. -/
lemma integral_exp_decay_Icc_le {ξp k : ℝ} (hk : 0 < k) (hξ : ξp ≤ 2) :
    ∫ ξ in Icc ξp 2, Real.exp (-(k * (ξ - ξp))) ≤ 1 / k := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hξ]
  have hd : ∀ ξ, HasDerivAt (fun ξ => -(Real.exp (-(k * (ξ - ξp)))) / k)
      (Real.exp (-(k * (ξ - ξp)))) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun ξ => -(k * (ξ - ξp))) (-(k * 1)) ξ :=
      (((hasDerivAt_id' ξ).sub_const ξp).const_mul k).neg
    have h2 := (h1.exp.neg).div_const k
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hd ξ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have : 0 < Real.exp (-(k * (2 - ξp))) := Real.exp_pos _
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
  rw [div_sub_div_same, neg_sub_neg, div_le_div_iff_of_pos_right hk]
  linarith

/-- **The hot piece of Theorem `directv4:thm:B`(a).** -/
theorem thmB_hot_piece {ξp P ν c₁ Ap Kh : ℝ} (hξ0 : 0 ≤ ξp) (hξ : ξp ≤ 2) (hP : 0 < P)
    (hc₁ : 0 < c₁) (hν : 0 ≤ ν) (hAp : 0 ≤ Ap) (hKh : 0 ≤ Kh) {m E ς : ℝ → ℝ}
    (hmc : Continuous m) (hEc : Continuous E) (hςc : Continuous ς) (hm0 : ∀ ξ, 0 ≤ m ξ)
    (hE0 : ∀ ξ, ξp ≤ ξ → 0 ≤ E ξ) (hE : ∀ ξ, ξp ≤ ξ → E ξ ≤ ν * P ^ 2 / 2)
    (hmono : ∀ ξ, ξp ≤ ξ → m ξ ≤ m ξp)
    (hm2 : ∀ ξ ∈ Icc ξp 2, m ξ * Real.exp (-(2 * c₁ * P * (2 - ξ))) ≤ m 2)
    (hmom : IntegrableOn (fun ξ => m ξ * (1 + ξ) ^ 10) (Ici ξp))
    (hot1 : ∀ ξ, ξp ≤ ξ → |ς ξ| ≤ Ap + Kh * (1 + ξ) ^ 5)
    (hot2 : ∀ ξ ∈ Icc ξp 2, |ς ξ| ≤ Ap * Real.exp (-(c₁ * P * (ξ - ξp))) +
      (Ap + 3 ^ 5 * Kh) * Real.exp (-(c₁ * P * (2 - ξ))) + Kh * (1 + ξ) ^ 5) :
    IntegrableOn (fun ξ => m ξ * E ξ * ς ξ ^ 2) (Ici ξp) ∧
      ∫ ξ in Ici ξp, m ξ * E ξ * ς ξ ^ 2 ≤
        3 * ν * P ^ 2 / 2 * (Ap ^ 2 * m ξp / (2 * c₁ * P) +
          (Ap + 3 ^ 5 * Kh) ^ 2 * m 2 * (2 - ξp) +
          Kh ^ 2 * ∫ ξ in Ici ξp, m ξ * (1 + ξ) ^ 10) +
        ν * P ^ 2 * Ap ^ 2 * ∫ ξ in Ioi 2, m ξ := by
  set F : ℝ → ℝ := fun ξ => m ξ * E ξ * ς ξ ^ 2 with hF
  have hFc : Continuous F := (hmc.mul hEc).mul (hςc.pow 2)
  have hP2 : 0 ≤ ν * P ^ 2 / 2 := by positivity
  have h10 : ∀ ξ, ξp ≤ ξ → 1 ≤ (1 + ξ) ^ 10 := fun ξ hξ' =>
    one_le_pow₀ (by linarith)
  -- the global bound on `Ici ξp`
  have hFb : ∀ ξ, ξp ≤ ξ → |F ξ| ≤ ν * P ^ 2 * (Ap ^ 2 + Kh ^ 2) * (m ξ * (1 + ξ) ^ 10) := by
    intro ξ hξ'
    have h1 := hot1 ξ hξ'
    have hs : ς ξ ^ 2 ≤ 2 * (Ap ^ 2 + Kh ^ 2 * ((1 + ξ) ^ 5) ^ 2) := by
      have h2 : ς ξ ^ 2 ≤ (Ap + Kh * (1 + ξ) ^ 5) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [sq_nonneg (Ap - Kh * (1 + ξ) ^ 5)]
    have hp : ((1 + ξ) ^ 5) ^ 2 = (1 + ξ) ^ 10 := by ring
    rw [hp] at hs
    have hEξ := hE ξ hξ'
    have hE0ξ := hE0 ξ hξ'
    have hmξ := hm0 ξ
    have h10ξ := h10 ξ hξ'
    rw [abs_of_nonneg (by simp only [hF]; positivity)]
    simp only [hF]
    calc m ξ * E ξ * ς ξ ^ 2 ≤ m ξ * (ν * P ^ 2 / 2) * (2 * (Ap ^ 2 + Kh ^ 2 * (1 + ξ) ^ 10)) := by
          gcongr
      _ = ν * P ^ 2 * (m ξ * (Ap ^ 2 + Kh ^ 2 * (1 + ξ) ^ 10)) := by ring
      _ ≤ ν * P ^ 2 * (m ξ * ((Ap ^ 2 + Kh ^ 2) * (1 + ξ) ^ 10)) := by
          gcongr; nlinarith [sq_nonneg Ap]
      _ = ν * P ^ 2 * (Ap ^ 2 + Kh ^ 2) * (m ξ * (1 + ξ) ^ 10) := by ring
  have hFint : IntegrableOn F (Ici ξp) := by
    refine (hmom.const_mul (ν * P ^ 2 * (Ap ^ 2 + Kh ^ 2))).mono'
      hFc.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards with ξ hξ'
    rw [Real.norm_eq_abs]; exact hFb ξ hξ'
  refine ⟨hFint, ?_⟩
  -- split at `2`
  have hsplit : Ici ξp = Icc ξp 2 ∪ Ioi 2 := by
    ext ξ; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
    constructor
    · intro h; by_cases h2 : ξ ≤ 2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr (not_le.mp h2)
    · rintro (h | h)
      · exact h.1
      · linarith
  have hdisj : Disjoint (Icc ξp 2) (Ioi 2) := by
    rw [Set.disjoint_left]; intro ξ h1 h2; exact absurd h1.2 (not_le.mpr h2)
  have hI1 : IntegrableOn F (Icc ξp 2) := hFint.mono_set (hsplit ▸ subset_union_left)
  have hI2 : IntegrableOn F (Ioi 2) := hFint.mono_set (hsplit ▸ subset_union_right)
  have hIoi : Ioi (2 : ℝ) ⊆ Ici ξp := Ioi_subset_Ici hξ
  have hFsplit : ∫ ξ in Ici ξp, F ξ = (∫ ξ in Icc ξp 2, F ξ) + ∫ ξ in Ioi 2, F ξ := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hI1 hI2]
  have hgI : IntegrableOn (fun ξ => m ξ * (1 + ξ) ^ 10) (Ioi 2) := hmom.mono_set hIoi
  have hsplitg : ∫ ξ in Ici ξp, m ξ * (1 + ξ) ^ 10 =
      (∫ ξ in Icc ξp 2, m ξ * (1 + ξ) ^ 10) + ∫ ξ in Ioi 2, m ξ * (1 + ξ) ^ 10 := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi (hmom.mono_set Icc_subset_Ici_self) hgI]
  rw [hFsplit, hsplitg]
  -- the piece on `[ξ₊, 2]`
  have hkpos : 0 < 2 * c₁ * P := by positivity
  set G1 : ℝ → ℝ := fun ξ => 3 * (ν * P ^ 2 / 2) * (Ap ^ 2 * m ξp) * Real.exp (-(2 * c₁ * P * (ξ - ξp)))
    with hG1
  set G2 : ℝ → ℝ := fun _ => 3 * (ν * P ^ 2 / 2) * ((Ap + 3 ^ 5 * Kh) ^ 2 * m 2) with hG2
  set G3 : ℝ → ℝ := fun ξ => 3 * (ν * P ^ 2 / 2) * Kh ^ 2 * (m ξ * (1 + ξ) ^ 10) with hG3
  have hGle : ∀ ξ ∈ Icc ξp 2, F ξ ≤ G1 ξ + G2 ξ + G3 ξ := by
    intro ξ hξ'
    have hs := sq_le_three_mul (hot2 ξ hξ')
    have hEξ := hE ξ hξ'.1
    have hE0ξ := hE0 ξ hξ'.1
    have hmξ := hm0 ξ
    have e1 : (Ap * Real.exp (-(c₁ * P * (ξ - ξp)))) ^ 2 =
        Ap ^ 2 * Real.exp (-(2 * c₁ * P * (ξ - ξp))) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have e2 : ((Ap + 3 ^ 5 * Kh) * Real.exp (-(c₁ * P * (2 - ξ)))) ^ 2 =
        (Ap + 3 ^ 5 * Kh) ^ 2 * Real.exp (-(2 * c₁ * P * (2 - ξ))) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have e3 : (Kh * (1 + ξ) ^ 5) ^ 2 = Kh ^ 2 * (1 + ξ) ^ 10 := by ring
    rw [e1, e2, e3] at hs
    have hmx : m ξ * (Ap ^ 2 * Real.exp (-(2 * c₁ * P * (ξ - ξp)))) ≤
        Ap ^ 2 * m ξp * Real.exp (-(2 * c₁ * P * (ξ - ξp))) := by
      have := hmono ξ hξ'.1
      have h0 : 0 ≤ Ap ^ 2 * Real.exp (-(2 * c₁ * P * (ξ - ξp))) := by positivity
      nlinarith
    have hmy : m ξ * ((Ap + 3 ^ 5 * Kh) ^ 2 * Real.exp (-(2 * c₁ * P * (2 - ξ)))) ≤
        (Ap + 3 ^ 5 * Kh) ^ 2 * m 2 := by
      have := hm2 ξ hξ'
      have h0 : 0 ≤ (Ap + 3 ^ 5 * Kh) ^ 2 := sq_nonneg _
      nlinarith
    have h3 : 0 ≤ 3 * (ν * P ^ 2 / 2) := by positivity
    simp only [hF, hG1, hG2, hG3]
    calc m ξ * E ξ * ς ξ ^ 2 ≤ m ξ * (ν * P ^ 2 / 2) * (3 * (Ap ^ 2 * Real.exp (-(2 * c₁ * P * (ξ - ξp))) +
          (Ap + 3 ^ 5 * Kh) ^ 2 * Real.exp (-(2 * c₁ * P * (2 - ξ))) +
          Kh ^ 2 * (1 + ξ) ^ 10)) := by gcongr
      _ = 3 * (ν * P ^ 2 / 2) * (m ξ * (Ap ^ 2 * Real.exp (-(2 * c₁ * P * (ξ - ξp))))) +
          3 * (ν * P ^ 2 / 2) * (m ξ * ((Ap + 3 ^ 5 * Kh) ^ 2 * Real.exp (-(2 * c₁ * P * (2 - ξ))))) +
          3 * (ν * P ^ 2 / 2) * Kh ^ 2 * (m ξ * (1 + ξ) ^ 10) := by ring
      _ ≤ 3 * (ν * P ^ 2 / 2) * (Ap ^ 2 * m ξp * Real.exp (-(2 * c₁ * P * (ξ - ξp)))) +
          3 * (ν * P ^ 2 / 2) * ((Ap + 3 ^ 5 * Kh) ^ 2 * m 2) +
          3 * (ν * P ^ 2 / 2) * Kh ^ 2 * (m ξ * (1 + ξ) ^ 10) := by gcongr
      _ = _ := by ring
  have iG1 : IntegrableOn G1 (Icc ξp 2) :=
    (by fun_prop : Continuous G1).integrableOn_Icc
  have iG2 : IntegrableOn G2 (Icc ξp 2) :=
    (by fun_prop : Continuous G2).integrableOn_Icc
  have iG3 : IntegrableOn G3 (Icc ξp 2) :=
    (hmom.mono_set Icc_subset_Ici_self).const_mul _
  have hint1 : ∫ ξ in Icc ξp 2, G1 ξ ≤ 3 * (ν * P ^ 2 / 2) * (Ap ^ 2 * m ξp) * (1 / (2 * c₁ * P)) := by
    simp only [hG1]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_exp_decay_Icc_le hkpos hξ)
      (by have := hm0 ξp; positivity)
  have hint2 : ∫ ξ in Icc ξp 2, G2 ξ =
      3 * (ν * P ^ 2 / 2) * ((Ap + 3 ^ 5 * Kh) ^ 2 * m 2) * (2 - ξp) := by
    simp only [hG2]
    rw [setIntegral_const, Real.volume_real_Icc_of_le hξ, smul_eq_mul]; ring
  have hint3 : ∫ ξ in Icc ξp 2, G3 ξ =
      3 * (ν * P ^ 2 / 2) * Kh ^ 2 * ∫ ξ in Icc ξp 2, m ξ * (1 + ξ) ^ 10 := by
    simp only [hG3]; rw [integral_const_mul]
  have hpiece1 : ∫ ξ in Icc ξp 2, F ξ ≤ 3 * (ν * P ^ 2 / 2) * (Ap ^ 2 * m ξp) * (1 / (2 * c₁ * P)) +
      3 * (ν * P ^ 2 / 2) * ((Ap + 3 ^ 5 * Kh) ^ 2 * m 2) * (2 - ξp) +
      3 * (ν * P ^ 2 / 2) * Kh ^ 2 * ∫ ξ in Icc ξp 2, m ξ * (1 + ξ) ^ 10 := by
    have hmono' : ∫ ξ in Icc ξp 2, F ξ ≤ ∫ ξ in Icc ξp 2, G1 ξ + G2 ξ + G3 ξ :=
      setIntegral_mono_on hI1 ((iG1.add iG2).add iG3) measurableSet_Icc hGle
    have e : ∫ ξ in Icc ξp 2, G1 ξ + G2 ξ + G3 ξ =
        (∫ ξ in Icc ξp 2, G1 ξ) + (∫ ξ in Icc ξp 2, G2 ξ) + ∫ ξ in Icc ξp 2, G3 ξ := by
      rw [integral_add (f := fun ξ => G1 ξ + G2 ξ) (g := G3) (iG1.add iG2) iG3,
        integral_add iG1 iG2]
    rw [e, hint2, hint3] at hmono'
    linarith
  -- the piece on `(2, ∞)`
  have hmI : IntegrableOn m (Ioi 2) := by
    refine hgI.mono' hmc.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with ξ hξ'
    rw [Real.norm_of_nonneg (hm0 ξ)]
    exact le_mul_of_one_le_right (hm0 ξ) (h10 ξ (hIoi hξ'))
  have hpiece2 : ∫ ξ in Ioi 2, F ξ ≤ ν * P ^ 2 * Ap ^ 2 * (∫ ξ in Ioi 2, m ξ) +
      ν * P ^ 2 * Kh ^ 2 * ∫ ξ in Ioi 2, m ξ * (1 + ξ) ^ 10 := by
    have hle : ∀ ξ ∈ Ioi (2 : ℝ), F ξ ≤ ν * P ^ 2 * Ap ^ 2 * m ξ +
        ν * P ^ 2 * Kh ^ 2 * (m ξ * (1 + ξ) ^ 10) := by
      intro ξ hξ'
      have hξ2 : ξp ≤ ξ := hIoi hξ'
      have h1 := hot1 ξ hξ2
      have hs : ς ξ ^ 2 ≤ 2 * (Ap ^ 2 + Kh ^ 2 * (1 + ξ) ^ 10) := by
        have h2 : ς ξ ^ 2 ≤ (Ap + Kh * (1 + ξ) ^ 5) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        nlinarith [sq_nonneg (Ap - Kh * (1 + ξ) ^ 5)]
      have hEξ := hE ξ hξ2
      have hE0ξ := hE0 ξ hξ2
      have hmξ := hm0 ξ
      simp only [hF]
      calc m ξ * E ξ * ς ξ ^ 2 ≤ m ξ * (ν * P ^ 2 / 2) * (2 * (Ap ^ 2 + Kh ^ 2 * (1 + ξ) ^ 10)) := by
            gcongr
        _ = _ := by ring
    have i1 : IntegrableOn (fun ξ => ν * P ^ 2 * Ap ^ 2 * m ξ) (Ioi 2) := hmI.const_mul _
    have i2 : IntegrableOn (fun ξ => ν * P ^ 2 * Kh ^ 2 * (m ξ * (1 + ξ) ^ 10)) (Ioi 2) :=
      hgI.const_mul _
    have hm2' : ∫ ξ in Ioi 2, F ξ ≤ ∫ ξ in Ioi 2, (ν * P ^ 2 * Ap ^ 2 * m ξ +
        ν * P ^ 2 * Kh ^ 2 * (m ξ * (1 + ξ) ^ 10)) :=
      setIntegral_mono_on hI2 (i1.add i2) measurableSet_Ioi hle
    refine hm2'.trans (le_of_eq ?_)
    rw [integral_add (f := fun ξ => ν * P ^ 2 * Ap ^ 2 * m ξ)
      (g := fun ξ => ν * P ^ 2 * Kh ^ 2 * (m ξ * (1 + ξ) ^ 10)) i1 i2, integral_const_mul,
      integral_const_mul]
  -- combine
  have hg0 : 0 ≤ ∫ ξ in Ioi 2, m ξ * (1 + ξ) ^ 10 := setIntegral_nonneg measurableSet_Ioi
    (fun ξ hξ' => mul_nonneg (hm0 ξ) (by positivity))
  have hKP : 0 ≤ ν * P ^ 2 * Kh ^ 2 := by positivity
  have h32 : ν * P ^ 2 * Kh ^ 2 * ∫ ξ in Ioi 2, m ξ * (1 + ξ) ^ 10 ≤
      3 * (ν * P ^ 2 / 2) * Kh ^ 2 * ∫ ξ in Ioi 2, m ξ * (1 + ξ) ^ 10 := by
    have : ν * P ^ 2 * Kh ^ 2 ≤ 3 * (ν * P ^ 2 / 2) * Kh ^ 2 := by
      have h0 : 0 ≤ ν * P ^ 2 * Kh ^ 2 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right this hg0
  have ek : 3 * (ν * P ^ 2 / 2) * (Ap ^ 2 * m ξp) * (1 / (2 * c₁ * P)) =
      3 * ν * P ^ 2 / 2 * (Ap ^ 2 * m ξp / (2 * c₁ * P)) := by ring
  linarith [hpiece1, hpiece2, h32, ek]

/-- **The hot piece with the scale relations**: `∫_{ξ₊}^∞ mEς² ≤ C(ν, c₁)N₀(A₊² + K_h²P)`. -/
theorem thmB_hot_piece_scaled {ξp P ν c₁ Ap Kh N₀ : ℝ} (hξ0 : 0 ≤ ξp) (hξ : ξp ≤ 2)
    (hP : 0 < P) (hP1 : 1 ≤ P) (hc₁ : 0 < c₁) (hν : 0 ≤ ν) (hAp : 0 ≤ Ap) (hKh : 0 ≤ Kh) {m E ς : ℝ → ℝ}
    (hmc : Continuous m) (hEc : Continuous E) (hςc : Continuous ς) (hm0 : ∀ ξ, 0 ≤ m ξ)
    (hE0 : ∀ ξ, ξp ≤ ξ → 0 ≤ E ξ) (hE : ∀ ξ, ξp ≤ ξ → E ξ ≤ ν * P ^ 2 / 2)
    (hmono : ∀ ξ, ξp ≤ ξ → m ξ ≤ m ξp)
    (hm2 : ∀ ξ ∈ Icc ξp 2, m ξ * Real.exp (-(2 * c₁ * P * (2 - ξ))) ≤ m 2)
    (hmom : IntegrableOn (fun ξ => m ξ * (1 + ξ) ^ 10) (Ici ξp))
    (hot1 : ∀ ξ, ξp ≤ ξ → |ς ξ| ≤ Ap + Kh * (1 + ξ) ^ 5)
    (hot2 : ∀ ξ ∈ Icc ξp 2, |ς ξ| ≤ Ap * Real.exp (-(c₁ * P * (ξ - ξp))) +
      (Ap + 3 ^ 5 * Kh) * Real.exp (-(c₁ * P * (2 - ξ))) + Kh * (1 + ξ) ^ 5)
    (s1 : P * m ξp ≤ N₀) (s2 : P ^ 2 * m 2 * (2 - ξp) ≤ N₀)
    (s3 : P ^ 2 * ∫ ξ in Ioi 2, m ξ ≤ N₀) (s4 : P * ∫ ξ in Ici ξp, m ξ * (1 + ξ) ^ 10 ≤ N₀) :
    ∫ ξ in Ici ξp, m ξ * E ξ * ς ξ ^ 2 ≤
      (3 * ν / 2 * (1 / (2 * c₁) + 2 * 3 ^ 10 + 1) + ν) * N₀ * (Ap ^ 2 + Kh ^ 2 * P) := by
  obtain ⟨-, h⟩ := thmB_hot_piece hξ0 hξ hP hc₁ hν hAp hKh hmc hEc hςc hm0 hE0 hE hmono hm2
    hmom hot1 hot2
  refine h.trans ?_
  have hm2' : 0 ≤ m 2 := hm0 2
  have hmp : 0 ≤ m ξp := hm0 ξp
  have hN0 : 0 ≤ N₀ := le_trans (mul_nonneg hP.le hmp) s1
  have hsq : (Ap + 3 ^ 5 * Kh) ^ 2 ≤ 2 * 3 ^ 10 * (Ap ^ 2 + Kh ^ 2) := by
    nlinarith [sq_nonneg (Ap - 3 ^ 5 * Kh)]
  have hI0 : 0 ≤ ∫ ξ in Ioi 2, m ξ := setIntegral_nonneg measurableSet_Ioi (fun ξ _ => hm0 ξ)
  have t1 : P ^ 2 * (Ap ^ 2 * m ξp / (2 * c₁ * P)) ≤ Ap ^ 2 * N₀ / (2 * c₁) := by
    have e : P ^ 2 * (Ap ^ 2 * m ξp / (2 * c₁ * P)) = Ap ^ 2 * (P * m ξp) / (2 * c₁) := by
      field_simp
    rw [e]; gcongr
  have t2 : P ^ 2 * ((Ap + 3 ^ 5 * Kh) ^ 2 * m 2 * (2 - ξp)) ≤ 2 * 3 ^ 10 * (Ap ^ 2 + Kh ^ 2) * N₀ := by
    have e : P ^ 2 * ((Ap + 3 ^ 5 * Kh) ^ 2 * m 2 * (2 - ξp)) =
        (Ap + 3 ^ 5 * Kh) ^ 2 * (P ^ 2 * m 2 * (2 - ξp)) := by ring
    rw [e]
    have h0 : 0 ≤ P ^ 2 * m 2 * (2 - ξp) := mul_nonneg (mul_nonneg (by positivity) hm2') (by linarith)
    exact mul_le_mul hsq s2 h0 (by positivity)
  have t3 : P ^ 2 * (Kh ^ 2 * ∫ ξ in Ici ξp, m ξ * (1 + ξ) ^ 10) ≤ Kh ^ 2 * P * N₀ := by
    have e : P ^ 2 * (Kh ^ 2 * ∫ ξ in Ici ξp, m ξ * (1 + ξ) ^ 10) =
        Kh ^ 2 * P * (P * ∫ ξ in Ici ξp, m ξ * (1 + ξ) ^ 10) := by ring
    rw [e]; gcongr
  have t4 : P ^ 2 * Ap ^ 2 * ∫ ξ in Ioi 2, m ξ ≤ Ap ^ 2 * N₀ := by
    have e : P ^ 2 * Ap ^ 2 * ∫ ξ in Ioi 2, m ξ = Ap ^ 2 * (P ^ 2 * ∫ ξ in Ioi 2, m ξ) := by ring
    rw [e]; gcongr
  have hfin : 3 * ν * P ^ 2 / 2 * (Ap ^ 2 * m ξp / (2 * c₁ * P) +
        (Ap + 3 ^ 5 * Kh) ^ 2 * m 2 * (2 - ξp) + Kh ^ 2 * ∫ ξ in Ici ξp, m ξ * (1 + ξ) ^ 10) +
        ν * P ^ 2 * Ap ^ 2 * ∫ ξ in Ioi 2, m ξ ≤
      3 * ν / 2 * (Ap ^ 2 * N₀ / (2 * c₁) + 2 * 3 ^ 10 * (Ap ^ 2 + Kh ^ 2) * N₀ + Kh ^ 2 * P * N₀) +
        ν * (Ap ^ 2 * N₀) := by
    have e : 3 * ν * P ^ 2 / 2 * (Ap ^ 2 * m ξp / (2 * c₁ * P) +
        (Ap + 3 ^ 5 * Kh) ^ 2 * m 2 * (2 - ξp) + Kh ^ 2 * ∫ ξ in Ici ξp, m ξ * (1 + ξ) ^ 10) +
        ν * P ^ 2 * Ap ^ 2 * ∫ ξ in Ioi 2, m ξ =
        3 * ν / 2 * (P ^ 2 * (Ap ^ 2 * m ξp / (2 * c₁ * P)) +
          P ^ 2 * ((Ap + 3 ^ 5 * Kh) ^ 2 * m 2 * (2 - ξp)) +
          P ^ 2 * (Kh ^ 2 * ∫ ξ in Ici ξp, m ξ * (1 + ξ) ^ 10)) +
        ν * (P ^ 2 * Ap ^ 2 * ∫ ξ in Ioi 2, m ξ) := by ring
    rw [e]
    have h3ν : 0 ≤ 3 * ν / 2 := by positivity
    gcongr
  refine hfin.trans ?_
  have hX : 0 ≤ Ap ^ 2 := sq_nonneg _
  have hY : 0 ≤ Kh ^ 2 := sq_nonneg _
  have hc1 : 0 ≤ 1 / (2 * c₁) := by positivity
  have h3ν : 0 ≤ 3 * ν / 2 := by positivity
  have hmid : 2 * 3 ^ 10 * (Ap ^ 2 + Kh ^ 2) * N₀ ≤ 2 * 3 ^ 10 * (Ap ^ 2 + Kh ^ 2 * P) * N₀ := by
    have : Kh ^ 2 ≤ Kh ^ 2 * P := by nlinarith
    have h' : Ap ^ 2 + Kh ^ 2 ≤ Ap ^ 2 + Kh ^ 2 * P := by linarith
    have h2 : (0 : ℝ) ≤ 2 * 3 ^ 10 := by norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' h2) hN0
  have hrhs : (3 * ν / 2 * (1 / (2 * c₁) + 2 * 3 ^ 10 + 1) + ν) * N₀ * (Ap ^ 2 + Kh ^ 2 * P) =
      3 * ν / 2 * (Ap ^ 2 * N₀ / (2 * c₁) + 2 * 3 ^ 10 * (Ap ^ 2 + Kh ^ 2 * P) * N₀ +
        Kh ^ 2 * P * N₀) + ν * (Ap ^ 2 * N₀) +
      (3 * ν / 2 * (1 / (2 * c₁)) * (Kh ^ 2 * P * N₀) + ν * (Kh ^ 2 * P * N₀) +
        3 * ν / 2 * (Ap ^ 2 * N₀)) := by ring
  rw [hrhs]
  have hextra : 0 ≤ 3 * ν / 2 * (1 / (2 * c₁)) * (Kh ^ 2 * P * N₀) + ν * (Kh ^ 2 * P * N₀) +
      3 * ν / 2 * (Ap ^ 2 * N₀) := by positivity
  have := mul_le_mul_of_nonneg_left hmid h3ν
  nlinarith

end ThermoBlowup
