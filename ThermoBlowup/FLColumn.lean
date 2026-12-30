/-
Copyright (c) 2026. All rights reserved.

# The localized fuel column on the fixed low circle (Lemma `fixedlowv4:localized`, Steps 2–3)

On the fixed low circle `|z| = ρa` the parameter `b = (z - μ)/(2a)` stays in a compact annulus, and
the small-parameter cold shape of the pocket is replaced by the compact-parameter Kummer ratio
`|H(x)| ≤ C_r e^{-a(X² - x²)/(2ν)}|H(X)|` (`freeH_ratio_annulus`). With the actual-free comparison
(`cold_difference_bound`) the cold continuation obeys `m|u|² ≤ 2|u(X)|²(C_r²m(X) + T²)` with
`T = (δ_D + 2εC_r/K)e^K` (`cold_integral_ratio`), so that the Gaussian weight of the cold interval
no longer enters (equation `fixedlowv4:coldratio`); the strip and hot continuations are those of the
pocket (`column_integral_ratio`).
-/
import ThermoBlowup.CPColumn

open MeasureTheory Set Filter Topology Real

namespace ThermoBlowup

section ColdRatio

variable {ν a : ℝ}

/-- The cold actual-free error with a ratio bound `C_r`: `T = (δ_D + 2εC_r/K)e^K`,
`K = 1 + 2(a + L + ε)`. -/
noncomputable def coldTr (a L ε δD Cr : ℝ) : ℝ :=
  (δD + 2 * ε * Cr / (1 + 2 * (a + L + ε))) * Real.exp (1 + 2 * (a + L + ε))

lemma coldTr_nonneg {a L ε δD Cr : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hδD : 0 ≤ δD)
    (hCr : 0 ≤ Cr) : 0 ≤ coldTr a L ε δD Cr := by
  unfold coldTr; positivity

/-- The fixed-low column factor `2(C_r² + T²/m_c) + (x_Z - x_c) + 2/(ax_Z)`. -/
noncomputable def colFacR (a xc xZ Cr T : ℝ) : ℝ :=
  2 * (Cr ^ 2 + T ^ 2 / ouW a xc) + (xZ - xc) + 2 / (a * xZ)

set_option maxHeartbeats 4000000 in
/-- **The cold continuation with a compact-parameter Kummer ratio** (equation
`fixedlowv4:coldratio`): if the free solution `H` has `|H(x)| ≤ C_re^{-a(X² - x²)/(2ν)}|H(X)|` on
`[0, X]`, then `∫_0^X m|y|² ≤ X·2|y(X)|²(C_r²m(X) + T²)`. -/
theorem cold_integral_ratio (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {X : ℝ} (hX : 0 ≤ X)
    (hX1 : X ≤ 1) {y y₁ : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ} {L ε δD Cr : ℝ} (hL : ‖lam‖ ≤ L)
    (hy : ∀ x ∈ Ioc 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioc 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X))
    (hE : ∀ x ∈ Icc 0 X, 0 ≤ E x) (hEε : ∀ x ∈ Icc 0 X, E x ≤ ε)
    (hHX : freeH ν a (lam - a) X ≠ 0)
    (hCr : ∀ x ∈ Icc 0 X, ‖freeH ν a (lam - a) x‖ ≤
      Cr * Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) * ‖freeH ν a (lam - a) X‖)
    (hδD : 0 ≤ δD)
    (hD : ‖y₁ X - y X / freeH ν a (lam - a) X * freeH1 ν a (lam - a) X‖ ≤ δD * ‖y X‖) :
    ∫ x in (0 : ℝ)..X, ouW a x * ‖y x‖ ^ 2 ≤
      X * (2 * ‖y X‖ ^ 2 * (Cr ^ 2 * ouW a X + coldTr a L ε δD Cr ^ 2)) := by
  have hν : 0 < ν := by linarith
  have hε0 : 0 ≤ ε := (hE 0 ⟨le_rfl, hX⟩).trans (hEε 0 ⟨le_rfl, hX⟩)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  set K := 1 + 2 * (a + L + ε) with hKd
  have hK : 0 < K := by rw [hKd]; positivity
  have hHXpos : 0 < ‖freeH ν a (lam - a) X‖ := norm_pos_iff.mpr hHX
  have hexp1 : ∀ x ∈ Icc 0 X, Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) ≤ 1 := by
    intro x hx
    rw [Real.exp_le_one_iff]
    have hx2 : x ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
    have : 0 ≤ a * (X ^ 2 - x ^ 2) / (2 * ν) :=
      div_nonneg (mul_nonneg ha.le (by linarith)) (by positivity)
    linarith
  have hCr1 : 1 ≤ Cr := by
    have h := hCr X ⟨hX, le_rfl⟩
    rw [sub_self, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h
    by_contra hlt
    push_neg at hlt
    have : Cr * ‖freeH ν a (lam - a) X‖ < 1 * ‖freeH ν a (lam - a) X‖ :=
      mul_lt_mul_of_pos_right hlt hHXpos
    linarith
  have hCr0 : 0 ≤ Cr := by linarith
  set S := Cr * ‖freeH ν a (lam - a) X‖ with hSd
  have hS : ∀ x ∈ Icc 0 X, ‖freeH ν a (lam - a) x‖ ≤ S := by
    intro x hx
    refine (hCr x hx).trans ?_
    rw [hSd]
    have h1 := hexp1 x hx
    have h2 : Cr * Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) ≤ Cr * 1 :=
      mul_le_mul_of_nonneg_left h1 hCr0
    nlinarith [norm_nonneg (freeH ν a (lam - a) X)]
  have hdiff := cold_difference_bound hν1 hν2 ha.le hX hX1 hL hy hy₁ hyc hy₁c hE hEε
    (fun x _ => freeH_hasDerivAt hν a (lam - a) x)
    (fun x _ => freeH_cold_form (a := a) hν lam x)
    (continuous_freeH hν a (lam - a)).continuousOn (continuous_freeH1 hν a (lam - a)).continuousOn
    hS hHX
  have hcS : ‖y X / freeH ν a (lam - a) X‖ * S = Cr * ‖y X‖ := by
    rw [norm_div, hSd]; field_simp
  set T := coldTr a L ε δD Cr with hTd
  have hT0 : 0 ≤ T := coldTr_nonneg ha.le hL0 hε0 hδD hCr0
  have hd : ∀ x ∈ Icc 0 X, ‖y x - y X / freeH ν a (lam - a) X * freeH ν a (lam - a) x‖ ≤
      T * ‖y X‖ := by
    intro x hx
    refine (hdiff x hx).trans ?_
    rw [hTd, coldTr]
    have h1 : 2 * ε * ‖y X / freeH ν a (lam - a) X‖ * S / K = 2 * ε * Cr / K * ‖y X‖ := by
      rw [mul_assoc (2 * ε), hcS]; ring
    rw [h1]
    have hexp := (Real.exp_pos K).le
    calc (‖y₁ X - y X / freeH ν a (lam - a) X * freeH1 ν a (lam - a) X‖ +
          2 * ε * Cr / K * ‖y X‖) * Real.exp K
        ≤ (δD * ‖y X‖ + 2 * ε * Cr / K * ‖y X‖) * Real.exp K :=
          mul_le_mul_of_nonneg_right (add_le_add hD le_rfl) hexp
      _ = (δD + 2 * ε * Cr / K) * Real.exp K * ‖y X‖ := by ring
  -- the pointwise bound
  have hpt : ∀ x ∈ Icc 0 X, ouW a x * ‖y x‖ ^ 2 ≤
      2 * ‖y X‖ ^ 2 * (Cr ^ 2 * ouW a X + T ^ 2) := by
    intro x hx
    set R := Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) with hRd
    have hR0 : 0 ≤ R := (Real.exp_pos _).le
    have hcH : ‖y X / freeH ν a (lam - a) X * freeH ν a (lam - a) x‖ ≤ ‖y X‖ * (Cr * R) := by
      rw [norm_mul, norm_div, div_mul_eq_mul_div, div_le_iff₀ hHXpos]
      have := mul_le_mul_of_nonneg_left (hCr x hx) (norm_nonneg (y X))
      calc ‖y X‖ * ‖freeH ν a (lam - a) x‖ ≤
          ‖y X‖ * (Cr * R * ‖freeH ν a (lam - a) X‖) := this
        _ = ‖y X‖ * (Cr * R) * ‖freeH ν a (lam - a) X‖ := by ring
    have hyx : ‖y x‖ ≤ ‖y X‖ * (Cr * R + T) := by
      have := norm_sub_norm_le (y x) (y X / freeH ν a (lam - a) X * freeH ν a (lam - a) x)
      have h2 := hd x hx
      nlinarith
    have hm0 : 0 < ouW a x := ouW_pos a x
    have hm1 : ouW a x ≤ 1 := by
      unfold ouW; apply Real.exp_le_one_iff.mpr
      have : 0 ≤ a * x ^ 2 / 2 := by have := hx.1; positivity
      linarith
    have hgf := cold_gauss_factor ha.le hν (by linarith) hx.1 hx.2
    have hR2 : ouW a x * R ^ 2 ≤ ouW a X := by
      have e : R ^ 2 = Real.exp (2 * (a * x ^ 2 / (2 * ν) - a * X ^ 2 / (2 * ν))) := by
        rw [hRd, sq, ← Real.exp_add]; congr 1; ring
      rw [e]; exact hgf
    have hy0 := norm_nonneg (y x)
    have hsq : ‖y x‖ ^ 2 ≤ ‖y X‖ ^ 2 * (2 * ((Cr * R) ^ 2 + T ^ 2)) := by
      have h1 : ‖y x‖ ^ 2 ≤ (‖y X‖ * (Cr * R + T)) ^ 2 := pow_le_pow_left₀ hy0 hyx 2
      have h2 : (Cr * R + T) ^ 2 ≤ 2 * ((Cr * R) ^ 2 + T ^ 2) := by
        nlinarith [sq_nonneg (Cr * R - T)]
      calc ‖y x‖ ^ 2 ≤ (‖y X‖ * (Cr * R + T)) ^ 2 := h1
        _ = ‖y X‖ ^ 2 * (Cr * R + T) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc ouW a x * ‖y x‖ ^ 2 ≤ ouW a x * (‖y X‖ ^ 2 * (2 * ((Cr * R) ^ 2 + T ^ 2))) :=
          mul_le_mul_of_nonneg_left hsq hm0.le
      _ = 2 * ‖y X‖ ^ 2 * (Cr ^ 2 * (ouW a x * R ^ 2) + T ^ 2 * ouW a x) := by ring
      _ ≤ 2 * ‖y X‖ ^ 2 * (Cr ^ 2 * ouW a X + T ^ 2 * 1) := by gcongr
      _ = 2 * ‖y X‖ ^ 2 * (Cr ^ 2 * ouW a X + T ^ 2) := by ring
  -- integrate
  have hcont : ContinuousOn (fun x => ouW a x * ‖y x‖ ^ 2) (Icc 0 X) :=
    (continuous_ouW a).continuousOn.mul ((continuous_norm.comp_continuousOn hyc).pow 2)
  have hint := intervalIntegral.integral_mono_on (μ := volume) hX
    (hcont.intervalIntegrable_of_Icc hX) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  exact hint

set_option maxHeartbeats 4000000 in
/-- **The localized column on the fixed low circle** (equation `fixedlowv4:localcolumn`): under the
hypotheses of `column_integral_bound` with the small-parameter cold shape replaced by the Kummer
ratio `C_r`, `∫_0^∞ m|u|² ≤ Q²·colFacR`. -/
theorem column_integral_ratio (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {xc xZ : ℝ} (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1) (hxcZ : xc ≤ xZ) (hxZ : 0 < xZ)
    {ur ud : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ} {L ε δD KE θ Q : ℝ} (hL : ‖lam‖ ≤ L)
    (hd : ∀ x, 0 < x → HasDerivAt ur (ud x) x)
    (hcold : ∀ x ∈ Ioc 0 xc,
      HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x + (lam + E x) * ur x)) x)
    (hhot : ∀ x ∈ Ici xZ,
      HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x + (lam + E x) * ur x)) x)
    (hurc : ContinuousOn ur (Ici 0)) (hudc : ContinuousOn ud (Ici 0))
    (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x) (hEε : ∀ x ∈ Icc 0 xc, E x ≤ ε)
    (hEK : ∀ x, E x ≤ KE)
    (hHX : freeH ν a (lam - a) xc ≠ 0) {Cr : ℝ}
    (hCr : ∀ x ∈ Icc 0 xc, ‖freeH ν a (lam - a) x‖ ≤
      Cr * Real.exp (-(a * (xc ^ 2 - x ^ 2) / (2 * ν))) * ‖freeH ν a (lam - a) xc‖)
    (hδD : 0 ≤ δD)
    (hD : ‖ud xc - ur xc / freeH ν a (lam - a) xc * freeH1 ν a (lam - a) xc‖ ≤ δD * ‖ur xc‖)
    (hθ0 : 0 ≤ θ) (hθa : 8 * θ ≤ a)
    (hre : ∀ x ∈ Ici xZ, 0 ≤ lam.re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ))
    (hint : IntegrableOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Ioi 0))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖ud x‖ ^ 2) (Ioi xZ))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * ur x‖ ^ 2) (Ioi xZ))
    (hQ : ∀ x ∈ Icc xc xZ, Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ ≤ Q) :
    ∫ x in Ioi 0, ouW a x * ‖ur x‖ ^ 2 ≤ Q ^ 2 * colFacR a xc xZ Cr (coldTr a L ε δD Cr) := by
  have hν : 0 < ν := by linarith
  have hQ0 : 0 ≤ Q :=
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hQ xc ⟨le_rfl, hxcZ⟩)
  have hptQ : ∀ x ∈ Icc xc xZ, ouW a x * ‖ur x‖ ^ 2 ≤ Q ^ 2 := by
    intro x hx
    have h1 := hQ x hx
    have h0 : 0 ≤ Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ := by positivity
    calc ouW a x * ‖ur x‖ ^ 2 = (Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖) ^ 2 := by
          rw [mul_pow, sqrt_ouW]
      _ ≤ Q ^ 2 := pow_le_pow_left₀ h0 h1 2
  set f : ℝ → ℝ := fun x => ouW a x * ‖ur x‖ ^ 2 with hfd
  have hint2 : IntegrableOn f (Ioi xc) := hint.mono_set (Ioi_subset_Ioi hxc0)
  have hint1 : IntegrableOn f (Ioc 0 xc) := hint.mono_set Ioc_subset_Ioi_self
  have hint3 : IntegrableOn f (Ioc xc xZ) := hint2.mono_set Ioc_subset_Ioi_self
  have hint4 : IntegrableOn f (Ioi xZ) := hint2.mono_set (Ioi_subset_Ioi hxcZ)
  have hs1 : ∫ x in Ioi 0, f x = (∫ x in Ioc 0 xc, f x) + ∫ x in Ioi xc, f x := by
    rw [← Ioc_union_Ioi_eq_Ioi hxc0, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint1 hint2]
  have hs2 : ∫ x in Ioi xc, f x = (∫ x in Ioc xc xZ, f x) + ∫ x in Ioi xZ, f x := by
    rw [← Ioc_union_Ioi_eq_Ioi hxcZ, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint3 hint4]
  -- the cold part
  set T := coldTr a L ε δD Cr with hTd
  have hmc : 0 < ouW a xc := ouW_pos a xc
  have hcoldI : ∫ x in Ioc 0 xc, f x ≤ 2 * ‖ur xc‖ ^ 2 * (Cr ^ 2 * ouW a xc + T ^ 2) := by
    rw [← intervalIntegral.integral_of_le hxc0]
    have h := cold_integral_ratio ha hν1 hν2.le hxc0 hxc1 hL (fun x hx => hd x hx.1) hcold
      (hurc.mono Icc_subset_Ici_self) (hudc.mono Icc_subset_Ici_self) (fun x _ => hE0 x) hEε
      hHX hCr hδD hD
    refine h.trans ?_
    have h0 : 0 ≤ 2 * ‖ur xc‖ ^ 2 * (Cr ^ 2 * ouW a xc + T ^ 2) := by positivity
    calc xc * (2 * ‖ur xc‖ ^ 2 * (Cr ^ 2 * ouW a xc + coldTr a L ε δD Cr ^ 2))
        = xc * (2 * ‖ur xc‖ ^ 2 * (Cr ^ 2 * ouW a xc + T ^ 2)) := by rw [hTd]
      _ ≤ 1 * (2 * ‖ur xc‖ ^ 2 * (Cr ^ 2 * ouW a xc + T ^ 2)) :=
          mul_le_mul_of_nonneg_right hxc1 h0
      _ = _ := one_mul _
  have hurc2 : ‖ur xc‖ ^ 2 ≤ Q ^ 2 / ouW a xc := by
    rw [le_div_iff₀ hmc, mul_comm]; exact hptQ xc ⟨le_rfl, hxcZ⟩
  have hcold' : ∫ x in Ioc 0 xc, f x ≤ Q ^ 2 * (2 * (Cr ^ 2 + T ^ 2 / ouW a xc)) := by
    refine hcoldI.trans ?_
    have hX0 : 0 ≤ Cr ^ 2 * ouW a xc + T ^ 2 := by positivity
    calc 2 * ‖ur xc‖ ^ 2 * (Cr ^ 2 * ouW a xc + T ^ 2)
        ≤ 2 * (Q ^ 2 / ouW a xc) * (Cr ^ 2 * ouW a xc + T ^ 2) := by gcongr
      _ = Q ^ 2 * (2 * (Cr ^ 2 + T ^ 2 / ouW a xc)) := by field_simp
  -- the strip
  have hstripI : ∫ x in Ioc xc xZ, f x ≤ Q ^ 2 * (xZ - xc) := by
    rw [← intervalIntegral.integral_of_le hxcZ]
    have hcont : ContinuousOn f (Icc xc xZ) :=
      (continuous_ouW a).continuousOn.mul ((continuous_norm.comp_continuousOn
        (hurc.mono (fun x (hx : x ∈ Icc xc xZ) => mem_Ici.mpr (le_trans hxc0 hx.1)))).pow 2)
    have h := intervalIntegral.integral_mono_on (μ := volume) hxcZ
      (hcont.intervalIntegrable_of_Icc hxcZ) intervalIntegrable_const hptQ
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  -- the hot part
  have hhotI := hot_integral_bound ha hν1 hν2 hxZ hθ0 hθa
    (fun x hx => hd x (lt_of_lt_of_le hxZ hx)) hhot hEc.continuousOn (fun x _ => hE0 x)
    (fun x _ => hEK x) hre hint4 hu12 hxu2
  have hZQ : (Real.exp (-(a * xZ ^ 2) / 4) * ‖ur xZ‖) ^ 2 ≤ Q ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hQ xZ ⟨hxcZ, le_rfl⟩) 2
  have hhot' : ∫ x in Ioi xZ, f x ≤ Q ^ 2 * (2 / (a * xZ)) :=
    hhotI.trans (mul_le_mul_of_nonneg_right hZQ (by positivity))
  rw [hs1, hs2]
  unfold colFacR
  have e : Q ^ 2 * (2 * (Cr ^ 2 + T ^ 2 / ouW a xc) + (xZ - xc) + 2 / (a * xZ)) = Q ^ 2 *
        (2 * (Cr ^ 2 + T ^ 2 / ouW a xc)) + Q ^ 2 * (xZ - xc) + Q ^ 2 * (2 / (a * xZ)) := by ring
  rw [e]
  linarith


end ColdRatio

end ThermoBlowup
