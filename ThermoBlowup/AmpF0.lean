/-
Copyright (c) 2026. All rights reserved.

`ψ_amp(F₀)/f₀ = 1 + o(1)` for the constructed family (Corollary `ampoverlapv4:positive`, the
normalization part): `ψ(F₀)/f₀ = cI₀ + J(U₀, 0)` and `1 = cI_φ + J(φ_amp)`.
-/
import ThermoBlowup.ActualB23

open MeasureTheory Set Filter Topology Metric ComplexConjugate Real

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- **`ψ_U = 1 + o(1)`**: from `ψ_U = cI₀ + J_U`, `1 = cI_φ + J_φ`, `|I_φ - I₀| ≤ ε₁ ≤ I₀/2`:
`|ψ_U - 1| ≤ 2(1 + e_φ)ε₁/I₀ + e_U + e_φ`. -/
lemma amp_psiU_core {I₀ ε₁ eJφ eJU : ℝ} {ψU c Iφ Jφ JU : ℂ} (hI₀ : 0 < I₀)
    (hψU : ψU = c * (I₀ : ℂ) + JU) (h1 : 1 = c * Iφ + Jφ)
    (hIφ : ‖Iφ - (I₀ : ℂ)‖ ≤ ε₁) (hε₁ : ε₁ ≤ I₀ / 2)
    (hJφ : ‖Jφ‖ ≤ eJφ) (hJU : ‖JU‖ ≤ eJU) :
    ‖ψU - 1‖ ≤ 2 * (1 + eJφ) * ε₁ / I₀ + eJU + eJφ := by
  have hI0n : ‖(I₀ : ℂ)‖ = I₀ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI₀]
  have hIφl : I₀ / 2 ≤ ‖Iφ‖ := by
    have := norm_sub_norm_le (I₀ : ℂ) Iφ
    rw [hI0n, norm_sub_rev] at this
    linarith
  have heJ : 0 ≤ eJφ := le_trans (norm_nonneg _) hJφ
  have hc : ‖c‖ ≤ 2 * (1 + eJφ) / I₀ := by
    have e : c * Iφ = 1 - Jφ := by rw [h1]; ring
    have h2 : ‖c‖ * ‖Iφ‖ ≤ 1 + eJφ := by
      rw [← norm_mul, e]
      calc ‖1 - Jφ‖ ≤ ‖(1 : ℂ)‖ + ‖Jφ‖ := norm_sub_le _ _
        _ ≤ 1 + eJφ := by rw [norm_one]; linarith
    rw [le_div_iff₀ hI₀]
    have h3 : ‖c‖ * (I₀ / 2) ≤ ‖c‖ * ‖Iφ‖ := mul_le_mul_of_nonneg_left hIφl (norm_nonneg _)
    nlinarith
  have e : ψU - 1 = c * ((I₀ : ℂ) - Iφ) + JU - Jφ := by rw [hψU, h1]; ring
  rw [e]
  have hc1 : ‖c * ((I₀ : ℂ) - Iφ)‖ ≤ 2 * (1 + eJφ) / I₀ * ε₁ := by
    rw [norm_mul, norm_sub_rev]
    exact mul_le_mul hc hIφ (norm_nonneg _) (by positivity)
  have h4 : ‖c * ((I₀ : ℂ) - Iφ) + JU - Jφ‖ ≤ ‖c * ((I₀ : ℂ) - Iφ)‖ + ‖JU‖ + ‖Jφ‖ :=
    (norm_sub_le _ _).trans (by have := norm_add_le (c * ((I₀ : ℂ) - Iφ)) JU; linarith)
  have e2 : 2 * (1 + eJφ) / I₀ * ε₁ = 2 * (1 + eJφ) * ε₁ / I₀ := by ring
  linarith

set_option maxHeartbeats 1000000 in
lemma amp_F0_final {a μ sP β ν K₁ K₃ K₄ KN Kd M CI z₀ ε ε' Ct C₂ γ lamA I₀ nJ nφ nU : ℝ}
    {k : ℕ} {nG ψF c Iφ Jφ JU : ℂ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hβ : 1 ≤ β) (ha : 400 ≤ a) (hμ : 0 < μ)
    (hPl : √a * Real.exp (a / 2) ≤ sP)
    (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hKN : 0 ≤ KN) (hM : 0 ≤ M)
    (hε : 0 < ε) (hε' : ε' = min ε (1 / 2))
    (hC₂ : C₂ = 4 * M * (K₃ + K₄) * (1 + |Kd| * KN) + |Kd| * M + |Kd| * KN)
    (hCt : Ct = 1 + 2 * K₁ + (1 + 2 * CI ^ 2) + M * (K₃ + K₄) + C₂)
    (hz₀ : z₀ = ε' / (100 * Ct))
    (hZ : (a + 1) ^ (k + 30) * (μ * sP + 1 / √sP) ≤ z₀)
    (hγμ : |γ / μ - ν⁻¹| ≤ ε' / 2)
    (hid : (lamA : ℂ) * nG = (γ : ℂ) * ψF)
    (hnb : ‖nG - ((β * ν : ℝ) : ℂ)‖ ≤ β * (K₁ * (μ * sP * (a + 1) ^ 21)))
    (hIb : |I₀ - √(π * ν / (2 * a))| ≤ (√(π * ν / (2 * a)) + 2 * CI ^ 2 * a ^ 16) / √sP)
    (hovb : ‖Iφ - (I₀ : ℂ)‖ ≤ M * (K₃ * (a + 1) ^ 23 * (μ * sP) + K₄ * (a + 1) ^ 12 / √sP))
    (hψU : ((β * ν : ℝ) : ℂ)⁻¹ * ψF = c * (I₀ : ℂ) + JU)
    (h1φ : 1 = c * Iφ + Jφ)
    (hJ : nJ ≤ Kd * (a + 1) ^ k * (μ * sP)) (hnJ : 0 ≤ nJ)
    (hJφ : ‖Jφ‖ ≤ nJ * nφ) (hφ : nφ ≤ KN * (a + 1) ^ 2) (hφ0 : 0 ≤ nφ)
    (hJU : ‖JU‖ ≤ nJ * nU) (hU : nU ≤ M) (hU0 : 0 ≤ nU) :
    ‖((β * ν : ℝ) : ℂ)⁻¹ * ψF - 1‖ ≤ ε := by
  have hν0 : 0 < ν := by linarith
  have hβ0 : 0 < β := by linarith
  have hβν : 0 < β * ν := mul_pos hβ0 hν0
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < sP := lt_of_lt_of_le (by positivity) hPl
  have hX0 : 0 ≤ μ * sP := by positivity
  have hsP : 0 < √sP := Real.sqrt_pos.mpr hP0
  have hiP0 : 0 ≤ 1 / √sP := by positivity
  -- the constants
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hCI2 : 0 ≤ 2 * CI ^ 2 := by positivity
  have hMK : 0 ≤ M * (K₃ + K₄) := mul_nonneg hM (add_nonneg hK₃ hK₄)
  have hCt1 : 1 ≤ Ct := by rw [hCt]; linarith
  have hCtK : 2 * K₁ ≤ Ct := by rw [hCt]; linarith
  have hCtC : 1 + 2 * CI ^ 2 ≤ Ct := by rw [hCt]; linarith
  have hCtM : M * (K₃ + K₄) ≤ Ct := by rw [hCt]; linarith
  have hCtC₂ : 2 * K₁ + C₂ ≤ Ct := by rw [hCt]; linarith
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := by rw [hε']; exact min_le_right _ _
  have hε'ε : ε' ≤ ε := by rw [hε']; exact min_le_left _ _
  have hCt0 : 0 < Ct := by linarith
  have hz₀0 : 0 < z₀ := by rw [hz₀]; positivity
  have hz₀C : Ct * z₀ = ε' / 100 := by
    rw [hz₀, mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]; ring
  have hz₀1 : z₀ ≤ 1 := by
    have h1 : z₀ ≤ Ct * z₀ := le_mul_of_one_le_left hz₀0.le hCt1
    rw [hz₀C] at h1
    linarith
  -- the smallness of `(a + 1)^j μP` and `(a + 1)^j/√P`
  have hpowle : ∀ j : ℕ, j ≤ k + 30 → (a + 1) ^ j ≤ (a + 1) ^ (k + 30) :=
    fun j hj => pow_le_pow_right₀ (by linarith) hj
  have hXZ : ∀ j : ℕ, j ≤ k + 30 → (a + 1) ^ j * (μ * sP) ≤ z₀ := by
    intro j hj
    have h1 : (a + 1) ^ j * (μ * sP) ≤ (a + 1) ^ (k + 30) * (μ * sP) :=
      mul_le_mul_of_nonneg_right (hpowle j hj) hX0
    have h2 : (a + 1) ^ (k + 30) * (μ * sP) ≤ (a + 1) ^ (k + 30) * (μ * sP + 1 / √sP) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hPZ : ∀ j : ℕ, j ≤ k + 30 → (a + 1) ^ j * (1 / √sP) ≤ z₀ := by
    intro j hj
    have h1 : (a + 1) ^ j * (1 / √sP) ≤ (a + 1) ^ (k + 30) * (1 / √sP) :=
      mul_le_mul_of_nonneg_right (hpowle j hj) hiP0
    have h2 : (a + 1) ^ (k + 30) * (1 / √sP) ≤ (a + 1) ^ (k + 30) * (μ * sP + 1 / √sP) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hγμ3 : |γ / μ| ≤ 3 := by
    have hν' : ν⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
    have hν'' : 0 < ν⁻¹ := inv_pos.mpr hν0
    have := abs_sub_abs_le_abs_sub (γ / μ) ν⁻¹
    rw [abs_of_pos hν''] at this
    linarith
  -- the normalized coefficient `n' = n/f₀`
  have hd₁ : ‖nG / ((β * ν : ℝ) : ℂ) - 1‖ ≤ 2 * K₁ * z₀ := by
    have h' : ‖nG - ((β * ν : ℝ) : ℂ)‖ ≤ β * (K₁ * ((a + 1) ^ 21 * (μ * sP))) := by
      refine hnb.trans (le_of_eq ?_); ring
    exact d1_bound hβ0 hν1 hK₁ h' (hXZ 21 (by omega))
  have hd₁' : 2 * K₁ * z₀ ≤ 1 / 2 := by
    have h1 : 2 * K₁ * z₀ ≤ Ct * z₀ := mul_le_mul_of_nonneg_right hCtK hz₀0.le
    rw [hz₀C] at h1
    linarith
  -- `I₀ ≥ 1/(2(a + 1))`
  obtain ⟨hS1, hS2⟩ := S_bounds ha hν1 hν2.le
  have hz17 : (1 + 2 * CI ^ 2) * z₀ ≤ 1 / 100 := by
    have h5 : (1 + 2 * CI ^ 2) * z₀ ≤ Ct * z₀ := mul_le_mul_of_nonneg_right hCtC hz₀0.le
    rw [hz₀C] at h5
    linarith
  have hI0lb : 1 / (2 * (a + 1)) ≤ I₀ := I0_lower ha1 hS1 hS2 hsP hIb (hPZ 17 (by omega)) hz17
  have hI₀pos : 0 < I₀ := lt_of_lt_of_le (by positivity) hI0lb
  -- `ε₁ ≤ M(K₃ + K₄)z₀/(a + 1)`
  have hε₁ : M * (K₃ * (a + 1) ^ 23 * (μ * sP) + K₄ * (a + 1) ^ 12 / √sP) ≤
      M * (K₃ + K₄) * z₀ / (a + 1) :=
    eps1_bound ha0.le hX0 hsP hM hK₃ hK₄ (hXZ 24 (by omega)) (hPZ 13 (by omega))
  have hMz : M * (K₃ + K₄) * z₀ ≤ 1 / 100 := by
    have h5 : M * (K₃ + K₄) * z₀ ≤ Ct * z₀ := mul_le_mul_of_nonneg_right hCtM hz₀0.le
    rw [hz₀C] at h5
    linarith
  obtain ⟨hq, hε₁I'⟩ := eps1_div_I0 ha0.le (by positivity) hε₁ hI0lb
  have hε₁I := hε₁I' (by linarith)
  -- the norms of `J`
  have hJ' : nJ ≤ |Kd| * ((a + 1) ^ k * (μ * sP)) := by
    refine hJ.trans ?_
    have h1 : Kd ≤ |Kd| := le_abs_self Kd
    have h0 : 0 ≤ (a + 1) ^ k * (μ * sP) := by positivity
    calc Kd * (a + 1) ^ k * (μ * sP) = Kd * ((a + 1) ^ k * (μ * sP)) := by ring
      _ ≤ |Kd| * ((a + 1) ^ k * (μ * sP)) := mul_le_mul_of_nonneg_right h1 h0
  have hJz : nJ ≤ |Kd| * z₀ :=
    hJ'.trans (mul_le_mul_of_nonneg_left (hXZ k (by omega)) (abs_nonneg _))
  have hJφ' : ‖Jφ‖ ≤ |Kd| * KN * z₀ := by
    refine hJφ.trans ?_
    have h1 : nJ * nφ ≤ |Kd| * ((a + 1) ^ k * (μ * sP)) * (KN * (a + 1) ^ 2) :=
      mul_le_mul hJ' hφ hφ0 (by positivity)
    have h2 : (a + 1) ^ (k + 2) * (μ * sP) ≤ z₀ := hXZ (k + 2) (by omega)
    have e : |Kd| * ((a + 1) ^ k * (μ * sP)) * (KN * (a + 1) ^ 2) =
        |Kd| * KN * ((a + 1) ^ (k + 2) * (μ * sP)) := by ring
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hJU' : ‖JU‖ ≤ |Kd| * M * z₀ := by
    refine hJU.trans ?_
    calc nJ * nU ≤ |Kd| * z₀ * M := mul_le_mul hJz hU hU0 (by positivity)
      _ = |Kd| * M * z₀ := by ring
  -- the overlap arithmetic
  have hcore := amp_psiU_core hI₀pos hψU h1φ hovb hε₁I hJφ' hJU'
  have hfin : 2 * (1 + |Kd| * KN * z₀) *
      (M * (K₃ * (a + 1) ^ 23 * (μ * sP) + K₄ * (a + 1) ^ 12 / √sP)) / I₀ +
      |Kd| * M * z₀ + |Kd| * KN * z₀ ≤ C₂ * z₀ := by
    have hKK : 0 ≤ |Kd| * KN := by positivity
    have hkz : |Kd| * KN * z₀ ≤ |Kd| * KN := by
      have := mul_le_mul_of_nonneg_left hz₀1 hKK
      linarith
    have hq0 : 0 ≤ M * (K₃ * (a + 1) ^ 23 * (μ * sP) + K₄ * (a + 1) ^ 12 / √sP) / I₀ := by
      positivity
    have h3 : 2 * (1 + |Kd| * KN * z₀) *
        (M * (K₃ * (a + 1) ^ 23 * (μ * sP) + K₄ * (a + 1) ^ 12 / √sP)) / I₀ ≤
        2 * (1 + |Kd| * KN) * (2 * (M * (K₃ + K₄) * z₀)) := by
      have e : 2 * (1 + |Kd| * KN * z₀) *
          (M * (K₃ * (a + 1) ^ 23 * (μ * sP) + K₄ * (a + 1) ^ 12 / √sP)) / I₀ =
          2 * (1 + |Kd| * KN * z₀) *
            (M * (K₃ * (a + 1) ^ 23 * (μ * sP) + K₄ * (a + 1) ^ 12 / √sP) / I₀) := by
        ring
      rw [e]
      exact mul_le_mul (by linarith) hq hq0 (by positivity)
    have e : C₂ * z₀ = 2 * (1 + |Kd| * KN) * (2 * (M * (K₃ + K₄) * z₀)) + |Kd| * M * z₀ +
        |Kd| * KN * z₀ := by rw [hC₂]; ring
    linarith
  have hsmall : C₂ * z₀ ≤ ε' / 100 := by
    have h5 : (2 * K₁ + C₂) * z₀ ≤ Ct * z₀ := mul_le_mul_of_nonneg_right hCtC₂ hz₀0.le
    rw [hz₀C] at h5
    have : 0 ≤ 2 * K₁ * z₀ := by positivity
    have e : (2 * K₁ + C₂) * z₀ = 2 * K₁ * z₀ + C₂ * z₀ := by ring
    linarith
  linarith

set_option maxHeartbeats 4000000 in
/-- **`ψ_amp(F₀)/f₀ = 1 + o(1)` for the constructed family**, with `λ_amp/μ → ν⁻¹`. -/
theorem amp_F0_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ KN : ℝ, 0 ≤ KN ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv ∧
        ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ∧
        |lamA / famMu K K' ν β - ν⁻¹| ≤ ε ∧ 0 < lamA ∧
        ∃ hS : SteadyProfile (famA K K' ν β) (famMu K K' ν β) ν
            (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν))
            (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν)),
          ‖((β * ν : ℝ) : ℂ)⁻¹ * ψ (hS.cnF.toH ha, 0) - 1‖ ≤ ε := by
  have hdec : AmpAdjDecomp K K' ν N₀ hν1 hν2 := ampAdjDecomp_holds hF hν1 hν2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KA, KN, K₁, K₃, K₄, -, hKN, hK₁, hK₃, hK₄, β₁, hov⟩ := amp_overlap_family hF hν1 hν2 hN₀
  refine ⟨KN, hKN, ?_⟩
  obtain ⟨Kd, k, β₂, hd⟩ := hdec KA KN
  obtain ⟨CI, -, βI, hI0⟩ := overlap_I0_family hF hνI
  obtain ⟨βc, hcore⟩ := core_facts hF
  have hM0 : 0 ≤ √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) := Real.sqrt_nonneg _
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 4 * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) * (K₃ + K₄) *
      (1 + |Kd| * KN) + |Kd| * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) + |Kd| * KN :=
    ⟨_, rfl⟩
  obtain ⟨Ct, hCt⟩ : ∃ Ct, Ct = 1 + 2 * K₁ + (1 + 2 * CI ^ 2) +
      √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) * (K₃ + K₄) + C₂ := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min ε (1 / 2) := ⟨_, rfl⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = ε' / (100 * Ct) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min hε (by norm_num)
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hCt0 : 0 < Ct := by rw [hCt]; positivity
  have hz₀0 : 0 < z₀ := by rw [hz₀]; positivity
  have hZ := amp_Z_tendsto hF hν1 hν2 (k + 30)
  have hγ := famGamma_ratio_tendsto hF hνI
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop β₁, eventually_ge_atTop β₂, eventually_ge_atTop βI,
    eventually_ge_atTop βc, hZ.eventually (Iic_mem_nhds hz₀0),
    hγ.eventually (Metric.closedBall_mem_nhds (1 / ν) (by positivity : (0 : ℝ) < ε' / 2))]
    with β hβ₁ hβ₂ hβI hβc hZβ hγβ
  obtain ⟨ha, P, lamA, φ, ψ, wu, wv, hD, honly, hφu, ha400, hψn, hlamK, hS, nG, h₀, hid, hnb, hh0ae, -,
    hU0n, hinner, hovb⟩ := hov β hβ₁
  obtain ⟨c, J, hψdec, hJ⟩ := hd β hβ₂ ha P lamA φ ψ wu wv hD hψn hlamK h₀ hh0ae
  obtain ⟨-, -, -, h1b, hPl, -, hμ0, -⟩ := hcore β hβc ν hνI
  obtain ⟨-, hIb⟩ := hI0 β hβI
  refine ⟨ha, P, lamA, φ, ψ, wu, wv, hD, hψn, ?_⟩
  have hPl' : √((mZero K K' β ν).2.2.2.1) * Real.exp ((mZero K K' β ν).2.2.2.1 / 2) ≤
      Pstar (mZero K K' β ν).2.2.2.1 := hPl
  have hZ' : ((mZero K K' β ν).2.2.2.1 + 1) ^ (k + 30) * (famMu K K' ν β *
      Pstar (mZero K K' β ν).2.2.2.1 + 1 / √(Pstar (mZero K K' β ν).2.2.2.1)) ≤ z₀ := hZβ
  have hγμ : |β * (famMu K K' ν β * deriv (famA K K' ν) β / famA K K' ν β -
      deriv (famMu K K' ν) β) / famMu K K' ν β - ν⁻¹| ≤ ε' / 2 := by
    have h := mem_closedBall.mp hγβ
    rwa [Real.dist_eq, one_div] at h
  have e1 : ((((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) =
      ((β * ν : ℝ) : ℂ)⁻¹ • ((hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := by
    rw [Prod.smul_mk, smul_zero]
  have e2 : ψ (((β * ν : ℝ) : ℂ)⁻¹ • ((hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) =
      ((β * ν : ℝ) : ℂ)⁻¹ * ψ ((hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) :=
    (map_smul ψ _ _).trans (smul_eq_mul _ _)
  have hψU : ((β * ν : ℝ) : ℂ)⁻¹ * ψ ((hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) =
      c * (((∫ x in Ioi 0, Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
        (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2) : ℝ) : ℂ) +
      J ((((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := by
    rw [← e2, ← e1, hψdec]
    simp only [hinner]
  have h1φ : (1 : ℂ) = c * inner ℂ h₀ (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 +
      J (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) :=
    ((hψdec _).symm.trans hD.hψ1).symm
  have hUn : ‖((((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) :=
    (norm_prod_le_iff.mpr ⟨le_rfl, by simp⟩).trans hU0n
  have hfin1 := amp_positive_final hν1 hν2 h1b ha400 hμ0 hPl' hK₁ hK₃ hK₄ hKN hM0 hε hε' hC₂ hCt hz₀
    hZ' hγμ hid hnb hIb hovb hψU h1φ hJ (norm_nonneg _) (J.le_opNorm _) hφu (norm_nonneg _)
    (J.le_opNorm _) hUn (norm_nonneg _)
  have hfin2 := amp_F0_final hν1 hν2 h1b ha400 hμ0 hPl' hK₁ hK₃ hK₄ hKN hM0 hε hε' hC₂ hCt hz₀
    hZ' hγμ hid hnb hIb hovb hψU h1φ hJ (norm_nonneg _) (J.le_opNorm _) hφu (norm_nonneg _)
    (J.le_opNorm _) hUn (norm_nonneg _)
  exact ⟨hfin1.1, hfin1.2, hS, hfin2⟩

end ThermoBlowup
