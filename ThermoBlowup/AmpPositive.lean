/-
Copyright (c) 2026. All rights reserved.

Corollary `ampoverlapv4:positive` for the constructed family, from Theorem `ampadjv4:theorem`
(the decomposition `ψ_amp = cH₀ + J`, `‖J‖ ≤ N(a)μP`, stated as the hypothesis
`AmpAdjDecomp`): for every `ε > 0` and all large `β`, the amplitude eigenvalue (the only
eigenvalue of `𝓛` in `|z| < 2aN₀/ℰ_a`) satisfies `|λ_amp/μ - ν⁻¹| ≤ ε` and `λ_amp > 0`.

Proof (as in the paper): `1 = ψ(φ_amp) = c⟨H₀, φ_amp,u⟩ + J(φ_amp)` and
`ψ(F₀)/f₀ = cI₀ + J(U₀, 0)`, so with `|⟨H₀, φ_amp,u⟩ - I₀| ≤ ε₁` (`amp_overlap_family`),
`I₀ ≥ 1/(2(a + 1))` (`overlap_I0_family`), `|c| ≤ 2(1 + ‖J‖‖φ‖)/I₀` and
`|ψ(F₀)/f₀ - 1| ≤ |c|ε₁ + ‖J‖(‖U₀‖ + ‖φ‖)`; with `λ_ampn = γψ(F₀)`, `|n/f₀ - 1| ≤ 2K₁μP(a + 1)²¹`
and `γ/μ → ν⁻¹` (`famGamma_ratio_tendsto`) this gives `λ_amp/μ → ν⁻¹`; all error terms are
`O((a + 1)^m(μP + P^{-1/2}))`, which tends to `0` (`μP ≤ 48a²e^{-κa}`, `κ = 1/(2ν) - 1/2 > 0`).
-/
import ThermoBlowup.AmpOverlap

open MeasureTheory Set Filter Topology Metric ComplexConjugate Real

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- **The conclusion of Theorem `ampadjv4:theorem` for the actual amplitude row**, in the form used
by Corollary `ampoverlapv4:positive`: for all large `β` and every actual amplitude row, with
`H₀ = (m_ν/m)U₀` (`U₀ = f/(βν)`), `ψ_amp(g) = c⟨H₀, g_u⟩ + J(g)` with
`‖J‖ ≤ K_d(a + 1)^kμP`. -/
def AmpAdjDecomp (K K' : ℝ → ℝ → ℝ) (ν N₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) : Prop :=
  ∀ KA KN : ℝ, ∃ Kd : ℝ, ∃ k : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1)
    (P : CoupledProfile) (lamA : ℝ) (φ : (ouDomain ha).prod (ouDomain ha))
    (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
    AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv →
    ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 →
    |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β →
    ∀ h₀ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
      (h₀ : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] (fun x =>
        ((gw ((mZero K K' β ν).2.2.2.1 / ν) x / gw (mZero K K' β ν).2.2.2.1 x *
          (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) : ℝ) : ℂ)) →
      ∃ (c : ℂ) (J : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        (∀ g, ψ g = c * inner ℂ h₀ g.1 + J g) ∧
        ‖J‖ ≤ Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ k *
          (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1)

/-- **The arithmetic core of Corollary `ampoverlapv4:positive`**: from `λn = γψ_U`,
`|n - 1| ≤ d₁ ≤ 1/2`, `ψ_U = cI₀ + J_U`, `1 = cI_φ + J_φ`, `|I_φ - I₀| ≤ ε₁ ≤ I₀/2`,
`|J_φ| ≤ e_φ`, `|J_U| ≤ e_U`:
`|λ/μ - ν⁻¹| ≤ |γ/μ - ν⁻¹| + 2|γ/μ|(d₁ + 2(1 + e_φ)ε₁/I₀ + e_U + e_φ)`. -/
lemma amp_ratio_core {lam γ μ ν I₀ d₁ ε₁ eJφ eJU : ℝ} {n ψU c Iφ Jφ JU : ℂ}
    (hμ : 0 < μ) (hI₀ : 0 < I₀) (hid : (lam : ℂ) * n = (γ : ℂ) * ψU)
    (hn : ‖n - 1‖ ≤ d₁) (hd₁ : d₁ ≤ 1 / 2)
    (hψU : ψU = c * (I₀ : ℂ) + JU) (h1 : 1 = c * Iφ + Jφ)
    (hIφ : ‖Iφ - (I₀ : ℂ)‖ ≤ ε₁) (hε₁ : ε₁ ≤ I₀ / 2)
    (hJφ : ‖Jφ‖ ≤ eJφ) (hJU : ‖JU‖ ≤ eJU) :
    |lam / μ - ν⁻¹| ≤ |γ / μ - ν⁻¹| +
      2 * |γ / μ| * (d₁ + (2 * (1 + eJφ) * ε₁ / I₀ + eJU + eJφ)) := by
  have hI0n : ‖(I₀ : ℂ)‖ = I₀ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI₀]
  have hIφl : I₀ / 2 ≤ ‖Iφ‖ := by
    have := norm_sub_norm_le (I₀ : ℂ) Iφ
    rw [hI0n, norm_sub_rev] at this
    linarith
  have heJ : 0 ≤ eJφ := le_trans (norm_nonneg _) hJφ
  have hε0 : 0 ≤ ε₁ := le_trans (norm_nonneg _) hIφ
  -- `|c| ≤ 2(1 + e_φ)/I₀`
  have hc : ‖c‖ ≤ 2 * (1 + eJφ) / I₀ := by
    have e : c * Iφ = 1 - Jφ := by rw [h1]; ring
    have h2 : ‖c‖ * ‖Iφ‖ ≤ 1 + eJφ := by
      rw [← norm_mul, e]
      calc ‖1 - Jφ‖ ≤ ‖(1 : ℂ)‖ + ‖Jφ‖ := norm_sub_le _ _
        _ ≤ 1 + eJφ := by rw [norm_one]; linarith
    rw [le_div_iff₀ hI₀]
    have h3 : ‖c‖ * (I₀ / 2) ≤ ‖c‖ * ‖Iφ‖ := mul_le_mul_of_nonneg_left hIφl (norm_nonneg _)
    nlinarith
  -- `|ψ_U - 1| ≤ d₂`
  have hψ1 : ‖ψU - 1‖ ≤ 2 * (1 + eJφ) * ε₁ / I₀ + eJU + eJφ := by
    have e : ψU - 1 = c * ((I₀ : ℂ) - Iφ) + JU - Jφ := by rw [hψU, h1]; ring
    rw [e]
    have hc1 : ‖c * ((I₀ : ℂ) - Iφ)‖ ≤ 2 * (1 + eJφ) / I₀ * ε₁ := by
      rw [norm_mul, norm_sub_rev]
      exact mul_le_mul hc hIφ (norm_nonneg _) (by positivity)
    have h4 : ‖c * ((I₀ : ℂ) - Iφ) + JU - Jφ‖ ≤ ‖c * ((I₀ : ℂ) - Iφ)‖ + ‖JU‖ + ‖Jφ‖ :=
      (norm_sub_le _ _).trans (by have := norm_add_le (c * ((I₀ : ℂ) - Iφ)) JU; linarith)
    have e2 : 2 * (1 + eJφ) / I₀ * ε₁ = 2 * (1 + eJφ) * ε₁ / I₀ := by ring
    linarith
  -- `|n| ≥ 1/2`
  have hnl : 1 / 2 ≤ ‖n‖ := by
    have := norm_sub_norm_le (1 : ℂ) n
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hnpos : 0 < ‖n‖ := by linarith
  have hn0 : n ≠ 0 := norm_pos_iff.mp hnpos
  -- `λ/μ - γ/μ = (γ/μ)(ψ_U - n)/n`
  have hlam : ((lam / μ - γ / μ : ℝ) : ℂ) = ((γ / μ : ℝ) : ℂ) * ((ψU - n) / n) := by
    have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    have hl : (lam : ℂ) = (γ : ℂ) * ψU / n := by rw [eq_div_iff hn0, hid]
    push_cast
    rw [hl]
    field_simp
  have hD : ‖ψU - n‖ ≤ d₁ + (2 * (1 + eJφ) * ε₁ / I₀ + eJU + eJφ) := by
    have e : ψU - n = (ψU - 1) - (n - 1) := by ring
    rw [e]
    have := norm_sub_le (ψU - 1) (n - 1)
    linarith
  have hD0 : 0 ≤ d₁ + (2 * (1 + eJφ) * ε₁ / I₀ + eJU + eJφ) := le_trans (norm_nonneg _) hD
  have h3 : |lam / μ - γ / μ| ≤ 2 * |γ / μ| * (d₁ + (2 * (1 + eJφ) * ε₁ / I₀ + eJU + eJφ)) := by
    have h := congrArg norm hlam
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_div] at h
    rw [h]
    have hq : ‖ψU - n‖ / ‖n‖ ≤ 2 * (d₁ + (2 * (1 + eJφ) * ε₁ / I₀ + eJU + eJφ)) := by
      rw [div_le_iff₀ hnpos]
      nlinarith
    calc |γ / μ| * (‖ψU - n‖ / ‖n‖) ≤
          |γ / μ| * (2 * (d₁ + (2 * (1 + eJφ) * ε₁ / I₀ + eJU + eJφ))) :=
          mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      _ = _ := by ring
  have e : lam / μ - ν⁻¹ = (lam / μ - γ / μ) + (γ / μ - ν⁻¹) := by ring
  rw [e]
  have := abs_add_le (lam / μ - γ / μ) (γ / μ - ν⁻¹)
  linarith

/-- `(t + 1)^m e^{-κt} → 0`. -/
lemma tendsto_poly_exp (m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun t : ℝ => (t + 1) ^ m * Real.exp (-(κ * t))) atTop (𝓝 0) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (tendsto_id.const_mul_atTop hκ)).const_mul ((2 / κ) ^ m)
  rw [mul_zero] at h
  refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simp only [Function.comp, id]
  have h1 : (t + 1) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
  have e : (2 / κ) ^ m * ((κ * t) ^ m * Real.exp (-(κ * t))) =
      (2 * t) ^ m * Real.exp (-(κ * t)) := by
    rw [← mul_assoc, ← mul_pow]
    congr 2
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- **The smallness `(a + 1)^m(μP + P^{-1/2}) → 0`** along the constructed family
(`μP ≤ 48a²e^{-κa}`, `κ = 1/(2ν) - 1/2 > 0`, `P ≥ e^{a/2}`). -/
lemma amp_Z_tendsto (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (m : ℕ) :
    Tendsto (fun β => (famA K K' ν β + 1) ^ m * (famMu K K' ν β * Pstar (famA K K' ν β) +
      1 / √(Pstar (famA K K' ν β)))) atTop (𝓝 0) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = 1 / (2 * ν) - 1 / 2 := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκdef, sub_pos, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hg := ((tendsto_poly_exp (m + 2) hκ).const_mul 48).add
    (tendsto_poly_exp m (by norm_num : (0 : ℝ) < 1 / 4))
  rw [mul_zero, add_zero] at hg
  have hA := famA_tendsto_atTop hF hνI
  obtain ⟨βc, hcore⟩ := core_facts hF
  refine squeeze_zero' ?_ ?_ (hg.comp hA)
  · filter_upwards [eventually_ge_atTop βc] with β hβ
    obtain ⟨h400, -, -, -, hPl, -, hμ0, -⟩ := hcore β hβ ν hνI
    have hP0 : 0 < Pstar (famA K K' ν β) := by
      have : 0 < Real.sqrt (famA K K' ν β) * Real.exp (famA K K' ν β / 2) := by
        have : 0 < famA K K' ν β := by linarith
        positivity
      linarith
    positivity
  · filter_upwards [eventually_ge_atTop βc] with β hβ
    obtain ⟨h400, -, -, -, hPl, hPu, hμ0, hμu, -⟩ := hcore β hβ ν hνI
    simp only [Function.comp]
    set a := famA K K' ν β with hadef
    set μ := famMu K K' ν β with hμdef
    have ha0 : 0 < a := by linarith
    have hsa : 1 ≤ Real.sqrt a := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by linarith)
    have hP0 : 0 < Pstar a := by
      have : 0 < Real.sqrt a * Real.exp (a / 2) := by positivity
      linarith
    -- `μP ≤ 48a²e^{-κa}`
    have hμP : μ * Pstar a ≤ 48 * a ^ 2 * Real.exp (-(κ * a)) := by
      have h1 : μ * Pstar a ≤ (12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν)))) *
          (4 * Real.sqrt a * Real.exp (a / 2)) := mul_le_mul hμu hPu hP0.le (by positivity)
      have hs : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
      have he : Real.exp (-(a / (2 * ν))) * Real.exp (a / 2) = Real.exp (-(κ * a)) := by
        rw [← Real.exp_add]; congr 1; rw [hκdef]; ring
      have e : (12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν)))) *
          (4 * Real.sqrt a * Real.exp (a / 2)) =
          48 * a * (Real.sqrt a * Real.sqrt a) *
            (Real.exp (-(a / (2 * ν))) * Real.exp (a / 2)) := by ring
      rw [e, hs, he] at h1
      calc μ * Pstar a ≤ 48 * a * a * Real.exp (-(κ * a)) := h1
        _ = 48 * a ^ 2 * Real.exp (-(κ * a)) := by ring
    -- `P^{-1/2} ≤ e^{-a/4}`
    have hsP : Real.exp (a / 4) ≤ √(Pstar a) := by
      rw [Real.le_sqrt (Real.exp_pos _).le hP0.le]
      have e : Real.exp (a / 4) ^ 2 = Real.exp (a / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e]
      have : Real.exp (a / 2) ≤ Real.sqrt a * Real.exp (a / 2) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hsa
      linarith
    have hiP : 1 / √(Pstar a) ≤ Real.exp (-(1 / 4 * a)) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hP0)]
      have e : Real.exp (-(1 / 4 * a)) * Real.exp (a / 4) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
      have := mul_le_mul_of_nonneg_left hsP (Real.exp_pos (-(1 / 4 * a))).le
      linarith
    have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha0.le (by linarith) 2
    have hpow : (a + 1) ^ (m + 2) = (a + 1) ^ m * (a + 1) ^ 2 := pow_add _ _ _
    have hm0 : 0 ≤ (a + 1) ^ m := by positivity
    have t1 : (a + 1) ^ m * (μ * Pstar a) ≤ 48 * ((a + 1) ^ (m + 2) * Real.exp (-(κ * a))) := by
      calc (a + 1) ^ m * (μ * Pstar a) ≤ (a + 1) ^ m * (48 * a ^ 2 * Real.exp (-(κ * a))) :=
            mul_le_mul_of_nonneg_left hμP hm0
        _ ≤ (a + 1) ^ m * (48 * (a + 1) ^ 2 * Real.exp (-(κ * a))) := by
            apply mul_le_mul_of_nonneg_left _ hm0
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (by norm_num))
              (Real.exp_pos _).le
        _ = 48 * ((a + 1) ^ (m + 2) * Real.exp (-(κ * a))) := by rw [hpow]; ring
    have t2 : (a + 1) ^ m * (1 / √(Pstar a)) ≤ (a + 1) ^ m * Real.exp (-(1 / 4 * a)) :=
      mul_le_mul_of_nonneg_left hiP hm0
    rw [mul_add]
    linarith

/-- `1/a ≤ √(πν/(2a)) ≤ 1` for `a ≥ 400`, `ν ∈ [1/2, 1]`. -/
lemma S_bounds {a ν : ℝ} (ha : 400 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    1 / a ≤ √(π * ν / (2 * a)) ∧ √(π * ν / (2 * a)) ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity), div_pow, one_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 3 / 2 ≤ π * ν := by nlinarith
    have h2 : 1 * (2 * a) ≤ π * ν * a ^ 2 := by nlinarith
    linarith
  · rw [Real.sqrt_le_one, div_le_one (by positivity)]
    nlinarith

/-- `I₀ ≥ 1/(2(a + 1))` from `|I₀ - S| ≤ (S + 2C²a¹⁶)/√P`, `1/a ≤ S ≤ 1` and
`(1 + 2C²)(a + 1)¹⁷/√P ≤ 1/100`. -/
lemma I0_lower {a S I₀ CI sP z : ℝ} (ha : 1 ≤ a) (hS1 : 1 / a ≤ S) (hS2 : S ≤ 1)
    (hsP : 0 < sP) (hIb : |I₀ - S| ≤ (S + 2 * CI ^ 2 * a ^ 16) / sP)
    (h17 : (a + 1) ^ 17 * (1 / sP) ≤ z) (hz : (1 + 2 * CI ^ 2) * z ≤ 1 / 100) :
    1 / (2 * (a + 1)) ≤ I₀ := by
  have ha0 : 0 < a := by linarith
  have hi : 0 ≤ 1 / sP := by positivity
  have hC : 0 ≤ CI ^ 2 := sq_nonneg CI
  have h1 := (abs_le.mp hIb).1
  have ha16 : a ^ 16 ≤ (a + 1) ^ 16 := pow_le_pow_left₀ ha0.le (by linarith) 16
  have h16 : 1 ≤ (a + 1) ^ 16 := one_le_pow₀ (by linarith)
  have h2 : (S + 2 * CI ^ 2 * a ^ 16) / sP ≤ (1 + 2 * CI ^ 2) * ((a + 1) ^ 16 * (1 / sP)) := by
    rw [div_eq_mul_one_div]
    have h3 : S + 2 * CI ^ 2 * a ^ 16 ≤ (1 + 2 * CI ^ 2) * (a + 1) ^ 16 := by
      have h4 : 2 * CI ^ 2 * a ^ 16 ≤ 2 * CI ^ 2 * (a + 1) ^ 16 :=
        mul_le_mul_of_nonneg_left ha16 (by positivity)
      have h5 : S ≤ (a + 1) ^ 16 := by linarith
      have e : (1 + 2 * CI ^ 2) * (a + 1) ^ 16 = (a + 1) ^ 16 + 2 * CI ^ 2 * (a + 1) ^ 16 := by
        ring
      linarith
    calc (S + 2 * CI ^ 2 * a ^ 16) * (1 / sP) ≤ (1 + 2 * CI ^ 2) * (a + 1) ^ 16 * (1 / sP) :=
          mul_le_mul_of_nonneg_right h3 hi
      _ = (1 + 2 * CI ^ 2) * ((a + 1) ^ 16 * (1 / sP)) := by ring
  have e : (a + 1) ^ 17 = (a + 1) ^ 16 * (a + 1) := pow_succ _ _
  rw [e] at h17
  have h6 : (1 + 2 * CI ^ 2) * ((a + 1) ^ 16 * (1 / sP)) ≤ 1 / (100 * (a + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have h7 : (1 + 2 * CI ^ 2) * ((a + 1) ^ 16 * (a + 1) * (1 / sP)) ≤ (1 + 2 * CI ^ 2) * z :=
      mul_le_mul_of_nonneg_left h17 (by positivity)
    have e2 : (1 + 2 * CI ^ 2) * ((a + 1) ^ 16 * (1 / sP)) * (100 * (a + 1)) =
        100 * ((1 + 2 * CI ^ 2) * ((a + 1) ^ 16 * (a + 1) * (1 / sP))) := by ring
    linarith
  have h8 : 1 / (2 * (a + 1)) + 1 / (100 * (a + 1)) ≤ 1 / a := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) ha0]
    nlinarith
  linarith

/-- `ε₁ = M(K₃(a + 1)²³X + K₄(a + 1)¹²/√P) ≤ M(K₃ + K₄)z/(a + 1)`. -/
lemma eps1_bound {a X sP M K₃ K₄ z : ℝ} (ha : 0 ≤ a) (hX : 0 ≤ X) (hsP : 0 < sP) (hM : 0 ≤ M)
    (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (h24 : (a + 1) ^ 24 * X ≤ z)
    (h13 : (a + 1) ^ 13 * (1 / sP) ≤ z) :
    M * (K₃ * (a + 1) ^ 23 * X + K₄ * (a + 1) ^ 12 / sP) ≤ M * (K₃ + K₄) * z / (a + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have e1 : (a + 1) ^ 24 = (a + 1) ^ 23 * (a + 1) := pow_succ _ _
  have e2 : (a + 1) ^ 13 = (a + 1) ^ 12 * (a + 1) := pow_succ _ _
  rw [e1] at h24
  rw [e2] at h13
  have e3 : M * (K₃ * (a + 1) ^ 23 * X + K₄ * (a + 1) ^ 12 / sP) * (a + 1) =
      M * (K₃ * ((a + 1) ^ 23 * (a + 1) * X) + K₄ * ((a + 1) ^ 12 * (a + 1) * (1 / sP))) := by
    ring
  rw [e3]
  have h3 : K₃ * ((a + 1) ^ 23 * (a + 1) * X) + K₄ * ((a + 1) ^ 12 * (a + 1) * (1 / sP)) ≤
      (K₃ + K₄) * z := by
    have h4 := mul_le_mul_of_nonneg_left h24 hK₃
    have h5 := mul_le_mul_of_nonneg_left h13 hK₄
    have e4 : (K₃ + K₄) * z = K₃ * z + K₄ * z := by ring
    linarith
  calc _ ≤ M * ((K₃ + K₄) * z) := mul_le_mul_of_nonneg_left h3 hM
    _ = M * (K₃ + K₄) * z := by ring

/-- `e ≤ w/(a + 1)` and `I₀ ≥ 1/(2(a + 1))` give `e/I₀ ≤ 2w`, and `e ≤ I₀/2` if `w ≤ 1/4`. -/
lemma eps1_div_I0 {a e I₀ w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) (he : e ≤ w / (a + 1))
    (hI : 1 / (2 * (a + 1)) ≤ I₀) : e / I₀ ≤ 2 * w ∧ (w ≤ 1 / 4 → e ≤ I₀ / 2) := by
  have ha1 : 0 < a + 1 := by linarith
  have hI0 : 0 < I₀ := lt_of_lt_of_le (by positivity) hI
  have hwI : w / (a + 1) ≤ 2 * w * I₀ := by
    rw [div_le_iff₀ ha1]
    have h := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 2 * w * (a + 1))
    have e2 : 2 * w * (a + 1) * (1 / (2 * (a + 1))) = w := by field_simp
    have e3 : 2 * w * (a + 1) * I₀ = 2 * w * I₀ * (a + 1) := by ring
    linarith
  refine ⟨?_, fun hw4 => ?_⟩
  · rw [div_le_iff₀ hI0]; linarith
  · have h1 : 2 * w * I₀ ≤ 2 * (1 / 4) * I₀ :=
      mul_le_mul_of_nonneg_right (by linarith) hI0.le
    linarith

/-- `|n/f₀ - 1| ≤ 2K₁z` from `|n - βν| ≤ βK₁Y`, `Y ≤ z`, `ν ≥ 1/2`. -/
lemma d1_bound {β ν K₁ Y z : ℝ} {nG : ℂ} (hβ : 0 < β) (hν : 1 / 2 ≤ ν) (hK₁ : 0 ≤ K₁)
    (hnb : ‖nG - ((β * ν : ℝ) : ℂ)‖ ≤ β * (K₁ * Y)) (hY : Y ≤ z) :
    ‖nG / ((β * ν : ℝ) : ℂ) - 1‖ ≤ 2 * K₁ * z := by
  have hν0 : 0 < ν := by linarith
  have hβν : 0 < β * ν := mul_pos hβ hν0
  have hf₀c : ((β * ν : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβν.ne'
  have hf₀n : ‖((β * ν : ℝ) : ℂ)‖ = β * ν := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβν]
  have e : nG / ((β * ν : ℝ) : ℂ) - 1 = (nG - ((β * ν : ℝ) : ℂ)) / ((β * ν : ℝ) : ℂ) := by
    field_simp
  rw [e, norm_div, hf₀n, div_le_iff₀ hβν]
  have h2 : β * (K₁ * Y) ≤ β * (K₁ * z) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hK₁) hβ.le
  have hz0 : 0 ≤ K₁ * z * β := le_trans (norm_nonneg _) (by
    have := hnb.trans h2
    calc _ ≤ β * (K₁ * z) := this
      _ = K₁ * z * β := by ring)
  have h4 : K₁ * z * β * 1 ≤ K₁ * z * β * (2 * ν) := mul_le_mul_of_nonneg_left (by linarith) hz0
  have e2 : 2 * K₁ * z * (β * ν) = K₁ * z * β * (2 * ν) := by ring
  have e3 : β * (K₁ * z) = K₁ * z * β * 1 := by ring
  linarith

/-- **The final arithmetic of Corollary `ampoverlapv4:positive`**, in real and complex numbers
only: with `n' = n/f₀`, `|n' - 1| ≤ 2K₁z₀`, `I₀ ≥ 1/(2(a + 1))`, `ε₁/I₀ ≤ 2M(K₃ + K₄)z₀`,
`‖J‖ ≤ |K_d|z₀`, the core arithmetic `amp_ratio_core` gives `|λ/μ - ν⁻¹| ≤ ε'/2 + 6(2K₁ + C₂)z₀
≤ ε'`, `ε' = min ε (1/2)`, `z₀ = ε'/(100C_t)`. -/
lemma amp_positive_final {a μ sP β ν K₁ K₃ K₄ KN Kd M CI z₀ ε ε' Ct C₂ γ lamA I₀ nJ nφ nU : ℝ}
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
    |lamA / μ - ν⁻¹| ≤ ε ∧ 0 < lamA := by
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
  -- the eigenvalue identity divided by `f₀`
  have hid' : (lamA : ℂ) * (nG / ((β * ν : ℝ) : ℂ)) = (γ : ℂ) * (((β * ν : ℝ) : ℂ)⁻¹ * ψF) := by
    rw [mul_div_assoc', hid, div_eq_mul_inv]; ring
  -- the core arithmetic
  have hcore := amp_ratio_core (ν := ν) hμ hI₀pos hid' hd₁ hd₁' hψU h1φ hovb hε₁I hJφ' hJU'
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
  have hfinal : |lamA / μ - ν⁻¹| ≤ ε' / 2 + 6 * (2 * K₁ * z₀ + C₂ * z₀) := by
    refine hcore.trans ?_
    have hin : 0 ≤ 2 * K₁ * z₀ + (2 * (1 + |Kd| * KN * z₀) *
        (M * (K₃ * (a + 1) ^ 23 * (μ * sP) + K₄ * (a + 1) ^ 12 / √sP)) / I₀ +
        |Kd| * M * z₀ + |Kd| * KN * z₀) := by positivity
    have h1 : 2 * |γ / μ| * (2 * K₁ * z₀ + (2 * (1 + |Kd| * KN * z₀) *
        (M * (K₃ * (a + 1) ^ 23 * (μ * sP) + K₄ * (a + 1) ^ 12 / √sP)) / I₀ +
        |Kd| * M * z₀ + |Kd| * KN * z₀)) ≤ 2 * 3 * (2 * K₁ * z₀ + C₂ * z₀) :=
      mul_le_mul (by linarith) (by linarith) hin (by norm_num)
    linarith
  have hsmall : 6 * (2 * K₁ * z₀ + C₂ * z₀) ≤ ε' / 2 := by
    have h5 : (2 * K₁ + C₂) * z₀ ≤ Ct * z₀ := mul_le_mul_of_nonneg_right hCtC₂ hz₀0.le
    rw [hz₀C] at h5
    have e : 2 * K₁ * z₀ + C₂ * z₀ = (2 * K₁ + C₂) * z₀ := by ring
    linarith
  have hres : |lamA / μ - ν⁻¹| ≤ ε' := by linarith
  refine ⟨by linarith, ?_⟩
  have hν1' : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ (by norm_num) hν0, inv_one]; linarith
  have h1 := (abs_le.mp hres).1
  have h2 : 0 < lamA / μ := by linarith
  have h3 := mul_pos h2 hμ
  rwa [div_mul_cancel₀ _ hμ.ne'] at h3

set_option maxHeartbeats 4000000 in
/-- **Corollary `ampoverlapv4:positive` for the constructed family, from Theorem
`ampadjv4:theorem`** (the hypothesis `AmpAdjDecomp`): for every `ε > 0` and all large `β`, the
amplitude eigenvalue — the only eigenvalue of `𝓛` in `|z| < 2aN₀/ℰ_a` — satisfies
`|λ_amp/μ - ν⁻¹| ≤ ε` and `λ_amp > 0`. -/
theorem amp_positive_of_decomp (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) (hdec : AmpAdjDecomp K K' ν N₀ hν1 hν2) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖μ‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          μ = lamA) ∧
        |lamA / famMu K K' ν β - ν⁻¹| ≤ ε ∧ 0 < lamA := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KA, KN, K₁, K₃, K₄, -, hKN, hK₁, hK₃, hK₄, β₁, hov⟩ := amp_overlap_family hF hν1 hν2 hN₀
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
  refine ⟨ha, P, lamA, φ, ψ, wu, wv, hD, honly, ?_⟩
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
  exact amp_positive_final hν1 hν2 h1b ha400 hμ0 hPl' hK₁ hK₃ hK₄ hKN hM0 hε hε' hC₂ hCt hz₀
    hZ' hγμ hid hnb hIb hovb hψU h1φ hJ (norm_nonneg _) (J.le_opNorm _) hφu (norm_nonneg _)
    (J.le_opNorm _) hUn (norm_nonneg _)

end ThermoBlowup
