/-
Copyright (c) 2026. All rights reserved.

# Lemmas `uc8:fastcol` (pointwise bounds) and `rc9:fastloc` for the constructed family

`fastcol_bounds_family`: the crude structure and the localization of the eigenvectors of the
realized `𝓛_β` with eigenvalue `λ`, `c_LP² ≤ λ ≤ C_ΛP²` (paper lines 28293–28360 and 29402–29437),
at the scale `P = P_b` and the cuts `x(±K) = 1 + (±K log P − c₀)/P`, `K ≥ K₀(H)`. The factor `N(a)` of
the paper is a constant here, and the qualitative hypothesis (Q) is not needed.
-/
import ThermoBlowup.FastColFamily
import ThermoBlowup.FimiReduced

open MeasureTheory Set Filter Topology
open scoped Real

namespace ThermoBlowup.FastCol

open ThermoBlowup.Dyn

/-- The arithmetic of the final bounds. `S = q²C_Λ²`, `C = 10⁵S`. -/
lemma fast_arith {cL CΛ P H ε B G q C : ℝ} (hcL0 : 0 < cL) (hcL1 : cL ≤ 1) (hCΛ : 100 ≤ CΛ)
    (hq : q = CΛ / cL) (hB : B = 8 * CΛ * P) (hG : G = 33 * q * B)
    (hC : C = 10 ^ 5 * (q ^ 2 * CΛ ^ 2)) (hCP : C ≤ P) (hε : ε = P ^ (-(H + 4))) :
    1 ≤ q ∧ 1 ≤ P ∧ 0 < ε ∧ C * P ^ 3 * ε ≤ P ^ (-H) ∧ 4 * G ≤ C * P ∧
      4 * (64 * CΛ * P * G) ≤ C * P ^ 2 ∧ 4 * (CΛ * P ^ 2 * G) ≤ C * P ^ 3 ∧
      84 * CΛ * (4 * B) ≤ C * P ∧ 84 * CΛ * B ≤ C * P ∧
      404 * q ^ 2 * B ≤ C * P ∧ 68 * CΛ * q * P * G ≤ C * P ^ 2 ∧
      34 * q * P * B ≤ C / 2 * P ^ 2 ∧ 8 * CΛ * P ^ 2 * G ≤ C / 2 * P ^ 3 := by
  have hCΛ1 : 1 ≤ CΛ := by linarith
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hcL0]; linarith
  have hq0 : 0 < q := by linarith
  have hC0 : 0 < CΛ := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = q ^ 2 * CΛ ^ 2 := ⟨_, rfl⟩
  rw [← hS] at hC
  have s1 : q * CΛ ≤ S := by
    have := mul_le_mul (le_self_pow₀ hq1 (n := 2) (by norm_num))
      (le_self_pow₀ hCΛ1 (n := 2) (by norm_num)) hC0.le (by positivity)
    rw [hS]; exact this
  have s2 : q * CΛ ^ 2 ≤ S := by
    rw [hS]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hq1 (by norm_num)) (by positivity)
  have s3 : CΛ ^ 2 ≤ S := by
    rw [hS]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq1)
  have s4 : q ^ 2 * CΛ ≤ S := by
    rw [hS]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hCΛ1 (by norm_num)) (by positivity)
  have hS1 : 1 ≤ S := (one_le_pow₀ (n := 2) hCΛ1).trans s3
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hε0 : 0 < ε := by rw [hε]; exact Real.rpow_pos_of_pos hP0 _
  have hGe : G = 264 * (q * CΛ) * P := by rw [hG, hB]; ring
  refine ⟨hq1, hP1, hε0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : P ^ 4 * ε = P ^ (-H) := by
      rw [hε, ← Real.rpow_natCast P 4, ← Real.rpow_add hP0]
      congr 1; push_cast; ring
    have h2 : C * P ^ 3 ≤ P ^ 4 := by
      have := mul_le_mul_of_nonneg_right hCP (by positivity : 0 ≤ P ^ 3)
      calc C * P ^ 3 ≤ P * P ^ 3 := this
        _ = P ^ 4 := by ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_right h2 hε0.le
  · have h := mul_le_mul_of_nonneg_right s1 hP0.le
    have h2 : 0 ≤ S * P := by positivity
    rw [hGe, hC]; linarith
  · have h := mul_le_mul_of_nonneg_right s2 (sq_nonneg P)
    have h2 : 0 ≤ S * P ^ 2 := by positivity
    have e : 4 * (64 * CΛ * P * G) = 67584 * (q * CΛ ^ 2 * P ^ 2) := by rw [hGe]; ring
    rw [e, hC]; linarith
  · have h := mul_le_mul_of_nonneg_right s2 (by positivity : 0 ≤ P ^ 3)
    have h2 : 0 ≤ S * P ^ 3 := by positivity
    have e : 4 * (CΛ * P ^ 2 * G) = 1056 * (q * CΛ ^ 2 * P ^ 3) := by rw [hGe]; ring
    rw [e, hC]; linarith
  · have h := mul_le_mul_of_nonneg_right s3 hP0.le
    have h2 : 0 ≤ S * P := by positivity
    have e : 84 * CΛ * (4 * B) = 2688 * (CΛ ^ 2 * P) := by rw [hB]; ring
    rw [e, hC]; linarith
  · have h := mul_le_mul_of_nonneg_right s3 hP0.le
    have h2 : 0 ≤ S * P := by positivity
    have e : 84 * CΛ * B = 672 * (CΛ ^ 2 * P) := by rw [hB]; ring
    rw [e, hC]; linarith
  · have h := mul_le_mul_of_nonneg_right s4 hP0.le
    have h2 : 0 ≤ S * P := by positivity
    have e : 404 * q ^ 2 * B = 3232 * (q ^ 2 * CΛ * P) := by rw [hB]; ring
    rw [e, hC]; linarith
  · have h2 : 0 ≤ S * P ^ 2 := by positivity
    have e : 68 * CΛ * q * P * G = 17952 * (S * P ^ 2) := by rw [hGe, hS]; ring
    rw [e, hC]; linarith
  · have h := mul_le_mul_of_nonneg_right s1 (sq_nonneg P)
    have h2 : 0 ≤ S * P ^ 2 := by positivity
    have e : 34 * q * P * B = 272 * (q * CΛ * P ^ 2) := by rw [hB]; ring
    rw [e, hC]; linarith
  · have h := mul_le_mul_of_nonneg_right s2 (by positivity : 0 ≤ P ^ 3)
    have h2 : 0 ≤ S * P ^ 3 := by positivity
    have e : 8 * CΛ * P ^ 2 * G = 2112 * (q * CΛ ^ 2 * P ^ 3) := by rw [hGe]; ring
    rw [e, hC]; linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `uc8:fastcol` (pointwise bounds) and Lemma `rc9:fastloc` for the constructed family.**
For `c_LP² ≤ λ ≤ C_ΛP²` and every eigenvector `φ = (u, v)` of the realized `𝓛_β` with
eigenvalue `λ` and `‖u‖, ‖v‖ ≤ 1`, with a constant `C` that depends on `c_L, C_Λ` only and
`x(K) = 1 + (K log P − c₀)/P`:

* `|φ(x)| ≤ CP(1 + x)`, `sup_{[0,3]}|φ'| ≤ CP²`, `|φ'(x)| ≤ CP³(1 + x)`;
* `|u(x)| + |u'(x)| ≤ P^{−H}(1 + x)` for `x ≥ x(K)`;
* `|φ| + P⁻¹|φ'| ≤ CPe^{−c₂P(x(−K) − x)} + P^{−H}` on `[0, x(−K)]`, `c₂ = c_L/8`;
* `|φ| + P⁻¹|φ'| ≤ CPe^{−c₂P(x − x(K))} + P^{−H}(1 + x)` for `x ≥ x(K)`,

for every `H ≥ 0` and every cut `K ≥ K₀(H)`, for all large `β`, uniformly in `ν ∈ [1/2, 1)`. -/
theorem fastcol_bounds_family {cL CΛ : ℝ} (hcL0 : 0 < cL) (hcL1 : cL ≤ 1) (hCΛ : 100 ≤ CΛ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H : ℝ, 0 ≤ H → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ ν, 1 / 2 ≤ ν → ν < 1 → ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ (φ : (ouDomain D.ha).prod (ouDomain D.ha)) (lam : ℝ),
        D.linOp φ = (lam : ℂ) • (φ : H2Space (refA ν β)) →
        cL * Dyn.refP ν β ^ 2 ≤ lam → lam ≤ CΛ * Dyn.refP ν β ^ 2 →
        ‖(φ : H2Space (refA ν β)).1‖ ≤ 1 → ‖(φ : H2Space (refA ν β)).2‖ ≤ 1 →
        ∀ (P : ℝ) (u u' v v' : ℝ → ℂ), P = Dyn.refP ν β →
          u = ouRep D.ha (φ : H2Space (refA ν β)).1 → u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 →
          v = ouRep D.ha (φ : H2Space (refA ν β)).2 → v' = ouRepD D.ha (φ : H2Space (refA ν β)).2 →
          (∀ x, 0 ≤ x → ‖u x‖ + ‖v x‖ ≤ C * P * (1 + x)) ∧
          (∀ x ∈ Icc (0 : ℝ) 3, ‖u' x‖ + ‖v' x‖ ≤ C * P ^ 2) ∧
          (∀ x, 0 ≤ x → ‖u' x‖ + ‖v' x‖ ≤ C * P ^ 3 * (1 + x)) ∧
          (∀ x, cutPoint K P ≤ x → ‖u x‖ + ‖u' x‖ ≤ P ^ (-H) * (1 + x)) ∧
          (∀ x ∈ Icc 0 (cutPoint (-K) P), ‖u x‖ + ‖v x‖ + P⁻¹ * (‖u' x‖ + ‖v' x‖) ≤
            C * P * Real.exp (-(cL / 8 * P * (cutPoint (-K) P - x))) + P ^ (-H)) ∧
          (∀ x, cutPoint K P ≤ x → ‖u x‖ + ‖v x‖ + P⁻¹ * (‖u' x‖ + ‖v' x‖) ≤
            C * P * Real.exp (-(cL / 8 * P * (x - cutPoint K P))) + P ^ (-H) * (1 + x)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = CΛ / cL := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 10 ^ 5 * (q ^ 2 * CΛ ^ 2) := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hcL0]; linarith
  have hC1 : 1 ≤ C := by
    have h1 : 1 ≤ q ^ 2 * CΛ ^ 2 := by
      have := mul_le_mul (one_le_pow₀ (n := 2) hq1) (one_le_pow₀ (n := 2) (by linarith : 1 ≤ CΛ))
        zero_le_one (by positivity)
      linarith
    rw [hC]; linarith
  refine ⟨C, hC1, fun H hH => ?_⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 100 * (H + 4) + 300 := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by linarith
  refine ⟨K₁ + 4 * (H + 3) / cL, by positivity, fun K hK => ?_⟩
  have hKK₁ : K₁ ≤ K := by
    have : 0 ≤ 4 * (H + 3) / cL := by positivity
    linarith
  obtain ⟨β₁, h₁⟩ := fastcol_core (H₁ := H + 4) (Kc := K₁) hcL0 hcL1 hCΛ (by linarith)
    (by linarith)
  obtain ⟨β₂, h₂⟩ := fastcol_core (H₁ := H + 4) (Kc := K) hcL0 hcL1 hCΛ (by linarith)
    (by linarith)
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max (max β₁ β₂) (max βC C), fun β hβ ν hν1 hν2 D φ lam hφ hl1 hl2 hn1 hn2
    P u u' v v' hP hu hu' hv hv' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ1, hβ2⟩, hβC, hβCC⟩ := hβ
  have F0 := hCF β hβC ν ⟨hν1, hν2.le⟩
  have hPβ : β ≤ P := by rw [hP]; exact F0.hPβ
  have hCP : C ≤ P := hβCC.trans hPβ
  obtain ⟨B, hB⟩ : ∃ B, B = 8 * CΛ * P := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 33 * q * B := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = P ^ (-(H + 4)) := ⟨_, rfl⟩
  obtain ⟨-, hP1, hε0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ :=
    fast_arith hcL0 hcL1 hCΛ hq hB hG hC hCP hε
  have hP0 : 0 < P := by linarith
  have hB0 : 0 < B := by rw [hB]; positivity
  have hG0 : 0 < G := by rw [hG]; positivity
  have hCΛ1 : 1 ≤ CΛ := by linarith
  have hC0 : 0 < C := by linarith
  obtain ⟨a1, a2, a3, -, a5, a6⟩ := h₁ β hβ1 ν hν1 hν2 D φ lam hφ hl1 hl2 hn1 hn2 P B G ε _ _
    u u' v v' hP hB (by rw [hG, hq]) hε rfl rfl hu hu' hv hv'
  obtain ⟨-, -, -, b4, b5, b6⟩ := h₂ β hβ2 ν hν1 hν2 D φ lam hφ hl1 hl2 hn1 hn2 P B G ε _ _
    u u' v v' hP hB (by rw [hG, hq]) hε rfl rfl hu hu' hv hv'
  rw [← hq] at a5 a6 b5 b6
  have hcm : cutPoint (-K) P = 1 + (-(K * Real.log P) - innerC0) / P := by
    unfold cutPoint; rw [neg_mul]
  have hlog0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hPP : P ^ 1 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have hPP2 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  rw [pow_one] at hPP
  -- the cut lies in `(0, 2]`
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := a1 x hx
    have := mul_le_mul_of_nonneg_right e2 (by linarith : 0 ≤ 1 + x)
    linarith
  · obtain ⟨h1, h2⟩ := a2 x hx
    linarith
  · obtain ⟨h1, h2⟩ := a3 x hx
    have := mul_le_mul_of_nonneg_right e4 (by linarith : 0 ≤ 1 + x)
    linarith
  · -- the fuel tail
    have hgap : cutPoint K P - (1 + (K₁ * Real.log P - innerC0) / P) =
        (K - K₁) * Real.log P / P := by unfold cutPoint; field_simp; ring
    have hgap0 : 0 ≤ (K - K₁) * Real.log P / P := by
      have : 0 ≤ K - K₁ := by linarith
      positivity
    have hxZ1 : 1 + (K₁ * Real.log P - innerC0) / P ≤ x := by linarith
    obtain ⟨h1, -⟩ := a5 x hxZ1
    obtain ⟨h2, -⟩ := a6 x hxZ1
    obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = Real.exp (-(cL / 4 * P) *
      (x - (1 + (K₁ * Real.log P - innerC0) / P))) := ⟨_, rfl⟩
    rw [← hE₁] at h1 h2
    have hx0 : 0 ≤ x := by
      have h3 : 0 ≤ (K₁ * Real.log P - innerC0) / P + 1 := by
        have h4 : -(1 : ℝ) ≤ (K₁ * Real.log P - innerC0) / P := by
          rw [le_div_iff₀ hP0]
          have := mul_nonneg hK₁0.le hlog0
          linarith [innerC0_bounds.2]
        linarith
      linarith
    have hE₁0 : 0 < E₁ := by rw [hE₁]; exact Real.exp_pos _
    have hE₁le : P ^ 2 * E₁ ≤ P ^ 3 * ε := by
      have h3 : E₁ ≤ P ^ (-(H + 3)) := by
        rw [hE₁, rpow_neg_eq_exp hP0]
        refine Real.exp_le_exp.mpr ?_
        have h4 : (H + 3) * Real.log P ≤ cL / 4 * P *
            (x - (1 + (K₁ * Real.log P - innerC0) / P)) := by
          have h5 : cL / 4 * P * ((K - K₁) * Real.log P / P) ≤ cL / 4 * P *
              (x - (1 + (K₁ * Real.log P - innerC0) / P)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h6 : cL / 4 * P * ((K - K₁) * Real.log P / P) = cL / 4 * (K - K₁) * Real.log P := by
            field_simp
          have h7 : H + 3 ≤ cL / 4 * (K - K₁) := by
            have h8 : 4 * (H + 3) / cL ≤ K - K₁ := by linarith
            rw [div_le_iff₀ hcL0] at h8
            linarith
          have h8 := mul_le_mul_of_nonneg_right h7 hlog0
          linarith
        linarith
      have h4 : P ^ 2 * P ^ (-(H + 3)) = P ^ 3 * ε := by
        rw [hε, ← Real.rpow_natCast P 2, ← Real.rpow_natCast P 3, ← Real.rpow_add hP0,
          ← Real.rpow_add hP0]
        congr 1; push_cast; ring
      rw [← h4]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hxp : 1 ≤ 1 + x := by linarith
    -- collect
    have k1 : 2 * (B * E₁) + 2 * (16 * q * P * B * E₁) ≤ 34 * q * P * B * E₁ := by
      have h3 : 1 ≤ q * P := by
        have := mul_le_mul hq1 hP1 zero_le_one (by linarith)
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_pos hB0 hE₁0).le
      linarith
    have k2 : 34 * q * P * B * E₁ ≤ C / 2 * (P ^ 3 * ε) := by
      have h3 := mul_le_mul_of_nonneg_right e9 hE₁0.le
      have h4 := mul_le_mul_of_nonneg_left hE₁le (by positivity : 0 ≤ C / 2)
      linarith
    have k3 : 2 * (3 * (ε * G)) + 2 * (CΛ * P ^ 2 * (ε * G)) ≤ C / 2 * (P ^ 3 * ε) := by
      have h3 : 1 ≤ CΛ * P ^ 2 := by
        have := mul_le_mul hCΛ1 (one_le_pow₀ (n := 2) hP1) zero_le_one (by linarith)
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_pos hε0 hG0).le
      have h5 := mul_le_mul_of_nonneg_right e10 hε0.le
      linarith
    have k4 := mul_le_mul_of_nonneg_right k3 (by linarith : 0 ≤ 1 + x)
    have k5 : C / 2 * (P ^ 3 * ε) ≤ C / 2 * (P ^ 3 * ε) * (1 + x) :=
      le_mul_of_one_le_right (by positivity) hxp
    have k6 := mul_le_mul_of_nonneg_right e1 (by linarith : 0 ≤ 1 + x)
    linarith
  · -- the cold side
    rw [hcm] at hx ⊢
    obtain ⟨h1, h2, h3, h4⟩ := b4 x hx
    obtain ⟨W, hW⟩ : ∃ W, W = 4 * B * Real.exp (-(cL / 4 * P *
      (1 + (-(K * Real.log P) - innerC0) / P - x))) + ε * B := ⟨_, rfl⟩
    rw [← hW] at h1 h2 h3 h4
    have hW0 : 0 ≤ W := by rw [hW]; positivity
    have h5 : P⁻¹ * (‖u' x‖ + ‖v' x‖) ≤ 80 * CΛ * W := by
      rw [inv_mul_le_iff₀ hP0]
      linarith
    have h6 : ‖u x‖ + ‖v x‖ + P⁻¹ * (‖u' x‖ + ‖v' x‖) ≤ 84 * CΛ * W := by
      have := mul_le_mul_of_nonneg_right hCΛ1 hW0
      linarith
    refine h6.trans ?_
    have h7 : Real.exp (-(cL / 4 * P * (1 + (-(K * Real.log P) - innerC0) / P - x))) ≤
        Real.exp (-(cL / 8 * P * (1 + (-(K * Real.log P) - innerC0) / P - x))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have h8 : 0 ≤ 1 + (-(K * Real.log P) - innerC0) / P - x := by linarith [hx.2]
      have h9 := mul_nonneg (mul_nonneg hcL0.le hP0.le) h8
      linarith
    have h8 : 84 * CΛ * (4 * B) * Real.exp (-(cL / 4 * P *
        (1 + (-(K * Real.log P) - innerC0) / P - x))) ≤ C * P *
        Real.exp (-(cL / 8 * P * (1 + (-(K * Real.log P) - innerC0) / P - x))) :=
      mul_le_mul e5 h7 (Real.exp_pos _).le (by positivity)
    have h9 : 84 * CΛ * B * ε ≤ P ^ (-H) := by
      have h10 := mul_le_mul_of_nonneg_right e6 hε0.le
      have h11 : C * P * ε ≤ C * P ^ 3 * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPP hC0.le) hε0.le
      linarith
    have h10 : 84 * CΛ * W = 84 * CΛ * (4 * B) * Real.exp (-(cL / 4 * P *
        (1 + (-(K * Real.log P) - innerC0) / P - x))) + 84 * CΛ * B * ε := by rw [hW]; ring
    rw [h10]
    exact add_le_add h8 h9
  · -- the hot side
    unfold cutPoint at hx ⊢
    obtain ⟨h1, h2⟩ := b5 x hx
    obtain ⟨h3, h4⟩ := b6 x hx
    have hd0 : 0 ≤ x - (1 + (K * Real.log P - innerC0) / P) := by linarith
    obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = Real.exp (-(cL / 4 * P) *
      (x - (1 + (K * Real.log P - innerC0) / P))) := ⟨_, rfl⟩
    obtain ⟨E₂, hE₂⟩ : ∃ E₂, E₂ = Real.exp (-(cL / 4 * P / 2) *
      (x - (1 + (K * Real.log P - innerC0) / P))) := ⟨_, rfl⟩
    rw [← hE₁] at h1 h3
    rw [← hE₂] at h2 h4
    have hE₂' : Real.exp (-(cL / 8 * P * (x - (1 + (K * Real.log P - innerC0) / P)))) = E₂ := by
      rw [hE₂]; congr 1; ring
    have hE12 : E₁ ≤ E₂ := by
      rw [hE₁, hE₂]
      refine Real.exp_le_exp.mpr ?_
      have := mul_nonneg (mul_nonneg hcL0.le hP0.le) hd0
      linarith
    have hE₂0 : 0 < E₂ := by rw [hE₂]; exact Real.exp_pos _
    rw [hE₂']
    have hx0 : 0 ≤ x := by
      have h5 : -(1 : ℝ) ≤ (K * Real.log P - innerC0) / P := by
        rw [le_div_iff₀ hP0]
        have := mul_nonneg (by linarith : 0 ≤ K) hlog0
        linarith [innerC0_bounds.2]
      linarith
    have hxp : 0 ≤ 1 + x := by linarith
    have hinv : P⁻¹ * P = 1 := inv_mul_cancel₀ hP0.ne'
    have h5 : P⁻¹ * ‖u' x‖ ≤ 2 * (16 * q * B * E₂ + CΛ * P * (ε * G) * (1 + x)) := by
      rw [inv_mul_le_iff₀ hP0]
      have h6 := mul_le_mul_of_nonneg_left hE12 (by positivity : 0 ≤ 16 * q * P * B)
      linarith
    have h6 : P⁻¹ * ‖v' x‖ ≤ 2 * (176 * q ^ 2 * B * E₂ + 6 * CΛ * q * P * (ε * G) * (1 + x)) := by
      rw [inv_mul_le_iff₀ hP0]
      linarith
    have hqq : q ≤ q ^ 2 := le_self_pow₀ hq1 (by norm_num)
    have hBE : 0 < B * E₂ := mul_pos hB0 hE₂0
    have hεG : 0 ≤ ε * G * (1 + x) := by positivity
    -- the exponential part
    have k1 : 2 * (B * E₂) + 2 * (9 * q * B * E₂) + 2 * (16 * q * B * E₂) +
        2 * (176 * q ^ 2 * B * E₂) ≤ 404 * q ^ 2 * B * E₂ := by
      have h7 := mul_le_mul_of_nonneg_right hqq hBE.le
      have h8 := mul_le_mul_of_nonneg_right (hq1.trans hqq) hBE.le
      linarith
    have k2 : 404 * q ^ 2 * B * E₂ ≤ C * P * E₂ := mul_le_mul_of_nonneg_right e7 hE₂0.le
    -- the small part
    have k3 : 2 * (3 * (ε * G) * (1 + x)) + 2 * (24 * q * (ε * G) * (1 + x)) +
        2 * (CΛ * P * (ε * G) * (1 + x)) + 2 * (6 * CΛ * q * P * (ε * G) * (1 + x)) ≤
        68 * CΛ * q * P * (ε * G * (1 + x)) := by
      have hcp : 1 ≤ CΛ * P := by
        have := mul_le_mul hCΛ1 hP1 zero_le_one (by linarith); linarith
      have h7 : 1 ≤ CΛ * q * P := by
        have := mul_le_mul hcp hq1 zero_le_one (by linarith); linarith
      have h8 : q ≤ CΛ * q * P := by
        have := mul_le_mul_of_nonneg_right hcp (by linarith : 0 ≤ q); linarith
      have h9 : CΛ * P ≤ CΛ * q * P := by
        have := mul_le_mul_of_nonneg_left hq1 (by linarith : 0 ≤ CΛ * P); linarith
      have m1 := mul_le_mul_of_nonneg_right h7 hεG
      have m2 := mul_le_mul_of_nonneg_right h8 hεG
      have m3 := mul_le_mul_of_nonneg_right h9 hεG
      linarith
    have k4 : 68 * CΛ * q * P * (ε * G * (1 + x)) ≤ P ^ (-H) * (1 + x) := by
      have h7 := mul_le_mul_of_nonneg_right e8 hε0.le
      have h8 : C * P ^ 2 * ε ≤ C * P ^ 3 * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPP2 hC0.le) hε0.le
      have h9 := mul_le_mul_of_nonneg_right ((h7.trans h8).trans e1) hxp
      linarith
    have h1' : ‖u x‖ ≤ 2 * (B * E₂ + 3 * (ε * G) * (1 + x)) := by
      have := mul_le_mul_of_nonneg_left hE12 hB0.le
      linarith
    rw [mul_add]
    linarith

end ThermoBlowup.FastCol
