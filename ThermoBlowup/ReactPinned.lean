/-
Copyright (c) 2026. All rights reserved.

# Lemma `uc8:hY` with the maximum scale made explicit

* `hY_regions_pinned`, **`hY_pinned`**: the statements `hY_regions_family`, `hY_family` of `ProfileMult.lean` with
  `P = √(2e^{max w}/ν)`; the proofs are the same.
-/
import ThermoBlowup.ProfileMult

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **The regional bounds behind Lemma `uc8:hY` for the constructed family** (`hY_regions_family`) with the scale
`P = √(2e^{max w}/ν)` made explicit: with `x_c = x(-400 log P)`, `x_h = x(400 log P)`, the density `h[Y]` obeys the cold,
strip and hot bounds, the strip mass is polynomial, and `|Ė| + |(Ef)˙| ≤ 3·10¹²(a + 1)³P²`. -/
theorem hY_regions_pinned (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ ξm : ℝ, 0 ≤ ξm ∧
      (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤ asmW K K' β ν (mZero K K' β ν) ξm) ∧
      ∃ P : ℝ, P = asmP K K' β ν (mZero K K' β ν) ξm ∧
      400 ≤ famA K K' ν β ∧ exp (famA K K' ν β / 3) ≤ P ∧ P ≤ exp (famA K K' ν β) ∧
      0 < stripX P (-(400 * log P)) ∧ stripX P (-(400 * log P)) ≤ stripX P (400 * log P) ∧
      stripX P (400 * log P) - stripX P (-(400 * log P)) ≤ 800 * famA K K' ν β / P ∧
      (∀ x, 0 ≤ x → 0 < famEw K K' ν β x ∧ famEw K K' ν β x ≤ P ^ 2) ∧
      (∀ x, 0 ≤ x → x ≤ stripX P (-(400 * log P)) → ∀ yu yv : ℝ,
        |hDens K K' ν β yu yv x| ≤ 1 / (3 * P ^ 3) * (|yu| + |yv|)) ∧
      (∀ x, stripX P (-(400 * log P)) ≤ x → x ≤ stripX P (400 * log P) → ∀ yu yv : ℝ,
        |hDens K K' ν β yu yv x| ≤
          3 * 10 ^ 9 * (famA K K' ν β + 1) ^ 2 * √(famEw K K' ν β x) * |yu| +
          3 * 10 ^ 12 * (famA K K' ν β + 1) ^ 3 * √(famEw K K' ν β x) * |yv|) ∧
      (∀ x, stripX P (400 * log P) ≤ x → ∀ yu yv : ℝ,
        |hDens K K' ν β yu yv x| ≤
          3 * 10 ^ 9 * (famA K K' ν β + 1) ^ 2 * √(famEw K K' ν β x) * |yu| +
          1 / (3 * P ^ 3) * (1 + x) * |yv|) ∧
      (∀ x ∈ Icc (stripX P (-(400 * log P))) (stripX P (400 * log P)),
        gw (famA K K' ν β) x * famEw K K' ν β x ≤ 200 * famA K K' ν β ^ 2 * P) ∧
      (∀ x, 0 ≤ x → |famEw K K' ν β x * wDot K K' ν β x| + |ν * rDot K K' ν β x| ≤
        3 * 10 ^ 12 * (famA K K' ν β + 1) ^ 3 * P ^ 2) := by
  obtain ⟨C, hC, β₂, hH⟩ := profile_hyp_H hF (M := 400) (by norm_num)
  obtain ⟨β₃, h6⟩ := profile_H6_dot hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨β₄, hsharp⟩ := fixedCut_sharp hF
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (10 ^ 9) (1 / 50) 4 (by norm_num))
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1 (hY_large C (max P₀ 1))
  refine ⟨max (max (max β₂ β₃) (max βZ βA)) (max β₄ (exp a₀)), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ2, hβ3⟩, hβZ, hβA⟩, hβ4, hβe⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have F := hA β hβA ν hν _ hy hy0
  obtain ⟨ξm, hξm, hmax, ⟨hP1, hP2, -, -, hm1, hm2, -⟩, hH2, ⟨-, hH3ii, hH3iii, hH3iv⟩, hH4⟩ :=
    hH β hβ2 ν hν _ hy hy0
  obtain ⟨-, -, -, -, -, -, -, hlog, -⟩ := hsharp β hβ4 ν hν
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν1 : ν ≤ 1 := hν.2
  -- the scale `a`
  have hfamA : famA K K' ν β = (mZero K K' β ν).2.2.2.1 := rfl
  rw [hfamA]
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  have ha₀a : a₀ ≤ a := by
    have : a₀ ≤ log β := by rw [Real.le_log_iff_exp_le hβ0]; exact hβe
    linarith
  obtain ⟨ha400, hL1, hL2, hL3, hL4, hL5⟩ := ha₀ a ha₀a
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  -- the scale `P` and its facts
  have hE_max : ∀ x, 0 ≤ x → exp (asmW K K' β ν (mZero K K' β ν) x) ≤
      ν * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 / 2 := by
    intro x hx
    have hsq : asmP K K' β ν (mZero K K' β ν) ξm ^ 2 =
        2 * exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := by
      unfold asmP; rw [Real.sq_sqrt (by positivity)]
    rw [hsq]
    have e : ν * (2 * exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) / 2 =
        exp (asmW K K' β ν (mZero K K' β ν) ξm) := by field_simp
    rw [e]
    exact exp_le_exp.mpr (hmax x hx)
  set P := asmP K K' β ν (mZero K K' β ν) ξm with hPdef
  have hP3 : exp (a / 3) ≤ P := hP1
  have hPea : P ≤ exp a := hP2
  have hexp13 : exp (1 / 3 * a) = exp (a / 3) := by ring_nf
  rw [hexp13] at hL1 hL2 hL3 hL4 hL5
  have hP1' : 1 ≤ P := le_trans (one_le_exp (by positivity)) hP3
  have hP0 : 0 < P := by linarith
  have hlogP : log P ≤ a := by
    calc log P ≤ log (exp a) := Real.log_le_log hP0 hPea
      _ = a := Real.log_exp a
  have hlogP0 : a / 3 ≤ log P := by rw [Real.le_log_iff_exp_le hP0]; exact hP3
  have hPs := Pstar_le_mul ha1 hm1
  have hPs0 : 0 ≤ Pstar a := (Pstar_pos (by linarith)).le
  have hc0 := innerC0_bounds
  -- the largeness conditions in the form used below
  have hA1 : 3 * 10 ^ 10 * a ^ 2 * (√C + 1) ≤ P ^ 194 := by
    have h1 : a ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
    have h2 : P ≤ P ^ 194 := le_self_pow₀ hP1' (by norm_num)
    have h3 : 3 * 10 ^ 10 * a ^ 2 * (√C + 1) ≤ 3 * 10 ^ 10 * (√C + 1) * (a + 1) ^ 2 := by
      have := Real.sqrt_nonneg C
      nlinarith
    linarith
  have hA2 : 4 * 10 ^ 9 * a ≤ P ^ 3 := by
    have h2 : P ≤ P ^ 3 := le_self_pow₀ hP1' (by norm_num)
    linarith
  have hA3 : C * a ^ 6 ≤ P := by
    have h1 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0 (by linarith) 6
    have := mul_le_mul_of_nonneg_left h1 hC.le
    linarith
  have hA4 : 1000 * (a + 1) ^ 2 ≤ P := le_trans hL4 hP3
  have hA5 : 10 ^ 9 * a * P ^ 3 ≤ exp (P / 50) := by
    have hPP0 : P₀ ≤ P := le_trans (le_max_left _ _) (le_trans hL5 hP3)
    have h1 := hP₀ P hPP0
    have h2 : a ≤ P := by nlinarith
    have h3 : 10 ^ 9 * a * P ^ 3 ≤ 10 ^ 9 * (P + 1) ^ 4 := by
      have : a * P ^ 3 ≤ (P + 1) ^ 4 := by
        have h4 : a * P ^ 3 ≤ P * P ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
        have h5 : P * P ^ 3 ≤ (P + 1) ^ 4 := by
          have : P ^ 4 ≤ (P + 1) ^ 4 := pow_le_pow_left₀ hP0.le (by linarith) 4
          nlinarith
        linarith
      linarith
    have e : exp (1 / 50 * P) = exp (P / 50) := by ring_nf
    linarith
  -- the cuts
  have hlogP1 : 1 ≤ log P := by linarith
  have hcut : 400 * log P + 2 ≤ P / 2 := by nlinarith
  have hxc0 : 0 < stripX P (-(400 * log P)) := by
    unfold stripX
    rw [show (-(400 * log P) - innerC0) / P = -((400 * log P + innerC0) / P) by ring]
    have : (400 * log P + innerC0) / P < 1 := by
      rw [div_lt_one hP0]; linarith [hc0.2]
    linarith
  have hxch : stripX P (-(400 * log P)) ≤ stripX P (400 * log P) := by
    unfold stripX
    have : (-(400 * log P) - innerC0) / P ≤ (400 * log P - innerC0) / P :=
      div_le_div_of_nonneg_right (by linarith) hP0.le
    linarith
  have hlen : stripX P (400 * log P) - stripX P (-(400 * log P)) ≤ 800 * a / P := by
    unfold stripX
    have e : 1 + (400 * log P - innerC0) / P - (1 + (-(400 * log P) - innerC0) / P) =
        800 * log P / P := by field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hP0.le
  have hxc1 : stripX P (-(400 * log P)) ≤ 1 := by
    unfold stripX
    have : (-(400 * log P) - innerC0) / P ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hc0.1]) hP0.le
    linarith
  have hxh1 : 1 ≤ stripX P (400 * log P) := by
    unfold stripX
    have : 0 ≤ (400 * log P - innerC0) / P := div_nonneg (by linarith [hc0.2]) hP0.le
    linarith
  -- `E` facts
  have hEfacts : ∀ x, 0 ≤ x → 0 < famEw K K' ν β x ∧ famEw K K' ν β x ≤ P ^ 2 / 2 := by
    intro x hx
    refine ⟨exp_pos _, ?_⟩
    have := hE_max x hx
    have hP2' : ν * P ^ 2 / 2 ≤ P ^ 2 / 2 := by
      have : 0 ≤ P ^ 2 := sq_nonneg P
      nlinarith
    exact le_trans this hP2'
  -- the strip coordinates
  have hstrip_eta : ∀ x, stripX P (-(400 * log P)) ≤ x → x ≤ stripX P (400 * log P) →
      |innerC0 + P * (x - 1)| ≤ 400 * log P ∧ 1 + (innerC0 + P * (x - 1) - innerC0) / P = x := by
    intro x hx1 hx2
    unfold stripX at hx1 hx2
    have h1 : -(400 * log P) - innerC0 ≤ P * (x - 1) := by
      have := (div_le_iff₀' hP0).mp (by linarith : (-(400 * log P) - innerC0) / P ≤ x - 1)
      linarith
    have h2 : P * (x - 1) ≤ 400 * log P - innerC0 := by
      have := (le_div_iff₀' hP0).mp (by linarith : x - 1 ≤ (400 * log P - innerC0) / P)
      linarith
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    field_simp
    ring
  have hEP : ∀ x, 0 ≤ x → famEw K K' ν β x ≤ P ^ 2 := fun x hx =>
    le_trans (hEfacts x hx).2 (by nlinarith [sq_nonneg P])
  have habsc0 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
  -- the cold region
  have hcoldR : ∀ x, 0 ≤ x → x ≤ stripX P (-(400 * log P)) →
      (∀ yu yv : ℝ, |hDens K K' ν β yu yv x| ≤ 1 / (3 * P ^ 3) * (|yu| + |yv|)) ∧
      |famEw K K' ν β x * wDot K K' ν β x| + |ν * rDot K K' ν β x| ≤ P ^ 2 := by
    intro x hx hxc
    have hx1 : x ≤ 1 := le_trans hxc hxc1
    obtain ⟨-, -, -, -, hcold⟩ := h6 β hβ3 ν hν x hx
    obtain ⟨c1, c2⟩ := hcold hx1
    have hE4 := hH4 x ⟨hx, hxc⟩
    have e400 : exp (-(400 * log P)) = 1 / P ^ 400 := by
      have h := exp_neg_nat_mul_log hP0 400
      simpa using h
    rw [e400] at hE4
    exact hY_cold_region ha1 hP1' hPs0 hPs hC.le hA1 (exp_pos _) hE4 c1 c2
  -- the strip
  have hstripR : ∀ x, stripX P (-(400 * log P)) ≤ x → x ≤ stripX P (400 * log P) →
      (∀ yu yv : ℝ, |hDens K K' ν β yu yv x| ≤
        3 * 10 ^ 9 * (a + 1) ^ 2 * √(famEw K K' ν β x) * |yu| +
        3 * 10 ^ 12 * (a + 1) ^ 3 * √(famEw K K' ν β x) * |yv|) ∧
      |famEw K K' ν β x * wDot K K' ν β x| + |ν * rDot K K' ν β x| ≤
        3 * 10 ^ 12 * (a + 1) ^ 3 * P ^ 2 := by
    intro x hx1 hx2
    have hx0 : 0 ≤ x := le_trans hxc0.le hx1
    obtain ⟨hη, hxη⟩ := hstrip_eta x hx1 hx2
    obtain ⟨-, -, hstripH6, -, -⟩ := h6 β hβ3 ν hν x hx0
    have hY := hstripH6 |innerC0 + Pstar a * (x - 1)| le_rfl
    have hYb : 1 + |innerC0 + Pstar a * (x - 1)| ≤ 192600 * (a + 1) ^ 2 := by
      have hxm1 : |x - 1| ≤ (400 * log P + 5 / 4) / P := by
        have e : x - 1 = (innerC0 + P * (x - 1) - innerC0) / P := by field_simp; ring
        rw [e, abs_div, abs_of_pos hP0]
        apply div_le_div_of_nonneg_right _ hP0.le
        calc |innerC0 + P * (x - 1) - innerC0| ≤ |innerC0 + P * (x - 1)| + |innerC0| :=
              abs_sub _ _
          _ ≤ 400 * log P + 5 / 4 := by linarith
      have h1 : Pstar a * |x - 1| ≤ 480 * a * (400 * log P + 5 / 4) := by
        calc Pstar a * |x - 1| ≤ (480 * a * P) * ((400 * log P + 5 / 4) / P) :=
              mul_le_mul hPs hxm1 (abs_nonneg _) (by positivity)
          _ = 480 * a * (400 * log P + 5 / 4) := by field_simp
      have h2 : |innerC0 + Pstar a * (x - 1)| ≤ 5 / 4 + Pstar a * |x - 1| := by
        calc |innerC0 + Pstar a * (x - 1)| ≤ |innerC0| + |Pstar a * (x - 1)| := abs_add_le _ _
          _ ≤ 5 / 4 + Pstar a * |x - 1| := by
              rw [abs_mul, abs_of_nonneg hPs0]; linarith
      have h3 : 480 * a * (400 * log P + 5 / 4) ≤ 480 * a * (400 * a + 5 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hfb : asmF K K' β ν (mZero K K' β ν) x ≤ 800 * (a + 1) := by
      have h2 := hH2 _ hη
      have hmomF : momF K K' β ν (mZero K K' β ν) P (innerC0 + P * (x - 1)) =
          asmF K K' β ν (mZero K K' β ν) x := by
        unfold momF; rw [hxη]
      rw [hmomF] at h2
      have h3 : |asmF K K' β ν (mZero K K' β ν) x - innerTheta (innerC0 + P * (x - 1))| ≤
          C * a ^ 6 / P * (1 + |innerC0 + P * (x - 1)|) :=
        le_trans (le_add_of_nonneg_left (abs_nonneg _)) h2
      have h4 := innerTheta_le_one_add_abs (innerC0 + P * (x - 1))
      have h5 : C * a ^ 6 / P ≤ 1 := by rw [div_le_one hP0]; exact hA3
      have h6' : C * a ^ 6 / P * (1 + |innerC0 + P * (x - 1)|) ≤
          1 + |innerC0 + P * (x - 1)| := by
        have : 0 ≤ 1 + |innerC0 + P * (x - 1)| := by positivity
        nlinarith
      have h7 := le_abs_self (asmF K K' β ν (mZero K K' β ν) x - innerTheta (innerC0 + P * (x - 1)))
      linarith
    have hf0 := F.fpos x hx0
    exact hY_strip_region ha0 (exp_pos _) (hEP x hx0) hf0 hν0 (abs_nonneg _) hYb hfb hY
  -- the hot region
  have hhotR : ∀ x, stripX P (400 * log P) ≤ x →
      (∀ yu yv : ℝ, |hDens K K' ν β yu yv x| ≤
        3 * 10 ^ 9 * (a + 1) ^ 2 * √(famEw K K' ν β x) * |yu| +
        1 / (3 * P ^ 3) * (1 + x) * |yv|) ∧
      |famEw K K' ν β x * wDot K K' ν β x| + |ν * rDot K K' ν β x| ≤
        3 * 10 ^ 12 * (a + 1) ^ 3 * P ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans hxh1 hx
    have hx0 : 0 ≤ x := by linarith
    obtain ⟨-, -, -, hhot, -⟩ := h6 β hβ3 ν hν x hx0
    obtain ⟨k1, k2⟩ := hhot hx1
    have hf0 := F.fpos x hx0
    have hE0 := exp_pos (asmW K K' β ν (mZero K K' β ν) x)
    have hδ : 30600 * Pstar a * √(exp (asmW K K' β ν (mZero K K' β ν) x)) *
        asmF K K' β ν (mZero K K' β ν) x ≤ 1 / (3 * P ^ 3) := by
      rcases le_or_gt x 2 with hx2 | hx2
      · have hPx : 400 * log P - innerC0 ≤ P * (x - 1) := by
          unfold stripX at hx
          have := (div_le_iff₀' hP0).mp (by linarith : (400 * log P - innerC0) / P ≤ x - 1)
          linarith
        have hη20 : 20 ≤ innerC0 + P * (x - 1) := by linarith
        have hfx := hH3iii x hη20 hx2
        have hexp : exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤ 3 / P ^ 8 := by
          have h1 : exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤
              exp (-((400 * log P - 20) / 50)) := exp_le_exp.mpr (by linarith)
          have h2 : exp (-((400 * log P - 20) / 50)) = exp (2 / 5) * (1 / P ^ 8) := by
            have e1 : -((400 * log P - 20) / 50) = 2 / 5 + -(((8 : ℕ) : ℝ) * log P) := by
              push_cast; ring
            rw [e1, exp_add, exp_neg_nat_mul_log hP0 8]
          have h3 : exp (2 / 5) ≤ 3 := by
            have := Real.exp_one_lt_d9
            have h4 : exp (2 / 5) ≤ exp 1 := exp_le_exp.mpr (by norm_num)
            linarith
          rw [h2] at h1
          calc exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤ exp (2 / 5) * (1 / P ^ 8) := h1
            _ ≤ 3 * (1 / P ^ 8) := mul_le_mul_of_nonneg_right h3 (by positivity)
            _ = 3 / P ^ 8 := by ring
        have hf70 : asmF K K' β ν (mZero K K' β ν) x ≤ 70 / P ^ 8 := by
          have : 23 * exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤ 23 * (3 / P ^ 8) :=
            mul_le_mul_of_nonneg_left hexp (by norm_num)
          have h70 : 23 * (3 / P ^ 8) ≤ 70 / P ^ 8 := by
            rw [show 23 * (3 / P ^ 8) = 69 / P ^ 8 by ring]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith
        have hsE : √(exp (asmW K K' β ν (mZero K K' β ν) x)) ≤ P := by
          rw [show P = √(P ^ 2) from (Real.sqrt_sq hP0.le).symm]
          exact Real.sqrt_le_sqrt (hEP x hx0)
        exact hot_near_small ha1 hP1' hPs0 hPs (Real.sqrt_nonneg _) hsE hf0.le hf70 hA2
      · exact hot_far_small ha1 hP1' hPs0 hPs hx0 hE0 hf0.le (hH3ii x hx2.le).1
          (hH3iv x hx2.le) hA5
    exact hY_hot_region ha1 hP1' hPs0 hPs hx0 hE0 (hEP x hx0) hf0 hν0 k1 k2 hδ
      (fun hx2 => hH3iv x hx2) hA5
  have hP2pos : 0 ≤ P ^ 2 := sq_nonneg P
  have hbig : P ^ 2 ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 * P ^ 2 := by
    have : (1 : ℝ) ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 := by
      have : 1 ≤ (a + 1) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith
  refine ⟨ξm, hξm, hmax, P, hPdef, ha400, hP3, hPea, hxc0, hxch, hlen,
    fun x hx => ⟨(hEfacts x hx).1, hEP x hx⟩,
    fun x hx hxc => (hcoldR x hx hxc).1, fun x hx1 hx2 => (hstripR x hx1 hx2).1,
    fun x hx => (hhotR x hx).1, ?_, ?_⟩
  · -- the strip mass
    intro x hx
    have hx0 : 0 ≤ x := le_trans hxc0.le hx.1
    have hg : gw a x ≤ gw a (stripX P (-(400 * log P))) := gw_anti_x ha0 hxc0.le hx.1
    have hgc : gw a (stripX P (-(400 * log P))) ≤ exp 1 * (120 * a ^ 2 / P) := by
      unfold gw
      have hxcd : stripX P (-(400 * log P)) = 1 - (400 * log P + innerC0) / P := by
        unfold stripX; ring
      have hδ0 : a * ((400 * log P + innerC0) / P) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hP0]
        have : a * (400 * log P + innerC0) ≤ a * (400 * a + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hc0.2]) ha0
        nlinarith
      have hδpos : 0 ≤ (400 * log P + innerC0) / P := div_nonneg (by linarith [hc0.1]) hP0.le
      have h1 : -(a * stripX P (-(400 * log P)) ^ 2) / 2 ≤ 1 + -(a / 2) := by
        rw [hxcd]
        nlinarith [sq_nonneg ((400 * log P + innerC0) / P)]
      have h2 : exp (-(a / 2)) ≤ 120 * a ^ 2 / P := by
        rw [le_div_iff₀ hP0]; linarith
      calc exp (-(a * stripX P (-(400 * log P)) ^ 2) / 2) ≤ exp (1 + -(a / 2)) :=
            exp_le_exp.mpr h1
        _ = exp 1 * exp (-(a / 2)) := exp_add _ _
        _ ≤ exp 1 * (120 * a ^ 2 / P) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    have hE2 := (hEfacts x hx0).2
    have he3 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    calc gw a x * famEw K K' ν β x ≤ (exp 1 * (120 * a ^ 2 / P)) * (P ^ 2 / 2) :=
          mul_le_mul (hg.trans hgc) hE2 (hEfacts x hx0).1.le (by positivity)
      _ ≤ (3 * (120 * a ^ 2 / P)) * (P ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right he3 (by positivity)
      _ = 180 * a ^ 2 * P := by field_simp; ring
      _ ≤ 200 * a ^ 2 * P := by nlinarith [sq_nonneg a]
  · -- the `L^∞` bound
    intro x hx
    rcases le_or_gt x (stripX P (-(400 * log P))) with hxc | hxc
    · exact le_trans (hcoldR x hx hxc).2 hbig
    · rcases le_or_gt x (stripX P (400 * log P)) with hxh | hxh
      · exact (hstripR x hxc.le hxh).2
      · exact (hhotR x hxh.le).2

set_option maxHeartbeats 4000000 in
/-- **Lemma `uc8:hY` for the constructed family with the maximum scale made explicit.** With `E = e^w`, `ẇ = β∂_βw`, `ṙ = β∂_βr` at
fixed physical `x`, `h[Y] = (Ėy_u + (Ef)˙y_v)/√E` (`Ė = Eẇ`, `(Ef)˙ = νṙ`), `P` the maximum
scale and the observation strip `I = [x(-400 log P), x(400 log P)]`: for all large `β`, uniformly
in `ν ∈ [1/2, 1]`,
`‖h[Y]‖_X ≤ 10¹⁷(a + 1)⁵(sup_I|Y| + a^{-1/4}‖√Ey_u‖_X) + P⁻³‖(1 + x)Y‖_{X²}`
for every measurable `Y` with `(1 + x)Y ∈ X²`, and `|Ė| + |(Ef)˙| ≤ 3·10¹²(a + 1)³P²`. -/
theorem hY_pinned (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ ξm : ℝ, 0 ≤ ξm ∧
      (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤ asmW K K' β ν (mZero K K' β ν) ξm) ∧
      ∃ P : ℝ, P = asmP K K' β ν (mZero K K' β ν) ξm ∧
      exp (famA K K' ν β / 3) ≤ P ∧ P ≤ exp (famA K K' ν β) ∧
      (∀ x, 0 ≤ x → |famEw K K' ν β x * wDot K K' ν β x| + |ν * rDot K K' ν β x| ≤
        3 * 10 ^ 12 * (famA K K' ν β + 1) ^ 3 * P ^ 2) ∧
      ∀ (yu yv : ℝ → ℝ) (S : ℝ), 0 ≤ S →
        AEStronglyMeasurable yu (volume.restrict (Ioi 0)) →
        AEStronglyMeasurable yv (volume.restrict (Ioi 0)) →
        IntegrableOn (fun x => gw (famA K K' ν β) x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2))
          (Ioi 0) →
        (∀ x ∈ Icc (stripX P (-(400 * log P))) (stripX P (400 * log P)),
          |yu x| ≤ S ∧ |yv x| ≤ S) →
        IntegrableOn (fun x => gw (famA K K' ν β) x * hDens K K' ν β (yu x) (yv x) x ^ 2)
          (Ioi 0) ∧
        √(∫ x in Ioi 0, gw (famA K K' ν β) x * hDens K K' ν β (yu x) (yv x) x ^ 2) ≤
          10 ^ 17 * (famA K K' ν β + 1) ^ 5 *
            (S + √(∫ x in Ioi 0, gw (famA K K' ν β) x * famEw K K' ν β x * yu x ^ 2) /
              √(√(famA K K' ν β))) +
          1 / P ^ 3 * √(∫ x in Ioi 0, gw (famA K K' ν β) x * (1 + x) ^ 2 *
            (yu x ^ 2 + yv x ^ 2)) := by
  obtain ⟨βR, hR⟩ := hY_regions_pinned hF
  obtain ⟨βM, hM⟩ := dot_aestronglyMeasurable hF
  obtain ⟨βC, hCo⟩ := profile_continuousOn hF
  refine ⟨max βR (max βM βC), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨hβR, hβM, hβC⟩ := hβ
  obtain ⟨ξm, hξm, hmax, P, hPdef, ha400, hP3, hPea, hxc0, hxch, hlen, hE, hcold, hstrip, hhot, hmass, hLinf⟩ :=
    hR β hβR ν hν
  obtain ⟨hwm, hrm⟩ := hM β hβM ν hν
  obtain ⟨hwc, -⟩ := hCo β hβC ν hν
  refine ⟨ξm, hξm, hmax, P, hPdef, hP3, hPea, hLinf, ?_⟩
  intro yu yv S hS hyum hyvm hint hY
  set a := famA K K' ν β with hadef
  have ha1 : 1 ≤ a := by linarith
  have hP1 : 1 ≤ P := le_trans (one_le_exp (by positivity)) hP3
  have hP0 : 0 < P := by linarith
  set xc := stripX P (-(400 * log P)) with hxcdef
  set xh := stripX P (400 * log P) with hxhdef
  -- measurability
  have hEc : ContinuousOn (famEw K K' ν β) (Ici 0) := hwc.rexp
  have hEm : AEStronglyMeasurable (famEw K K' ν β) (volume.restrict (Ioi 0)) :=
    (hEc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hEc' : ContinuousOn (famEw K K' ν β) (Icc xc xh) :=
    hEc.mono fun x hx => le_trans hxc0.le hx.1
  have hhm : AEStronglyMeasurable (fun x => hDens K K' ν β (yu x) (yv x) x)
      (volume.restrict (Ioi 0)) := by
    have h1 : AEMeasurable (fun x => famEw K K' ν β x * wDot K K' ν β x * yu x +
        ν * rDot K K' ν β x * yv x) (volume.restrict (Ioi 0)) :=
      ((hEm.aemeasurable.mul hwm.aemeasurable).mul hyum.aemeasurable).add
        ((aemeasurable_const.mul hrm.aemeasurable).mul hyvm.aemeasurable)
    have h2 : AEMeasurable (fun x => √(famEw K K' ν β x)) (volume.restrict (Ioi 0)) :=
      Real.continuous_sqrt.measurable.comp_aemeasurable hEm.aemeasurable
    exact (h1.div h2).aestronglyMeasurable
  -- the pointwise majorant
  have hpt : ∀ x, 0 < x → |hDens K K' ν β (yu x) (yv x) x| ≤
      3 * 10 ^ 9 * (a + 1) ^ 2 * √(famEw K K' ν β x) * |yu x| +
      (Icc xc xh).indicator (fun x => 3 * 10 ^ 12 * (a + 1) ^ 3 * √(famEw K K' ν β x) * S) x +
      1 / (3 * P ^ 3) * (1 + x) * (|yu x| + |yv x|) := by
    intro x hx
    have hs := Real.sqrt_nonneg (famEw K K' ν β x)
    have hind0 : 0 ≤ (Icc xc xh).indicator
        (fun x => 3 * 10 ^ 12 * (a + 1) ^ 3 * √(famEw K K' ν β x) * S) x :=
      Set.indicator_nonneg (fun y _ => by positivity) x
    have hx1 : 0 < 1 + x := by linarith
    have hc0 : 0 ≤ 1 / (3 * P ^ 3) * (1 + x) := by positivity
    rcases le_or_gt x xc with hxc | hxc
    · have h := hcold x hx.le hxc (yu x) (yv x)
      have h2 : 1 / (3 * P ^ 3) * (|yu x| + |yv x|) ≤
          1 / (3 * P ^ 3) * (1 + x) * (|yu x| + |yv x|) := by
        have : 0 ≤ |yu x| + |yv x| := by positivity
        have h3 : 1 / (3 * P ^ 3) ≤ 1 / (3 * P ^ 3) * (1 + x) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_right h3 this
      have h0 : 0 ≤ 3 * 10 ^ 9 * (a + 1) ^ 2 * √(famEw K K' ν β x) * |yu x| := by positivity
      exact le_trans h (le_trans h2 (le_add_of_nonneg_left (add_nonneg h0 hind0)))
    · rcases le_or_gt x xh with hxh | hxh
      · have h := hstrip x hxc.le hxh (yu x) (yv x)
        have hmem : x ∈ Icc xc xh := ⟨hxc.le, hxh⟩
        rw [Set.indicator_of_mem hmem]
        have hyv := (hY x hmem).2
        have h2 : 3 * 10 ^ 12 * (a + 1) ^ 3 * √(famEw K K' ν β x) * |yv x| ≤
            3 * 10 ^ 12 * (a + 1) ^ 3 * √(famEw K K' ν β x) * S :=
          mul_le_mul_of_nonneg_left hyv (by positivity)
        have h0 : 0 ≤ 1 / (3 * P ^ 3) * (1 + x) * (|yu x| + |yv x|) := by positivity
        exact le_trans h (le_trans (add_le_add le_rfl h2) (le_add_of_nonneg_right h0))
      · have h := hhot x hxh.le (yu x) (yv x)
        have h2 : 1 / (3 * P ^ 3) * (1 + x) * |yv x| ≤
            1 / (3 * P ^ 3) * (1 + x) * (|yu x| + |yv x|) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (yu x)]) hc0
        exact le_trans h (add_le_add (le_add_of_nonneg_right hind0) h2)
  have hL2 := hY_L2 (a := a) (Pm := P ^ 2) (A := 3 * 10 ^ 9 * (a + 1) ^ 2)
    (B := 3 * 10 ^ 12 * (a + 1) ^ 3) (c := 1 / (3 * P ^ 3)) (S := S) (E := famEw K K' ν β)
    (h := fun x => hDens K K' ν β (yu x) (yv x) x) (yu := yu) (yv := yv)
    (by linarith) hxc0 (by positivity) (by positivity) (by positivity) hS
    (fun x hx => (hE x hx.le).1) (fun x hx => (hE x hx.le).2) hEm hEc' hhm hyum hyvm hint hpt
  refine ⟨hL2.1, le_trans hL2.2 ?_⟩
  -- the arithmetic
  set X := √(∫ x in Ioi 0, gw a x * famEw K K' ν β x * yu x ^ 2) with hXdef
  set Z := √(∫ x in Ioi 0, gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)) with hZdef
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hI : ∫ x in Icc xc xh, gw a x * famEw K K' ν β x ≤ 160000 * a ^ 3 := by
    have h1 := setIntegral_Icc_le_const (f := fun x => gw a x * famEw K K' ν β x) hxch
      ((continuous_gw a).continuousOn.mul hEc') hmass
    have h2 : 200 * a ^ 2 * P * (xh - xc) ≤ 200 * a ^ 2 * P * (800 * a / P) :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    have h3 : 200 * a ^ 2 * P * (800 * a / P) = 160000 * a ^ 3 := by field_simp; ring
    linarith
  have hsI : √(∫ x in Icc xc xh, gw a x * famEw K K' ν β x) ≤ 400 * (a + 1) ^ 2 := by
    rw [show 400 * (a + 1) ^ 2 = √((400 * (a + 1) ^ 2) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have : a ^ 3 ≤ (a + 1) ^ 4 := by
      have h4 : a ^ 3 ≤ (a + 1) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have h5 : (a + 1) ^ 3 ≤ (a + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    nlinarith
  have hs3 : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs6 : √6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hq0 : 0 < √(√a) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hq : √(√a) ≤ a + 1 := by
    have h1 : √a ≤ a := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h2 : √(√a) ≤ √a := by
      rw [Real.sqrt_le_left (Real.sqrt_nonneg _)]
      have : 1 ≤ √a := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      nlinarith
    linarith
  have ha5 : (a + 1) ^ 3 ≤ (a + 1) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have ha5' : (a + 1) ^ 4 ≤ (a + 1) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- the three terms
  have t1 : √3 * (3 * 10 ^ 9 * (a + 1) ^ 2) * X ≤ 10 ^ 17 * (a + 1) ^ 5 * (X / √(√a)) := by
    have e : √3 * (3 * 10 ^ 9 * (a + 1) ^ 2) * X =
        (√3 * (3 * 10 ^ 9 * (a + 1) ^ 2) * √(√a)) * (X / √(√a)) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg hX0 hq0.le)
    have h1 : √3 * (3 * 10 ^ 9 * (a + 1) ^ 2) * √(√a) ≤ 2 * (3 * 10 ^ 9 * (a + 1) ^ 2) * (a + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs3 (by positivity)) hq hq0.le (by positivity)
    have h2 : 2 * (3 * 10 ^ 9 * (a + 1) ^ 2) * (a + 1) = 6 * 10 ^ 9 * (a + 1) ^ 3 := by ring
    calc √3 * (3 * 10 ^ 9 * (a + 1) ^ 2) * √(√a) ≤ 2 * (3 * 10 ^ 9 * (a + 1) ^ 2) * (a + 1) := h1
      _ = 6 * 10 ^ 9 * (a + 1) ^ 3 := h2
      _ ≤ 6 * 10 ^ 9 * (a + 1) ^ 5 := mul_le_mul_of_nonneg_left ha5 (by norm_num)
      _ ≤ 10 ^ 17 * (a + 1) ^ 5 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have t2 : √3 * (3 * 10 ^ 12 * (a + 1) ^ 3) * S *
      √(∫ x in Icc xc xh, gw a x * famEw K K' ν β x) ≤ 10 ^ 17 * (a + 1) ^ 5 * S := by
    have h1 : √3 * (3 * 10 ^ 12 * (a + 1) ^ 3) * S *
        √(∫ x in Icc xc xh, gw a x * famEw K K' ν β x) ≤
        2 * (3 * 10 ^ 12 * (a + 1) ^ 3) * S * (400 * (a + 1) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs3 (by positivity)) hS)
        hsI (Real.sqrt_nonneg _) (by positivity)
    have h2 : 2 * (3 * 10 ^ 12 * (a + 1) ^ 3) * S * (400 * (a + 1) ^ 2) =
        2.4 * 10 ^ 15 * (a + 1) ^ 5 * S := by ring
    have h3 : 2.4 * 10 ^ 15 * (a + 1) ^ 5 * S ≤ 10 ^ 17 * (a + 1) ^ 5 * S := by
      apply mul_le_mul_of_nonneg_right _ hS
      apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have t3 : √6 * (1 / (3 * P ^ 3)) * Z ≤ 1 / P ^ 3 * Z := by
    apply mul_le_mul_of_nonneg_right _ hZ0
    rw [show 1 / P ^ 3 = 3 * (1 / (3 * P ^ 3)) by field_simp]
    exact mul_le_mul_of_nonneg_right hs6 (by positivity)
  have e1 : 10 ^ 17 * (a + 1) ^ 5 * (S + X / √(√a)) =
      10 ^ 17 * (a + 1) ^ 5 * S + 10 ^ 17 * (a + 1) ^ 5 * (X / √(√a)) := by ring
  rw [e1]
  linarith

end ThermoBlowup
