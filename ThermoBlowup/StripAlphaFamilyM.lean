/-
Copyright (c) 2026. All rights reserved.

**Lemma `directv4:lem:strip` for the constructed family**, at every strip width `M ≥ 100`.

Under the assumptions of Theorem `directv4:thm:B` there is `α ∈ ℝ` such that, on the strip
`I = [-Z, Z]` in the variable `η = c₀ + P(ξ - 1)`, with `ς = -ψ_u + Lψ_v` and
`r_* = P^{-2}S_v + P^{-1}(|λ|‖ψ‖ + |α|) + P^{2-M}‖ψ‖ + P^{-c₁M}|α|` (`c₁ = 1/40`):
`|ς - Lαϑ'| ≤ N(a)(1 + η²)r_*`, `|ς_η - Lαϑ''| ≤ N(a)(1 + |η|)r_*`, `A₊ + |ς_η(Z)| ≤ N(a)r_*`
and `Σ = sup_I(|ς| + |ς_η|) ≤ C|α| + N(a)r_*` (`C = 4`). Here `Lα = Γ₁(20)` is the coefficient of
the inner mode `ϑ'` in the variation of parameters (`StripAlphaM.lean`), and `S_v` enters through
the bounds `|ψ_v| ≤ S(1 + ξ)` on `[ξ₋, ∞)`.
-/
import ThermoBlowup.StripAlphaM
import ThermoBlowup.ThmBFamilyM

open Real Set Filter Topology MeasureTheory ComplexConjugate

namespace ThermoBlowup

section StripRow

variable {Mc a ν lam μ P Cq K : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- `X ≤ 480|λ| + 1440C_qP³e^{-Z}` for a normalized row. -/
lemma thmB_X_le' (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hCq : 0 ≤ Cq) {lam : ℝ} :
    clXM Mc a ν P Cq lam 1 ≤ 480 * |lam| + 1440 * Cq * (P ^ 3 * exp (-(Mc * log P))) := by
  have hden := nuPm_ge H
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hL0 : 0 ≤ ν⁻¹ := by positivity
  unfold clXM
  have hden0 : 0 < ν * P * gw a 1 := by linarith
  rw [div_le_iff₀ hden0]
  have hc0 : 0 ≤ Cq * (P ^ 3 * exp (-(Mc * log P))) := by
    have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
    positivity
  have hnum : |lam| * (1 + 1 ^ 2) + Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + 1 ^ 2)
      ≤ 2 * |lam| + 6 * (Cq * (P ^ 3 * exp (-(Mc * log P)))) := by
    have e : Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + 1 ^ 2) =
        2 * (1 + ν⁻¹) * (Cq * (P ^ 3 * exp (-(Mc * log P)))) := by ring
    rw [e]
    have : 2 * (1 + ν⁻¹) * (Cq * (P ^ 3 * exp (-(Mc * log P)))) ≤
        6 * (Cq * (P ^ 3 * exp (-(Mc * log P)))) :=
      mul_le_mul_of_nonneg_right (by linarith) hc0
    norm_num
    linarith
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hrhs : 0 ≤ 480 * |lam| + 1440 * Cq * (P ^ 3 * exp (-(Mc * log P))) := by positivity
  calc |lam| * (1 + 1 ^ 2) + Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + 1 ^ 2) ≤
        2 * |lam| + 6 * (Cq * (P ^ 3 * exp (-(Mc * log P)))) := hnum
    _ = (480 * |lam| + 1440 * Cq * (P ^ 3 * exp (-(Mc * log P)))) * (1 / 240) := by ring
    _ ≤ (480 * |lam| + 1440 * Cq * (P ^ 3 * exp (-(Mc * log P)))) * (ν * P * gw a 1) :=
        mul_le_mul_of_nonneg_left hden hrhs

/-- The absorbed strip remainder for a normalized row:
`2((2α₂ + α₃)|A| + β₂X + γ₂S) ≤ 3·10⁸Y¹¹(|A|/P + |λ|/P + P²e^{-Z} + S/P²)`. -/
lemma strip_T_rhs (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) {S A : ℝ}
    (hS0 : 0 ≤ S) (hA : 0 ≤ A) :
    2 * ((2 * clα₂M Mc a ν P Cq + clα₃M Mc P) * A + clβ₂ a ν P * clXM Mc a ν P Cq lam 1 +
        clγ₂M Mc a ν P lam * S) ≤
      3 * 10 ^ 8 * thmBY Mc K Cq a ^ 11 *
        (A / P + |lam| / P + P ^ 2 * exp (-(Mc * log P)) + S / P ^ 2) := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  have hP0 := h.P0
  have hP1 := h.P1
  have ha0 := h.a0
  have hν1 : ν ≤ 1 := H.hν2.le
  have hν0 : 0 < ν := by linarith [H.hν1]
  obtain ⟨hY1, -, -, hYM, -, hYC, hYa⟩ := thmBY_facts hMc hK0 hCq ha0.le
  obtain ⟨hδ⟩ : Cq * a ^ 6 / P * (1 + Mc * log P) ≤ 1 ∧ True :=
    ⟨cond_delta hMc h hK0 hCq hPbig, trivial⟩
  set Y := thmBY Mc K Cq a with hYdef
  have hY0 : 0 ≤ Y := by linarith
  have hα₂ := clα₂M_le hMc h H.hcut hCq hδ (ν := ν)
  have hα₂0 := clα₂M_nonneg' hMc h hCq (ν := ν) (a := a)
  have hα₃ := clα₃M_le hMc h (ν := ν)
  have hα₃0 : 0 ≤ clα₃M Mc P := by
    have := clE1M_nonneg (Mc := Mc) (P := P); unfold clα₃M; positivity
  have hγ₂ := clγ₂M_le hMc h H.hcut hlam (ν := ν)
  have hγ₂0 := clγ₂M_nonneg' h (Mc := Mc) (ν := ν) (a := a) (lam := lam)
  have hX := thmB_X_le' H hCq (lam := lam)
  have hX0 : 0 ≤ clXM Mc a ν P Cq lam 1 := by
    unfold clXM
    have := gw_pos a 1
    positivity
  have hβ₂0 := clβ₂_nonneg' h
  have hβ₂ : clβ₂ a ν P ≤ 10 ^ 5 * Y / P := by
    unfold clβ₂
    have : 12403 * (8 * a * ν / P) = 99224 * (a * ν) / P := by ring
    rw [this]
    apply div_le_div_of_nonneg_right _ hP0.le
    have : a * ν ≤ Y := by nlinarith
    nlinarith
  have hinv : 1 / P ^ 2 ≤ 1 / P := inv_le_inv_of_regime h
  -- the coefficient of `A`
  have k1 : 2 * clα₂M Mc a ν P Cq + clα₃M Mc P ≤ 11 * 10 ^ 5 * Y ^ 11 / P := by
    have c1 : (4 * 10 ^ 5 + 11 * Mc ^ 2 * Cq) * (a + 1) ^ 8 ≤ 5 * 10 ^ 5 * Y ^ 11 := by
      have d1 : Mc ^ 2 * Cq * (a + 1) ^ 8 ≤ Y ^ 2 * Y * Y ^ 8 := by gcongr; linarith
      have d2 : (a + 1) ^ 8 ≤ Y ^ 11 := by
        calc (a + 1) ^ 8 ≤ Y ^ 8 := pow_le_pow_left₀ (by linarith) hYa 8
          _ ≤ Y ^ 11 := pow_le_pow_right₀ hY1 (by norm_num)
      have e : Y ^ 2 * Y * Y ^ 8 = Y ^ 11 := by ring
      have e2 : (4 * 10 ^ 5 + 11 * Mc ^ 2 * Cq) * (a + 1) ^ 8 =
          4 * 10 ^ 5 * (a + 1) ^ 8 + 11 * (Mc ^ 2 * Cq * (a + 1) ^ 8) := by ring
      have hY11 : 0 ≤ Y ^ 11 := pow_nonneg hY0 11
      linarith
    have c2 : 93 / P ^ 2 ≤ 93 * Y ^ 11 / P := by
      have hY11 : 1 ≤ Y ^ 11 := one_le_pow₀ hY1
      calc 93 / P ^ 2 = 93 * (1 / P ^ 2) := by ring
        _ ≤ 93 * (1 / P) := by gcongr
        _ ≤ 93 * Y ^ 11 / P := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (by nlinarith) hP0.le
    calc 2 * clα₂M Mc a ν P Cq + clα₃M Mc P ≤
          2 * ((4 * 10 ^ 5 + 11 * Mc ^ 2 * Cq) * (a + 1) ^ 8 / P) + 93 / P ^ 2 := by linarith
      _ ≤ 2 * (5 * 10 ^ 5 * Y ^ 11 / P) + 93 * Y ^ 11 / P := by
          gcongr
      _ = 1000093 * Y ^ 11 / P := by ring
      _ ≤ 11 * 10 ^ 5 * Y ^ 11 / P := by
          have hY11 : 0 ≤ Y ^ 11 := pow_nonneg hY0 11
          have hnum : 1000093 * Y ^ 11 ≤ 11 * 10 ^ 5 * Y ^ 11 := by linarith
          exact div_le_div_of_nonneg_right hnum hP0.le
  -- `β₂X`
  have k2 : clβ₂ a ν P * clXM Mc a ν P Cq lam 1 ≤
      144 * 10 ^ 6 * Y ^ 2 * (|lam| / P + P ^ 2 * exp (-(Mc * log P))) := by
    have hX' : clXM Mc a ν P Cq lam 1 ≤ 1440 * Y * (|lam| + P ^ 3 * exp (-(Mc * log P))) := by
      have : 0 ≤ P ^ 3 * exp (-(Mc * log P)) := by positivity
      nlinarith [abs_nonneg lam]
    calc clβ₂ a ν P * clXM Mc a ν P Cq lam 1 ≤ (10 ^ 5 * Y / P) *
          (1440 * Y * (|lam| + P ^ 3 * exp (-(Mc * log P)))) := mul_le_mul hβ₂ hX' hX0 (by positivity)
      _ = 144 * 10 ^ 6 * Y ^ 2 * (|lam| / P + P ^ 2 * exp (-(Mc * log P))) := by
          field_simp
          ring
  -- `γ₂S`
  have k3 : clγ₂M Mc a ν P lam * S ≤ 3 * 10 ^ 6 * Y ^ 2 * (S / P ^ 2) := by
    calc clγ₂M Mc a ν P lam * S ≤ (3 * 10 ^ 6 * (a + 1) ^ 2 / P ^ 2) * S :=
          mul_le_mul_of_nonneg_right hγ₂ hS0
      _ = 3 * 10 ^ 6 * (a + 1) ^ 2 * (S / P ^ 2) := by ring
      _ ≤ 3 * 10 ^ 6 * Y ^ 2 * (S / P ^ 2) := by gcongr
  have kA : (2 * clα₂M Mc a ν P Cq + clα₃M Mc P) * A ≤ 11 * 10 ^ 5 * Y ^ 11 * (A / P) := by
    calc (2 * clα₂M Mc a ν P Cq + clα₃M Mc P) * A ≤ (11 * 10 ^ 5 * Y ^ 11 / P) * A :=
          mul_le_mul_of_nonneg_right k1 hA
      _ = 11 * 10 ^ 5 * Y ^ 11 * (A / P) := by ring
  have y2 : Y ^ 2 ≤ Y ^ 11 := pow_le_pow_right₀ hY1 (by norm_num)
  have p1 : 0 ≤ |lam| / P + P ^ 2 * exp (-(Mc * log P)) := by positivity
  have p2 : 0 ≤ S / P ^ 2 := by positivity
  have p3 : 0 ≤ A / P := by positivity
  have k2' : 144 * 10 ^ 6 * Y ^ 2 * (|lam| / P + P ^ 2 * exp (-(Mc * log P))) ≤
      144 * 10 ^ 6 * Y ^ 11 * (|lam| / P + P ^ 2 * exp (-(Mc * log P))) := by gcongr
  have k3' : 3 * 10 ^ 6 * Y ^ 2 * (S / P ^ 2) ≤ 3 * 10 ^ 6 * Y ^ 11 * (S / P ^ 2) := by gcongr
  have e : 3 * 10 ^ 8 * Y ^ 11 * (A / P + |lam| / P + P ^ 2 * exp (-(Mc * log P)) + S / P ^ 2) =
      3 * 10 ^ 8 * (Y ^ 11 * (A / P)) +
        3 * 10 ^ 8 * (Y ^ 11 * (|lam| / P + P ^ 2 * exp (-(Mc * log P)))) +
        3 * 10 ^ 8 * (Y ^ 11 * (S / P ^ 2)) := by ring
  have q1 : 0 ≤ Y ^ 11 * (A / P) := by positivity
  have q2 : 0 ≤ Y ^ 11 * (|lam| / P + P ^ 2 * exp (-(Mc * log P))) := by positivity
  have q3 : 0 ≤ Y ^ 11 * (S / P ^ 2) := by positivity
  have e1 : 11 * 10 ^ 5 * Y ^ 11 * (A / P) = 11 * 10 ^ 5 * (Y ^ 11 * (A / P)) := by ring
  have e2 : 144 * 10 ^ 6 * Y ^ 11 * (|lam| / P + P ^ 2 * exp (-(Mc * log P))) =
      144 * 10 ^ 6 * (Y ^ 11 * (|lam| / P + P ^ 2 * exp (-(Mc * log P)))) := by ring
  have e3 : 3 * 10 ^ 6 * Y ^ 11 * (S / P ^ 2) = 3 * 10 ^ 6 * (Y ^ 11 * (S / P ^ 2)) := by ring
  rw [e]
  linarith

set_option maxHeartbeats 2000000 in
/-- **Lemma `directv4:lem:strip` for a row** at the strip width `Mc ≥ 100` (`‖ψ_u‖, ‖ψ_v‖ ≤ N_p`
in `L²(m)`): with `A = ς(20)y₂'(20) - ς_η(20)y₂(20)` (`= Lα`) and for every `S ≥ S_v`, with
`ρ = |A|/P + |λ|N_p/P + P²e^{-Z}N_p + S/P²` and `N = 3·10⁸Y¹¹`:
`|ς - Aϑ'| ≤ KN(1 + η²)ρ`, `|ς_η - Aϑ''| ≤ KN(1 + |η|)ρ` on `[-Z, Z]`,
`|ς(Z)| + |ς_η(Z)| ≤ Nρ`, and `|ς| + |ς_η| ≤ 2|A| + 2κNρ` on `[-Z, Z]`. -/
theorem strip_alpha_row (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v')
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0)) {Np : ℝ} (hNp : 0 < Np)
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16) (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ ξ ≥ stripX P (-(Mc * log P)), |v ξ| ≤ S * (1 + ξ)) :
    (∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripS ν u v P η - (stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20) *
          fundY1 η| ≤ K * (3 * 10 ^ 8 * thmBY Mc K Cq a ^ 11) * (1 + η ^ 2) *
          (|stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| / P +
            |lam| * Np / P + P ^ 2 * exp (-(Mc * log P)) * Np + S / P ^ 2) ∧
      |stripS' ν u' v' P η - (stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20) *
          fundY1' η| ≤ K * (3 * 10 ^ 8 * thmBY Mc K Cq a ^ 11) * (1 + |η|) *
          (|stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| / P +
            |lam| * Np / P + P ^ 2 * exp (-(Mc * log P)) * Np + S / P ^ 2)) ∧
    |stripS ν u v P (Mc * log P)| + |stripS' ν u' v' P (Mc * log P)| ≤
      3 * 10 ^ 8 * thmBY Mc K Cq a ^ 11 *
        (|stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| / P +
          |lam| * Np / P + P ^ 2 * exp (-(Mc * log P)) * Np + S / P ^ 2) ∧
    (∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| + |stripS' ν u' v' P η| ≤
      2 * |stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| +
        2 * clKapM Mc P K * (3 * 10 ^ 8 * thmBY Mc K Cq a ^ 11 *
          (|stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| / P +
            |lam| * Np / P + P ^ 2 * exp (-(Mc * log P)) * Np + S / P ^ 2))) := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  obtain ⟨hμ0, hμ1⟩ := mu_le_one_of_hypM H hMc hK0 hCq hPbig
  obtain ⟨hα₁, hα23, hθ, hθw, hc, hCV, has, hP5, hPa, hP40, hfsmall, -⟩ :=
    thmB_conditionsM hMc h H.hcut hK0 hCq hlam hPbig
  obtain ⟨hcond, hcond2, hcond3, hcond4⟩ := nu_conditions H.hν1 H.hν2 H.ha haν hμ0 hμ1
  have hP0 := h.P0
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Np⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact inv_pos.mpr hNp
  have hcN : c * Np = 1 := by rw [hcdef]; exact inv_mul_cancel₀ hNp.ne'
  have hu' := integrableOn_scale_sq hu c
  have hv' := integrableOn_scale_sq hv c
  have hu2' : ∫ x in Ioi 0, gw a x * (c * u x) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [integral_scale_sq, one_pow]
    calc c ^ 2 * ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ c ^ 2 * Np ^ 2 :=
          mul_le_mul_of_nonneg_left hu2 (sq_nonneg c)
      _ = (c * Np) ^ 2 := by ring
      _ = 1 := by rw [hcN, one_pow]
  have hv2' : ∫ x in Ioi 0, gw a x * (c * v x) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [integral_scale_sq, one_pow]
    calc c ^ 2 * ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ c ^ 2 * Np ^ 2 :=
          mul_le_mul_of_nonneg_left hv2 (sq_nonneg c)
      _ = (c * Np) ^ 2 := by ring
      _ = 1 := by rw [hcN, one_pow]
  have hS' : ∀ ξ ≥ stripX P (-(Mc * log P)), |c * v ξ| ≤ (c * S) * (1 + ξ) := by
    intro ξ hξ
    rw [abs_mul, abs_of_pos hc0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hS ξ hξ) hc0.le
  obtain ⟨T, hT0, hstr, hend, hsig, hTb⟩ := actual_strip_alphaM (R.smul c) H (G.smul c) hu' hu2'
    hv' hv2' (by positivity : 0 ≤ c * S) hS' hK0 hK hlam hμ1 hcond hcond2 hcond3 hcond4 hfsmall hc
    hCV has hP5 hPa hα₁ hθ hα23
  -- the scaled strip functions
  have hsS : ∀ η, stripS ν (fun x => c * u x) (fun x => c * v x) P η = c * stripS ν u v P η :=
    fun η => by unfold stripS; ring
  have hsS' : ∀ η, stripS' ν (fun x => c * u' x) (fun x => c * v' x) P η =
      c * stripS' ν u' v' P η := fun η => by unfold stripS'; ring
  set A := stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20 with hAdef
  have hAc : stripS ν (fun x => c * u x) (fun x => c * v x) P 20 * fundY2' 20 -
      stripS' ν (fun x => c * u' x) (fun x => c * v' x) P 20 * fundY2 20 = c * A := by
    rw [hsS, hsS', hAdef]; ring
  rw [hAc] at hstr hsig hTb
  simp only [hsS, hsS'] at hstr hsig hend
  -- the bound on `T`
  have hTb2 := hTb.trans (strip_T_rhs H hMc hK0 hCq hlam hPbig (by positivity : 0 ≤ c * S)
    (abs_nonneg (c * A)))
  set N := 3 * 10 ^ 8 * thmBY Mc K Cq a ^ 11 with hNdef
  have hN0 : 0 ≤ N := by
    have := (thmBY_facts hMc hK0 hCq h.a0.le).1
    rw [hNdef]; positivity
  set ρ := |A| / P + |lam| * Np / P + P ^ 2 * exp (-(Mc * log P)) * Np + S / P ^ 2 with hρdef
  have hcρ : |c * A| / P + |lam| / P + P ^ 2 * exp (-(Mc * log P)) + c * S / P ^ 2 = c * ρ := by
    rw [hρdef, abs_mul, abs_of_pos hc0]
    linear_combination (-(|lam| / P + P ^ 2 * exp (-(Mc * log P)))) * hcN
  rw [hcρ] at hTb2
  -- `T ≤ c·Nρ`
  have hTc : T ≤ c * (N * ρ) := by
    calc T ≤ N * (c * ρ) := hTb2
      _ = c * (N * ρ) := by ring
  -- divide by `c`
  have hdiv : ∀ x y : ℝ, c * x ≤ c * y → x ≤ y := fun x y hxy => le_of_mul_le_mul_left hxy hc0
  refine ⟨fun η hη => ?_, ?_, fun η hη => ?_⟩
  · obtain ⟨h1, h2⟩ := hstr η hη
    have e1 : c * stripS ν u v P η - c * A * fundY1 η = c * (stripS ν u v P η - A * fundY1 η) := by
      ring
    have e2 : c * stripS' ν u' v' P η - c * A * fundY1' η =
        c * (stripS' ν u' v' P η - A * fundY1' η) := by ring
    rw [e1, abs_mul, abs_of_pos hc0] at h1
    rw [e2, abs_mul, abs_of_pos hc0] at h2
    have hK1 : 0 ≤ K * (1 + η ^ 2) := by positivity
    have hK2 : 0 ≤ K * (1 + |η|) := by positivity
    constructor
    · apply hdiv
      calc c * |stripS ν u v P η - A * fundY1 η| ≤ K * (1 + η ^ 2) * T := h1
        _ ≤ K * (1 + η ^ 2) * (c * (N * ρ)) := mul_le_mul_of_nonneg_left hTc hK1
        _ = c * (K * N * (1 + η ^ 2) * ρ) := by ring
    · apply hdiv
      calc c * |stripS' ν u' v' P η - A * fundY1' η| ≤ K * (1 + |η|) * T := h2
        _ ≤ K * (1 + |η|) * (c * (N * ρ)) := mul_le_mul_of_nonneg_left hTc hK2
        _ = c * (K * N * (1 + |η|) * ρ) := by ring
  · apply hdiv
    rw [abs_mul, abs_mul, abs_of_pos hc0] at hend
    calc c * (|stripS ν u v P (Mc * log P)| + |stripS' ν u' v' P (Mc * log P)|) =
          c * |stripS ν u v P (Mc * log P)| + c * |stripS' ν u' v' P (Mc * log P)| := by ring
      _ ≤ T := hend
      _ ≤ c * (N * ρ) := hTc
  · have h1 := hsig η hη
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc0] at h1
    have hκ0 := clKapM_nonneg' hMc h hK0 (ν := ν)
    apply hdiv
    calc c * (|stripS ν u v P η| + |stripS' ν u' v' P η|) =
          c * |stripS ν u v P η| + c * |stripS' ν u' v' P η| := by ring
      _ ≤ 2 * (c * |A|) + 2 * clKapM Mc P K * T := h1
      _ ≤ 2 * (c * |A|) + 2 * clKapM Mc P K * (c * (N * ρ)) := by gcongr
      _ = c * (2 * |A| + 2 * clKapM Mc P K * (N * ρ)) := by ring

end StripRow

section StripFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- `P²e^{-M log P} = P^{2-M}`. -/
lemma rpow_two_sub_eq {P M : ℝ} (hP : 0 < P) : P ^ 2 * exp (-(M * log P)) = P ^ (2 - M) := by
  rw [Real.rpow_def_of_pos hP, show log P * (2 - M) = 2 * log P + -(M * log P) by ring,
    Real.exp_add]
  congr 1
  rw [show (2 : ℝ) * log P = ((2 : ℕ) : ℝ) * log P by norm_num, Real.exp_nat_mul,
    Real.exp_log hP]

set_option maxHeartbeats 2000000 in
/-- **Lemma `directv4:lem:strip` for the constructed family** at every strip width `M ≥ 100`: for
fixed `ν ∈ [1/2, 1)` there are `N_s` and `β₀` such that for `β ≥ β₀`, with the true scale `P`, every
nonzero Hyp-E row has an `α ∈ ℝ` (`Lα = Γ₁(20)`) such that for every `S ≥ S_v`, with
`r_* = S/P² + (|λ|‖ψ‖ + |α|)/P + P^{2-M}‖ψ‖ + P^{-M/40}|α|` and `N(a) = N_s(a + 1)¹⁶`, on the strip
`[-M log P, M log P]`: `|ς - Lαϑ'| ≤ N(a)(1 + η²)r_*`, `|ς_η - Lαϑ''| ≤ N(a)(1 + |η|)r_*`,
`|ς(Z)| + |ς_η(Z)| ≤ N(a)r_*` (`A₊ = |ς(Z)|`), and `|ς| + |ς_η| ≤ 4|α| + N(a)r_*`. -/
theorem directv4_strip_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {M : ℝ} (hM : 100 ≤ M) :
    ∃ Ns : ℝ, 0 ≤ Ns ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ, 0 < P ∧
      (∀ x, 0 ≤ x → rowE K K' ν β x ≤ ν * P ^ 2 / 2) ∧
      (∃ ξm, 0 ≤ ξm ∧ rowE K K' ν β ξm = ν * P ^ 2 / 2) ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        HypERow K K' ν β hν1 hν2 ha Pr lam ψ → ψ ≠ 0 →
        ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧ ∃ α : ℝ,
          ∀ S : ℝ, 0 ≤ S → (∀ ξ ≥ 1 + (-(M * log P) - innerC0) / P,
              |rowRe ha wv ξ| ≤ S * (1 + ξ)) →
            (∀ η ∈ Icc (-(M * log P)) (M * log P),
              |stripS ν (rowRe ha wu) (rowRe ha wv) P η - ν⁻¹ * α * fundY1 η| ≤
                Ns * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 * (1 + η ^ 2) *
                  (S / P ^ 2 + (|lam| * ‖ψ‖ + |α|) / P + P ^ (2 - M) * ‖ψ‖ +
                    P ^ (-(M / 40)) * |α|) ∧
              |stripS' ν (rowReD ha wu) (rowReD ha wv) P η - ν⁻¹ * α * fundY1' η| ≤
                Ns * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 * (1 + |η|) *
                  (S / P ^ 2 + (|lam| * ‖ψ‖ + |α|) / P + P ^ (2 - M) * ‖ψ‖ +
                    P ^ (-(M / 40)) * |α|)) ∧
            |stripS ν (rowRe ha wu) (rowRe ha wv) P (M * log P)| +
                |stripS' ν (rowReD ha wu) (rowReD ha wv) P (M * log P)| ≤
              Ns * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 *
                (S / P ^ 2 + (|lam| * ‖ψ‖ + |α|) / P + P ^ (2 - M) * ‖ψ‖ +
                  P ^ (-(M / 40)) * |α|) ∧
            ∀ η ∈ Icc (-(M * log P)) (M * log P),
              |stripS ν (rowRe ha wu) (rowRe ha wv) P η| +
                  |stripS' ν (rowReD ha wu) (rowReD ha wv) P η| ≤
                4 * |α| + Ns * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 *
                  (S / P ^ 2 + (|lam| * ‖ψ‖ + |α|) / P + P ^ (2 - M) * ‖ψ‖ +
                    P ^ (-(M / 40)) * |α|) := by
  obtain ⟨Cq, hCq, Ksv, hKsv0, hKsv, β₀, hS⟩ := thmB_family_setup hF hν1 hν2 hM 0 0
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = (1 + clM10) * (1 + clM4) * M * (1 + Ksv) * (1 + Cq) :=
    ⟨_, rfl⟩
  have hM10 := clM10_nonneg
  have hM4 := clM4_nonneg
  have hW1 : 1 ≤ W := by
    have h1 : 1 ≤ (1 + clM10) * (1 + clM4) := by nlinarith
    have h2 : 1 ≤ (1 + clM10) * (1 + clM4) * M := by nlinarith
    have h3 : 1 ≤ (1 + clM10) * (1 + clM4) * M * (1 + Ksv) := by nlinarith
    rw [hWdef]; nlinarith
  have hW0 : 0 ≤ W := by linarith
  have hν0 : 0 < ν := by linarith
  refine ⟨3 * 10 ^ 9 * (1 + Ksv) * M ^ 2 * W ^ 11, by positivity, β₀, fun β hβ => ?_⟩
  obtain ⟨P, H, hscale, hPbig, -, haν, -, hrows⟩ := hS β hβ
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  refine ⟨P, hP0, fun x hx => (H.hE x hx).2, hscale, fun ha Pr lam ψ hrow hψ => ?_⟩
  obtain ⟨wu, wv, hrep, R, G, hIu, hIv, hu2, hv2, hlam⟩ := hrows ha Pr lam ψ hrow
  have hNp : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have h := regime_of_hypM H hM hKsv0 hCq.le hPbig
  have hY : thmBY M Ksv Cq (mZero K K' β ν).2.2.2.1 = W * ((mZero K K' β ν).2.2.2.1 + 1) := by
    rw [hWdef]; rfl
  have hA1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith [H.ha]
  set A := stripS ν (rowRe ha wu) (rowRe ha wv) P 20 * fundY2' 20 -
    stripS' ν (rowReD ha wu) (rowReD ha wv) P 20 * fundY2 20 with hAdef
  refine ⟨wu, wv, hrep, ν * A, fun S hS0 hSv => ?_⟩
  have hLα : ν⁻¹ * (ν * A) = A := by field_simp
  rw [hLα]
  obtain ⟨hstr, hend, hsig⟩ := strip_alpha_row R H G hIu hIv hNp hu2 hv2 hM hKsv0 hKsv hCq.le hlam
    haν hPbig hS0 hSv
  rw [← hAdef] at hstr hend hsig
  -- the quantities
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = S / P ^ 2 + (|lam| * ‖ψ‖ + |ν * A|) / P +
      P ^ (2 - M) * ‖ψ‖ + P ^ (-(M / 40)) * |ν * A| := ⟨_, rfl⟩
  rw [← hrdef]
  have hrpos : 0 ≤ P ^ (-(M / 40)) * |ν * A| := mul_nonneg (Real.rpow_nonneg hP0.le _) (abs_nonneg _)
  have hνA : |A| ≤ 2 * |ν * A| := by
    rw [abs_mul, abs_of_pos hν0]
    have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
    calc |A| = ν⁻¹ * (ν * |A|) := by field_simp
      _ ≤ 2 * (ν * |A|) := mul_le_mul_of_nonneg_right hL2 (by positivity)
  have hρ : |A| / P + |lam| * ‖ψ‖ / P + P ^ 2 * exp (-(M * log P)) * ‖ψ‖ + S / P ^ 2 ≤ 2 * r := by
    rw [hrdef, rpow_two_sub_eq hP0 (M := M)]
    have k1 : |A| / P ≤ 2 * |ν * A| / P := div_le_div_of_nonneg_right hνA hP0.le
    have k0 : 0 ≤ |lam| * ‖ψ‖ / P := by positivity
    have k2 : 0 ≤ P ^ (2 - M) * ‖ψ‖ := by positivity
    have k3 : 0 ≤ S / P ^ 2 := by positivity
    have e : (|lam| * ‖ψ‖ + |ν * A|) / P = |lam| * ‖ψ‖ / P + |ν * A| / P := by ring
    have e2 : 2 * |ν * A| / P = 2 * (|ν * A| / P) := by ring
    rw [show P ^ (2 - M) = P ^ 2 * exp (-(M * log P)) from (rpow_two_sub_eq hP0).symm] at k2 ⊢
    nlinarith
  have hr0 : 0 ≤ r := by rw [hrdef]; positivity
  -- the constants
  rw [hY] at hstr hend hsig
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = 3 * 10 ^ 8 * (W * ((mZero K K' β ν).2.2.2.1 + 1)) ^ 11 :=
    ⟨_, rfl⟩
  rw [← hNdef] at hstr hend hsig
  have hN0 : 0 ≤ N := by rw [hNdef]; positivity
  have hpow : ((mZero K K' β ν).2.2.2.1 + 1) ^ 11 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 :=
    pow_le_pow_right₀ hA1 (by norm_num)
  have hpow13 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 13 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 :=
    pow_le_pow_right₀ hA1 (by norm_num)
  have hKN : Ksv * N * 2 ≤ 3 * 10 ^ 9 * (1 + Ksv) * M ^ 2 * W ^ 11 *
      ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 := by
    rw [hNdef, mul_pow]
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have : Ksv * (3 * 10 ^ 8 * (W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 11)) * 2 ≤
        (1 + Ksv) * (6 * 10 ^ 8) * W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 := by
      have : Ksv * (3 * 10 ^ 8 * (W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 11)) * 2 =
          Ksv * (6 * 10 ^ 8) * W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 11 := by ring
      rw [this]
      gcongr
      linarith
    have h2 : (1 + Ksv) * (6 * 10 ^ 8) * W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 ≤
        3 * 10 ^ 9 * (1 + Ksv) * M ^ 2 * W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 := by
      have : (1 + Ksv) * (6 * 10 ^ 8) * W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 =
          (6 * 10 ^ 8) * ((1 + Ksv) * W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16) := by ring
      rw [this, show 3 * 10 ^ 9 * (1 + Ksv) * M ^ 2 * W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16
        = (3 * 10 ^ 9 * M ^ 2) * ((1 + Ksv) * W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16) by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    linarith
  have hN16 : N * 2 ≤ 3 * 10 ^ 9 * (1 + Ksv) * M ^ 2 * W ^ 11 *
      ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 := by
    rw [hNdef, mul_pow]
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have e : 3 * 10 ^ 8 * (W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 11) * 2 =
        (6 * 10 ^ 8) * (W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 11) := by ring
    rw [e]
    have h1 : W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 11 ≤
        W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 := by gcongr
    have h2 : (6 * 10 ^ 8) * (W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16) ≤
        3 * 10 ^ 9 * (1 + Ksv) * M ^ 2 * W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 := by
      have : 3 * 10 ^ 9 * (1 + Ksv) * M ^ 2 * W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 =
          (3 * 10 ^ 9 * (1 + Ksv) * M ^ 2) * (W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16) := by
        ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    nlinarith [pow_nonneg hW0 11, pow_nonneg (by linarith : (0 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 + 1) 11]
  -- the κ term
  have hκ := clKapM_le hM h hKsv0 (ν := ν)
  have hκ0 := clKapM_nonneg' hM h hKsv0 (ν := ν)
  have hκN : 2 * clKapM M P Ksv * N * 2 ≤ 3 * 10 ^ 9 * (1 + Ksv) * M ^ 2 * W ^ 11 *
      ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 := by
    rw [hNdef, mul_pow]
    calc 2 * clKapM M P Ksv * (3 * 10 ^ 8 * (W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 11)) * 2 ≤
          2 * (2 * M ^ 2 * Ksv * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2) *
            (3 * 10 ^ 8 * (W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 11)) * 2 := by gcongr
      _ = 2.4 * 10 ^ 9 * Ksv * M ^ 2 * W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 13 := by ring
      _ ≤ 3 * 10 ^ 9 * (1 + Ksv) * M ^ 2 * W ^ 11 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 := by
          have : (2.4 : ℝ) * 10 ^ 9 * Ksv ≤ 3 * 10 ^ 9 * (1 + Ksv) := by nlinarith
          gcongr
  set Ns := 3 * 10 ^ 9 * (1 + Ksv) * M ^ 2 * W ^ 11 with hNsdef
  refine ⟨fun η hη => ⟨?_, ?_⟩, ?_, fun η hη => ?_⟩
  · refine ((hstr η hη).1).trans ?_
    have h1 : 0 ≤ 1 + η ^ 2 := by positivity
    calc Ksv * N * (1 + η ^ 2) *
          (|A| / P + |lam| * ‖ψ‖ / P + P ^ 2 * exp (-(M * log P)) * ‖ψ‖ + S / P ^ 2) ≤
          Ksv * N * (1 + η ^ 2) * (2 * r) := by gcongr
      _ = (Ksv * N * 2) * (1 + η ^ 2) * r := by ring
      _ ≤ (Ns * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16) * (1 + η ^ 2) * r := by gcongr
  · refine ((hstr η hη).2).trans ?_
    have h1 : 0 ≤ 1 + |η| := by positivity
    calc Ksv * N * (1 + |η|) *
          (|A| / P + |lam| * ‖ψ‖ / P + P ^ 2 * exp (-(M * log P)) * ‖ψ‖ + S / P ^ 2) ≤
          Ksv * N * (1 + |η|) * (2 * r) := by gcongr
      _ = (Ksv * N * 2) * (1 + |η|) * r := by ring
      _ ≤ (Ns * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16) * (1 + |η|) * r := by gcongr
  · refine hend.trans ?_
    calc N * (|A| / P + |lam| * ‖ψ‖ / P + P ^ 2 * exp (-(M * log P)) * ‖ψ‖ + S / P ^ 2) ≤
          N * (2 * r) := by gcongr
      _ = (N * 2) * r := by ring
      _ ≤ (Ns * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16) * r := by gcongr
  · refine (hsig η hη).trans ?_
    have k1 : 2 * |A| ≤ 4 * |ν * A| := by linarith
    have k2 : 2 * clKapM M P Ksv * (N * (|A| / P + |lam| * ‖ψ‖ / P +
        P ^ 2 * exp (-(M * log P)) * ‖ψ‖ + S / P ^ 2)) ≤
        (Ns * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16) * r := by
      calc 2 * clKapM M P Ksv * (N * (|A| / P + |lam| * ‖ψ‖ / P +
            P ^ 2 * exp (-(M * log P)) * ‖ψ‖ + S / P ^ 2)) ≤
            2 * clKapM M P Ksv * (N * (2 * r)) := by gcongr
        _ = (2 * clKapM M P Ksv * N * 2) * r := by ring
        _ ≤ (Ns * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16) * r := by gcongr
    linarith

end StripFamily

end ThermoBlowup
