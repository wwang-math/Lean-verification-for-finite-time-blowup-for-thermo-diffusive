/-
Copyright (c) 2026. All rights reserved.

# The low-annulus outer coefficient (`lowv4:outer`, equation `lowv4:cexp`)

With the even expansion `(lowv4:Vexp)` (`lowv4_Vexp`) for `d = ν` at the shifted parameter
`b_μ = b - μ/(2a)` and for `d = 1` at `b`, and the thermal value `U(1) = -a - 2b + O(a⁻¹)`
(`recUlow_thermal`), the numerator of `c_out` is `N = (m - μ)/a + O(a⁻²)`,
`m = 2(1 - ν)(1 - b)(1 - 2b)`, and its denominator is `D = a + 4b - 1 + O(a⁻¹)`; the division
(`cout_leading`) gives `a²c_out(2ab) = 2(1 - ν)(1 - b)(1 - 2b) + O(a⁻¹ + μ)` uniformly for `b` in
a compact set with `b ≠ 0`, `Re b > -1` (`lowv4_cexp`).
-/
import ThermoBlowup.EvenExpansion
import ThermoBlowup.LowAnnulus

open Real Set Filter Topology Metric

namespace ThermoBlowup

/-- The parameter shift in the `ν`-term: with `b_μ = b - μ/(2a)`,
`(2b_μ - 1) - 2ν(1 - b_μ)(1 - 2b_μ)/a - ((2b - 1) - 2(1 - b)(1 - 2b)/a) - (m - μ)/a
  = -νμ(3 - 4b + μ/a)/a²`, `m = 2(1 - ν)(1 - b)(1 - 2b)`. -/
lemma cexp_shift_algebra {a ν μ : ℝ} {b : ℂ} (ha : a ≠ 0) :
    (2 * (b - μ / (2 * a)) - 1) - 2 * ν * (1 - (b - μ / (2 * a))) * (1 - 2 * (b - μ / (2 * a))) / a -
        ((2 * b - 1) - 2 * 1 * (1 - b) * (1 - 2 * b) / a) -
        (2 * (1 - ν) * (1 - b) * (1 - 2 * b) - μ) / a =
      -((ν : ℂ) * μ * (3 - 4 * b + μ / a)) / (a : ℂ) ^ 2 := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  field_simp
  ring

/-- The size of the leading coefficient: `|2(1 - ν)(1 - b)(1 - 2b)| ≤ 2|1 - ν|(1 + B)(1 + 2B)`. -/
lemma cexp_m_bound {ν B : ℝ} {b : ℂ} (hb : ‖b‖ ≤ B) :
    ‖2 * (1 - (ν : ℂ)) * (1 - b) * (1 - 2 * b)‖ ≤ 2 * |1 - ν| * (1 + B) * (1 + 2 * B) := by
  have h1 : ‖(1 : ℂ) - ν‖ = |1 - ν| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖(1 : ℂ) - b‖ ≤ 1 + B := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have h3 : ‖(1 : ℂ) - 2 * b‖ ≤ 1 + 2 * B := (norm_sub_le _ _).trans (by
    rw [norm_one, norm_mul]; norm_num; linarith)
  rw [norm_mul, norm_mul, norm_mul, h1]
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this]
  have hB : 0 ≤ B := (norm_nonneg _).trans hb
  have := abs_nonneg (1 - ν)
  gcongr

set_option maxHeartbeats 4000000 in
/-- **Lemma `lowv4:outer`, equation `(lowv4:cexp)`.** For `b` in a compact set with `b ≠ 0`
and `Re b > -1` and `0 ≤ μ ≤ μ₀`, the exact outer coefficient satisfies
`|a²c_out(2ab) - 2(1 - ν)(1 - b)(1 - 2b)| ≤ C/a + μ` for `a ≥ A₀`. -/
theorem lowv4_cexp {ν μ₀ : ℝ} (hν : 0 < ν) (hμ₀ : 0 ≤ μ₀) {Kb : Set ℂ} (hK : IsCompact Kb)
    (hK0 : ∀ b ∈ Kb, b ≠ 0) (hKre : ∀ b ∈ Kb, -1 < b.re) :
    ∃ A₀ C : ℝ, 0 < A₀ ∧ ∀ a, A₀ ≤ a → ∀ b ∈ Kb, ∀ μ ∈ Icc 0 μ₀,
      (serSol ν a 0 (2 * a * b - a - μ) 1 ≠ 0 ∧ serSol 1 a 0 (2 * a * b - a) 1 ≠ 0 ∧
        2 * a * b - a ∈ lowDisc 1 a 1 ∧
        serSol1 1 a 0 (2 * a * b - a) 1 / serSol 1 a 0 (2 * a * b - a) 1 -
          recU1 a (2 * a * b - a) ≠ 0) ∧
      ‖(a : ℂ) ^ 2 * cOut a ν μ (2 * a * b) - 2 * (1 - ν) * (1 - b) * (1 - 2 * b)‖ ≤
        C / a + μ := by
  -- the margin `ρ` and the enlarged compact set `K'`
  have hpos : ∀ b ∈ Kb, 0 < min ‖b‖ (b.re + 1) := fun b hb =>
    lt_min (norm_pos_iff.mpr (hK0 b hb)) (by linarith [hKre b hb])
  obtain ⟨ρ₀, hρ₀, hρ₀b⟩ := hK.exists_forall_le'
    ((continuous_norm.min (Complex.continuous_re.add continuous_const)).continuousOn) hpos
  set ρ := ρ₀ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  set K' := cthickening ρ Kb with hK'def
  have hK'c : IsCompact K' := hK.cthickening
  have hK'mem : ∀ b' ∈ K', ∃ b ∈ Kb, dist b' b ≤ ρ := by
    intro b' hb'
    rw [hK'def, cthickening_eq_biUnion_closedBall Kb hρ.le, hK.isClosed.closure_eq] at hb'
    simp only [mem_iUnion, mem_closedBall] at hb'
    obtain ⟨b, hb, hd⟩ := hb'
    exact ⟨b, hb, hd⟩
  have hK'0 : ∀ b' ∈ K', b' ≠ 0 := by
    intro b' hb' h0
    obtain ⟨b, hb, hd⟩ := hK'mem b' hb'
    have h1 := hρ₀b b hb
    have h2 : ‖b‖ ≤ ρ := by rw [h0, dist_comm, dist_zero_right] at hd; exact hd
    have h3 : ρ₀ ≤ ‖b‖ := h1.trans (min_le_left _ _)
    linarith
  have hK're : ∀ b' ∈ K', -1 < b'.re := by
    intro b' hb'
    obtain ⟨b, hb, hd⟩ := hK'mem b' hb'
    have h1 : ρ₀ ≤ b.re + 1 := (hρ₀b b hb).trans (min_le_right _ _)
    have h2 : |b'.re - b.re| ≤ ρ := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact hd)
    have := (abs_le.mp h2).1
    linarith
  have hKK' : Kb ⊆ K' := self_subset_cthickening Kb
  -- bounds and expansions
  obtain ⟨B₀, hB₀⟩ := hK'c.exists_bound_of_continuousOn (f := fun b : ℂ => b) continuousOn_id
  set B := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ b ∈ K', ‖b‖ ≤ B := fun b hb => (hB₀ b hb).trans (le_max_left _ _)
  obtain ⟨Aν, Cν₀, hAν, hVν⟩ := lowv4_Vexp hν hK'c hK'0 hK're
  obtain ⟨A1, C1₀, hA1, hV1⟩ := lowv4_Vexp one_pos hK'c hK'0 hK're
  set Cν := max Cν₀ 0 with hCνdef
  set C1 := max C1₀ 0 with hC1def
  have hCν : 0 ≤ Cν := le_max_right _ _
  have hC1 : 0 ≤ C1 := le_max_right _ _
  set CU := 528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1) with hCU
  have hCU0 : 0 ≤ CU := by positivity
  set C2 := 4 * B + 1 + (C1 + 2 * (1 + B) * (1 + 2 * B) + CU) with hC2
  have hC20 : 0 ≤ C2 := by positivity
  set CN := Cν + C1 + ν * μ₀ * (3 + 4 * B + μ₀) with hCN
  have hCN0 : 0 ≤ CN := by positivity
  set Mm := 2 * |1 - ν| * (1 + B) * (1 + 2 * B) + μ₀ with hMm
  have hMm0 : 0 ≤ Mm := by positivity
  set A₀ := max (max (max Aν A1) (max 800 (128 * (2 * B + 1))))
    (max (μ₀ / (2 * ρ) + 1) (2 * C2 + 1)) with hA₀
  have k1 : max (max Aν A1) (max 800 (128 * (2 * B + 1))) ≤ A₀ := le_max_left _ _
  have k2 : max (μ₀ / (2 * ρ) + 1) (2 * C2 + 1) ≤ A₀ := le_max_right _ _
  have hA800 : (800 : ℝ) ≤ A₀ :=
    (le_max_left (800 : ℝ) (128 * (2 * B + 1))).trans ((le_max_right _ _).trans k1)
  refine ⟨A₀, 2 * (CN + Mm * C2), lt_of_lt_of_le (by norm_num) hA800, ?_⟩
  intro a ha b hb μ hμ
  have haν : Aν ≤ a := (le_max_left Aν A1).trans ((le_max_left _ _).trans (k1.trans ha))
  have ha1 : A1 ≤ a := (le_max_right Aν A1).trans ((le_max_left _ _).trans (k1.trans ha))
  have ha800 : (800 : ℝ) ≤ a := hA800.trans ha
  have haB : 128 * (2 * B + 1) ≤ a :=
    (le_max_right (800 : ℝ) (128 * (2 * B + 1))).trans ((le_max_right _ _).trans (k1.trans ha))
  have haρ : μ₀ / (2 * ρ) + 1 ≤ a := (le_max_left _ (2 * C2 + 1)).trans (k2.trans ha)
  have haC2 : 2 * C2 + 1 ≤ a := (le_max_right (μ₀ / (2 * ρ) + 1) _).trans (k2.trans ha)
  have ha0 : 0 < a := by linarith
  have ha1' : 1 ≤ a := by linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hbK' := hKK' hb
  have hbB := hB b hbK'
  -- the shifted parameter
  set bμ : ℂ := b - μ / (2 * a) with hbμ
  have hbμK' : bμ ∈ K' := by
    apply mem_cthickening_of_dist_le bμ b ρ Kb hb
    rw [hbμ, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have : ‖(μ : ℂ) / (2 * a)‖ = μ / (2 * a) := by
      rw [show ((μ : ℂ) / (2 * a)) = ((μ / (2 * a) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := hμ.1; positivity)]
    rw [this, div_le_iff₀ (by positivity)]
    have h1 : μ₀ ≤ 2 * ρ * a := by
      have := haρ
      rw [div_add_one (by positivity), div_le_iff₀ (by positivity)] at this
      nlinarith
    nlinarith [hμ.2]
  -- the even expansions at `x = 1`
  obtain ⟨hνne, hνexp⟩ := hVν a haν bμ hbμK' 1 (by norm_num)
  obtain ⟨h1ne, h1exp⟩ := hV1 a ha1 b hbK' 1 (by norm_num)
  have hshift : 2 * (a : ℂ) * bμ - a = 2 * a * b - a - μ := by
    rw [hbμ]; field_simp; ring
  rw [hshift] at hνne hνexp
  simp only [one_pow, mul_one] at hνexp h1exp
  -- the thermal value
  have hU := recUlow_thermal hbB ha800 haB
  rw [← recU1_eq_recUlow] at hU
  -- numerator and denominator
  set Vν := serSol1 ν a 0 (2 * a * b - a - μ) 1 / serSol ν a 0 (2 * a * b - a - μ) 1 with hVνd
  set V1 := serSol1 1 a 0 (2 * a * b - a) 1 / serSol 1 a 0 (2 * a * b - a) 1 with hV1d
  set U := recU1 a (2 * a * b - a) with hUd
  have hcout : cOut a ν μ (2 * a * b) = (Vν - V1) / (V1 - U) := by
    unfold cOut
    rfl
  set m : ℂ := 2 * (1 - ν) * (1 - b) * (1 - 2 * b) with hm
  set m' : ℂ := m - μ with hm'
  have hN : ‖(Vν - V1) - m' / a‖ ≤ CN / a ^ 2 := by
    have e : (Vν - V1) - m' / a =
        (Vν - ((2 * bμ - 1) - 2 * ν * (1 - bμ) * (1 - 2 * bμ) / a)) -
          (V1 - ((2 * b - 1) - 2 * 1 * (1 - b) * (1 - 2 * b) / a)) +
          ((2 * bμ - 1) - 2 * ν * (1 - bμ) * (1 - 2 * bμ) / a -
            ((2 * b - 1) - 2 * 1 * (1 - b) * (1 - 2 * b) / a) - (m - μ) / a) := by
      rw [hm']; ring
    have hbr_eq : (2 * bμ - 1) - 2 * ν * (1 - bμ) * (1 - 2 * bμ) / a -
        ((2 * b - 1) - 2 * 1 * (1 - b) * (1 - 2 * b) / a) - (m - μ) / a =
        -((ν : ℂ) * μ * (3 - 4 * b + μ / a)) / (a : ℂ) ^ 2 := by
      rw [hbμ, hm]; exact cexp_shift_algebra ha0.ne'
    rw [e, hbr_eq]
    have hbr : ‖-((ν : ℂ) * μ * (3 - 4 * b + μ / a)) / (a : ℂ) ^ 2‖ ≤
        ν * μ₀ * (3 + 4 * B + μ₀) / a ^ 2 := by
      rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0,
        norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hν, abs_of_nonneg hμ.1]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h3 : ‖(3 : ℂ) - 4 * b + μ / a‖ ≤ 3 + 4 * B + μ₀ := by
        calc ‖(3 : ℂ) - 4 * b + μ / a‖ ≤ ‖(3 : ℂ) - 4 * b‖ + ‖(μ : ℂ) / a‖ := norm_add_le _ _
          _ ≤ (3 + 4 * B) + μ₀ := by
              gcongr
              · calc ‖(3 : ℂ) - 4 * b‖ ≤ ‖(3 : ℂ)‖ + ‖4 * b‖ := norm_sub_le _ _
                  _ ≤ 3 + 4 * B := by
                      rw [norm_mul]; norm_num; linarith
              · rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                  Real.norm_eq_abs, abs_of_nonneg hμ.1, abs_of_pos ha0]
                calc μ / a ≤ μ / 1 := div_le_div_of_nonneg_left hμ.1 one_pos ha1'
                  _ ≤ μ₀ := by rw [div_one]; exact hμ.2
          _ = 3 + 4 * B + μ₀ := by ring
      exact mul_le_mul (mul_le_mul_of_nonneg_left hμ.2 hν.le) h3 (norm_nonneg _) (by positivity)
    have hνe : ‖Vν - ((2 * bμ - 1) - 2 * ν * (1 - bμ) * (1 - 2 * bμ) / a)‖ ≤ Cν / a ^ 2 := by
      have k : ‖Vν - ((2 * bμ - 1) - 2 * ν * (1 - bμ) * (1 - 2 * bμ) / a)‖ ≤ Cν₀ / a ^ 2 := by
        convert hνexp using 3
        push_cast
        ring
      exact k.trans (by gcongr; exact le_max_left _ _)
    have h1e : ‖V1 - ((2 * b - 1) - 2 * 1 * (1 - b) * (1 - 2 * b) / a)‖ ≤ C1 / a ^ 2 := by
      have k : ‖V1 - ((2 * b - 1) - 2 * 1 * (1 - b) * (1 - 2 * b) / a)‖ ≤ C1₀ / a ^ 2 := by
        convert h1exp using 3
        push_cast
        ring
      exact k.trans (by gcongr; exact le_max_left _ _)
    calc _ ≤ ‖Vν - ((2 * bμ - 1) - 2 * ν * (1 - bμ) * (1 - 2 * bμ) / a) -
          (V1 - ((2 * b - 1) - 2 * 1 * (1 - b) * (1 - 2 * b) / a))‖ +
          ‖-((ν : ℂ) * μ * (3 - 4 * b + μ / a)) / (a : ℂ) ^ 2‖ := norm_add_le _ _
      _ ≤ (Cν / a ^ 2 + C1 / a ^ 2) + ν * μ₀ * (3 + 4 * B + μ₀) / a ^ 2 := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add hνe h1e)
      _ = CN / a ^ 2 := by rw [hCN]; ring
  have hD : ‖(V1 - U) - a‖ ≤ C2 := by
    have e : (V1 - U) - a = (V1 - ((2 * b - 1) - 2 * 1 * (1 - b) * (1 - 2 * b) / a)) -
        2 * 1 * (1 - b) * (1 - 2 * b) / a + (4 * b - 1) - (U + a + 2 * b) := by ring
    rw [e]
    have h1e : ‖V1 - ((2 * b - 1) - 2 * 1 * (1 - b) * (1 - 2 * b) / a)‖ ≤ C1 := by
      have k : ‖V1 - ((2 * b - 1) - 2 * 1 * (1 - b) * (1 - 2 * b) / a)‖ ≤ C1₀ / a ^ 2 := by
        convert h1exp using 3
        push_cast
        ring
      calc _ ≤ C1₀ / a ^ 2 := k
        _ ≤ C1 / a ^ 2 := by gcongr; exact le_max_left _ _
        _ ≤ C1 / 1 := by
            apply div_le_div_of_nonneg_left hC1 one_pos
            nlinarith
        _ = C1 := div_one _
    have h2e : ‖2 * 1 * (1 - b) * (1 - 2 * b) / (a : ℂ)‖ ≤ 2 * (1 + B) * (1 + 2 * B) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      have hm1 := cexp_m_bound (ν := 0) hbB
      simp only [Complex.ofReal_zero, sub_zero, abs_one, mul_one] at hm1
      calc ‖2 * 1 * (1 - b) * (1 - 2 * b)‖ / a ≤ ‖2 * 1 * (1 - b) * (1 - 2 * b)‖ / 1 := by
            apply div_le_div_of_nonneg_left (norm_nonneg _) one_pos ha1'
        _ ≤ 2 * (1 + B) * (1 + 2 * B) := by
            rw [div_one]
            calc ‖2 * 1 * (1 - b) * (1 - 2 * b)‖ = ‖2 * (1 - b) * (1 - 2 * b)‖ := by ring_nf
              _ ≤ _ := hm1
    have h3e : ‖4 * b - 1‖ ≤ 4 * B + 1 := by
      calc ‖4 * b - 1‖ ≤ ‖4 * b‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 4 * B + 1 := by rw [norm_mul, norm_one]; norm_num; linarith
    have h4e : ‖U + a + 2 * b‖ ≤ CU := by
      calc ‖U + a + 2 * b‖ ≤ CU / a := hU
        _ ≤ CU / 1 := div_le_div_of_nonneg_left hCU0 one_pos ha1'
        _ = CU := div_one _
    calc _ ≤ ‖V1 - ((2 * b - 1) - 2 * 1 * (1 - b) * (1 - 2 * b) / a) -
          2 * 1 * (1 - b) * (1 - 2 * b) / a + (4 * b - 1)‖ + ‖U + a + 2 * b‖ := norm_sub_le _ _
      _ ≤ (‖V1 - ((2 * b - 1) - 2 * 1 * (1 - b) * (1 - 2 * b) / a)‖ +
          ‖2 * 1 * (1 - b) * (1 - 2 * b) / (a : ℂ)‖ + ‖4 * b - 1‖) + ‖U + a + 2 * b‖ := by
          gcongr
          exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ (C1 + 2 * (1 + B) * (1 + 2 * B) + (4 * B + 1)) + CU := by gcongr
      _ = C2 := by rw [hC2]; ring
  have hC2a : C2 ≤ a / 2 := by linarith
  have hD0 : V1 - U ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0] at hD
    linarith
  have hdisc : 2 * (a : ℂ) * b - a ∈ lowDisc 1 a 1 := by
    show 32 * 1 * ‖2 * (a : ℂ) * b - a‖ < (a * 1) ^ 2
    have h1 : ‖2 * (a : ℂ) * b - a‖ ≤ a * (2 * B + 1) := by
      calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = 2 * a * ‖b‖ + a := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
            norm_num
        _ ≤ a * (2 * B + 1) := by nlinarith
    have h2 : 32 * (2 * B + 1) < a := by linarith
    nlinarith
  refine ⟨⟨hνne, h1ne, hdisc, hD0⟩, ?_⟩
  have hlead := cout_leading ha0 hN hD hC2a
  have hm'b : ‖m'‖ ≤ Mm := by
    rw [hm', hMm]
    calc ‖m - μ‖ ≤ ‖m‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * |1 - ν| * (1 + B) * (1 + 2 * B) + μ₀ := by
          gcongr
          · exact cexp_m_bound hbB
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ.1]; exact hμ.2
  rw [hcout]
  have e2 : (a : ℂ) ^ 2 * ((Vν - V1) / (V1 - U)) - m =
      ((a : ℂ) ^ 2 * (Vν - V1) / (V1 - U) - m') - μ := by rw [hm']; ring
  rw [e2]
  calc _ ≤ ‖(a : ℂ) ^ 2 * (Vν - V1) / (V1 - U) - m'‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 * (CN + ‖m'‖ * C2) / a + μ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ.1]
        gcongr
    _ ≤ 2 * (CN + Mm * C2) / a + μ := by gcongr

/-- The outer coefficient is holomorphic where its two even solutions and its denominator do not
vanish and the thermal parameter lies in the low disc. -/
theorem cOut_differentiableAt {a ν μ : ℝ} {z : ℂ} (ha : 200 ≤ a) (hν : 0 < ν)
    (hdisc : z - a ∈ lowDisc 1 a 1) (h1 : serSol ν a 0 (z - a - μ) 1 ≠ 0)
    (h2 : serSol 1 a 0 (z - a) 1 ≠ 0)
    (h3 : serSol1 1 a 0 (z - a) 1 / serSol 1 a 0 (z - a) 1 - recU1 a (z - a) ≠ 0) :
    DifferentiableAt ℂ (cOut a ν μ) z := by
  have ha0 : 0 < a := by linarith
  have hs : ∀ (d : ℝ) (hd : 0 < d) (w : ℂ), DifferentiableAt ℂ (fun z : ℂ => z - w) z :=
    fun _ _ w => differentiableAt_id.sub_const w
  have hG : ∀ (d : ℝ), 0 < d → ∀ w : ℂ,
      DifferentiableAt ℂ (fun z : ℂ => serSol d a 0 (z - w) 1) z ∧
      DifferentiableAt ℂ (fun z : ℂ => serSol1 d a 0 (z - w) 1) z := by
    intro d hd w
    exact ⟨(serSol_differentiable hd a (by norm_num) 1 _).comp z (hs d hd w),
      (serSol1_differentiable hd a (by norm_num) 1 _).comp z (hs d hd w)⟩
  obtain ⟨hGν, hG1ν⟩ := hG ν hν ((a : ℂ) + μ)
  obtain ⟨hG1, hG11⟩ := hG 1 one_pos (a : ℂ)
  have hU : DifferentiableAt ℂ (fun z : ℂ => recU1 a (z - a)) z := by
    have hfun : (fun z : ℂ => recU1 a (z - a)) = fun z => recUlow 1 a 1 (z - a) := by
      funext z; exact recU1_eq_recUlow a (z - a)
    rw [hfun]
    have hd := (recUlow_differentiableOn (d := 1) (a := a) ha0 one_pos one_pos
      (by norm_num; linarith)).differentiableAt
      ((lowDisc_isOpen 1 a 1).mem_nhds hdisc)
    have hc := hd.comp z ((differentiableAt_id (𝕜 := ℂ) (x := z)).sub_const (a : ℂ))
    exact hc
  have hN : DifferentiableAt ℂ (fun z : ℂ => serSol1 ν a 0 (z - a - μ) 1 / serSol ν a 0 (z - a - μ) 1 -
      serSol1 1 a 0 (z - a) 1 / serSol 1 a 0 (z - a) 1) z := by
    have k1 : DifferentiableAt ℂ (fun z : ℂ => serSol1 ν a 0 (z - a - μ) 1) z := by
      have := hG1ν; simp only [show ∀ z : ℂ, z - ((a : ℂ) + μ) = z - a - μ from fun z => by ring]
        at this; exact this
    have k2 : DifferentiableAt ℂ (fun z : ℂ => serSol ν a 0 (z - a - μ) 1) z := by
      have := hGν; simp only [show ∀ z : ℂ, z - ((a : ℂ) + μ) = z - a - μ from fun z => by ring]
        at this; exact this
    exact (k1.div k2 h1).sub (hG11.div hG1 h2)
  have hD : DifferentiableAt ℂ (fun z : ℂ => serSol1 1 a 0 (z - a) 1 / serSol 1 a 0 (z - a) 1 -
      recU1 a (z - a)) z := (hG11.div hG1 h2).sub hU
  unfold cOut
  exact hN.div hD h3

set_option maxHeartbeats 2000000 in
/-- **Lemma `lowv4:outer`: the remainder is holomorphic on a neighbourhood.** For `b` in a
compact set with `b ≠ 0`, `Re b > -1` there are an open set `U ⊇ Kb` and `A₀` such that for
`a ≥ A₀`, `0 ≤ μ ≤ μ₀` the map `b ↦ a²c_out(2ab)` is holomorphic on `U`, and on `Kb` it is within
`C/a + μ` of `2(1 - ν)(1 - b)(1 - 2b)`. -/
theorem lowv4_cexp_holomorphic {ν μ₀ : ℝ} (hν : 0 < ν) (hμ₀ : 0 ≤ μ₀) {Kb : Set ℂ}
    (hK : IsCompact Kb) (hK0 : ∀ b ∈ Kb, b ≠ 0) (hKre : ∀ b ∈ Kb, -1 < b.re) :
    ∃ U : Set ℂ, IsOpen U ∧ Kb ⊆ U ∧ ∃ A₀ C : ℝ, 0 < A₀ ∧ ∀ a, A₀ ≤ a → ∀ μ ∈ Icc 0 μ₀,
      DifferentiableOn ℂ (fun b => (a : ℂ) ^ 2 * cOut a ν μ (2 * a * b)) U ∧
      ∀ b ∈ Kb, ‖(a : ℂ) ^ 2 * cOut a ν μ (2 * a * b) - 2 * (1 - ν) * (1 - b) * (1 - 2 * b)‖ ≤
        C / a + μ := by
  have hpos : ∀ b ∈ Kb, 0 < min ‖b‖ (b.re + 1) := fun b hb =>
    lt_min (norm_pos_iff.mpr (hK0 b hb)) (by linarith [hKre b hb])
  obtain ⟨ρ₀, hρ₀, hρ₀b⟩ := hK.exists_forall_le'
    ((continuous_norm.min (Complex.continuous_re.add continuous_const)).continuousOn) hpos
  set ρ := ρ₀ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  set K₂ := cthickening ρ Kb with hK₂
  have hK₂c : IsCompact K₂ := hK.cthickening
  have hK₂mem : ∀ b' ∈ K₂, ∃ b ∈ Kb, dist b' b ≤ ρ := by
    intro b' hb'
    rw [hK₂, cthickening_eq_biUnion_closedBall Kb hρ.le, hK.isClosed.closure_eq] at hb'
    simp only [mem_iUnion, mem_closedBall] at hb'
    obtain ⟨b, hb, hd⟩ := hb'
    exact ⟨b, hb, hd⟩
  have hK₂0 : ∀ b' ∈ K₂, b' ≠ 0 := by
    intro b' hb' h0
    obtain ⟨b, hb, hd⟩ := hK₂mem b' hb'
    have h2 : ‖b‖ ≤ ρ := by rw [h0, dist_comm, dist_zero_right] at hd; exact hd
    have h3 : ρ₀ ≤ ‖b‖ := (hρ₀b b hb).trans (min_le_left _ _)
    linarith
  have hK₂re : ∀ b' ∈ K₂, -1 < b'.re := by
    intro b' hb'
    obtain ⟨b, hb, hd⟩ := hK₂mem b' hb'
    have h1 : ρ₀ ≤ b.re + 1 := (hρ₀b b hb).trans (min_le_right _ _)
    have h2 : |b'.re - b.re| ≤ ρ := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact hd)
    have := (abs_le.mp h2).1
    linarith
  obtain ⟨A₀, C, hA₀, hmain⟩ := lowv4_cexp hν hμ₀ hK₂c hK₂0 hK₂re
  refine ⟨thickening ρ Kb, isOpen_thickening, self_subset_thickening hρ Kb, max A₀ 200, C,
    lt_of_lt_of_le hA₀ (le_max_left _ _), ?_⟩
  intro a ha μ hμ
  have haA : A₀ ≤ a := le_trans (le_max_left _ _) ha
  have ha200 : (200 : ℝ) ≤ a := le_trans (le_max_right _ _) ha
  refine ⟨?_, fun b hb => (hmain a haA b (self_subset_cthickening Kb hb) μ hμ).2⟩
  intro b hb
  have hbK₂ : b ∈ K₂ := thickening_subset_cthickening ρ Kb hb
  obtain ⟨⟨h1, h2, hdisc, h3⟩, -⟩ := hmain a haA b hbK₂ μ hμ
  have hz : 2 * (a : ℂ) * b - a - μ = 2 * a * b - a - μ := rfl
  have hc := cOut_differentiableAt (z := 2 * a * b) (μ := μ) ha200 hν hdisc h1 h2 h3
  have hlin : DifferentiableAt ℂ (fun b : ℂ => 2 * (a : ℂ) * b) b :=
    (differentiableAt_id.const_mul _)
  exact ((hc.comp b hlin).const_mul ((a : ℂ) ^ 2)).differentiableWithinAt

end ThermoBlowup
