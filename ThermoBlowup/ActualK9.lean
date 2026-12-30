/-
Copyright (c) 2026. All rights reserved.

# Track A, File 9: Conditional Boosted Observations of the Actual Filtered Kernels (`depthobsv4:filtered`)

Instantiates **Corollary `depthobsv4:filtered`** (`paper.txt` lines 20465–20538; Track A Item 8)
unconditionally on the constructed family `hF : ColdFamily K K'` (under ONLY the paper's
scalar-validity hypotheses `depthobsv4:assumptions` on a measurable set `V`), using:
- the named canonical boosted multiplier `Actual.omegaStar` and its bounded multiplication operator
  `Actual.omegaStarOp : XSpace a →L[ℂ] XSpace a` (characterized a.e. by `omegaStarOp_ae`);
- the named canonical rate-`ϖ` reduced and full artificial filtered kernels
  `Actual.KprepRate`, `Actual.KprepFull`, `Actual.KburnRate`, `Actual.KburnFull` (`YSpace = Y₀ × ℂ²`)
  paired with the actual ambient physical field kernels `Actual.Wprep`, `Actual.WprepFull`,
  `Actual.Wburn`, `Actual.WburnFull` (`X2Space`), proving their exact Fourier-uniqueness
  compatibility `a^{-1/4} √E (W_X)_u = (K_Y)_{Y₀,2}` for every `t : ℝ`;
- the named static pinned central columns `χ_i = φ_i - (ℓ φ_i) F_a` (`Canon.phiS`, `Canon.phiA`,
  `Canon.pin`, `Actual.Fa`);
- `ObservationUpgrade.observation_upgrade` with `H = 3` and `Wave2.depthobsv4_filtered`.

Every existential binder is strictly a constant or proof (Rule 5 of `COMMON.md`).
-/
import ThermoBlowup.ActualK4
import ThermoBlowup.GaussianReserve
import ThermoBlowup.StripGrowth
import ThermoBlowup.Wave2_K6

open Real Complex MeasureTheory Set Filter Topology Metric Finset
open scoped ENNReal

namespace ThermoBlowup.Actual

/-! ### Section 0: Exact Law Remainder & Pointwise Observation Upgrade (`depthobsv4:scalar`, `:upgrade`) -/

section LawRemainderAndUpgrade

/-- The exact law remainder `Q_B(z) = B [(1 + z / (ρ B))^ρ - 1] - z` (`paper.txt` line 20337). -/
noncomputable def lawRem (ρ : ℕ) (B z : ℝ) : ℝ := B * ((1 + z / (ρ * B)) ^ ρ - 1) - z

/-- `κ_ρ = (1 - 1 / ρ)^ρ` (`paper.txt` line 20338). -/
noncomputable def kappaRho (ρ : ℕ) : ℝ := (1 - 1 / (ρ : ℝ)) ^ ρ

private lemma one_sub_inv_nonneg' {ρ : ℕ} (hρ : 1 ≤ ρ) : 0 ≤ 1 - 1 / (ρ : ℝ) := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  rw [sub_nonneg, div_le_one hρ0]
  exact_mod_cast hρ

private lemma kappaRho_lt_half' {ρ : ℕ} (hρ : 1 ≤ ρ) : kappaRho ρ < 1 / 2 := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  have h1 : 1 - 1 / (ρ : ℝ) < Real.exp (-1 / ρ) := by
    have := Real.add_one_lt_exp (show -1 / (ρ : ℝ) ≠ 0 from div_ne_zero (by norm_num) hρ0.ne')
    have e : -1 / (ρ : ℝ) + 1 = 1 - 1 / ρ := by ring
    linarith
  have hlt : kappaRho ρ < Real.exp (-1) := by
    calc kappaRho ρ = (1 - 1 / (ρ : ℝ)) ^ ρ := rfl
      _ < Real.exp (-1 / ρ) ^ ρ := pow_lt_pow_left₀ h1 (one_sub_inv_nonneg' hρ) (by omega)
      _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h2 : Real.exp (-1) < 1 / 2 := by
    have h : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
      _ < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) h
  exact hlt.trans h2

private lemma lawRem_chord' {ρ : ℕ} (hρ : 1 ≤ ρ) {B u : ℝ} (hB : 0 < B) (hu0 : 0 ≤ u) (huB : u ≤ B) :
    lawRem ρ B (-u) ≤ kappaRho ρ * u := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  have hs0 : 0 ≤ u / B := div_nonneg hu0 hB.le
  have hs1 : u / B ≤ 1 := (div_le_one hB).mpr huB
  have hconv := (convexOn_pow ρ).2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show 1 - 1 / (ρ : ℝ) ∈ Set.Ici 0 from one_sub_inv_nonneg' hρ)
    (show 0 ≤ 1 - u / B by linarith) hs0 (by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at hconv
  have e1 : 1 - u / B + u / B * (1 - 1 / (ρ : ℝ)) = 1 + -u / (ρ * B) := by field_simp; ring
  rw [e1] at hconv
  have h2 : B * ((1 + -u / (ρ * B)) ^ ρ - 1) ≤
      B * (1 - u / B + u / B * (1 - 1 / (ρ : ℝ)) ^ ρ - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hB.le
  have e2 : B * (1 - u / B + u / B * (1 - 1 / (ρ : ℝ)) ^ ρ - 1) =
      -u + (1 - 1 / (ρ : ℝ)) ^ ρ * u := by field_simp; ring
  unfold lawRem kappaRho; linarith

private lemma lawRem_le_sq' {ρ : ℕ} (hρ : 1 ≤ ρ) {B z : ℝ} (hB : 0 < B) (hz : |z| ≤ ρ * B) :
    lawRem ρ B z ≤ 2 ^ ρ * z ^ 2 / B := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  have htab : |z / (ρ * B)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ρ * B), div_le_one (by positivity)]; exact hz
  have h1add : ∀ t : ℝ, |t| ≤ 1 → (1 + t) ^ ρ - 1 - ρ * t ≤ (ρ : ℝ) ^ 2 * 2 ^ ρ * t ^ 2 := by
    intro t ht
    have hgeom : ∀ k : ℕ, (1 + t) ^ k - 1 = t * ∑ j ∈ range k, (1 + t) ^ j := fun k => by
      rw [← geom_sum_mul (1 + t) k]; ring
    have e : (1 + t) ^ ρ - 1 - ρ * t = t * ∑ k ∈ range ρ, ((1 + t) ^ k - 1) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub, hgeom ρ]; ring
    have e2 : (1 + t) ^ ρ - 1 - ρ * t = t ^ 2 * ∑ k ∈ range ρ, ∑ j ∈ range k, (1 + t) ^ j := by
      rw [e]; simp_rw [hgeom]; rw [← mul_sum]; ring
    rw [e2]
    have hpos : 0 ≤ 1 + t := by linarith [neg_abs_le t]
    have hle2 : 1 + t ≤ 2 := by linarith [le_abs_self t]
    have hsum : ∑ k ∈ range ρ, ∑ j ∈ range k, (1 + t) ^ j ≤ (ρ : ℝ) ^ 2 * 2 ^ ρ := by
      calc ∑ k ∈ range ρ, ∑ j ∈ range k, (1 + t) ^ j
          ≤ ∑ k ∈ range ρ, ∑ j ∈ range k, (2 : ℝ) ^ ρ :=
            sum_le_sum fun k hk => sum_le_sum fun j hj => by
              simp only [Finset.mem_range] at hk hj
              exact (pow_le_pow_left₀ hpos hle2 j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        _ = ∑ k ∈ range ρ, (k : ℝ) * 2 ^ ρ := by simp [sum_const, card_range]
        _ ≤ ∑ k ∈ range ρ, (ρ : ℝ) * 2 ^ ρ :=
            sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.mem_range.mp hk).le) (by positivity)
        _ = (ρ : ℝ) ^ 2 * 2 ^ ρ := by simp [sum_const, card_range]; ring
    exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg t)).trans_eq (by ring)
  have h := h1add (z / (ρ * B)) htab
  have hBt : B * (ρ * (z / (ρ * B))) = z := by field_simp
  calc lawRem ρ B z = B * ((1 + z / (ρ * B)) ^ ρ - 1 - ρ * (z / (ρ * B))) := by
        unfold lawRem; linear_combination hBt
    _ ≤ B * ((ρ : ℝ) ^ 2 * 2 ^ ρ * (z / (ρ * B)) ^ 2) := mul_le_mul_of_nonneg_left h hB.le
    _ = 2 ^ ρ * z ^ 2 / B := by field_simp

private lemma depthobs_scalar' {ρ : ℕ} (hρ : 2 ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C θ : ℝ, 0 < θ ∧ ∀ B A d : ℝ, 0 < B → 0 ≤ d → -B ≤ A - d → |A| ≤ θ * B →
      lawRem ρ B (A - d) ≤ (kappaRho ρ + ε) * d + C * A ^ 2 / B := by
  have hρ1 : 1 ≤ ρ := by omega
  have hρR : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hκ0 : 0 ≤ kappaRho ρ := pow_nonneg (one_sub_inv_nonneg' hρ1) ρ
  set κ := kappaRho ρ
  set M := 1 + κ / ε
  have hM : 1 ≤ M := by have := div_nonneg hκ0 hε.le; linarith
  have hM0 : 0 < M := by linarith
  refine ⟨2 ^ ρ * M ^ 2, 1 / M, by positivity, fun B A d hB hd hz hA => ?_⟩
  have hAB : M * |A| ≤ B := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hM0] at hA; linarith
  have hAB' : |A| ≤ B := le_trans (le_mul_of_one_le_left (abs_nonneg A) hM) hAB
  have hρB : B ≤ ρ * B := le_mul_of_one_le_left hB.le hρR
  rcases le_or_gt 0 (A - d) with hpos | hneg
  · have hz1 : |A - d| ≤ |A| := by rw [abs_of_nonneg hpos]; linarith [le_abs_self A]
    have h := lawRem_le_sq' hρ1 hB (hz1.trans (hAB'.trans hρB))
    have hsq : (A - d) ^ 2 ≤ M ^ 2 * A ^ 2 := by
      have h1 : (A - d) ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs (A - d), ← sq_abs A]; exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
      have h2 : A ^ 2 ≤ M ^ 2 * A ^ 2 := le_mul_of_one_le_left (sq_nonneg A) (by nlinarith)
      linarith
    have h3 : 2 ^ ρ * (A - d) ^ 2 / B ≤ 2 ^ ρ * M ^ 2 * A ^ 2 / B := by
      apply div_le_div_of_nonneg_right _ hB.le
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ ρ); linarith
    have h4 : 0 ≤ (κ + ε) * d := mul_nonneg (by linarith) hd
    linarith
  · rcases le_or_gt (κ * |A| / ε) d with hdbig | hdsmall
    · have h := lawRem_chord' (u := d - A) hρ1 hB (by linarith) (by linarith)
      rw [show -(d - A) = A - d by ring] at h
      have h1 : κ * |A| ≤ ε * d := by rw [div_le_iff₀ hε] at hdbig; linarith
      have h2 : κ * (d - A) ≤ κ * d + κ * |A| := by have := neg_abs_le A; nlinarith
      have hCA : 0 ≤ 2 ^ ρ * M ^ 2 * A ^ 2 / B := by positivity
      nlinarith
    · have hz1 : |A - d| ≤ M * |A| := by
        rw [abs_of_neg hneg]
        have h1 : d < κ * |A| / ε := hdsmall
        have h2 : κ * |A| / ε = κ / ε * |A| := by ring
        have := neg_abs_le A
        nlinarith
      have h := lawRem_le_sq' hρ1 hB (hz1.trans (hAB.trans hρB))
      have hsq : (A - d) ^ 2 ≤ M ^ 2 * A ^ 2 := by
        rw [← sq_abs (A - d), ← sq_abs A, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
      have h3 : 2 ^ ρ * (A - d) ^ 2 / B ≤ 2 ^ ρ * M ^ 2 * A ^ 2 / B := by
        apply div_le_div_of_nonneg_right _ hB.le
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ ρ); linarith
      have h4 : 0 ≤ (κ + ε) * d := mul_nonneg (by linarith) hd
      linarith

private lemma exp_half_dominates' (K s : ℝ) : ∀ᶠ a in atTop, K * (1 + a) ^ s ≤ Real.exp (a / 2) := by
  obtain ⟨a₀, _, h⟩ := exists_rpow_le_exp (K := K * 2 ^ s * Real.exp (1 / 2)) (s := s) one_pos
  filter_upwards [eventually_ge_atTop (2 * a₀ - 1), eventually_ge_atTop (1 : ℝ)] with a ha ha1
  have h1 := h ((1 + a) / 2) (by linarith)
  have e1 : (1 + a) ^ s = 2 ^ s * ((1 + a) / 2) ^ s := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]; congr 1; ring
  have e2 : Real.exp (a / 2) = Real.exp ((1 + a) / 2) * Real.exp (-(1 / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  have he' : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; norm_num
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(1 / 2))).le
  have e3 : K * 2 ^ s * Real.exp (1 / 2) * ((1 + a) / 2) ^ s * Real.exp (-(1 / 2)) =
      K * (2 ^ s * ((1 + a) / 2) ^ s) := by
    calc _ = K * (2 ^ s * ((1 + a) / 2) ^ s) * (Real.exp (1 / 2) * Real.exp (-(1 / 2))) := by ring
      _ = K * (2 ^ s * ((1 + a) / 2) ^ s) := by rw [he', mul_one]
  rw [e3, one_mul] at h2; exact h2

private lemma dominates_of_exp_le' {P : ℝ → ℝ}
    (hPlow : ∃ K m : ℝ, 0 < K ∧ ∀ᶠ a in atTop, Real.exp (a / 2) ≤ K * (1 + a) ^ m * P a) :
    ∀ K' k : ℝ, ∀ᶠ a in atTop, K' * (1 + a) ^ k ≤ P a := by
  obtain ⟨K, m, hK, hP⟩ := hPlow
  intro K' k
  filter_upwards [hP, exp_half_dominates' (K' * K) (k + m), eventually_ge_atTop (0 : ℝ)]
    with a h1 h2 ha
  have hpos : 0 < K * (1 + a) ^ m := mul_pos hK (Real.rpow_pos_of_pos (by linarith) _)
  have e : K' * K * (1 + a) ^ (k + m) = K' * (1 + a) ^ k * (K * (1 + a) ^ m) := by
    rw [Real.rpow_add (by linarith)]; ring
  rw [e] at h2
  exact le_of_mul_le_mul_right (by linarith [h2.trans h1]) hpos

private lemma one_add_pow_le_exp' {ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) (j : ℕ) :
    (1 + d) ^ j ≤ (1 + j / ε) ^ j * Real.exp (ε * d) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; rw [pow_zero, pow_zero, one_mul]; exact Real.one_le_exp (by positivity)
  · have h1 : 1 + d ≤ (1 + j / ε) * Real.exp (ε / j * d) := by
      have h2 := Real.add_one_le_exp (ε / j * d)
      have h4 : 1 + d ≤ (1 + j / ε) * (ε / j * d + 1) := by
        have e : (1 + j / ε) * (ε / j * d + 1) = 1 + d + j / ε + ε / j * d := by field_simp; ring
        rw [e]
        have hjε : 0 ≤ (j : ℝ) / ε := by positivity
        have hεj : 0 ≤ ε / j * d := by positivity
        linarith
      exact h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc (1 + d) ^ j ≤ ((1 + j / ε) * Real.exp (ε / j * d)) ^ j := pow_le_pow_left₀ (by linarith) h1 j
      _ = (1 + j / ε) ^ j * Real.exp (ε * d) := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp

set_option maxHeartbeats 1000000 in
private theorem observation_upgrade' {ρ : ℕ} (hρ : 2 ≤ ρ) (j : ℕ) {c₀ K₀ m₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hK₀ : 0 ≤ K₀) {B P Δ : ℝ → ℝ}
    (hB : ∀ K k : ℝ, ∀ᶠ a in atTop, K * (1 + a) ^ k ≤ B a)
    (hPlow : ∃ K m : ℝ, 0 < K ∧ ∀ᶠ a in atTop, Real.exp (a / 2) ≤ K * (1 + a) ^ m * P a)
    (hPup : ∃ K m : ℝ, 0 < K ∧ ∀ᶠ a in atTop, P a ≤ K * (1 + a) ^ m * Real.exp (a / 2))
    (hΔ : Tendsto Δ atTop (𝓝 0)) (hΔlog : Tendsto (fun a => Δ a * Real.log (P a)) atTop (𝓝 0))
    {H : ℝ} (hH : 0 < H) :
    ∃ K m : ℝ, 0 ≤ K ∧ ∀ᶠ a in atTop, ∀ d A wf : ℝ, 0 ≤ d → -B a ≤ A - d →
      |A| ≤ K₀ * (1 + a) ^ m₀ → Real.exp (wf / 2) ≤ K₀ * (1 + a) ^ m₀ * P a →
      √(Real.exp (wf - d)) * Real.exp (lawRem ρ (B a) (A - d)) * (1 + d) ^ j * Real.exp (c₀ * Δ a * d) ≤
        K * (1 + a) ^ m * √(Real.exp (wf - d)) + P a ^ (-H) := by
  have hρ1 : 1 ≤ ρ := by omega
  have hκ : kappaRho ρ < 1 / 2 := kappaRho_lt_half' hρ1
  set ε := (1 / 2 - kappaRho ρ) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨C₁, θ, hθ, hscalar⟩ := depthobs_scalar' hρ hε0
  set M := 1 + (j : ℝ) / ε
  set AH := (H + 2) / ε with hAH
  have hAH0 : 0 < AH := by positivity
  obtain ⟨KP, mP, hKP, hPup'⟩ := hPup
  set CL := |Real.log KP| + |mP| + 1 with hCL
  have hCL0 : 0 < CL := by positivity
  set m' := max m₀ 1
  refine ⟨Real.exp 2 * (1 + AH * CL) ^ j, (j : ℝ), by positivity, ?_⟩
  have hPdom := dominates_of_exp_le' hPlow
  have E4 : ∀ᶠ a in atTop, c₀ * |Δ a| ≤ ε := by
    have h : Tendsto (fun a => c₀ * |Δ a|) atTop (𝓝 (c₀ * |0|)) := (hΔ.abs).const_mul c₀
    rw [abs_zero, mul_zero] at h; exact h.eventually (ge_mem_nhds hε0)
  have E7 : ∀ᶠ a in atTop, Real.log (P a) ≤ CL * (1 + a) := by
    filter_upwards [hPup', hPdom 1 0, eventually_ge_atTop (0 : ℝ)] with a h1 h2 ha
    simp only [Real.rpow_zero, mul_one] at h2
    have hP0 : 0 < P a := by linarith
    have hl := Real.log_le_log hP0 h1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hKP.ne' (by positivity),
      Real.log_exp, Real.log_rpow (by linarith)] at hl
    have hlog1 : Real.log (1 + a) ≤ a := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + a); linarith
    have hlog0 : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
    have h3 : mP * Real.log (1 + a) ≤ |mP| * a :=
      (mul_le_mul_of_nonneg_right (le_abs_self mP) hlog0).trans
        (mul_le_mul_of_nonneg_left hlog1 (abs_nonneg _))
    have t1 : Real.log KP ≤ |Real.log KP| * (1 + a) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
    have t2 : |mP| * a ≤ |mP| * (1 + a) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    rw [hCL]; linarith
  have E9 : ∀ᶠ a in atTop, c₀ * AH * |Δ a * Real.log (P a)| ≤ 1 := by
    have h : Tendsto (fun a => c₀ * AH * |Δ a * Real.log (P a)|) atTop (𝓝 (c₀ * AH * |0|)) :=
      (hΔlog.abs).const_mul (c₀ * AH)
    rw [abs_zero, mul_zero] at h; exact h.eventually (ge_mem_nhds one_pos)
  filter_upwards [hB 1 0, hB (K₀ / θ) m₀, hB (max C₁ 0 * K₀ ^ 2) (2 * m₀), E4,
    hPdom (Real.exp 1 * M ^ j * K₀) m₀, hPdom 1 0, E7,
    hB (2 ^ ρ * (K₀ + AH * CL) ^ 2) (2 * m'), hB ((K₀ + AH * CL) / ρ) m', E9,
    eventually_ge_atTop (0 : ℝ)] with a h1 h2 h3 h4 h5 h6 h7 h8 h8' h9 ha0
  intro d A wf hd hz hA hw
  simp only [Real.rpow_zero, mul_one] at h1 h6
  have ha1 : 1 ≤ 1 + a := by linarith
  have hB0 : 0 < B a := by linarith
  have hP0 : 0 < P a := by linarith
  have hlogP0 : 0 ≤ Real.log (P a) := Real.log_nonneg h6
  set N₀ := K₀ * (1 + a) ^ m₀ with hN₀
  set S := √(Real.exp (wf - d)) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSe : S = Real.exp (wf / 2) * Real.exp (-d / 2) := by
    rw [hS, ← Real.exp_add]
    have hsq : Real.exp ((wf - d) / 2) ^ 2 = Real.exp (wf - d) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]; congr 1; ring
  have hNH0 : 0 ≤ Real.exp 2 * (1 + AH * CL) ^ j * (1 + a) ^ (j : ℝ) := by positivity
  by_cases hdeep : AH * Real.log (P a) < d
  · have hAθ : |A| ≤ θ * B a := by
      have : K₀ / θ * (1 + a) ^ m₀ = N₀ / θ := by rw [hN₀]; ring
      rw [this, div_le_iff₀ hθ] at h2; linarith
    have hQ := hscalar (B a) A d hB0 hd hz hAθ
    have hCA : C₁ * A ^ 2 / B a ≤ 1 := by
      rw [div_le_one hB0]
      have hA2 : A ^ 2 ≤ N₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
      have e : max C₁ 0 * K₀ ^ 2 * (1 + a) ^ (2 * m₀) = max C₁ 0 * N₀ ^ 2 := by
        rw [hN₀, mul_pow, ← Real.rpow_natCast ((1 + a) ^ m₀), ← Real.rpow_mul (by linarith)]
        push_cast; ring_nf
      rw [e] at h3
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hA2 (le_max_right _ _)).trans h3)
    have hQ' : lawRem ρ (B a) (A - d) ≤ (kappaRho ρ + ε) * d + 1 := by linarith
    have hpow : (1 + d) ^ j ≤ M ^ j * Real.exp (ε * d) := one_add_pow_le_exp' hε0 hd j
    have hΔd : c₀ * Δ a * d ≤ ε * d :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self _) hc₀).trans h4) hd
    have hdecay : Real.exp (-(ε * d)) ≤ P a ^ (-(H + 2)) := by
      rw [Real.rpow_def_of_pos hP0]; apply Real.exp_le_exp.mpr
      have : ε * (AH * Real.log (P a)) = (H + 2) * Real.log (P a) := by rw [hAH]; field_simp
      have h1' : ε * (AH * Real.log (P a)) ≤ ε * d := mul_le_mul_of_nonneg_left hdeep.le hε0.le
      linarith
    have hkey : S * Real.exp (lawRem ρ (B a) (A - d)) * (1 + d) ^ j * Real.exp (c₀ * Δ a * d) ≤
        Real.exp 1 * M ^ j * Real.exp (wf / 2) * Real.exp (-(ε * d)) := by
      have step : S * Real.exp (lawRem ρ (B a) (A - d)) * (1 + d) ^ j * Real.exp (c₀ * Δ a * d) ≤
          S * Real.exp ((kappaRho ρ + ε) * d + 1) * (M ^ j * Real.exp (ε * d)) * Real.exp (ε * d) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hQ') hS0)
          hpow (by positivity) (by positivity)) (Real.exp_le_exp.mpr hΔd) (Real.exp_pos _).le (by positivity)
      refine step.trans_eq ?_
      rw [hSe]
      have e1 : Real.exp (wf / 2) * Real.exp (-d / 2) * Real.exp ((kappaRho ρ + ε) * d + 1) *
          Real.exp (ε * d) * Real.exp (ε * d) =
          Real.exp (wf / 2 + -d / 2 + ((kappaRho ρ + ε) * d + 1) + ε * d + ε * d) := by simp only [Real.exp_add]
      have e2 : wf / 2 + -d / 2 + ((kappaRho ρ + ε) * d + 1) + ε * d + ε * d =
          1 + wf / 2 + -(ε * d) := by rw [hε]; ring
      calc Real.exp (wf / 2) * Real.exp (-d / 2) * Real.exp ((kappaRho ρ + ε) * d + 1) *
            (M ^ j * Real.exp (ε * d)) * Real.exp (ε * d)
          = M ^ j * (Real.exp (wf / 2) * Real.exp (-d / 2) * Real.exp ((kappaRho ρ + ε) * d + 1) *
              Real.exp (ε * d) * Real.exp (ε * d)) := by ring
        _ = M ^ j * Real.exp (1 + wf / 2 + -(ε * d)) := by rw [e1, e2]
        _ = Real.exp 1 * M ^ j * Real.exp (wf / 2) * Real.exp (-(ε * d)) := by rw [Real.exp_add, Real.exp_add]; ring
    calc S * Real.exp (lawRem ρ (B a) (A - d)) * (1 + d) ^ j * Real.exp (c₀ * Δ a * d)
        ≤ Real.exp 1 * M ^ j * Real.exp (wf / 2) * Real.exp (-(ε * d)) := hkey
      _ ≤ Real.exp 1 * M ^ j * (N₀ * P a) * P a ^ (-(H + 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity)) hdecay (Real.exp_pos _).le (by positivity)
      _ = Real.exp 1 * M ^ j * N₀ * (P a * P a ^ (-(H + 2))) := by ring
      _ = Real.exp 1 * M ^ j * N₀ * P a ^ (-(H + 1)) := by
          rw [show -(H + 1) = 1 + -(H + 2) by ring, Real.rpow_add hP0, Real.rpow_one]
      _ ≤ P a * P a ^ (-(H + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hP0 _).le
          have : Real.exp 1 * M ^ j * K₀ * (1 + a) ^ m₀ = Real.exp 1 * M ^ j * N₀ := by rw [hN₀]; ring
          rw [this] at h5; exact h5
      _ = P a ^ (-H) := by rw [show -H = 1 + -(H + 1) by ring, Real.rpow_add hP0, Real.rpow_one]
      _ ≤ Real.exp 2 * (1 + AH * CL) ^ j * (1 + a) ^ (j : ℝ) * S + P a ^ (-H) := by
          have := mul_nonneg hNH0 hS0; linarith
  · rw [not_lt] at hdeep
    have hpm : (1 + a) ^ m₀ ≤ (1 + a) ^ m' := Real.rpow_le_rpow_of_exponent_le ha1 (le_max_left _ _)
    have hp1 : 1 + a ≤ (1 + a) ^ m' := by
      calc 1 + a = (1 + a) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 + a) ^ m' := Real.rpow_le_rpow_of_exponent_le ha1 (le_max_right _ _)
    have hZ : |A - d| ≤ (K₀ + AH * CL) * (1 + a) ^ m' := by
      have t1 : |A - d| ≤ |A| + d := (abs_sub A d).trans_eq (by rw [abs_of_nonneg hd])
      have t2 : N₀ ≤ K₀ * (1 + a) ^ m' := mul_le_mul_of_nonneg_left hpm hK₀
      have t3 : d ≤ AH * CL * (1 + a) ^ m' := by
        calc d ≤ AH * Real.log (P a) := hdeep
          _ ≤ AH * (CL * (1 + a)) := mul_le_mul_of_nonneg_left h7 hAH0.le
          _ ≤ AH * (CL * (1 + a) ^ m') := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp1 hCL0.le) hAH0.le
          _ = AH * CL * (1 + a) ^ m' := by ring
      have t4 : (K₀ + AH * CL) * (1 + a) ^ m' = K₀ * (1 + a) ^ m' + AH * CL * (1 + a) ^ m' := by ring
      linarith
    have hZρ : |A - d| ≤ ρ * B a := by
      have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
      have : (K₀ + AH * CL) / ρ * (1 + a) ^ m' = (K₀ + AH * CL) * (1 + a) ^ m' / ρ := by ring
      rw [this, div_le_iff₀ hρ0] at h8'; linarith
    have hQ1 : lawRem ρ (B a) (A - d) ≤ 1 := by
      refine (lawRem_le_sq' hρ1 hB0 hZρ).trans ?_
      rw [div_le_one hB0]
      have hsq : (A - d) ^ 2 ≤ ((K₀ + AH * CL) * (1 + a) ^ m') ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hZ 2
      have e : 2 ^ ρ * (K₀ + AH * CL) ^ 2 * (1 + a) ^ (2 * m') =
          2 ^ ρ * ((K₀ + AH * CL) * (1 + a) ^ m') ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((1 + a) ^ m'), ← Real.rpow_mul (by linarith)]
        push_cast; ring_nf
      rw [e] at h8
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans h8
    have hpowd : (1 + d) ^ j ≤ (1 + AH * CL) ^ j * (1 + a) ^ (j : ℝ) := by
      rw [Real.rpow_natCast, ← mul_pow]; apply pow_le_pow_left₀ (by linarith)
      have : d ≤ AH * CL * (1 + a) :=
        hdeep.trans ((mul_le_mul_of_nonneg_left h7 hAH0.le).trans_eq (by ring))
      have t5 : 1 + AH * CL * (1 + a) ≤ (1 + AH * CL) * (1 + a) := by
        have := mul_pos hAH0 hCL0; nlinarith
      linarith
    have hΔd : c₀ * Δ a * d ≤ 1 := by
      have t1 : c₀ * Δ a * d ≤ c₀ * |Δ a| * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hc₀) hd
      have t2 : c₀ * |Δ a| * d ≤ c₀ * |Δ a| * (AH * Real.log (P a)) :=
        mul_le_mul_of_nonneg_left hdeep (by positivity)
      have t3 : c₀ * |Δ a| * (AH * Real.log (P a)) = c₀ * AH * |Δ a * Real.log (P a)| := by
        rw [abs_mul, abs_of_nonneg hlogP0]; ring
      linarith
    calc S * Real.exp (lawRem ρ (B a) (A - d)) * (1 + d) ^ j * Real.exp (c₀ * Δ a * d)
        ≤ S * Real.exp 1 * ((1 + AH * CL) ^ j * (1 + a) ^ (j : ℝ)) * Real.exp 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hQ1) hS0)
            hpowd (by positivity) (by positivity)) (Real.exp_le_exp.mpr hΔd) (Real.exp_pos _).le (by positivity)
      _ = Real.exp 2 * (1 + AH * CL) ^ j * (1 + a) ^ (j : ℝ) * S := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
      _ ≤ Real.exp 2 * (1 + AH * CL) ^ j * (1 + a) ^ (j : ℝ) * S + P a ^ (-H) := by
          have : 0 < P a ^ (-H) := Real.rpow_pos_of_pos hP0 _; linarith

end LawRemainderAndUpgrade

/-! ### Section 1: Named Boosted Multiplier, Rate-`ϖ` Reduced Kernels, and Boosted Norm -/

section Definitions

/-- Canonical boosted fuel multiplier `ω_* = 1_V √E exp(Q_B(A - d)) (1 + d)^j exp(c₀ Δ d)`
of Theorem `depthobsv4:upgrade` / Corollary `depthobsv4:filtered` (`paper.txt` lines 20395, 20470). -/
noncomputable def omegaStar (K K' : ℝ → ℝ → ℝ) (ν β : ℝ)
    (ρ j : ℕ) (c₀ : ℝ) (B Δ : ℝ → ℝ) (V : Set ℝ) (d A : ℝ → ℝ) (x : ℝ) : ℝ :=
  V.indicator (fun y => Real.sqrt ((prof K K' ν β).E y) *
    Real.exp (lawRem ρ (B (famA K K' ν β)) (A y - d y)) *
    (1 + d y) ^ j * Real.exp (c₀ * Δ (famA K K' ν β) * d y)) x

/-- Total bounded multiplication operator `ω_* : XSpace a →L[ℂ] XSpace a` realizing
multiplication by `Actual.omegaStar` whenever it is measurable and uniformly bounded
(and `0` otherwise). -/
noncomputable def omegaStarOp (K K' : ℝ → ℝ → ℝ) (ν β : ℝ)
    (ρ j : ℕ) (c₀ : ℝ) (B Δ : ℝ → ℝ) (V : Set ℝ) (d A : ℝ → ℝ) :
    XSpace (famA K K' ν β) →L[ℂ] XSpace (famA K K' ν β) := by
  classical
  let ω := omegaStar K K' ν β ρ j c₀ B Δ V d A
  exact if h : ∃ (hω : Measurable ω) (Kω : ℝ) (hKω0 : 0 ≤ Kω) (_ : ∀ x, |ω x| ≤ Kω), True
    then mulOp ω h.choose h.choose_spec.choose_spec.choose
      h.choose_spec.choose_spec.choose_spec.choose
    else 0

/-- Uniqueness / characterization of `Actual.omegaStarOp`: whenever `omegaStar` is measurable and
bounded by `Kω ≥ 0`, `omegaStarOp` equals `mulOp (omegaStar ...)`. -/
lemma omegaStarOp_eq_mulOp {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    {ρ j : ℕ} {c₀ : ℝ} {B Δ : ℝ → ℝ} {V : Set ℝ} {d A : ℝ → ℝ}
    (hω : Measurable (omegaStar K K' ν β ρ j c₀ B Δ V d A))
    {Kω : ℝ} (hKω0 : 0 ≤ Kω) (hωb : ∀ x, |omegaStar K K' ν β ρ j c₀ B Δ V d A x| ≤ Kω) :
    omegaStarOp K K' ν β ρ j c₀ B Δ V d A =
      mulOp (omegaStar K K' ν β ρ j c₀ B Δ V d A) hω hKω0 hωb := by
  classical
  have hex : ∃ (hω' : Measurable (omegaStar K K' ν β ρ j c₀ B Δ V d A))
      (Kω' : ℝ) (hKω0' : 0 ≤ Kω') (_ : ∀ x, |omegaStar K K' ν β ρ j c₀ B Δ V d A x| ≤ Kω'), True :=
    ⟨hω, Kω, hKω0, hωb, trivial⟩
  simp only [omegaStarOp, hex, ↓reduceDIte]
  ext1 u; apply Lp.ext
  filter_upwards [mulOp_ae _ hex.choose hex.choose_spec.choose_spec.choose
      hex.choose_spec.choose_spec.choose_spec.choose u,
    mulOp_ae _ hω hKω0 hωb u] with x h1 h2
  rw [h1, h2]

lemma omegaStarOp_ae {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    {ρ j : ℕ} {c₀ : ℝ} {B Δ : ℝ → ℝ} {V : Set ℝ} {d A : ℝ → ℝ}
    (hω : Measurable (omegaStar K K' ν β ρ j c₀ B Δ V d A))
    {Kω : ℝ} (hKω0 : 0 ≤ Kω) (hωb : ∀ x, |omegaStar K K' ν β ρ j c₀ B Δ V d A x| ≤ Kω)
    (u : XSpace (famA K K' ν β)) :
    ((omegaStarOp K K' ν β ρ j c₀ B Δ V d A u : XSpace (famA K K' ν β)) : ℝ → ℂ) =ᵐ[ouMeasure (famA K K' ν β)]
      fun x => (omegaStar K K' ν β ρ j c₀ B Δ V d A x : ℂ) * u x := by
  rw [omegaStarOp_eq_mulOp hω hKω0 hωb]
  exact mulOp_ae _ hω hKω0 hωb u

/-- Canonical reduced prepared filtered kernel at arbitrary admissible filter rate `ϖ`
(`K_{prep,ϖ} = 𝓕⁻¹[𝓜_{prep,ϖ}(i·)]`). -/
noncomputable def KprepRate (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ]
      YSpace (famA K K' ν β) (famP K K' ν β) M :=
  invFourierCont (fun η => Mprep K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))

/-- Canonical reduced burning filtered kernel at arbitrary admissible filter rate `ϖ`
(`K_{burn,ϖ} = 𝓕⁻¹[𝓜_{burn,ϖ}(i·)]`). -/
noncomputable def KburnRate (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → XSpace (famA K K' ν β) →L[ℂ] YSpace (famA K K' ν β) (famP K K' ν β) M :=
  invFourierCont (fun η => Mburn K K' ν β M ω ϖ ((η : ℂ) * I))

/-- Product sum norm `‖K‖_{U → 𝒴_*} = ‖W_loc‖ + ‖ω_* W_u‖_X + ‖(k, v)‖_{ℂ²}` of Corollary
`depthobsv4:filtered` (`paper.txt` lines 20471–20476), evaluated on a coupled `(K_Y, W_X)` kernel
pair whose `Y₀ × ℂ²` and ambient `X²` realizations agree. -/
noncomputable def obsBoostKernelNorm {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {a P M : ℝ} (ωOp : XSpace a →L[ℂ] XSpace a)
    (KY : U →L[ℂ] YSpace a P M) (WX : U →L[ℂ] X2Space a) : ℝ :=
  ‖((ContinuousLinearMap.fst ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
      (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp KY‖ +
  ‖(ωOp.comp (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a))).comp WX‖ +
  ‖(ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)).comp KY‖

end Definitions

/-! ### Section 2: Helper Lemmas (Measurability, `Pstar` Bounds, Rate Transfer, Fuel Compatibility) -/

section Helpers

private lemma measurable_omegaStar {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    {ρ j : ℕ} {c₀ : ℝ} {B Δ : ℝ → ℝ} {V : Set ℝ} {d A : ℝ → ℝ}
    (hV : MeasurableSet V) (hd : Measurable d) (hA : Measurable A) :
    Measurable (omegaStar K K' ν β ρ j c₀ B Δ V d A) := by
  unfold omegaStar lawRem
  refine Measurable.indicator ?_ hV
  have hE : Measurable (fun y => Real.sqrt ((prof K K' ν β).E y)) := (prof K K' ν β).hE.sqrt
  have h1 : Measurable (fun y => A y - d y) := hA.sub hd
  have h2 : Measurable (fun y => Real.exp (B (famA K K' ν β) *
      ((1 + (A y - d y) / ((ρ : ℝ) * B (famA K K' ν β))) ^ ρ - 1) - (A y - d y))) := by
    have hpow : Measurable (fun y => (1 + (A y - d y) / ((ρ : ℝ) * B (famA K K' ν β))) ^ ρ) :=
      (measurable_const.add (h1.div_const _)).pow_const ρ
    exact ((measurable_const.mul (hpow.sub measurable_const)).sub h1).exp
  have h3 : Measurable (fun y => (1 + d y) ^ j) := (measurable_const.add hd).pow_const j
  have h4 : Measurable (fun y => Real.exp (c₀ * Δ (famA K K' ν β) * d y)) :=
    (measurable_const.mul hd).exp
  exact ((hE.mul h2).mul h3).mul h4

private lemma Pstar_hPlow :
    ∃ K m : ℝ, 0 < K ∧ ∀ᶠ a in atTop, Real.exp (a / 2) ≤ K * (1 + a) ^ m * Pstar a := by
  refine ⟨1, 0, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  simp only [Real.rpow_zero, mul_one, one_mul]
  have h1 : (1 : ℝ) ≤ √a := Real.one_le_sqrt.mpr ha
  calc Real.exp (a / 2) = 1 * Real.exp (a / 2) := (one_mul _).symm
    _ ≤ √a * Real.exp (a / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ Pstar a := (Pstar_bounds ha).1

private lemma Pstar_hPup :
    ∃ K m : ℝ, 0 < K ∧ ∀ᶠ a in atTop, Pstar a ≤ K * (1 + a) ^ m * Real.exp (a / 2) := by
  refine ⟨4, 1, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  rw [Real.rpow_one]
  have h1 : √a ≤ 1 + a := by
    have hsq : √a ≤ a := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    linarith
  calc Pstar a ≤ 4 * √a * Real.exp (a / 2) := (Pstar_bounds ha).2
    _ ≤ 4 * (1 + a) * Real.exp (a / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (Real.exp_pos _).le

private lemma prof_SE_eq_mulOp {a : ℝ} (Pr : CoupledProfile) :
    (Pr.SE.op : XSpace a →L[ℂ] XSpace a) =
      mulOp (fun x => Real.sqrt (Pr.E x)) Pr.hE.sqrt (Real.sqrt_nonneg Pr.KE)
        (fun x => by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt (Pr.hEb x)) := by
  ext1 u; apply Lp.ext
  filter_upwards [Pr.SE.op_ae u, mulOp_ae (fun x => Real.sqrt (Pr.E x)) Pr.hE.sqrt
      (Real.sqrt_nonneg Pr.KE)
      (fun x => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (Pr.hEb x)) u]
    with x h1 h2
  rw [h1, h2]; rfl

/-- Fourier compatibility: whenever `Uobs (iη)` and `FaY0` agree with `toY0` of `RQ (iη)` and `Fa`
(and for full artificial kernels, `PiCenY0` agrees with `toY0` of `PiCen`), the weighted fuel
component `snd ∘ fst ∘ K_Y t` equals `a^{-1/4} • SE.op ∘ fst ∘ W_X t` for EVERY `t : ℝ`. -/
private lemma kernel_fuel_compat {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {a P M : ℝ} (_ha : 0 < a) (Pr : CoupledProfile)
    {M_Y : ℝ → U →L[ℂ] YSpace a P M} {K_Y : ℝ → U →L[ℂ] YSpace a P M}
    {M_X : ℝ → U →L[ℂ] X2Space a} {W_X : ℝ → U →L[ℂ] X2Space a}
    (hKY : IsInvFourierCont M_Y K_Y) (hWX : IsInvFourierCont M_X W_X)
    (hpt : ∀ η : ℝ, ∀ u : U,
      ((M_Y η u).1).2 = ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • Pr.SE.op (M_X η u).1) :
    ∀ t : ℝ,
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        (Pr.SE.op.comp ((ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)).comp (W_X t))) =
      ((ContinuousLinearMap.snd ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
        (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp (K_Y t) := by
  let L_Y : (YSpace a P M) →L[ℂ] (XSpace a) :=
    (ContinuousLinearMap.snd ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
      (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))
  let L_X : (X2Space a) →L[ℂ] (XSpace a) :=
    ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
      (Pr.SE.op.comp (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)))
  have h1 := isInvFourierCont_comp_clm ((ContinuousLinearMap.compL ℂ U _ _) L_Y) hKY
  have h2 := isInvFourierCont_comp_clm ((ContinuousLinearMap.compL ℂ U _ _) L_X) hWX
  have hM_eq : (fun η => ((ContinuousLinearMap.compL ℂ U _ _) L_X) (M_X η)) =
      fun η => ((ContinuousLinearMap.compL ℂ U _ _) L_Y) (M_Y η) := by
    funext η; refine ContinuousLinearMap.ext fun u => ?_
    change ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • Pr.SE.op (M_X η u).1 = ((M_Y η u).1).2
    exact (hpt η u).symm
  rw [hM_eq] at h2
  have hK_eq : (fun t => L_X.comp (W_X t)) = fun t => L_Y.comp (K_Y t) :=
    (invFourierCont_eq_of_spec h2).symm.trans (invFourierCont_eq_of_spec h1)
  intro t
  have ht := congrFun hK_eq t
  simpa only [L_X, L_Y, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc] using ht

/-- Downward monotonicity of weighted exponential moments when `0 < c₁ ≤ c₂`. -/
private lemma moment_mono_rate {E : Type*} [NormedAddCommGroup E]
    {a c₁ c₂ B : ℝ} {q : ℕ} {f : ℝ → E}
    (ha : 0 < a) (hc12 : c₁ ≤ c₂)
    (hmeas : AEStronglyMeasurable f volume)
    (hint : Integrable (fun t => |t| ^ q * Real.exp (c₂ * a * |t|) * ‖f t‖) volume)
    (hbd : ∫ t, |t| ^ q * Real.exp (c₂ * a * |t|) * ‖f t‖ ≤ B) :
    Integrable (fun t => |t| ^ q * Real.exp (c₁ * a * |t|) * ‖f t‖) volume ∧
    ∫ t, |t| ^ q * Real.exp (c₁ * a * |t|) * ‖f t‖ ≤ B := by
  have hpt : ∀ t : ℝ, |t| ^ q * Real.exp (c₁ * a * |t|) * ‖f t‖ ≤
      |t| ^ q * Real.exp (c₂ * a * |t|) * ‖f t‖ := fun t => by
    have hexp : Real.exp (c₁ * a * |t|) ≤ Real.exp (c₂ * a * |t|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc12 ha.le) (abs_nonneg t))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (norm_nonneg _)
  have hint1 : Integrable (fun t => |t| ^ q * Real.exp (c₁ * a * |t|) * ‖f t‖) volume := by
    refine hint.mono' ((((continuous_abs.pow q).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable).mul
      hmeas.norm) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt t
  exact ⟨hint1, (integral_mono hint1 hint hpt).trans hbd⟩

/-- Component moment bounds extracted from a `YSpace a P M`-valued kernel `K_Y` and compatible
ambient `X2Space a`-valued kernel `W_X` (`a^{-1/4} √E ∘ fst ∘ W_X = snd ∘ fst ∘ K_Y`). -/
private lemma split_YSpace_moments {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {a P M c B_Y : ℝ} (ha : 0 < a) (Pr : CoupledProfile)
    {K_Y : ℝ → U →L[ℂ] YSpace a P M} {W_X : ℝ → U →L[ℂ] X2Space a}
    (hKY_meas : AEStronglyMeasurable K_Y volume)
    (hcompat : ∀ t : ℝ,
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        (Pr.SE.op.comp ((ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)).comp (W_X t))) =
      ((ContinuousLinearMap.snd ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
        (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp (K_Y t))
    {q : ℕ}
    (hKY_int : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_Y t‖) volume)
    (hKY_bd : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_Y t‖ ≤ B_Y) :
    let K_loc : ℝ → U →L[ℂ] BurnRows.ObsSpace P M := fun t =>
      ((ContinuousLinearMap.fst ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
        (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp (K_Y t)
    let K_kv : ℝ → U →L[ℂ] (ℂ × ℂ) := fun t =>
      (ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)).comp (K_Y t)
    let K_u : ℝ → U →L[ℂ] XSpace a := fun t =>
      (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)).comp (W_X t)
    let sE_op : XSpace a →L[ℂ] XSpace a :=
      mulOp (fun x => Real.sqrt (Pr.E x)) Pr.hE.sqrt (Real.sqrt_nonneg Pr.KE)
        (fun x => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (Pr.hEb x))
    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_loc t‖) volume ∧
    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_kv t‖) volume ∧
    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖sE_op.comp (K_u t)‖) volume ∧
    ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_loc t‖ ≤ B_Y ∧
    ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_kv t‖ ≤ B_Y ∧
    a ^ (-(1 : ℝ) / 4) * ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖sE_op.comp (K_u t)‖ ≤ B_Y := by
  intro K_loc K_kv K_u sE_op
  let pLoc : YSpace a P M →L[ℂ] BurnRows.ObsSpace P M :=
    (ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _)
  let pSE : YSpace a P M →L[ℂ] XSpace a :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _)
  let pKV : YSpace a P M →L[ℂ] (ℂ × ℂ) := ContinuousLinearMap.snd ℂ _ _
  have hpLoc_n : ‖(ContinuousLinearMap.compL ℂ U _ _) pLoc‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u => ?_
    exact ((norm_fst_le _).trans (norm_fst_le _)).trans (T.le_opNorm u)
  have hpKV_n : ‖(ContinuousLinearMap.compL ℂ U _ _) pKV‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u => ?_
    exact (norm_snd_le _).trans (T.le_opNorm u)
  have hpSE_n : ‖(ContinuousLinearMap.compL ℂ U _ _) pSE‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u => ?_
    exact ((norm_snd_le _).trans (norm_fst_le _)).trans (T.le_opNorm u)
  have hLoc_m := moment_comp_clm_le ((ContinuousLinearMap.compL ℂ U _ _) pLoc) hpLoc_n hKY_int hKY_bd hKY_meas
  have hKV_m := moment_comp_clm_le ((ContinuousLinearMap.compL ℂ U _ _) pKV) hpKV_n hKY_int hKY_bd hKY_meas
  have hSE_m := moment_comp_clm_le ((ContinuousLinearMap.compL ℂ U _ _) pSE) hpSE_n hKY_int hKY_bd hKY_meas
  rw [one_mul] at hLoc_m hKV_m hSE_m
  have hsE_eq : ∀ t, ‖pSE.comp (K_Y t)‖ = a ^ (-(1 : ℝ) / 4) * ‖sE_op.comp (K_u t)‖ := fun t => by
    have h1 := (hcompat t).symm
    change pSE.comp (K_Y t) = ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Pr.SE.op.comp (K_u t)) at h1
    rw [h1, prof_SE_eq_mulOp (a := a) Pr, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ha.le _)]
    congr 2; ring
  have ha14_pos : 0 < a ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos ha _
  have ha_cancel : a ^ ((1 : ℝ) / 4) * a ^ (-(1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add ha]; norm_num
  have hSE_int : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖sE_op.comp (K_u t)‖) volume := by
    have h1 := hSE_m.1.const_mul (a ^ ((1 : ℝ) / 4))
    refine h1.congr (Eventually.of_forall fun t => ?_)
    change a ^ ((1 : ℝ) / 4) * (|t| ^ q * Real.exp (c * a * |t|) * ‖pSE.comp (K_Y t)‖) = _
    rw [hsE_eq t]
    calc a ^ ((1 : ℝ) / 4) * (|t| ^ q * Real.exp (c * a * |t|) * (a ^ (-(1 : ℝ) / 4) * ‖sE_op.comp (K_u t)‖))
        = (a ^ ((1 : ℝ) / 4) * a ^ (-(1 : ℝ) / 4)) * (|t| ^ q * Real.exp (c * a * |t|) * ‖sE_op.comp (K_u t)‖) := by ring
      _ = |t| ^ q * Real.exp (c * a * |t|) * ‖sE_op.comp (K_u t)‖ := by rw [ha_cancel, one_mul]
  have hSE_bd : a ^ (-(1 : ℝ) / 4) * ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖sE_op.comp (K_u t)‖ ≤ B_Y := by
    rw [← integral_const_mul]
    have heq : (fun t => a ^ (-(1 : ℝ) / 4) * (|t| ^ q * Real.exp (c * a * |t|) * ‖sE_op.comp (K_u t)‖)) =
        fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖pSE.comp (K_Y t)‖ := by
      funext t; rw [hsE_eq t]; ring
    rw [heq]; exact hSE_m.2
  exact ⟨hLoc_m.1, hKV_m.1, hSE_int, hLoc_m.2, hKV_m.2, hSE_bd⟩

set_option maxHeartbeats 1200000 in
/-- Rate transfer for the reduced filtered kernels `KprepRate` and `KburnRate` from `ϖ = P` to any
admissible rate `ϖ ∈ [c₁ P, c₂ P]` (`ϖ ≥ 2a`), via `fullArt_triple_basis_free` with `C_χ = 0`,
`C_pin = 0` (`paper.txt` line 20505). -/
private lemma reduced_rate_transfer {K K' : ℝ → ℝ → ℝ} {ν β M H J Kg : ℝ} {ω : ℝ → ℝ}
    {b c c₁ c₂ N : ℝ} (_ha : 0 < famA K K' ν β) (hP0 : 0 < famP K K' ν β)
    (ha1 : 1 ≤ famA K K' ν β) (hP1 : 1 ≤ famP K K' ν β)
    (hc0 : 0 < c) (hcb : c < b) (hb : b ≤ 1 / 4) (hc₁ : 0 < c₁)
    (hN1 : 1 ≤ N) (hFa : ‖FaY0 K K' ν β M‖ ≤ N * famP K K' ν β)
    (hKp_c : IsInvFourierCont (fun η => Mprep K K' ν β M H J Kg ω (famP K K' ν β) ((η : ℂ) * I))
      (Kprep K K' ν β M H J Kg ω))
    (hKb_c : IsInvFourierCont (fun η => Mburn K K' ν β M ω (famP K K' ν β) ((η : ℂ) * I))
      (Kburn K K' ν β M ω))
    (hpt_red : ∀ t : ℝ, t ≠ 0 →
      |t| * Real.exp (b * famA K K' ν β * |t|) * ‖Kprep K K' ν β M H J Kg ω t‖ ≤ N / famP K K' ν β ∧
      |t| * Real.exp (b * famA K K' ν β * |t|) * ‖Kburn K K' ν β M ω t‖ ≤ N)
    (hmom_red : ∀ q : ℕ,
      let Bq := N * (q.factorial : ℝ) / (b - c) ^ q
      Integrable (fun t => |t| ^ q * Real.exp (c * famA K K' ν β * |t|) *
        ‖Kprep K K' ν β M H J Kg ω t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * famA K K' ν β * |t|) * ‖Kprep K K' ν β M H J Kg ω t‖ ≤
        Bq / (famP K K' ν β * famA K K' ν β ^ q) ∧
      Integrable (fun t => |t| ^ q * Real.exp (c * famA K K' ν β * |t|) *
        ‖Kburn K K' ν β M ω t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * famA K K' ν β * |t|) * ‖Kburn K K' ν β M ω t‖ ≤
        Bq / famA K K' ν β ^ q)
    {ϖ : ℝ} (hϖa : 2 * famA K K' ν β ≤ ϖ) (hϖ1 : c₁ * famP K K' ν β ≤ ϖ)
    (hϖ2 : ϖ ≤ c₂ * famP K K' ν β) :
    let a := famA K K' ν β
    let P := famP K K' ν β
    let M_q : ℕ → ℝ := fun q => (1 / (b - c)) ^ q
    let C_m : ℕ → ℝ := fun q =>
      (3 + (c₂ + 1) + 2 ^ (q + 2) * (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) +
        (1 + 2 / c₁ + 4) / (1 - c) ^ (q + 1) + (4 / c₁ + 4 + 4 / c₁)) *
        (q.factorial : ℝ) * M_q q
    IsInvFourierCont (fun η => Mprep K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
      (KprepRate K K' ν β M H J Kg ω ϖ) ∧
    IsInvFourierCont (fun η => Mburn K K' ν β M ω ϖ ((η : ℂ) * I))
      (KburnRate K K' ν β M ω ϖ) ∧
    ∀ q : ℕ,
      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
        ‖KprepRate K K' ν β M H J Kg ω ϖ t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KprepRate K K' ν β M H J Kg ω ϖ t‖ ≤
        C_m q * (1 + a) * N ^ 2 / (P * a ^ q) ∧
      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
        ‖KburnRate K K' ν β M ω ϖ t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KburnRate K K' ν β M ω ϖ t‖ ≤
        C_m q * (1 + a) * N ^ 2 / a ^ q := by
  let a := famA K K' ν β
  let P := famP K K' ν β
  have hbc0 : 0 < b - c := by linarith
  have hbc1 : b - c ≤ 1 := by linarith
  let M_q : ℕ → ℝ := fun q => (1 / (b - c)) ^ q
  have hMq0 : M_q 0 = 1 := pow_zero _
  have hMq1 : ∀ q, 1 ≤ M_q q := fun q => one_le_pow₀ ((one_le_div hbc0).mpr hbc1)
  let projW : YSpace a P M →L[ℂ] Y0Space a P M := ContinuousLinearMap.fst ℂ _ _
  let projKV : YSpace a P M →L[ℂ] (ℂ × ℂ) := ContinuousLinearMap.snd ℂ _ _
  let projK : YSpace a P M →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp projKV
  let projV : YSpace a P M →L[ℂ] ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp projKV
  -- Prepared branch (`C_χ = 0`, `C_pin = 0`, `D_in = 1 / P`, `D_pin = 1 / P`)
  let K_pW := fun t => projW.comp (Kprep K K' ν β M H J Kg ω t)
  let K_pk := fun t => projK.comp (Kprep K K' ν β M H J Kg ω t)
  let K_pv := fun t => projV.comp (Kprep K K' ν β M H J Kg ω t)
  have hKp_n : ∀ t, ‖K_pW t‖ ≤ ‖Kprep K K' ν β M H J Kg ω t‖ ∧
      ‖K_pk t‖ ≤ ‖Kprep K K' ν β M H J Kg ω t‖ ∧ ‖K_pv t‖ ≤ ‖Kprep K K' ν β M H J Kg ω t‖ := fun t =>
    ⟨ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
        (norm_fst_le _).trans (ContinuousLinearMap.le_opNorm _ v),
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
        ((norm_fst_le _).trans (norm_snd_le _)).trans (ContinuousLinearMap.le_opNorm _ v),
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
        ((norm_snd_le _).trans (norm_snd_le _)).trans (ContinuousLinearMap.le_opNorm _ v)⟩
  let M_Up : ℝ → GSpace a P H J Kg →L[ℂ] Y0Space a P M :=
    fun η => (Uobs K K' ν β M ((η : ℂ) * I)).comp (embG K K' ν β H J Kg)
  let M_pp : ℝ → GSpace a P H J Kg →L[ℂ] ℂ :=
    fun η => (pinM K K' ν β M ω ((η : ℂ) * I)).comp (embG K K' ν β H J Kg)
  have hKpW_c : IsInvFourierCont (fun η : ℝ => M_Up η -
      (((P : ℂ) / ((η : ℂ) * I + (P : ℂ))) • M_pp η).smulRight (FaY0 K K' ν β M)) K_pW := by
    have h0 := isInvFourierCont_comp_clm ((ContinuousLinearMap.compL ℂ _ _ _) projW) hKp_c
    have heq : (fun η : ℝ => ((ContinuousLinearMap.compL ℂ _ _ _) projW)
        (Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I))) =
        fun η : ℝ => M_Up η - (((P : ℂ) / ((η : ℂ) * I + (P : ℂ))) • M_pp η).smulRight (FaY0 K K' ν β M) := by
      funext η; refine ContinuousLinearMap.ext fun v => ?_
      simp [Mprep, Mord, WM, kM, projW, M_Up, M_pp, ContinuousLinearMap.smulRight_apply]
    rwa [heq] at h0
  have hKpk_c : IsInvFourierCont (fun η : ℝ =>
      ((P : ℂ) / ((η : ℂ) * I + (P : ℂ))) • M_pp η) K_pk := by
    have h0 := isInvFourierCont_comp_clm ((ContinuousLinearMap.compL ℂ _ _ _) projK) hKp_c
    have heq : (fun η : ℝ => ((ContinuousLinearMap.compL ℂ _ _ _) projK)
        (Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I))) =
        fun η : ℝ => ((P : ℂ) / ((η : ℂ) * I + (P : ℂ))) • M_pp η := by
      funext η; refine ContinuousLinearMap.ext fun v => ?_
      simp [Mprep, Mord, kM, projK, projKV, M_pp]
    rwa [heq] at h0
  have hKpv_c : IsInvFourierCont (fun η : ℝ =>
      (((η : ℂ) * I) * (P : ℂ) / ((η : ℂ) * I + (P : ℂ))) • M_pp η) K_pv := by
    have h0 := isInvFourierCont_comp_clm ((ContinuousLinearMap.compL ℂ _ _ _) projV) hKp_c
    have heq : (fun η : ℝ => ((ContinuousLinearMap.compL ℂ _ _ _) projV)
        (Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I))) =
        fun η : ℝ => (((η : ℂ) * I) * (P : ℂ) / ((η : ℂ) * I + (P : ℂ))) • M_pp η := by
      funext η; refine ContinuousLinearMap.ext fun v => ?_
      simp [Mprep, Mord, vM, projV, projKV, M_pp]
    rwa [heq] at h0
  have hprep_tr := fullArt_triple_basis_free (M_q := M_q)
    ha1 hP1 hc0 hcb hb hc₁ hϖa hϖ1 hϖ2 hN1 (by positivity : 0 ≤ 1 / P)
    (by positivity : 0 ≤ 1 / P) le_rfl hMq0 hMq1 hFa
    (0 : GSpace a P H J Kg →L[ℂ] Y0Space a P M) (0 : GSpace a P H J Kg →L[ℂ] ℂ)
    (by simp; positivity) (by simp; positivity)
    M_Up M_pp K_pW K_pk K_pv hKpW_c hKpk_c hKpv_c
    (fun q => by
      have hmq := hmom_red q
      have hwt_m : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)) volume :=
        ((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
      have hbd_eq : N * (q.factorial : ℝ) / (b - c) ^ q / (P * a ^ q) =
          N * (q.factorial : ℝ) * M_q q * (1 / P) / a ^ q := by
        dsimp only [M_q]; rw [div_pow, one_pow]; field_simp [hbc0.ne', hP0.ne', (by linarith : (0 : ℝ) < a).ne']
      have hWi : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pW t‖) volume :=
        hmq.1.mono' (hwt_m.mul (((ContinuousLinearMap.compL ℂ _ _ _) projW).continuous.comp_aestronglyMeasurable
          hKp_c.1.aestronglyMeasurable).norm)
          (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hKp_n t).1 (by positivity))
      have hki : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pk t‖) volume :=
        hmq.1.mono' (hwt_m.mul (((ContinuousLinearMap.compL ℂ _ _ _) projK).continuous.comp_aestronglyMeasurable
          hKp_c.1.aestronglyMeasurable).norm)
          (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hKp_n t).2.1 (by positivity))
      have hvi : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pv t‖) volume :=
        hmq.1.mono' (hwt_m.mul (((ContinuousLinearMap.compL ℂ _ _ _) projV).continuous.comp_aestronglyMeasurable
          hKp_c.1.aestronglyMeasurable).norm)
          (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hKp_n t).2.2 (by positivity))
      exact ⟨hWi, hki, hvi,
        (integral_mono hWi hmq.1 fun t => mul_le_mul_of_nonneg_left (hKp_n t).1 (by positivity)).trans (hmq.2.1.trans_eq hbd_eq),
        (integral_mono hki hmq.1 fun t => mul_le_mul_of_nonneg_left (hKp_n t).2.1 (by positivity)).trans (hmq.2.1.trans_eq hbd_eq),
        (integral_mono hvi hmq.1 fun t => mul_le_mul_of_nonneg_left (hKp_n t).2.2 (by positivity)).trans (hmq.2.1.trans_eq hbd_eq)⟩)
    (fun t ht => by
      have hb' := (hpt_red t ht).1.trans_eq (show N / P = N * (1 / P) by ring)
      exact ⟨(mul_le_mul_of_nonneg_left (hKp_n t).1 (by positivity)).trans hb',
        (mul_le_mul_of_nonneg_left (hKp_n t).2.1 (by positivity)).trans hb',
        (mul_le_mul_of_nonneg_left (hKp_n t).2.2 (by positivity)).trans hb'⟩)
  have hMp_eq : (fun η : ℝ =>
      ((((M_Up η + ((η : ℂ) * I + (a : ℂ))⁻¹ •
            ((0 : GSpace a P H J Kg →L[ℂ] Y0Space a P M) +
              (0 : GSpace a P H J Kg →L[ℂ] ℂ).smulRight (FaY0 K K' ν β M))) -
        (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
          (M_pp η + ((η : ℂ) * I + (a : ℂ))⁻¹ • (0 : GSpace a P H J Kg →L[ℂ] ℂ))).smulRight
          (FaY0 K K' ν β M)).prod
       ((((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
          (M_pp η + ((η : ℂ) * I + (a : ℂ))⁻¹ • (0 : GSpace a P H J Kg →L[ℂ] ℂ))).prod
        ((((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
          (M_pp η + ((η : ℂ) * I + (a : ℂ))⁻¹ • (0 : GSpace a P H J Kg →L[ℂ] ℂ))))))) =
      fun η : ℝ => Mprep K K' ν β M H J Kg ω ϖ ((η : ℂ) * I) := by
    funext η; refine ContinuousLinearMap.ext fun v => Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [Mprep, Mord, WM, kM, vM, M_Up, M_pp, ContinuousLinearMap.smulRight_apply]
  dsimp only at hprep_tr
  rw [hMp_eq] at hprep_tr
  change IsInvFourierCont _ (KprepRate K K' ν β M H J Kg ω ϖ) ∧ _ at hprep_tr
  -- Burning branch (`C_χ = 0`, `C_pin = 0`, `D_in = 1`, `D_pin = 1 / P`)
  let K_bW := fun t => projW.comp (Kburn K K' ν β M ω t)
  let K_bk := fun t => projK.comp (Kburn K K' ν β M ω t)
  let K_bv := fun t => projV.comp (Kburn K K' ν β M ω t)
  have hKb_n : ∀ t, ‖K_bW t‖ ≤ ‖Kburn K K' ν β M ω t‖ ∧
      ‖K_bk t‖ ≤ ‖Kburn K K' ν β M ω t‖ ∧ ‖K_bv t‖ ≤ ‖Kburn K K' ν β M ω t‖ := fun t =>
    ⟨ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
        (norm_fst_le _).trans (ContinuousLinearMap.le_opNorm _ h),
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
        ((norm_fst_le _).trans (norm_snd_le _)).trans (ContinuousLinearMap.le_opNorm _ h),
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
        ((norm_snd_le _).trans (norm_snd_le _)).trans (ContinuousLinearMap.le_opNorm _ h)⟩
  let M_Ub : ℝ → XSpace a →L[ℂ] Y0Space a P M :=
    fun η => (Uobs K K' ν β M ((η : ℂ) * I)).comp (burnOp K K' ν β)
  let M_pb : ℝ → XSpace a →L[ℂ] ℂ :=
    fun η => (pinM K K' ν β M ω ((η : ℂ) * I)).comp (burnOp K K' ν β)
  have hKbW_c : IsInvFourierCont (fun η : ℝ => M_Ub η -
      (((P : ℂ) / ((η : ℂ) * I + (P : ℂ))) • M_pb η).smulRight (FaY0 K K' ν β M)) K_bW := by
    have h0 := isInvFourierCont_comp_clm ((ContinuousLinearMap.compL ℂ _ _ _) projW) hKb_c
    have heq : (fun η : ℝ => ((ContinuousLinearMap.compL ℂ _ _ _) projW)
        (Mburn K K' ν β M ω P ((η : ℂ) * I))) =
        fun η : ℝ => M_Ub η - (((P : ℂ) / ((η : ℂ) * I + (P : ℂ))) • M_pb η).smulRight (FaY0 K K' ν β M) := by
      funext η; refine ContinuousLinearMap.ext fun h => ?_
      simp [Mburn, Mord, WM, kM, projW, M_Ub, M_pb, ContinuousLinearMap.smulRight_apply]
    rwa [heq] at h0
  have hKbk_c : IsInvFourierCont (fun η : ℝ =>
      ((P : ℂ) / ((η : ℂ) * I + (P : ℂ))) • M_pb η) K_bk := by
    have h0 := isInvFourierCont_comp_clm ((ContinuousLinearMap.compL ℂ _ _ _) projK) hKb_c
    have heq : (fun η : ℝ => ((ContinuousLinearMap.compL ℂ _ _ _) projK)
        (Mburn K K' ν β M ω P ((η : ℂ) * I))) =
        fun η : ℝ => ((P : ℂ) / ((η : ℂ) * I + (P : ℂ))) • M_pb η := by
      funext η; refine ContinuousLinearMap.ext fun h => ?_
      simp [Mburn, Mord, kM, projK, projKV, M_pb]
    rwa [heq] at h0
  have hKbv_c : IsInvFourierCont (fun η : ℝ =>
      (((η : ℂ) * I) * (P : ℂ) / ((η : ℂ) * I + (P : ℂ))) • M_pb η) K_bv := by
    have h0 := isInvFourierCont_comp_clm ((ContinuousLinearMap.compL ℂ _ _ _) projV) hKb_c
    have heq : (fun η : ℝ => ((ContinuousLinearMap.compL ℂ _ _ _) projV)
        (Mburn K K' ν β M ω P ((η : ℂ) * I))) =
        fun η : ℝ => (((η : ℂ) * I) * (P : ℂ) / ((η : ℂ) * I + (P : ℂ))) • M_pb η := by
      funext η; refine ContinuousLinearMap.ext fun h => ?_
      simp [Mburn, Mord, vM, projV, projKV, M_pb]
    rwa [heq] at h0
  have hburn_tr := fullArt_triple_basis_free (M_q := M_q)
    ha1 hP1 hc0 hcb hb hc₁ hϖa hϖ1 hϖ2 hN1 zero_le_one
    (by positivity : 0 ≤ 1 / P) ((div_le_one hP0).mpr hP1) hMq0 hMq1 hFa
    (0 : XSpace a →L[ℂ] Y0Space a P M) (0 : XSpace a →L[ℂ] ℂ)
    (by simp; positivity) (by simp; positivity)
    M_Ub M_pb K_bW K_bk K_bv hKbW_c hKbk_c hKbv_c
    (fun q => by
      have hmq := hmom_red q
      have hwt_m : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)) volume :=
        ((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
      have hbd_eq : N * (q.factorial : ℝ) / (b - c) ^ q / a ^ q =
          N * (q.factorial : ℝ) * M_q q * 1 / a ^ q := by
        dsimp only [M_q]; rw [div_pow, one_pow]; field_simp [hbc0.ne', (by linarith : (0 : ℝ) < a).ne']
      have hWi : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_bW t‖) volume :=
        hmq.2.2.1.mono' (hwt_m.mul (((ContinuousLinearMap.compL ℂ _ _ _) projW).continuous.comp_aestronglyMeasurable
          hKb_c.1.aestronglyMeasurable).norm)
          (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hKb_n t).1 (by positivity))
      have hki : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_bk t‖) volume :=
        hmq.2.2.1.mono' (hwt_m.mul (((ContinuousLinearMap.compL ℂ _ _ _) projK).continuous.comp_aestronglyMeasurable
          hKb_c.1.aestronglyMeasurable).norm)
          (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hKb_n t).2.1 (by positivity))
      have hvi : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_bv t‖) volume :=
        hmq.2.2.1.mono' (hwt_m.mul (((ContinuousLinearMap.compL ℂ _ _ _) projV).continuous.comp_aestronglyMeasurable
          hKb_c.1.aestronglyMeasurable).norm)
          (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hKb_n t).2.2 (by positivity))
      exact ⟨hWi, hki, hvi,
        (integral_mono hWi hmq.2.2.1 fun t => mul_le_mul_of_nonneg_left (hKb_n t).1 (by positivity)).trans (hmq.2.2.2.trans_eq hbd_eq),
        (integral_mono hki hmq.2.2.1 fun t => mul_le_mul_of_nonneg_left (hKb_n t).2.1 (by positivity)).trans (hmq.2.2.2.trans_eq hbd_eq),
        (integral_mono hvi hmq.2.2.1 fun t => mul_le_mul_of_nonneg_left (hKb_n t).2.2 (by positivity)).trans (hmq.2.2.2.trans_eq hbd_eq)⟩)
    (fun t ht => by
      have hb' := (hpt_red t ht).2.trans_eq (mul_one N).symm
      exact ⟨(mul_le_mul_of_nonneg_left (hKb_n t).1 (by positivity)).trans hb',
        (mul_le_mul_of_nonneg_left (hKb_n t).2.1 (by positivity)).trans hb',
        (mul_le_mul_of_nonneg_left (hKb_n t).2.2 (by positivity)).trans hb'⟩)
  have hMb_eq : (fun η : ℝ =>
      ((((M_Ub η + ((η : ℂ) * I + (a : ℂ))⁻¹ •
            ((0 : XSpace a →L[ℂ] Y0Space a P M) +
              (0 : XSpace a →L[ℂ] ℂ).smulRight (FaY0 K K' ν β M))) -
        (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
          (M_pb η + ((η : ℂ) * I + (a : ℂ))⁻¹ • (0 : XSpace a →L[ℂ] ℂ))).smulRight
          (FaY0 K K' ν β M)).prod
       ((((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
          (M_pb η + ((η : ℂ) * I + (a : ℂ))⁻¹ • (0 : XSpace a →L[ℂ] ℂ))).prod
        ((((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
          (M_pb η + ((η : ℂ) * I + (a : ℂ))⁻¹ • (0 : XSpace a →L[ℂ] ℂ))))))) =
      fun η : ℝ => Mburn K K' ν β M ω ϖ ((η : ℂ) * I) := by
    funext η; refine ContinuousLinearMap.ext fun h => Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [Mburn, Mord, WM, kM, vM, M_Ub, M_pb, ContinuousLinearMap.smulRight_apply]
  dsimp only at hburn_tr
  rw [hMb_eq] at hburn_tr
  change IsInvFourierCont _ (KburnRate K K' ν β M ω ϖ) ∧ _ at hburn_tr
  refine ⟨hprep_tr.1, hburn_tr.1, fun q => ⟨(hprep_tr.2.2 q).1, ?_, (hburn_tr.2.2 q).1, ?_⟩⟩
  · exact (hprep_tr.2.2 q).2.trans_eq (by dsimp only [a, P, M_q]; ring)
  · exact (hburn_tr.2.2 q).2.trans_eq (by dsimp only [a, M_q]; ring)

/-- Strip spectrum isolation for `|z.re| < a / 64` and `rieszP 0 (a/64) = PiCen`. -/
private lemma family_strip_64_data' {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_five : ℝ, 0 < ε_five ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_five →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (β_64 : ℝ),
          ∀ β ≥ β_64, ∀ (ha : 0 < famA K K' ν β),
            let a := famA K K' ν β
            sphere (0 : ℂ) (a / 32) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) →
            (∃ lamS lamA : ℝ, ∀ z : ℂ, |z.re| < a / 64 →
              z ∉ nonEig (lin K K' ν β ha hν1 hν2.le) → z = (lamS : ℂ) ∨ z = (lamA : ℂ)) ∧
            sphere (0 : ℂ) (a / 64) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
            rieszP (res K K' ν β) 0 (a / 64) = PiCen K K' ν β := by
  obtain ⟨ε_five, hε_five, hfive_all⟩ := SpecChain.frozenallv4_five_family hF
  refine ⟨ε_five, hε_five, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, _, _, _, _, _, _, β_five, _, _, _, _, _, _, _, _, lamS_5, lamA_5, lam1_5, _, _, _, _, _, _, hfive_fam⟩ :=
    hfive_all hL1 hL2
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := Canon.canon_central_static_family hF hν1 hν2
  refine ⟨hν1, hν2, max β_five β_st, fun β hβ ha hSph32 => ?_⟩
  have hβ_five : β_five ≤ β := (le_max_left _ _).trans hβ
  have hβ_st : β_st ≤ β := (le_max_right _ _).trans hβ
  let a := famA K K' ν β
  obtain ⟨_, hst_β⟩ := hst β hβ_st
  obtain ⟨ha800, hc_prof, _, _, _, _, _, _, _, _,
    _, hlamS_1, _, hlamA_1, _, _, _, _, _, _, _, _, _, _, huniqC, -⟩ := hst_β ha
  have hL_canon := actual_lin_eq_canon_L hν1 hν2.le ha hc_prof
  have ha800' : 800 ≤ a := ha800
  have hspec_strip : ∃ lamS lamA : ℝ, ∀ z : ℂ, |z.re| < a / 64 →
      z ∉ nonEig (lin K K' ν β ha hν1 hν2.le) → z = (lamS : ℂ) ∨ z = (lamA : ℂ) := by
    obtain ⟨_, Pr_5, R_5, hPE_5, hPμ_5, hPF_5, HR_5, _, _, _, _, _, h12, h2F, hexh,
      _, _, _, _, _, _, _, _, _, hd1, -⟩ := hfive_fam β hβ_five
    obtain ⟨_, hNE_5, -⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_5 hPμ_5 hPF_5 HR_5
    have hlam1_gt : a / 2 < lam1_5 β := by
      have hd1' : dist (lam1_5 β : ℂ) (a : ℂ) < a / 8 := hd1
      rw [dist_eq_norm] at hd1'
      have h1 : (lam1_5 β : ℂ) - (a : ℂ) = ((lam1_5 β - a : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs] at hd1'
      linarith [(abs_lt.mp hd1').1]
    refine ⟨lamS_5 β, lamA_5 β, fun z hz hnot => ?_⟩
    have hnot5 := mt (Set.ext_iff.mp hNE_5 z).mp hnot
    have hre : -(a / 32) ≤ z.re := by linarith [(abs_lt.mp hz).1]
    rcases (hexh z hre).mp hnot5 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2]
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2, h12]
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2, h12, h2F]
  have hSph64 : sphere (0 : ℂ) (a / 64) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) := by
    intro z hz
    rw [mem_sphere, dist_zero_right] at hz
    rw [hL_canon]
    intro u hu
    by_contra hne
    have hlt32 : ‖z‖ < 1 / 32 * Canon.a K K' ν β := by
      change ‖z‖ < 1 / 32 * a; linarith
    rcases huniqC u z hne hu hlt32 with h | h
    · rw [h, Complex.norm_real, Real.norm_eq_abs] at hz; linarith [hlamS_1, ha800']
    · rw [h, Complex.norm_real, Real.norm_eq_abs] at hz; linarith [hlamA_1, ha800']
  have hP64_eq : rieszP (res K K' ν β) 0 (a / 64) = PiCen K K' ν β := by
    obtain ⟨HR0, hRd0, hOpen0, hCpt0, -⟩ := res_spec K K' ν β ha hν1 hν2.le
    symm
    refine BurnRows.rieszP_eq_of_no_eigenvalues_annulus HR0 hOpen0 hRd0 hCpt0
      (by positivity) (by linarith) hSph64 hSph32 fun u lam hu hTu hlam32 => ?_
    rw [hL_canon] at hTu
    have hlt32 : ‖lam‖ < 1 / 32 * Canon.a K K' ν β := by
      change ‖lam‖ < 1 / 32 * a; linarith
    rcases huniqC u lam hu hTu hlt32 with h | h
    · rw [h, Complex.norm_real, Real.norm_eq_abs]; linarith [hlamS_1, ha800']
    · rw [h, Complex.norm_real, Real.norm_eq_abs]; linarith [hlamA_1, ha800']
  exact ⟨hspec_strip, hSph64, hP64_eq⟩

/-- Uniform strip characterization of `Actual.Uobs`: for `|z.re| < a / 64`, `Uobs z g = toY0 (RQ z g)`. -/
private lemma family_Uobs_spec_strip {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {M : ℝ} (hM0 : 0 < M) :
    ∃ ε_u : ℝ, 0 < ε_u ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_u →
        ∃ β_u : ℝ, ∀ β ≥ β_u,
          ∀ (ha : 0 < famA K K' ν β) (hP0 : 0 < famP K K' ν β),
            ∀ z : ℂ, |z.re| < famA K K' ν β / 64 →
              ∀ g : X2Space (famA K K' ν β),
                ∃ hU : R10.pairFormDomain ha (RQ K K' ν β z g),
                  Uobs K K' ν β M z g = toY0 (M := M) ha (prof K K' ν β) hP0 (RQ K K' ν β z g) hU := by
  obtain ⟨ε_ab, hε_ab, hab_all⟩ := family_strip_ambient_burning hF
  obtain ⟨ε_five, hε_five, h64_all⟩ := family_strip_64_data' hF
  obtain ⟨β_hinv, hhinv_fam⟩ := highv4_inverse_family hF hM0
  refine ⟨min ε_ab ε_five, lt_min hε_ab hε_five, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, _, _, β_ab, _, hab_fam⟩ :=
    hab_all hL1 (hL2.trans_le (add_le_add le_rfl (min_le_left _ _)))
  obtain ⟨_, _, β_64, h64_fam⟩ :=
    h64_all hL1 (hL2.trans_le (add_le_add le_rfl (min_le_right _ _)))
  refine ⟨max (max β_ab β_64) β_hinv, fun β hβ ha hP0 => ?_⟩
  have hβ_ab : β_ab ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ_64 : β_64 ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ_hinv : β_hinv ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨_, _, _, _, _, hSph32, hU_out, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hab_fam β hβ_ab
  obtain ⟨_, Pr_hi, _, hPE_hi, hPF_hi, hPμ_hi, _, R_hi, HR_hi, hhi_z⟩ :=
    hhinv_fam β hβ_hinv ν ⟨hν1, hν2.le⟩
  obtain ⟨_, hNE_hi, hR_hi⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_hi hPμ_hi hPF_hi HR_hi
  obtain ⟨hspec_strip, hSph64, hP64_eq⟩ := h64_fam β hβ_64 ha hSph32
  let P := famP K K' ν β
  let z₀ : ℂ := ((3600 * P ^ 2 : ℝ) : ℂ) * I
  have hz₀_im : z₀.im = 3600 * P ^ 2 := by
    dsimp only [z₀]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hz₀_re : z₀.re = 0 := by
    dsimp only [z₀]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  obtain ⟨hz₀_ne, _, hvg⟩ := hhi_z z₀
    (by rw [hz₀_im, abs_of_pos (by positivity)]; exact le_rfl)
    (by rw [hz₀_re, hz₀_im, abs_zero, abs_of_pos (by positivity)]; positivity)
  have hz₀_L : z₀ ∈ nonEig (lin K K' ν β ha hν1 hν2.le) := by rwa [← hNE_hi]
  have hReq := hR_hi z₀ hz₀_L
  obtain ⟨hUobs_spec, -, -, -⟩ :=
    Uobs_PiCenY0_strip (M := M) ha hν1 hν2 hP0 hSph32 hSph64 hP64_eq hU_out hspec_strip hz₀_L
      (by positivity : 0 ≤ 51 * Real.sqrt P * (3600 * P ^ 2) ^ (-(3 / 4 : ℝ)))
      (fun g => by
        obtain ⟨_, _, hpt, _⟩ := hvg g
        rw [hReq] at hpt
        have h1 : R10.stripSup ha P M (res K K' ν β z₀ g) ≤
            51 * Real.sqrt P * |z₀.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ :=
          R10.stripSup_le (by positivity) fun x hx => hpt x hx.1 hx.2
        rwa [hz₀_im, abs_of_pos (by positivity)] at h1)
  exact fun z hz g => hUobs_spec z hz g

/-- Helper encapsulating `Wave2.depthobsv4_filtered` with explicit Banach types so the headline
theorem never triggers heavy typeclass/defeq unfolding on `YSpace` / `GSpace`. -/
private lemma boost_kernel_pair_at {𝒢 ℬ : Type*}
    [NormedAddCommGroup 𝒢] [NormedSpace ℂ 𝒢] [NormedAddCommGroup ℬ] [NormedSpace ℂ ℬ]
    {a P M c N_3 Kω : ℝ} {N_q : ℕ → ℝ} {ω_star : ℝ → ℝ}
    (ha1 : 1 ≤ a) (hP1 : 1 ≤ P) (hc : 0 < c) (hN3 : 0 ≤ N_3) (hNq : ∀ q, 0 ≤ N_q q)
    (Pr : CoupledProfile) (hωm : Measurable ω_star) (hKω0 : 0 ≤ Kω) (hωb : ∀ x, |ω_star x| ≤ Kω)
    (hup3 : ∀ x, |ω_star x| ≤ N_3 * Real.sqrt (Pr.E x) + P ^ (-(3 : ℝ)))
    {Kp_Y : ℝ → 𝒢 →L[ℂ] YSpace a P M} {Wp_X : ℝ → 𝒢 →L[ℂ] X2Space a}
    {Kb_Y : ℝ → ℬ →L[ℂ] YSpace a P M} {Wb_X : ℝ → ℬ →L[ℂ] X2Space a}
    (hKp_m : AEStronglyMeasurable Kp_Y volume) (hWp_m : AEStronglyMeasurable Wp_X volume)
    (hKb_m : AEStronglyMeasurable Kb_Y volume) (hWb_m : AEStronglyMeasurable Wb_X volume)
    (hcomp_p : ∀ t : ℝ, ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
      (Pr.SE.op.comp ((ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)).comp (Wp_X t))) =
      ((ContinuousLinearMap.snd ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
        (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp (Kp_Y t))
    (hcomp_b : ∀ t : ℝ, ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
      (Pr.SE.op.comp ((ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)).comp (Wb_X t))) =
      ((ContinuousLinearMap.snd ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
        (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp (Kb_Y t))
    (hKp_mom : ∀ q : ℕ, Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Kp_Y t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kp_Y t‖ ≤ N_q q / (P * a ^ q))
    (hKb_mom : ∀ q : ℕ, Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Kb_Y t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kb_Y t‖ ≤ N_q q / a ^ q)
    (hWp_mom : ∀ q : ℕ,
      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
        ‖(ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)).comp (Wp_X t)‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
        ‖(ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)).comp (Wp_X t)‖ ≤ N_q q / a ^ q)
    (hWb_mom : ∀ q : ℕ,
      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
        ‖(ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)).comp (Wb_X t)‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
        ‖(ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)).comp (Wb_X t)‖ ≤ N_q q / a ^ q) :
    let ωOp : XSpace a →L[ℂ] XSpace a := mulOp ω_star hωm hKω0 hωb
    ∀ q : ℕ,
      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
        obsBoostKernelNorm ωOp (Kp_Y t) (Wp_X t)) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) * obsBoostKernelNorm ωOp (Kp_Y t) (Wp_X t) ≤
        (3 + N_3 * a ^ ((1 : ℝ) / 4)) * N_q q / (P * a ^ q) ∧
      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
        obsBoostKernelNorm ωOp (Kb_Y t) (Wb_X t)) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) * obsBoostKernelNorm ωOp (Kb_Y t) (Wb_X t) ≤
        (3 + N_3 * a ^ ((1 : ℝ) / 4)) * N_q q / a ^ q := by
  have ha : 0 < a := by linarith
  have hsEm : Measurable (fun x => Real.sqrt (Pr.E x)) := Pr.hE.sqrt
  have hsE0 : ∀ x, 0 ≤ Real.sqrt (Pr.E x) := fun x => Real.sqrt_nonneg _
  have hsEb : ∀ x, |Real.sqrt (Pr.E x)| ≤ Real.sqrt Pr.KE := fun x => by
    rw [abs_of_nonneg (hsE0 x)]; exact Real.sqrt_le_sqrt (Pr.hEb x)
  have hsqrtP1 : 1 ≤ √P := Real.one_le_sqrt.mpr hP1
  have hP2_1 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  let fstX : X2Space a →L[ℂ] XSpace a := ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)
  let fstObs : YSpace a P M →L[ℂ] BurnRows.ObsSpace P M :=
    (ContinuousLinearMap.fst ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
      (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))
  let sndKV : YSpace a P M →L[ℂ] (ℂ × ℂ) := ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)
  have hWp_fm : AEStronglyMeasurable (fun t => fstX.comp (Wp_X t)) volume :=
    ((ContinuousLinearMap.compL ℂ 𝒢 (X2Space a) (XSpace a)) fstX).continuous.comp_aestronglyMeasurable hWp_m
  have hWb_fm : AEStronglyMeasurable (fun t => fstX.comp (Wb_X t)) volume :=
    ((ContinuousLinearMap.compL ℂ ℬ (X2Space a) (XSpace a)) fstX).continuous.comp_aestronglyMeasurable hWb_m
  have hDF := (Wave2.depthobsv4_filtered (N_q := N_q) (N_stat := 1)
    ha1 hP1 hc hN3 zero_le_one hNq
    hωm hsEm hKω0 (Real.sqrt_nonneg Pr.KE) hωb hsEb hsE0 hup3
    (fun t => fstObs.comp (Kp_Y t)) (fun t => fstX.comp (Wp_X t)) (fun t => sndKV.comp (Kp_Y t))
    hWp_fm
    (fun q => (split_YSpace_moments ha Pr hKp_m hcomp_p (hKp_mom q).1 (hKp_mom q).2).1)
    (fun q => (split_YSpace_moments ha Pr hKp_m hcomp_p (hKp_mom q).1 (hKp_mom q).2).2.1)
    (fun q => (split_YSpace_moments ha Pr hKp_m hcomp_p (hKp_mom q).1 (hKp_mom q).2).2.2.1)
    (fun q => (hWp_mom q).1)
    (fun q => let s := split_YSpace_moments ha Pr hKp_m hcomp_p (hKp_mom q).1 (hKp_mom q).2
      ⟨s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2⟩)
    (fun q => (hWp_mom q).2.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (hNq q) hsqrtP1) (by positivity)))
    (fun t => fstObs.comp (Kb_Y t)) (fun t => fstX.comp (Wb_X t)) (fun t => sndKV.comp (Kb_Y t))
    hWb_fm
    (fun q => (split_YSpace_moments ha Pr hKb_m hcomp_b (hKb_mom q).1 (hKb_mom q).2).1)
    (fun q => (split_YSpace_moments ha Pr hKb_m hcomp_b (hKb_mom q).1 (hKb_mom q).2).2.1)
    (fun q => (split_YSpace_moments ha Pr hKb_m hcomp_b (hKb_mom q).1 (hKb_mom q).2).2.2.1)
    (fun q => (hWb_mom q).1)
    (fun q => let s := split_YSpace_moments ha Pr hKb_m hcomp_b (hKb_mom q).1 (hKb_mom q).2
      ⟨s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2⟩)
    (fun q => (hWb_mom q).2.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (hNq q) hP2_1) (by positivity)))
    (fun _ => (0 : BurnRows.ObsSpace P M)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => ⟨by simp; positivity, by simp; positivity⟩)
    (fun _ => by simp) (fun _ => by simp; positivity) (fun _ => by simp; positivity)).1
  intro ωOp q
  obtain ⟨hp_i, hp_b, hb_i, hb_b⟩ := hDF q
  have heq_p : ∀ t, obsBoostKernelNorm ωOp (Kp_Y t) (Wp_X t) =
      ‖fstObs.comp (Kp_Y t)‖ + ‖ωOp.comp (fstX.comp (Wp_X t))‖ +
      ‖sndKV.comp (Kp_Y t)‖ := fun t => by
    unfold obsBoostKernelNorm; rw [ContinuousLinearMap.comp_assoc ωOp]
  have heq_b : ∀ t, obsBoostKernelNorm ωOp (Kb_Y t) (Wb_X t) =
      ‖fstObs.comp (Kb_Y t)‖ + ‖ωOp.comp (fstX.comp (Wb_X t))‖ +
      ‖sndKV.comp (Kb_Y t)‖ := fun t => by
    unfold obsBoostKernelNorm; rw [ContinuousLinearMap.comp_assoc ωOp]
  simp_rw [heq_p, heq_b]
  exact ⟨hp_i, hp_b, hb_i, hb_b⟩

end Helpers

/-! ### Section 3: Headline Theorem (`depthobsv4:filtered`, paper line 20466) -/

section Headline

set_option maxHeartbeats 1600000 in
/-- **Headline Theorem (`depthobsv4:filtered`, paper line 20466)** (*Conditional boosted
observations of the actual filtered kernels*):
Unconditional on the constructed family `hF : ColdFamily K K'` (assuming ONLY the paper's
scalar-validity hypotheses `depthobsv4:assumptions` on a measurable set `V`), instantiated on the
named canonical boosted multiplier `Actual.omegaStar` / `Actual.omegaStarOp`, the named reduced
and full artificial filtered kernels (`Actual.KprepRate`, `Actual.KprepFull`, `Actual.KburnRate`,
`Actual.KburnFull`) paired with their actual ambient physical field kernels (`Actual.Wprep`,
`Actual.WprepFull`, `Actual.Wburn`, `Actual.WburnFull`), and the named static pinned central
columns `χ_i = φ_i - (ℓ φ_i) F_a` (`Canon.phiS`, `Canon.phiA`, `Canon.pin`, `Actual.Fa`), proving:
1. A.e. characterization of `Actual.omegaStarOp` on `L²(ouMeasure a)`.
2. Exact Fourier-uniqueness compatibility `a^{-1/4} √E (W_X)_u = (K_Y)_{Y₀,2}` for all four kernel
   pairs and every `t : ℝ`.
3. (`depthobsv4:prepared` and `depthobsv4:burning`): boosted `𝒴_* = Y_* × ℂ²` moments for BOTH
   reduced and full artificial prepared and burning kernels at every admissible filter rate
   `ϖ ∈ [c₁ P, c₂ P]`, `ϖ ≥ 2a`, and every fixed moment order `q : ℕ`.
4. (`depthobsv4:central`): boosted `Y_*` observation bound `‖χ_i‖_{Y_*} ≤ N(a) / P` for both
   central modes `i ∈ {s, amp}`.
Every existential binder is strictly a constant or proof (Rule 5). -/
theorem depthobsv4_filtered_actual {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {M H J Kg c₁ c₂ c₀ K₀ m₀ : ℝ} {ρ j : ℕ} {ω B Δ : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0)
    (hρ : 2 ≤ ρ) (hc₀ : 0 ≤ c₀) (hK₀ : 0 ≤ K₀)
    (hB : ∀ Kb kb : ℝ, ∀ᶠ a in atTop, Kb * (1 + a) ^ kb ≤ B a)
    (hΔ : Tendsto Δ atTop (𝓝 0))
    (hΔlog : Tendsto (fun a => Δ a * Real.log (Pstar a)) atTop (𝓝 0)) :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (c KN : ℝ) (DN : ℕ) (C_mom : ℕ → ℝ) (β₀ : ℝ),
          0 < c ∧ 1 ≤ KN ∧ (∀ q, 0 < C_mom q) ∧
          ∀ β ≥ β₀,
            ∃ (ha : 0 < famA K K' ν β) (_ : 0 < famP K K' ν β)
              (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
              let a := famA K K' ν β
              let P := famP K K' ν β
              let N := KN * (a + 1) ^ DN
              1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
              ∀ {V : Set ℝ} {d A wf : ℝ → ℝ},
                MeasurableSet V → Measurable d → Measurable A →
                -- ONLY the paper's `depthobsv4:assumptions` on `V`
                (∀ x ∈ V, 0 ≤ d x ∧ -B a ≤ A x - d x ∧ |A x| ≤ K₀ * (1 + a) ^ m₀ ∧
                  Real.exp (wf x / 2) ≤ K₀ * (1 + a) ^ m₀ * P ∧
                  (prof K K' ν β).E x = Real.exp (wf x - d x)) →
                let ωOp := omegaStarOp K K' ν β ρ j c₀ B Δ V d A
                -- 0. A.e. characterization of the boosted multiplication operator `ω_*`
                (∀ u : XSpace a, (ωOp u : ℝ → ℂ) =ᵐ[ouMeasure a]
                  fun x => (omegaStar K K' ν β ρ j c₀ B Δ V d A x : ℂ) * u x) ∧
                -- 1. Boosted prepared & burning kernel moments (`depthobsv4:prepared`, `:burning`)
                --    for BOTH reduced and full artificial filtered inverses at every rate `ϖ`
                (∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                  -- Compatibility of actual ambient fuel component `W_u` with `Y₀` observation
                  (∀ t : ℝ,
                    ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
                      ((prof K K' ν β).SE.op.comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (Wprep K K' ν β M H J Kg ω ϖ t))) =
                      ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (KprepRate K K' ν β M H J Kg ω ϖ t))) ∧
                    ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
                      ((prof K K' ν β).SE.op.comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (WprepFull K K' ν β M H J Kg ω ϖ t))) =
                      ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (KprepFull K K' ν β M H J Kg ω ϖ t))) ∧
                    ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
                      ((prof K K' ν β).SE.op.comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (Wburn K K' ν β M ω ϖ t))) =
                      ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (KburnRate K K' ν β M ω ϖ t))) ∧
                    ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
                      ((prof K K' ν β).SE.op.comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (WburnFull K K' ν β M ω ϖ t))) =
                      ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp
                        (KburnFull K K' ν β M ω ϖ t)))) ∧
                  ∀ q : ℕ,
                    -- (`depthobsv4:prepared`, reduced)
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                      obsBoostKernelNorm ωOp (KprepRate K K' ν β M H J Kg ω ϖ t)
                        (Wprep K K' ν β M H J Kg ω ϖ t)) volume ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                        obsBoostKernelNorm ωOp (KprepRate K K' ν β M H J Kg ω ϖ t)
                          (Wprep K K' ν β M H J Kg ω ϖ t) ≤
                      C_mom q * N / (P * a ^ q) ∧
                    -- (`depthobsv4:prepared`, full artificial)
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                      obsBoostKernelNorm ωOp (KprepFull K K' ν β M H J Kg ω ϖ t)
                        (WprepFull K K' ν β M H J Kg ω ϖ t)) volume ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                        obsBoostKernelNorm ωOp (KprepFull K K' ν β M H J Kg ω ϖ t)
                          (WprepFull K K' ν β M H J Kg ω ϖ t) ≤
                      C_mom q * N / (P * a ^ q) ∧
                    -- (`depthobsv4:burning`, reduced)
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                      obsBoostKernelNorm ωOp (KburnRate K K' ν β M ω ϖ t)
                        (Wburn K K' ν β M ω ϖ t)) volume ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                        obsBoostKernelNorm ωOp (KburnRate K K' ν β M ω ϖ t)
                          (Wburn K K' ν β M ω ϖ t) ≤
                      C_mom q * N / a ^ q ∧
                    -- (`depthobsv4:burning`, full artificial)
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                      obsBoostKernelNorm ωOp (KburnFull K K' ν β M ω ϖ t)
                        (WburnFull K K' ν β M ω ϖ t)) volume ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                        obsBoostKernelNorm ωOp (KburnFull K K' ν β M ω ϖ t)
                          (WburnFull K K' ν β M ω ϖ t) ≤
                      C_mom q * N / a ^ q) ∧
                -- 2. (`depthobsv4:central`) Static pinned central columns `χ_i = φ_i - (ℓ φ_i) F_a`
                (∀ i : Fin 2,
                  let φX : X2Space a :=
                    ![(Canon.phiS K K' ν β hν1 hν2.le ha).1,
                      (Canon.phiA K K' ν β hν1 hν2.le ha).1] i
                  let c_i : ℂ := Canon.pin K K' ω ν β φX
                  let χX : X2Space a := φX - c_i • Fa K K' ν β
                  R10.stripSup ha P M χX + ‖ωOp χX.1‖ ≤ N / P) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  -- 1. Pointwise observation upgrade with `H = 3` (`ObservationUpgrade.observation_upgrade`)
  obtain ⟨K_up, m_up, hKup0, hev_up⟩ :=
    observation_upgrade' (m₀ := m₀) hρ j hc₀ hK₀ hB Pstar_hPlow Pstar_hPup hΔ hΔlog
      (H := 3) (by norm_num)
  rw [Filter.eventually_atTop] at hev_up
  obtain ⟨A_up, hAup⟩ := hev_up
  obtain ⟨β_up, hβup_fam⟩ := family_a_mu_large hF (max A_up 1) (μ₀ := 1) one_pos
  -- 2. Upstream actual family packages (`ActualK2`, `ActualK3`, `ActualK4`)
  obtain ⟨ε_fk, hεfk, hfk_all⟩ :=
    family_filtered_and_central_bounds hF hM0 hH6 hJ0 hKg0 hω hωs hd₀
  obtain ⟨ε_art, hεart, hart_all⟩ :=
    artificialv4_fullkernel_actual hF hM0 hH6 hJ0 hKg0 hc₁ hc₁₂ hω hωs hd₀
  obtain ⟨ε_amb, hεamb, hamb_all⟩ :=
    ambientkernelv4_theorem_actual hF hM0 hH6 hJ0 hKg0 hc₁ hc₁₂ hω hωs hd₀
  obtain ⟨ε_obs, hεobs, hobs_all⟩ :=
    family_ordinary_obs_package hF hM0 hω hωs hd₀
  obtain ⟨ε_u, hεu, hu_all⟩ := family_Uobs_spec_strip hF hM0
  let ε_star : ℝ := min (min (min ε_fk ε_art) (min ε_amb ε_obs)) ε_u
  have hεstar : 0 < ε_star := lt_min (lt_min (lt_min hεfk hεart) (lt_min hεamb hεobs)) hεu
  refine ⟨ε_star, hεstar, fun {ν} hν_lo hν_hi => ?_⟩
  have hν_1 : ν⁻¹ < 1 + min (min ε_fk ε_art) (min ε_amb ε_obs) :=
    hν_hi.trans_le (by linarith [min_le_left (min (min ε_fk ε_art) (min ε_amb ε_obs)) ε_u])
  have hν_fk : ν⁻¹ < 1 + ε_fk :=
    hν_1.trans_le (by linarith [min_le_left ε_fk ε_art, min_le_left (min ε_fk ε_art) (min ε_amb ε_obs)])
  have hν_art : ν⁻¹ < 1 + ε_art :=
    hν_1.trans_le (by linarith [min_le_right ε_fk ε_art, min_le_left (min ε_fk ε_art) (min ε_amb ε_obs)])
  have hν_amb : ν⁻¹ < 1 + ε_amb :=
    hν_1.trans_le (by linarith [min_le_left ε_amb ε_obs, min_le_right (min ε_fk ε_art) (min ε_amb ε_obs)])
  have hν_obs : ν⁻¹ < 1 + ε_obs :=
    hν_1.trans_le (by linarith [min_le_right ε_amb ε_obs, min_le_right (min ε_fk ε_art) (min ε_amb ε_obs)])
  have hν_u : ν⁻¹ < 1 + ε_u :=
    hν_hi.trans_le (by linarith [min_le_right (min (min ε_fk ε_art) (min ε_amb ε_obs)) ε_u])
  obtain ⟨hν1, hν2, b_fk, c_fk, KN_fk, DN_fk, β_fk, hcfk0, hcfk_lt, hbfk1024, hKNfk1, hfk_fam⟩ :=
    hfk_all hν_lo hν_fk
  obtain ⟨_, _, _, c_art, _, C_art, D_art, β_art, hcart0, _, _, _, hCart0, hart_fam⟩ :=
    hart_all hν_lo hν_art
  obtain ⟨c_amb, KN_amb, DN_amb, C_amb, β_amb, hcamb0, hKNamb1, hCamb0, hamb_fam⟩ :=
    hamb_all hν_lo hν_amb
  obtain ⟨_, _, KN_obs, DN_obs, β_obs, hKNobs1, hobs_fam⟩ :=
    hobs_all hν_lo hν_obs
  obtain ⟨β_u, hu_fam⟩ := hu_all hν_lo hν_u
  obtain ⟨KN_cm, DN_cm, β_cm, hKNcm1, hcm_fam⟩ :=
    family_central_modes_package hF hν1 hν2 hM0 hω hωs hd₀
  -- Common decay rate `c` and uniform constants strictly outside `∀ β ≥ β₀, ∀ ϖ`
  let c : ℝ := min c_fk (min c_art c_amb)
  have hc0 : 0 < c := lt_min hcfk0 (lt_min hcart0 hcamb0)
  have hc_fk : c ≤ c_fk := min_le_left _ _
  have hc_art : c ≤ c_art := (min_le_right _ _).trans (min_le_left _ _)
  have hc_amb : c ≤ c_amb := (min_le_right _ _).trans (min_le_right _ _)
  have hbc_fk : 0 < b_fk - c_fk := by linarith
  let M_tr : ℕ → ℝ := fun q => (1 / (b_fk - c_fk)) ^ q
  let C_tr : ℕ → ℝ := fun q =>
    (3 + (c₂ + 1) + 2 ^ (q + 2) * (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) +
      (1 + 2 / c₁ + 4) / (1 - c_fk) ^ (q + 1) + (4 / c₁ + 4 + 4 / c₁)) *
      (q.factorial : ℝ) * M_tr q
  have hCtr0 : ∀ q, 0 < C_tr q := fun q => by
    have h1c : 0 < 1 - c_fk := by linarith
    have hfac : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
    have hM0' : 0 < M_tr q := by unfold M_tr; positivity
    unfold C_tr; positivity
  let C_mom : ℕ → ℝ := fun q => max (C_tr q) (max (C_art q) (C_amb q))
  have hCmom0 : ∀ q, 0 < C_mom q := fun q => lt_of_lt_of_le (hCtr0 q) (le_max_left _ _)
  let D_up : ℕ := Nat.ceil (max m_up 0)
  let KN0 : ℝ := max (max (KN_fk ^ 2) KN_amb) (max KN_obs (max KN_cm 1))
  let DN0 : ℕ := max (max (2 * DN_fk + 1) (max D_art DN_amb)) (max DN_obs DN_cm)
  have hKN01 : 1 ≤ KN0 := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let KN : ℝ := (4 + K_up) * KN0 ^ 2
  let DN : ℕ := 2 * DN0 + D_up + 1
  have hKN1 : 1 ≤ KN := by
    have h1 : (1 : ℝ) ≤ 4 + K_up := by linarith
    have h2 : (1 : ℝ) ≤ KN0 ^ 2 := one_le_pow₀ hKN01
    exact one_le_mul_of_one_le_of_one_le h1 h2
  let β₀ : ℝ := max (max (max β_up β_fk) β_u) (max (max β_art β_amb) (max β_obs β_cm))
  refine ⟨c, KN, DN, C_mom, β₀, hc0, hKN1, hCmom0, fun β hβ => ?_⟩
  have hβ_up : β_up ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_fk : β_fk ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_u : β_u ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hβ_art : β_art ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_amb : β_amb ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_obs : β_obs ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_cm : β_cm ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hFaY_fk, -, -, -, -, -, hKp_c, hKb_c, -, hpt_red, hmom_red⟩ :=
    hfk_fam β hβ_fk
  obtain ⟨_, _, _, -, -, -, hart_ϖ⟩ := hart_fam β hβ_art
  obtain ⟨_, _, _, _, _, hamb_ϖ⟩ := hamb_fam β hβ_amb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFaX_obs, -, -, -, -, -, -, -, -⟩ :=
    hobs_fam β hβ_obs
  have hUobs_spec := hu_fam β hβ_u ha hP0
  obtain ⟨_, _, _, _, _, hc_prof, hpin_in, hFa_dom, hφ_dom, hPi_sum, -, -, -, -,
    hφX_bd, -, -, -, hpin_split⟩ := hcm_fam β hβ_cm
  let a := famA K K' ν β
  let P := famP K K' ν β
  let N0 := KN0 * (a + 1) ^ DN0
  let N := KN * (a + 1) ^ DN
  have ha0 : 0 < a := ha
  have hP0_let : 0 < P := hP0
  have ha1_let : 1 ≤ a := ha1
  have hP1_let : 1 ≤ P := hP1
  have ha1_pos : 1 ≤ a + 1 := by linarith only [ha0]
  have ha_up : A_up ≤ a := (le_max_left A_up 1).trans (hβup_fam β hβ_up ν ⟨hν1, hν2.le⟩).1
  have hN01 : 1 ≤ N0 := one_le_mul_of_one_le_of_one_le hKN01 (one_le_pow₀ ha1_pos)
  have hNfk_sq : (1 + a) * (KN_fk * (a + 1) ^ DN_fk) ^ 2 ≤ N0 := by
    have hpow : (1 + a) * ((a + 1) ^ DN_fk) ^ 2 = (a + 1) ^ (2 * DN_fk + 1) := by
      rw [← pow_mul, mul_comm DN_fk 2, pow_succ]; ring
    have h1 : (1 + a) * (KN_fk * (a + 1) ^ DN_fk) ^ 2 = KN_fk ^ 2 * (a + 1) ^ (2 * DN_fk + 1) := by
      rw [mul_pow, ← hpow]; ring
    rw [h1]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
      (pow_le_pow_right₀ ha1_pos ((le_max_left _ _).trans (le_max_left _ _)))
      (by positivity) (by positivity)
  have hNart_le : (a + 1) ^ D_art ≤ N0 := by
    calc (a + 1) ^ D_art = 1 * (a + 1) ^ D_art := (one_mul _).symm
      _ ≤ KN0 * (a + 1) ^ DN0 := mul_le_mul hKN01
          (pow_le_pow_right₀ ha1_pos (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
          (by positivity) (by positivity)
  have hNamb_le : KN_amb * (a + 1) ^ DN_amb ≤ N0 :=
    mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
      (pow_le_pow_right₀ ha1_pos (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
      (by positivity) (by positivity)
  have hNobs_le : KN_obs * (a + 1) ^ DN_obs ≤ N0 :=
    mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (pow_le_pow_right₀ ha1_pos ((le_max_left _ _).trans (le_max_right _ _)))
      (by positivity) (by positivity)
  have hNcm_le : KN_cm * (a + 1) ^ DN_cm ≤ N0 :=
    mul_le_mul ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (pow_le_pow_right₀ ha1_pos ((le_max_right _ _).trans (le_max_right _ _)))
      (by positivity) (by positivity)
  have hN3_poly : K_up * (1 + a) ^ m_up ≤ K_up * (a + 1) ^ D_up := by
    have hm_le : m_up ≤ (D_up : ℝ) := (le_max_left m_up 0).trans (Nat.le_ceil _)
    have hpow : (1 + a) ^ m_up ≤ (a + 1) ^ D_up := by
      rw [show (1 : ℝ) + a = a + 1 by ring, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ha1_pos hm_le
    exact mul_le_mul_of_nonneg_left hpow hKup0
  have ha14_le : a ^ ((1 : ℝ) / 4) ≤ a + 1 := by
    have h1 : a ^ ((1 : ℝ) / 4) ≤ a := by
      calc a ^ ((1 : ℝ) / 4) ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1_let (by norm_num)
        _ = a := Real.rpow_one a
    linarith only [h1]
  have hcombo_le : (3 + K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4)) * N0 ≤ N := by
    have h1 : K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4) ≤ K_up * (a + 1) ^ (D_up + 1) := by
      calc K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4)
          ≤ (K_up * (a + 1) ^ D_up) * (a + 1) := mul_le_mul hN3_poly ha14_le (by positivity) (by positivity)
        _ = K_up * (a + 1) ^ (D_up + 1) := by rw [pow_succ]; ring
    have h3 : (3 : ℝ) ≤ 4 * (a + 1) ^ (D_up + 1) := by
      have hp1 : (1 : ℝ) ≤ (a + 1) ^ (D_up + 1) := one_le_pow₀ ha1_pos
      linarith only [hp1]
    have hsum : 3 + K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4) ≤ (4 + K_up) * (a + 1) ^ (D_up + 1) := by
      have heq : (4 + K_up) * (a + 1) ^ (D_up + 1) = 4 * (a + 1) ^ (D_up + 1) + K_up * (a + 1) ^ (D_up + 1) := by ring
      linarith only [h1, h3, heq]
    have hN0_sq : N0 ≤ KN0 ^ 2 * (a + 1) ^ (2 * DN0) := by
      calc N0 = KN0 * (a + 1) ^ DN0 := rfl
        _ ≤ (KN0 * (a + 1) ^ DN0) ^ 2 := le_self_pow₀ hN01 (by norm_num)
        _ = KN0 ^ 2 * (a + 1) ^ (2 * DN0) := by rw [mul_pow, ← pow_mul, mul_comm DN0 2]
    calc (3 + K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4)) * N0
        ≤ ((4 + K_up) * (a + 1) ^ (D_up + 1)) * (KN0 ^ 2 * (a + 1) ^ (2 * DN0)) :=
          mul_le_mul hsum hN0_sq (by positivity) (by positivity)
      _ = ((4 + K_up) * KN0 ^ 2) * ((a + 1) ^ (2 * DN0) * (a + 1) ^ (D_up + 1)) := by ring
      _ = N := by unfold N KN DN; rw [← pow_add, add_assoc]
  have hstat_le : (1 + K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4)) * N0 + (N0 + N0 ^ 2) ≤ N := by
    have h1 : K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4) * N0 ≤
        K_up * KN0 ^ 2 * (a + 1) ^ DN := by
      have h1a : K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4) ≤ K_up * (a + 1) ^ (D_up + 1) := by
        calc K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4)
            ≤ (K_up * (a + 1) ^ D_up) * (a + 1) := mul_le_mul hN3_poly ha14_le (by positivity) (by positivity)
          _ = K_up * (a + 1) ^ (D_up + 1) := by rw [pow_succ]; ring
      have hN0_sq : N0 ≤ KN0 ^ 2 * (a + 1) ^ (2 * DN0) := by
        calc N0 ≤ N0 ^ 2 := le_self_pow₀ hN01 (by norm_num)
          _ = KN0 ^ 2 * (a + 1) ^ (2 * DN0) := by unfold N0; rw [mul_pow, ← pow_mul, mul_comm DN0 2]
      calc K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4) * N0
          ≤ (K_up * (a + 1) ^ (D_up + 1)) * (KN0 ^ 2 * (a + 1) ^ (2 * DN0)) :=
            mul_le_mul h1a hN0_sq (by positivity) (by positivity)
        _ = K_up * KN0 ^ 2 * ((a + 1) ^ (2 * DN0) * (a + 1) ^ (D_up + 1)) := by ring
        _ = K_up * KN0 ^ 2 * (a + 1) ^ DN := by unfold DN; rw [← pow_add, add_assoc]
    have h2 : N0 + (N0 + N0 ^ 2) ≤ 4 * KN0 ^ 2 * (a + 1) ^ DN := by
      have hN0_sq : N0 ≤ N0 ^ 2 := le_self_pow₀ hN01 (by norm_num)
      have h3N : N0 + (N0 + N0 ^ 2) ≤ 4 * N0 ^ 2 := by linarith only [hN0_sq, show (0 : ℝ) ≤ N0 ^ 2 by positivity]
      have hpow : (a + 1) ^ (2 * DN0) ≤ (a + 1) ^ DN := pow_le_pow_right₀ ha1_pos (by omega)
      calc N0 + (N0 + N0 ^ 2) ≤ 4 * N0 ^ 2 := h3N
        _ = 4 * KN0 ^ 2 * (a + 1) ^ (2 * DN0) := by unfold N0; rw [mul_pow, ← pow_mul, mul_comm DN0 2]; ring
        _ ≤ 4 * KN0 ^ 2 * (a + 1) ^ DN := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hN_eq : N = 4 * KN0 ^ 2 * (a + 1) ^ DN + K_up * KN0 ^ 2 * (a + 1) ^ DN := by
      unfold N KN; ring
    have hL_eq : (1 + K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4)) * N0 + (N0 + N0 ^ 2) =
        (N0 + (N0 + N0 ^ 2)) + K_up * (1 + a) ^ m_up * a ^ ((1 : ℝ) / 4) * N0 := by ring
    linarith only [h1, h2, hN_eq, hL_eq]
  refine ⟨ha, hP0, hν1, hν2, ha1, hP1, h2aP, fun {V d A wf} hVm hdm hAm hV => ?_⟩
  let ω_star : ℝ → ℝ := omegaStar K K' ν β ρ j c₀ B Δ V d A
  let sE : ℝ → ℝ := fun x => Real.sqrt ((prof K K' ν β).E x)
  have hωm : Measurable ω_star := measurable_omegaStar hVm hdm hAm
  have hsEm : Measurable sE := (prof K K' ν β).hE.sqrt
  have hKE0 : 0 ≤ (prof K K' ν β).KE := le_trans ((prof K K' ν β).hE0 0) ((prof K K' ν β).hEb 0)
  have hsE0 : ∀ x, 0 ≤ sE x := fun x => Real.sqrt_nonneg _
  have hsEb : ∀ x, |sE x| ≤ Real.sqrt (prof K K' ν β).KE := fun x => by
    rw [abs_of_nonneg (hsE0 x)]; exact Real.sqrt_le_sqrt ((prof K K' ν β).hEb x)
  -- Pointwise upgrade `|ω_*(x)| ≤ N_3 * √E(x) + P^{-3}` on all of `ℝ`
  let N_3 : ℝ := K_up * (1 + a) ^ m_up
  have hN3_nn : 0 ≤ N_3 := mul_nonneg hKup0 (Real.rpow_nonneg (by linarith only [ha0]) _)
  have hω_nn : ∀ x, 0 ≤ ω_star x := fun x => by
    unfold ω_star omegaStar
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx]
      have hd0 : 0 ≤ d x := (hV x hx).1
      positivity
    · rw [Set.indicator_of_notMem hx]
  have hup3 : ∀ x, |ω_star x| ≤ N_3 * sE x + P ^ (-(3 : ℝ)) := fun x => by
    rw [abs_of_nonneg (hω_nn x)]
    unfold ω_star omegaStar
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx]
      obtain ⟨hd0, hzB, hAb, hwf, hEv⟩ := hV x hx
      have h1 := hAup a ha_up (d x) (A x) (wf x) hd0 hzB hAb hwf
      change Real.sqrt ((prof K K' ν β).E x) * Real.exp (lawRem ρ (B a) (A x - d x)) *
          (1 + d x) ^ j * Real.exp (c₀ * Δ a * d x) ≤ N_3 * sE x + P ^ (-(3 : ℝ))
      dsimp only [sE]
      rw [hEv]; exact h1
    · rw [Set.indicator_of_notMem hx]
      have h1 : 0 ≤ N_3 * sE x := mul_nonneg hN3_nn (hsE0 x)
      have h2 : 0 ≤ P ^ (-(3 : ℝ)) := Real.rpow_nonneg hP0_let.le _
      linarith only [h1, h2]
  let Kω : ℝ := N_3 * Real.sqrt (prof K K' ν β).KE + P ^ (-(3 : ℝ))
  have hKω0 : 0 ≤ Kω := by positivity
  have hωb : ∀ x, |ω_star x| ≤ Kω := fun x => by
    have h1 := hup3 x
    have h2 : sE x ≤ Real.sqrt (prof K K' ν β).KE := by
      have := hsEb x; rwa [abs_of_nonneg (hsE0 x)] at this
    have h3 : N_3 * sE x ≤ N_3 * Real.sqrt (prof K K' ν β).KE := mul_le_mul_of_nonneg_left h2 hN3_nn
    linarith only [h1, h3]
  have hωOp_eq : omegaStarOp K K' ν β ρ j c₀ B Δ V d A = mulOp ω_star hωm hKω0 hωb :=
    omegaStarOp_eq_mulOp hωm hKω0 hωb
  refine ⟨omegaStarOp_ae hωm hKω0 hωb, fun ϖ hϖa hϖ1 hϖ2 => ?_, fun i => ?_⟩
  · -- Section 1 of conclusion: prepared & burning boosted kernels (reduced + full) at rate `ϖ`
    obtain ⟨hKpF_ifc, hKbF_ifc, -, hArt_mom⟩ := hart_ϖ ϖ hϖa hϖ1 hϖ2
    obtain ⟨-, -, -, -, -, -, hWprep_ifc, hWpF_ifc, hWburn_ifc, hWbF_ifc, -, hAmb_mom⟩ :=
      hamb_ϖ ϖ hϖa hϖ1 hϖ2
    obtain ⟨hKpR_ifc, hKbR_ifc, hRed_mom⟩ := reduced_rate_transfer (N := KN_fk * (a + 1) ^ DN_fk)
      ha hP0 ha1 hP1 hcfk0 hcfk_lt (by linarith only [hbfk1024]) hc₁
      (one_le_mul_of_one_le_of_one_le hKNfk1 (one_le_pow₀ ha1_pos)) hFaY_fk
      hKp_c hKb_c (fun t ht => ⟨(hpt_red t ht).1, (hpt_red t ht).2.1⟩)
      (fun q => ⟨(hmom_red q).1, (hmom_red q).2.1, (hmom_red q).2.2.1, (hmom_red q).2.2.2.1⟩)
      hϖa hϖ1 hϖ2
    -- Fuel component compatibility on the imaginary axis `z = i η`
    have hPiY0 := PiCenY0_eq_sum_modes (M := M) ha hP0
      ![(Canon.phiS K K' ν β hν1 hν2.le ha).1, (Canon.phiA K K' ν β hν1 hν2.le ha).1]
      ![Canon.psiS K K' ν β hν1 hν2.le ha, Canon.psiA K K' ν β hν1 hν2.le ha]
      hφ_dom hPi_sum
    have hFaY0_2 : (FaY0 K K' ν β M).2 =
        ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (Fa K K' ν β).1 := by
      rw [FaY0_eq ha hP0 hFa_dom]; rfl
    have hPiCenY0_2 : ∀ g : X2Space a, (PiCenY0 K K' ν β M g).2 =
        ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (PiCen K K' ν β g).1 := fun g => by
      have hPi_g := congrArg (fun T => (T g).2) hPiY0
      rw [hPi_g, hPi_sum g]
      simp only [Fin.sum_univ_two, add_apply, ContinuousLinearMap.smulRight_apply,
        Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, map_add, map_smul, smul_add, toY0]
      change _ • ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • _ + _ • ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • _ = _
      rw [smul_comm _ ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ), smul_comm _ ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)]
    have hWM_2 : ∀ (η : ℝ) (g : X2Space a),
        (WM K K' ν β M ω ϖ ((η : ℂ) * I) g).2 =
          ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (WMX K K' ν β M ω ϖ ((η : ℂ) * I) g).1 := by
      intro η g
      have hzU : |(((η : ℂ) * I)).re| < a / 64 := by simp; positivity
      obtain ⟨hdom, hUeq⟩ := hUobs_spec ((η : ℂ) * I) hzU g
      simp only [WM, WMX, sub_apply, ContinuousLinearMap.smulRight_apply, Prod.snd_sub,
        Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, hUeq, hFaY0_2, map_sub, map_smul, smul_sub]
      change ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (RQ K K' ν β ((η : ℂ) * I) g).1 -
          kM K K' ν β M ω ϖ ((η : ℂ) * I) g • (((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (Fa K K' ν β).1) = _
      rw [smul_comm (kM K K' ν β M ω ϖ ((η : ℂ) * I) g) ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)]
    have hWMArt_2 : ∀ (η : ℝ) (g : X2Space a),
        (WMArt K K' ν β M ω ϖ ((η : ℂ) * I) g).2 =
          ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (WMXArt K K' ν β M ω ϖ ((η : ℂ) * I) g).1 := by
      intro η g
      have hzU : |(((η : ℂ) * I)).re| < a / 64 := by simp; positivity
      obtain ⟨hdom, hUeq⟩ := hUobs_spec ((η : ℂ) * I) hzU g
      simp only [WMArt, WMXArt, UobsArt, Rart, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add,
        Prod.smul_snd, Prod.smul_fst, hUeq, hFaY0_2, hPiCenY0_2, map_sub, map_add, map_smul,
        smul_sub, smul_add]
      change ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (RQ K K' ν β ((η : ℂ) * I) g).1 +
          ((η : ℂ) * I + (a : ℂ))⁻¹ • (((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (PiCen K K' ν β g).1) -
          kMArt K K' ν β M ω ϖ ((η : ℂ) * I) g • (((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op (Fa K K' ν β).1) = _
      rw [smul_comm (((η : ℂ) * I + (a : ℂ))⁻¹) ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ),
        smul_comm (kMArt K K' ν β M ω ϖ ((η : ℂ) * I) g) ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)]
    have hcomp_pR := kernel_fuel_compat ha (prof K K' ν β) hKpR_ifc hWprep_ifc
      (fun η v => hWM_2 η (embG K K' ν β H J Kg v))
    have hcomp_pF := kernel_fuel_compat ha (prof K K' ν β) hKpF_ifc hWpF_ifc
      (fun η v => hWMArt_2 η (embG K K' ν β H J Kg v))
    have hcomp_bR := kernel_fuel_compat ha (prof K K' ν β) hKbR_ifc hWburn_ifc
      (fun η u => hWM_2 η (burnOp K K' ν β u))
    have hcomp_bF := kernel_fuel_compat ha (prof K K' ν β) hKbF_ifc hWbF_ifc
      (fun η u => hWMArt_2 η (burnOp K K' ν β u))
    refine ⟨fun t => ⟨hcomp_pR t, hcomp_pF t, hcomp_bR t, hcomp_bF t⟩, ?_⟩
    -- Apply `Wave2.depthobsv4_filtered` to the reduced pair AND to the full artificial pair!
    let N_q : ℕ → ℝ := fun q => C_mom q * N0
    have hNq_nn : ∀ q, 0 ≤ N_q q := fun q => mul_nonneg (hCmom0 q).le (by positivity)
    -- Ambient `fst ∘ W` moment bounds from `ambientkernelv4_theorem_actual` (stronger than `√P` / `P²`)
    have hfst_G_n : ‖(ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (XSpace a))
        (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v =>
        (norm_fst_le _).trans (T.le_opNorm v)
    have hfst_B_n : ‖(ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (XSpace a))
        (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u =>
        (norm_fst_le _).trans (T.le_opNorm u)
    have hAmb_split : ∀ q : ℕ,
        let Bq := N_q q / a ^ q
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (Wprep K K' ν β M H J Kg ω ϖ t)‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (Wprep K K' ν β M H J Kg ω ϖ t)‖ ≤ Bq) ∧
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (Wburn K K' ν β M ω ϖ t)‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (Wburn K K' ν β M ω ϖ t)‖ ≤ Bq) ∧
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (WprepFull K K' ν β M H J Kg ω ϖ t)‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (WprepFull K K' ν β M H J Kg ω ϖ t)‖ ≤ Bq) ∧
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (WburnFull K K' ν β M ω ϖ t)‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
            ‖(ContinuousLinearMap.fst ℂ _ _).comp (WburnFull K K' ν β M ω ϖ t)‖ ≤ Bq) := by
      intro q
      obtain ⟨-, -, -, -, -, -, hWp_i, hWb_i, hWpF_i, hWbF_i, -, -, -, -, -, hWred_b, hWfull_b⟩ := hAmb_mom q
      have hBq_le : C_amb q * (KN_amb * (a + 1) ^ DN_amb) / a ^ q ≤ N_q q / a ^ q :=
        div_le_div_of_nonneg_right
          (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) hNamb_le (by positivity) (hCmom0 q).le)
          (by positivity)
      have hred_sum : (fun t => |t| ^ q * Real.exp (c_amb * a * |t|) *
            (‖Wprep K K' ν β M H J Kg ω ϖ t‖ + ‖Wburn K K' ν β M ω ϖ t‖)) =
          fun t => |t| ^ q * Real.exp (c_amb * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖ +
            |t| ^ q * Real.exp (c_amb * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖ := by funext t; ring
      have hfull_sum : (fun t => |t| ^ q * Real.exp (c_amb * a * |t|) *
            (‖WprepFull K K' ν β M H J Kg ω ϖ t‖ + ‖WburnFull K K' ν β M ω ϖ t‖)) =
          fun t => |t| ^ q * Real.exp (c_amb * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖ +
            |t| ^ q * Real.exp (c_amb * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖ := by funext t; ring
      rw [hred_sum, integral_add hWp_i hWb_i] at hWred_b
      rw [hfull_sum, integral_add hWpF_i hWbF_i] at hWfull_b
      have hWp_b : ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖ ≤ N_q q / a ^ q := by
        have hnn : 0 ≤ ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖ :=
          integral_nonneg fun t => by positivity
        linarith only [hWred_b, hnn, hBq_le]
      have hWb_b : ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖ ≤ N_q q / a ^ q := by
        have hnn : 0 ≤ ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖ :=
          integral_nonneg fun t => by positivity
        linarith only [hWred_b, hnn, hBq_le]
      have hWpF_b : ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖ ≤ N_q q / a ^ q := by
        have hnn : 0 ≤ ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖ :=
          integral_nonneg fun t => by positivity
        linarith only [hWfull_b, hnn, hBq_le]
      have hWbF_b : ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖ ≤ N_q q / a ^ q := by
        have hnn : 0 ≤ ∫ t, |t| ^ q * Real.exp (c_amb * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖ :=
          integral_nonneg fun t => by positivity
        linarith only [hWfull_b, hnn, hBq_le]
      have m1 := moment_mono_rate ha hc_amb hWprep_ifc.1.aestronglyMeasurable hWp_i hWp_b
      have m2 := moment_mono_rate ha hc_amb hWburn_ifc.1.aestronglyMeasurable hWb_i hWb_b
      have m3 := moment_mono_rate ha hc_amb hWpF_ifc.1.aestronglyMeasurable hWpF_i hWpF_b
      have m4 := moment_mono_rate ha hc_amb hWbF_ifc.1.aestronglyMeasurable hWbF_i hWbF_b
      have f1 := moment_comp_clm_le
        ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (XSpace a))
          (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)))
        hfst_G_n m1.1 m1.2 hWprep_ifc.1.aestronglyMeasurable
      have f2 := moment_comp_clm_le
        ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (XSpace a))
          (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)))
        hfst_B_n m2.1 m2.2 hWburn_ifc.1.aestronglyMeasurable
      have f3 := moment_comp_clm_le
        ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (XSpace a))
          (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)))
        hfst_G_n m3.1 m3.2 hWpF_ifc.1.aestronglyMeasurable
      have f4 := moment_comp_clm_le
        ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (XSpace a))
          (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)))
        hfst_B_n m4.1 m4.2 hWbF_ifc.1.aestronglyMeasurable
      rw [one_mul] at f1 f2 f3 f4
      exact ⟨f1, f2, f3, f4⟩
    -- Component moments for reduced and full kernels at common rate `c`
    have hRed_split : ∀ q : ℕ,
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖KprepRate K K' ν β M H J Kg ω ϖ t‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KprepRate K K' ν β M H J Kg ω ϖ t‖ ≤
            N_q q / (P * a ^ q)) ∧
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖KburnRate K K' ν β M ω ϖ t‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KburnRate K K' ν β M ω ϖ t‖ ≤
            N_q q / a ^ q) := fun q => by
      obtain ⟨h1i, h1b, h2i, h2b⟩ := hRed_mom q
      have h1b' : ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖KprepRate K K' ν β M H J Kg ω ϖ t‖ ≤
          N_q q / (P * a ^ q) := by
        refine h1b.trans ?_
        have hnum : C_tr q * (1 + a) * (KN_fk * (a + 1) ^ DN_fk) ^ 2 ≤ N_q q := by
          rw [mul_assoc]
          exact mul_le_mul (le_max_left _ _) hNfk_sq (by positivity) (hCmom0 q).le
        exact div_le_div_of_nonneg_right hnum (by positivity)
      have h2b' : ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖KburnRate K K' ν β M ω ϖ t‖ ≤
          N_q q / a ^ q := by
        refine h2b.trans ?_
        have hnum : C_tr q * (1 + a) * (KN_fk * (a + 1) ^ DN_fk) ^ 2 ≤ N_q q := by
          rw [mul_assoc]
          exact mul_le_mul (le_max_left _ _) hNfk_sq (by positivity) (hCmom0 q).le
        exact div_le_div_of_nonneg_right hnum (by positivity)
      exact ⟨moment_mono_rate ha hc_fk hKpR_ifc.1.aestronglyMeasurable h1i h1b',
        moment_mono_rate ha hc_fk hKbR_ifc.1.aestronglyMeasurable h2i h2b'⟩
    have hFull_split : ∀ q : ℕ,
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖KprepFull K K' ν β M H J Kg ω ϖ t‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KprepFull K K' ν β M H J Kg ω ϖ t‖ ≤
            N_q q / (P * a ^ q)) ∧
        (Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
            ‖KburnFull K K' ν β M ω ϖ t‖) volume ∧
          ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KburnFull K K' ν β M ω ϖ t‖ ≤
            N_q q / a ^ q) := fun q => by
      obtain ⟨h1i, h1b, h2i, h2b⟩ := hArt_mom q
      have h1b' : ∫ t, |t| ^ q * Real.exp (c_art * a * |t|) * ‖KprepFull K K' ν β M H J Kg ω ϖ t‖ ≤
          N_q q / (P * a ^ q) :=
        h1b.trans (div_le_div_of_nonneg_right
          (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hNart_le (by positivity) (hCmom0 q).le)
          (by positivity))
      have h2b' : ∫ t, |t| ^ q * Real.exp (c_art * a * |t|) * ‖KburnFull K K' ν β M ω ϖ t‖ ≤
          N_q q / a ^ q :=
        h2b.trans (div_le_div_of_nonneg_right
          (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hNart_le (by positivity) (hCmom0 q).le)
          (by positivity))
      exact ⟨moment_mono_rate ha hc_art hKpF_ifc.1.aestronglyMeasurable h1i h1b',
        moment_mono_rate ha hc_art hKbF_ifc.1.aestronglyMeasurable h2i h2b'⟩
    -- Invoke `boost_kernel_pair_at` on reduced pair and full artificial pair
    have hDF_red := boost_kernel_pair_at (𝒢 := GSpace a P H J Kg) (ℬ := XSpace a)
      ha1_let hP1_let hc0 hN3_nn hNq_nn (prof K K' ν β) hωm hKω0 hωb hup3
      hKpR_ifc.1.aestronglyMeasurable hWprep_ifc.1.aestronglyMeasurable
      hKbR_ifc.1.aestronglyMeasurable hWburn_ifc.1.aestronglyMeasurable
      hcomp_pR hcomp_bR (fun q => (hRed_split q).1) (fun q => (hRed_split q).2)
      (fun q => (hAmb_split q).1) (fun q => (hAmb_split q).2.1)
    have hDF_full := boost_kernel_pair_at (𝒢 := GSpace a P H J Kg) (ℬ := XSpace a)
      ha1_let hP1_let hc0 hN3_nn hNq_nn (prof K K' ν β) hωm hKω0 hωb hup3
      hKpF_ifc.1.aestronglyMeasurable hWpF_ifc.1.aestronglyMeasurable
      hKbF_ifc.1.aestronglyMeasurable hWbF_ifc.1.aestronglyMeasurable
      hcomp_pF hcomp_bF (fun q => (hFull_split q).1) (fun q => (hFull_split q).2)
      (fun q => (hAmb_split q).2.2.1) (fun q => (hAmb_split q).2.2.2)
    intro q
    obtain ⟨hpR_i, hpR_b, hbR_i, hbR_b⟩ := hDF_red q
    obtain ⟨hpF_i, hpF_b, hbF_i, hbF_b⟩ := hDF_full q
    have hcoeff_le : (3 + N_3 * a ^ ((1 : ℝ) / 4)) * N_q q ≤ C_mom q * N := by
      calc (3 + N_3 * a ^ ((1 : ℝ) / 4)) * (C_mom q * N0)
          = C_mom q * ((3 + N_3 * a ^ ((1 : ℝ) / 4)) * N0) := by ring
        _ ≤ C_mom q * N := mul_le_mul_of_nonneg_left hcombo_le (hCmom0 q).le
    rw [hωOp_eq]
    exact ⟨hpR_i, hpR_b.trans (div_le_div_of_nonneg_right hcoeff_le (by positivity)),
      hpF_i, hpF_b.trans (div_le_div_of_nonneg_right hcoeff_le (by positivity)),
      hbR_i, hbR_b.trans (div_le_div_of_nonneg_right hcoeff_le (by positivity)),
      hbF_i, hbF_b.trans (div_le_div_of_nonneg_right hcoeff_le (by positivity))⟩
  · -- Section 2 of conclusion: (`depthobsv4:central`) static pinned central columns `χ_i`
    let φX : X2Space a :=
      ![(Canon.phiS K K' ν β hν1 hν2.le ha).1, (Canon.phiA K K' ν β hν1 hν2.le ha).1] i
    let φY : Y0Space a P M := toY0 (M := M) ha (prof K K' ν β) hP0 φX (hφ_dom i)
    have hc_eq : Canon.pin K K' ω ν β φX = pinY0 K K' ν β M ω φY := by
      have h1 : Canon.pin K K' ω ν β φX = R10.pinX (a := a) ha ω P
          (asmW' K K' β ν (mZero K K' β ν)) φX :=
        Canon.pin_eq_pinX ha hP0 hω hωs (hφ_dom i).2
      have h2 : pinY0 K K' ν β M ω φY = R10.pinX (a := a) ha ω P
          (asmW' K K' β ν (mZero K K' β ν)) φX :=
        pinY0_toY0_eq_pinX ha hP0 hω hωs hpin_in (hφ_dom i)
      exact h1.trans h2.symm
    let c_i : ℂ := Canon.pin K K' ω ν β φX
    let χX : X2Space a := φX - c_i • Fa K K' ν β
    have hφX_dom : R10.pairFormDomain ha φX := hφ_dom i
    have hFaX_dom : R10.pairFormDomain ha (Fa K K' ν β) := hFa_dom
    have hχ_dom : R10.pairFormDomain ha χX := hφX_dom.sub (hFaX_dom.smul c_i)
    have hχY_eq : toY0 (M := M) ha (prof K K' ν β) hP0 χX hχ_dom =
        φY - pinY0 K K' ν β M ω φY • FaY0 K K' ν β M := by
      have h1 := toY0_sub (M := M) (Pr := prof K K' ν β) (hP0 := hP0) hφX_dom (hFaX_dom.smul c_i)
      have h2 := toY0_smul (M := M) (Pr := prof K K' ν β) (hP0 := hP0) c_i hFaX_dom
      rw [h2, ← FaY0_eq ha hP0 hFaX_dom] at h1
      change toY0 ha (prof K K' ν β) hP0 (φX - c_i • Fa K K' ν β) (hφX_dom.sub (hFaX_dom.smul c_i)) = _
      rw [h1]
      change φY - Canon.pin K K' ω ν β φX • FaY0 K K' ν β M = _
      rw [hc_eq]
    obtain ⟨hci_bd, hχY_bd⟩ := hpin_split i (hφ_dom i)
    have hci_N0 : ‖c_i‖ ≤ N0 / P := by
      change ‖Canon.pin K K' ω ν β φX‖ ≤ N0 / P
      rw [hc_eq]; exact hci_bd.trans (div_le_div_of_nonneg_right hNcm_le hP0_let.le)
    have hχY_N0 : ‖toY0 (M := M) ha (prof K K' ν β) hP0 χX hχ_dom‖ ≤ N0 / P := by
      rw [hχY_eq]; exact hχY_bd.trans (div_le_div_of_nonneg_right hNcm_le hP0_let.le)
    have hsup_bd : R10.stripSup ha P M χX ≤ N0 / P := by
      have h1 : ‖(toY0 (M := M) ha (prof K K' ν β) hP0 χX hχ_dom).1‖ ≤ N0 / P :=
        (norm_fst_le _).trans hχY_N0
      rwa [toY0, BurnRows.norm_obsMap] at h1
    have hsE_bd : a ^ (-(1 : ℝ) / 4) * ‖mulOp sE hsEm (Real.sqrt_nonneg _) hsEb χX.1‖ ≤ N0 / P := by
      have h1 : ‖(toY0 (M := M) ha (prof K K' ν β) hP0 χX hχ_dom).2‖ ≤ N0 / P :=
        (norm_snd_le _).trans hχY_N0
      change ‖((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (prof K K' ν β).SE.op χX.1‖ ≤ N0 / P at h1
      rw [prof_SE_eq_mulOp (a := a) (prof K K' ν β), norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha0.le _)] at h1
      rwa [show -(1 / 4 : ℝ) = -(1 : ℝ) / 4 by ring] at h1
    have hχu_bd : ‖χX.1‖ ≤ N0 + N0 ^ 2 := by
      have hφu : ‖φX.1‖ ≤ N0 := ((norm_fst_le φX).trans (hφX_bd i)).trans hNcm_le
      have hFau : ‖(Fa K K' ν β).1‖ ≤ N0 * P :=
        ((norm_fst_le _).trans hFaX_obs).trans (mul_le_mul_of_nonneg_right hNobs_le hP0_let.le)
      calc ‖χX.1‖ = ‖φX.1 - c_i • (Fa K K' ν β).1‖ := rfl
        _ ≤ ‖φX.1‖ + ‖c_i‖ * ‖(Fa K K' ν β).1‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_smul]
        _ ≤ N0 + (N0 / P) * (N0 * P) := add_le_add hφu (mul_le_mul hci_N0 hFau (norm_nonneg _) (by positivity))
        _ = N0 + N0 ^ 2 := by field_simp [hP0_let.ne']
    have hmul_bd := Wave2.depthobsv4_mulOp_norm_le hωm hsEm hKω0 (Real.sqrt_nonneg _) hωb hsEb hN3_nn
      (Real.rpow_nonneg hP0_let.le _) hsE0 hup3 χX.1
    have ha14_cancel : a ^ ((1 : ℝ) / 4) * a ^ (-(1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add ha0]; norm_num
    have hsE_unw : ‖mulOp sE hsEm (Real.sqrt_nonneg _) hsEb χX.1‖ ≤ a ^ ((1 : ℝ) / 4) * (N0 / P) := by
      have h1 := mul_le_mul_of_nonneg_left hsE_bd (Real.rpow_pos_of_pos ha0 ((1 : ℝ) / 4)).le
      rwa [← mul_assoc, ha14_cancel, one_mul] at h1
    have hP3_le : P ^ (-(3 : ℝ)) ≤ 1 / P := by
      calc P ^ (-(3 : ℝ)) ≤ P ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1_let (by norm_num)
        _ = 1 / P := by rw [Real.rpow_neg_one, one_div]
    have hω_bd : ‖omegaStarOp K K' ν β ρ j c₀ B Δ V d A χX.1‖ ≤
        (N_3 * a ^ ((1 : ℝ) / 4) * N0 + (N0 + N0 ^ 2)) / P := by
      rw [hωOp_eq]
      refine hmul_bd.trans ?_
      have ht1 : N_3 * ‖mulOp sE hsEm (Real.sqrt_nonneg _) hsEb χX.1‖ ≤
          N_3 * a ^ ((1 : ℝ) / 4) * N0 / P :=
        (mul_le_mul_of_nonneg_left hsE_unw hN3_nn).trans_eq (by ring)
      have ht2 : P ^ (-(3 : ℝ)) * ‖χX.1‖ ≤ (N0 + N0 ^ 2) / P :=
        (mul_le_mul hP3_le hχu_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact (add_le_add ht1 ht2).trans_eq (by ring)
    change R10.stripSup ha P M χX + ‖omegaStarOp K K' ν β ρ j c₀ B Δ V d A χX.1‖ ≤ N / P
    calc R10.stripSup ha P M χX + ‖omegaStarOp K K' ν β ρ j c₀ B Δ V d A χX.1‖
        ≤ N0 / P + (N_3 * a ^ ((1 : ℝ) / 4) * N0 + (N0 + N0 ^ 2)) / P := add_le_add hsup_bd hω_bd
      _ = ((1 + N_3 * a ^ ((1 : ℝ) / 4)) * N0 + (N0 + N0 ^ 2)) / P := by ring
      _ ≤ N / P := div_le_div_of_nonneg_right hstat_le hP0_let.le

end Headline

end ThermoBlowup.Actual
