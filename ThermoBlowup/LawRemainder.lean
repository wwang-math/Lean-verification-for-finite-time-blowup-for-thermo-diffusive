/-
# The exact law remainder on its negative interval (Lemma `depthobsv4:scalar`)

Fix an integer `ρ ≥ 2` and put
`Q_B(z) = B[(1 + z/(ρB))^ρ - 1] - z`, `κ_ρ = (1 - 1/ρ)^ρ < e^{-1} < 1/2`.

> **Lemma `depthobsv4:scalar`.** For each fixed `ε > 0`, for sufficiently large `a`,
> `0 ≤ Q_B(A - d) ≤ (κ_ρ + ε) d + C_{ρ,ε} A²/B` whenever `d ≥ 0`, `z = A - d ≥ -B`,
> `|A| ≤ N₀(a)` (and `B = B(a)` dominates every fixed polynomial in `a`).

The only role of "`a` large" is to make `|A|/B` small. We prove the inequality for
`|A| ≤ θ B` with an explicit `θ = θ(ρ, ε) > 0` and `C_{ρ,ε} = 2^ρ (1 + κ_ρ/ε)²`
(`depthobs_scalar`), and then the paper's formulation for `N₀(a)/B(a) → 0`
(`depthobs_scalar_eventually`).

The proof follows the paper. Bernoulli's inequality gives `Q_B ≥ 0`; convexity of `t^ρ` gives
the chord bound `Q_B(-u) ≤ κ_ρ u` on `[0, B]`; and an explicit second-order bound
`(1+t)^ρ - 1 - ρt ≤ ρ² 2^ρ t²` for `|t| ≤ 1` replaces Taylor's formula.
-/
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Filter.AtTopBot.Basic

open Real Set Filter Topology Finset

namespace ThermoBlowup

/-- The law remainder `Q_B(z) = B[(1 + z/(ρB))^ρ - 1] - z`. -/
noncomputable def lawRem (ρ : ℕ) (B z : ℝ) : ℝ := B * ((1 + z / (ρ * B)) ^ ρ - 1) - z

/-- `κ_ρ = (1 - 1/ρ)^ρ`. -/
noncomputable def kappaRho (ρ : ℕ) : ℝ := (1 - 1 / (ρ : ℝ)) ^ ρ

lemma one_sub_inv_nonneg {ρ : ℕ} (hρ : 1 ≤ ρ) : 0 ≤ 1 - 1 / (ρ : ℝ) := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  rw [sub_nonneg, div_le_one hρ0]
  exact_mod_cast hρ

lemma kappaRho_nonneg {ρ : ℕ} (hρ : 1 ≤ ρ) : 0 ≤ kappaRho ρ :=
  pow_nonneg (one_sub_inv_nonneg hρ) ρ

/-- `κ_ρ < e^{-1}` (from `log(1 - 1/ρ) < -1/ρ`). -/
theorem kappaRho_lt_exp {ρ : ℕ} (hρ : 1 ≤ ρ) : kappaRho ρ < exp (-1) := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  have h1 : 1 - 1 / (ρ : ℝ) < exp (-1 / ρ) := by
    have := add_one_lt_exp (show -1 / (ρ : ℝ) ≠ 0 from div_ne_zero (by norm_num) hρ0.ne')
    have e : -1 / (ρ : ℝ) + 1 = 1 - 1 / ρ := by ring
    linarith
  calc kappaRho ρ = (1 - 1 / (ρ : ℝ)) ^ ρ := rfl
    _ < exp (-1 / ρ) ^ ρ := pow_lt_pow_left₀ h1 (one_sub_inv_nonneg hρ) (by omega)
    _ = exp (-1) := by
      rw [← exp_nat_mul]
      congr 1
      field_simp

/-- `e^{-1} < 1/2`. -/
theorem exp_neg_one_lt_half : exp (-1) < 1 / 2 := by
  have h : (2 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  calc exp (-1) = 1 / exp 1 := by rw [exp_neg, one_div]
    _ < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) h

/-- `Q_B(z) ≥ 0` for `z ≥ -B` (Bernoulli's inequality). -/
theorem lawRem_nonneg {ρ : ℕ} (hρ : 1 ≤ ρ) {B z : ℝ} (hB : 0 < B) (hz : -B ≤ z) :
    0 ≤ lawRem ρ B z := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : -2 ≤ z / (ρ * B) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hb := one_add_mul_le_pow ht ρ
  have e : (ρ : ℝ) * (z / (ρ * B)) = z / B := by field_simp
  rw [e] at hb
  have e2 : B * (z / B) = z := by field_simp
  unfold lawRem
  nlinarith [mul_le_mul_of_nonneg_left hb hB.le]

/-- The chord bound `Q_B(-u) ≤ κ_ρ u` for `0 ≤ u ≤ B` (convexity of `t ↦ t^ρ`). -/
theorem lawRem_chord {ρ : ℕ} (hρ : 1 ≤ ρ) {B u : ℝ} (hB : 0 < B) (hu0 : 0 ≤ u) (huB : u ≤ B) :
    lawRem ρ B (-u) ≤ kappaRho ρ * u := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  have hs0 : 0 ≤ u / B := div_nonneg hu0 hB.le
  have hs1 : u / B ≤ 1 := (div_le_one hB).mpr huB
  have hconv := (convexOn_pow ρ).2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show 1 - 1 / (ρ : ℝ) ∈ Set.Ici 0 from one_sub_inv_nonneg hρ)
    (show 0 ≤ 1 - u / B by linarith) hs0 (by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at hconv
  have e1 : 1 - u / B + u / B * (1 - 1 / (ρ : ℝ)) = 1 + -u / (ρ * B) := by
    field_simp
    ring
  rw [e1] at hconv
  have h2 : B * ((1 + -u / (ρ * B)) ^ ρ - 1) ≤
      B * (1 - u / B + u / B * (1 - 1 / (ρ : ℝ)) ^ ρ - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hB.le
  have e2 : B * (1 - u / B + u / B * (1 - 1 / (ρ : ℝ)) ^ ρ - 1) =
      -u + (1 - 1 / (ρ : ℝ)) ^ ρ * u := by
    field_simp
    ring
  unfold lawRem kappaRho
  linarith

/-- An explicit second-order bound: `(1+t)^ρ - 1 - ρt ≤ ρ² 2^ρ t²` for `|t| ≤ 1`. -/
theorem one_add_pow_sub_le {ρ : ℕ} {t : ℝ} (ht : |t| ≤ 1) :
    (1 + t) ^ ρ - 1 - ρ * t ≤ (ρ : ℝ) ^ 2 * 2 ^ ρ * t ^ 2 := by
  have hgeom : ∀ k : ℕ, (1 + t) ^ k - 1 = t * ∑ j ∈ range k, (1 + t) ^ j := by
    intro k
    rw [← geom_sum_mul (1 + t) k]
    ring
  have e : (1 + t) ^ ρ - 1 - ρ * t = t * ∑ k ∈ range ρ, ((1 + t) ^ k - 1) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub, hgeom ρ]
    ring
  have e2 : (1 + t) ^ ρ - 1 - ρ * t = t ^ 2 * ∑ k ∈ range ρ, ∑ j ∈ range k, (1 + t) ^ j := by
    rw [e]
    simp_rw [hgeom]
    rw [← mul_sum]
    ring
  rw [e2]
  have hpos : 0 ≤ 1 + t := by linarith [neg_abs_le t]
  have hle2 : 1 + t ≤ 2 := by linarith [le_abs_self t]
  have hsum : ∑ k ∈ range ρ, ∑ j ∈ range k, (1 + t) ^ j ≤ (ρ : ℝ) ^ 2 * 2 ^ ρ := by
    calc ∑ k ∈ range ρ, ∑ j ∈ range k, (1 + t) ^ j
        ≤ ∑ k ∈ range ρ, ∑ j ∈ range k, (2 : ℝ) ^ ρ := by
          apply sum_le_sum
          intro k hk
          apply sum_le_sum
          intro j hj
          simp only [Finset.mem_range] at hk hj
          exact (pow_le_pow_left₀ hpos hle2 j).trans
            (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = ∑ k ∈ range ρ, (k : ℝ) * 2 ^ ρ := by simp [sum_const, card_range]
      _ ≤ ∑ k ∈ range ρ, (ρ : ℝ) * 2 ^ ρ := by
          apply sum_le_sum
          intro k hk
          simp only [Finset.mem_range] at hk
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) (by positivity)
      _ = (ρ : ℝ) ^ 2 * 2 ^ ρ := by simp [sum_const, card_range]; ring
  calc t ^ 2 * ∑ k ∈ range ρ, ∑ j ∈ range k, (1 + t) ^ j ≤ t ^ 2 * ((ρ : ℝ) ^ 2 * 2 ^ ρ) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg t)
    _ = (ρ : ℝ) ^ 2 * 2 ^ ρ * t ^ 2 := by ring

/-- `Q_B(z) ≤ 2^ρ z²/B` for `|z| ≤ ρB`. -/
theorem lawRem_le_sq {ρ : ℕ} (hρ : 1 ≤ ρ) {B z : ℝ} (hB : 0 < B) (hz : |z| ≤ ρ * B) :
    lawRem ρ B z ≤ 2 ^ ρ * z ^ 2 / B := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  have htab : |z / (ρ * B)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ρ * B), div_le_one (by positivity)]
    exact hz
  have h := one_add_pow_sub_le (ρ := ρ) htab
  have hBt : B * (ρ * (z / (ρ * B))) = z := by field_simp
  calc lawRem ρ B z = B * ((1 + z / (ρ * B)) ^ ρ - 1 - ρ * (z / (ρ * B))) := by
        unfold lawRem
        linear_combination hBt
    _ ≤ B * ((ρ : ℝ) ^ 2 * 2 ^ ρ * (z / (ρ * B)) ^ 2) := mul_le_mul_of_nonneg_left h hB.le
    _ = 2 ^ ρ * z ^ 2 / B := by
        field_simp

/-- **Lemma `depthobsv4:scalar`**, with "large `a`" made explicit as `|A| ≤ θ B`: for every
`ε > 0` there are `C, θ > 0` (namely `C = 2^ρ (1 + κ_ρ/ε)²`, `θ = (1 + κ_ρ/ε)⁻¹`) such that
`0 ≤ Q_B(A - d) ≤ (κ_ρ + ε) d + C A²/B` whenever `B > 0`, `d ≥ 0`, `A - d ≥ -B` and
`|A| ≤ θ B`. -/
theorem depthobs_scalar {ρ : ℕ} (hρ : 2 ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C θ : ℝ, 0 < θ ∧ ∀ B A d : ℝ, 0 < B → 0 ≤ d → -B ≤ A - d → |A| ≤ θ * B →
      0 ≤ lawRem ρ B (A - d) ∧
        lawRem ρ B (A - d) ≤ (kappaRho ρ + ε) * d + C * A ^ 2 / B := by
  have hρ1 : 1 ≤ ρ := by omega
  have hρR : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hκ0 := kappaRho_nonneg hρ1
  set κ := kappaRho ρ with hκ
  set M := 1 + κ / ε with hMdef
  have hM : 1 ≤ M := by have := div_nonneg hκ0 hε.le; linarith
  have hM0 : 0 < M := by linarith
  refine ⟨2 ^ ρ * M ^ 2, 1 / M, by positivity, fun B A d hB hd hz hA => ⟨lawRem_nonneg hρ1 hB hz, ?_⟩⟩
  have hAB : M * |A| ≤ B := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hM0] at hA
    linarith
  have hAB' : |A| ≤ B := le_trans (le_mul_of_one_le_left (abs_nonneg A) hM) hAB
  have hρB : B ≤ ρ * B := le_mul_of_one_le_left hB.le hρR
  have hCA : 0 ≤ 2 ^ ρ * M ^ 2 * A ^ 2 / B := by positivity
  rcases le_or_gt 0 (A - d) with hpos | hneg
  · -- `0 ≤ A - d ≤ |A|`: the quadratic bound
    have hz1 : |A - d| ≤ |A| := by rw [abs_of_nonneg hpos]; linarith [le_abs_self A]
    have h := lawRem_le_sq hρ1 hB (le_trans hz1 (le_trans hAB' hρB))
    have hsq : (A - d) ^ 2 ≤ M ^ 2 * A ^ 2 := by
      have h1 : (A - d) ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs (A - d), ← sq_abs A]
        exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
      have h2 : A ^ 2 ≤ M ^ 2 * A ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg A) (by nlinarith)
      linarith
    have h3 : 2 ^ ρ * (A - d) ^ 2 / B ≤ 2 ^ ρ * M ^ 2 * A ^ 2 / B := by
      apply div_le_div_of_nonneg_right _ hB.le
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ ρ)
      linarith
    have h4 : 0 ≤ (κ + ε) * d := mul_nonneg (by linarith) hd
    linarith
  · rcases le_or_gt (κ * |A| / ε) d with hdbig | hdsmall
    · -- the chord bound
      have hu0 : 0 ≤ d - A := by linarith
      have huB : d - A ≤ B := by linarith
      have h := lawRem_chord hρ1 hB hu0 huB
      rw [show -(d - A) = A - d by ring] at h
      have h1 : κ * |A| ≤ ε * d := by
        rw [div_le_iff₀ hε] at hdbig
        linarith
      have h2 : κ * (d - A) ≤ κ * d + κ * |A| := by
        have := neg_abs_le A
        nlinarith
      nlinarith
    · -- the quadratic bound with `|A - d| ≤ M |A|`
      have hz1 : |A - d| ≤ M * |A| := by
        rw [abs_of_neg hneg]
        have h1 : d < κ * |A| / ε := hdsmall
        have h2 : κ * |A| / ε = κ / ε * |A| := by ring
        have := neg_abs_le A
        rw [hMdef]
        nlinarith
      have h := lawRem_le_sq hρ1 hB (le_trans hz1 (le_trans hAB hρB))
      have hsq : (A - d) ^ 2 ≤ M ^ 2 * A ^ 2 := by
        rw [← sq_abs (A - d), ← sq_abs A, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
      have h3 : 2 ^ ρ * (A - d) ^ 2 / B ≤ 2 ^ ρ * M ^ 2 * A ^ 2 / B := by
        apply div_le_div_of_nonneg_right _ hB.le
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ ρ)
        linarith
      have h4 : 0 ≤ (κ + ε) * d := mul_nonneg (by linarith) hd
      linarith

/-- **Lemma `depthobsv4:scalar`**, in the paper's form: if `B(a) > 0` eventually and
`N₀(a)/B(a) → 0` (`B` dominates the polynomial `N₀`), then for each fixed `ε > 0` there is
`C_{ρ,ε}` such that, for all sufficiently large `a`,
`0 ≤ Q_B(A - d) ≤ (κ_ρ + ε) d + C_{ρ,ε} A²/B` whenever `d ≥ 0`, `A - d ≥ -B`, `|A| ≤ N₀(a)`. -/
theorem depthobs_scalar_eventually {ρ : ℕ} (hρ : 2 ≤ ρ) {ε : ℝ} (hε : 0 < ε)
    {N₀ B : ℝ → ℝ} (hB : ∀ᶠ a in atTop, 0 < B a)
    (hdom : Tendsto (fun a => N₀ a / B a) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ a in atTop, ∀ A d : ℝ, 0 ≤ d → -B a ≤ A - d → |A| ≤ N₀ a →
      0 ≤ lawRem ρ (B a) (A - d) ∧
        lawRem ρ (B a) (A - d) ≤ (kappaRho ρ + ε) * d + C * A ^ 2 / B a := by
  obtain ⟨C, θ, hθ, h⟩ := depthobs_scalar hρ hε
  refine ⟨C, ?_⟩
  filter_upwards [hB, hdom.eventually (gt_mem_nhds hθ)] with a hBa hsmall A d hd hz hA
  refine h (B a) A d hBa hd hz ?_
  rw [div_lt_iff₀ hBa] at hsmall
  linarith

end ThermoBlowup
