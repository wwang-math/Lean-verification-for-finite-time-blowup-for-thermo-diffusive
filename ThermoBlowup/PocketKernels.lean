/-
Copyright (c) 2026. All rights reserved.

# The scalar kernels with their zero residues displayed (Lemma `pocketv4:kernels`)

For the constructed family, fixed `ν ∈ [1/2, 1)`, `c > 0`, `K_Z > 0` and all large `β`, at every
`0 < |z| ≤ a/32` (`pocketv4_kernels_family`):
* the conjugated rows `Φ̂_z(x, ·)`, `Γ̂_z(x, ·)` and columns `Φ̂_z(·, y)`, `Γ̂_z(·, y)` have `L²`
  norms `≤ C(a^{-3/4} + a^{1/4}/|z|)` (equation `pocketv4:globalrows`; `CommonHyp.fuel_kernel_row`,
  `CommonHyp.fuel_kernel_col`, `freeResolvent_kernel_row`, `freeResolvent_kernel_col`);
* the kernel values `|Φ̂_z(x, y)| + |Γ̂_z(x, y)| ≤ C(a^{-1/2} + a^{1/2}/|z|)` (equation
  `pocketv4:globalpoint`; `CommonHyp.fuel_point_kernel`, `thermal_point_kernel`);
* if `|z| ≥ ca²/P`, then `|Γ̂_z(x, y)| ≤ Ca^{-1/2}` for `x, y ≥ x_c = x(-K_Z log P)` (equation
  `pocketv4:localthermal`): the explicit residue split `thermal_local_kernel` and the residue
  `|z|⁻¹e^{-a(x² + y²)/4}/h₀² ≤ 24/(ca)` at the cold edge (`residue_arith`, with
  `P ≤ 8√ae^{a/2}` and `a(K_Z log P + |c₀|) ≤ P`).
The fractional powers are handled through `q = a^{1/4}` (`qpow_facts`).
-/
import ThermoBlowup.FLResAnnulus

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section PocketKernelArith

/-- The quarter power `q = a^{1/4}`: `q⁴ = a`, `√a = q²`, `a^{3/4} = q³`. -/
lemma qpow_facts {a : ℝ} (ha : 0 < a) :
    0 < Real.sqrt (Real.sqrt a) ∧ Real.sqrt (Real.sqrt a) ^ 4 = a ∧
      Real.sqrt a = Real.sqrt (Real.sqrt a) ^ 2 ∧
      Real.sqrt (Real.sqrt (a ^ 3)) = Real.sqrt (Real.sqrt a) ^ 3 := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hq : 0 < Real.sqrt (Real.sqrt a) := Real.sqrt_pos.mpr hs
  have h2 : Real.sqrt (Real.sqrt a) ^ 2 = Real.sqrt a := Real.sq_sqrt hs.le
  have h4 : Real.sqrt (Real.sqrt a) ^ 4 = a := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2, Real.sq_sqrt ha.le]
  refine ⟨hq, h4, h2.symm, ?_⟩
  have e : a ^ 3 = (Real.sqrt (Real.sqrt a) ^ 3) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul, h4]
  rw [e, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sqrt_sq (by positivity), pow_two,
    Real.sqrt_mul_self (by positivity)]

/-- `x⁴ ≤ c⁴` gives `x ≤ c` for `x, c ≥ 0`. -/
lemma le_of_pow_four_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 4 ≤ c ^ 4) : x ≤ c :=
  (pow_le_pow_iff_left₀ hx hc (by norm_num)).mp h

/-- `x⁸ ≤ c⁸` gives `x ≤ c` for `x, c ≥ 0`. -/
lemma le_of_pow_eight_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 8 ≤ c ^ 8) : x ≤ c :=
  (pow_le_pow_iff_left₀ hx hc (by norm_num)).mp h

/-- The fuel point value: `A + (8a + |z|)B(C₁ + C₂) ≤ (7 + 342Q + 36N)(a^{-1/2} + a^{1/2}/|z|)`
from `A⁸ ≤ 2²²/a⁴`, `B⁴ ≤ 9/a³`, `C₁⁴ ≤ 5aN⁴/|z|⁴`, `C₂⁴ ≤ 116352Q⁴/(a + |z|)³`. -/
lemma fuel_point_arith {a r A B C₁ C₂ N Q : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r ≤ a / 32)
    (hN : 0 ≤ N) (hQ : 0 ≤ Q) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hA : A ^ 8 ≤ 2 ^ 22 / a ^ 4) (hB : B ^ 4 ≤ 9 / a ^ 3)
    (hC₁ : C₁ ^ 4 ≤ 5 * a * N ^ 4 / r ^ 4) (hC₂ : C₂ ^ 4 ≤ 116352 * Q ^ 4 / (a + r) ^ 3) :
    A + (8 * a + r) * B * (C₁ + C₂) ≤
      (7 + 342 * Q + 36 * N) * (1 / Real.sqrt a + Real.sqrt a / r) := by
  obtain ⟨hq, h4, h2, -⟩ := qpow_facts ha
  set q := Real.sqrt (Real.sqrt a) with hqd
  rw [h2]
  have hq4 : 0 < q ^ 4 := by positivity
  -- the four factors
  have hA' : A ≤ 7 / q ^ 2 := by
    have h : (A * q ^ 2) ^ 8 ≤ 7 ^ 8 := by
      have e : (A * q ^ 2) ^ 8 = A ^ 8 * a ^ 4 := by rw [← h4]; ring
      rw [e]
      calc A ^ 8 * a ^ 4 ≤ 2 ^ 22 / a ^ 4 * a ^ 4 := mul_le_mul_of_nonneg_right hA (by positivity)
        _ = 2 ^ 22 := by field_simp
        _ ≤ 7 ^ 8 := by norm_num
    have := le_of_pow_eight_le (by positivity) (by norm_num) h
    rw [le_div_iff₀ (by positivity)]; exact this
  have hB' : B ≤ 2 / q ^ 3 := by
    have h : (B * q ^ 3) ^ 4 ≤ 2 ^ 4 := by
      have e : (B * q ^ 3) ^ 4 = B ^ 4 * a ^ 3 := by rw [← h4]; ring
      rw [e]
      calc B ^ 4 * a ^ 3 ≤ 9 / a ^ 3 * a ^ 3 := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = 9 := by field_simp
        _ ≤ 2 ^ 4 := by norm_num
    have := le_of_pow_four_le (by positivity) (by norm_num) h
    rw [le_div_iff₀ (by positivity)]; exact this
  have hC₁' : C₁ ≤ 2 * N * q / r := by
    have h : (C₁ * r) ^ 4 ≤ (2 * N * q) ^ 4 := by
      have e : (2 * N * q) ^ 4 = 16 * a * N ^ 4 := by rw [← h4]; ring
      rw [e, mul_pow]
      calc C₁ ^ 4 * r ^ 4 ≤ 5 * a * N ^ 4 / r ^ 4 * r ^ 4 :=
            mul_le_mul_of_nonneg_right hC₁ (by positivity)
        _ = 5 * a * N ^ 4 := by field_simp
        _ ≤ 16 * a * N ^ 4 := by nlinarith [pow_nonneg hN 4]
    have := le_of_pow_four_le (by positivity) (by positivity) h
    rw [le_div_iff₀ hr]; exact this
  have hC₂' : C₂ ≤ 19 * Q / q ^ 3 := by
    have h : (C₂ * q ^ 3) ^ 4 ≤ (19 * Q) ^ 4 := by
      have e : (C₂ * q ^ 3) ^ 4 = C₂ ^ 4 * a ^ 3 := by rw [← h4]; ring
      rw [e]
      have h1 : 116352 * Q ^ 4 / (a + r) ^ 3 ≤ 116352 * Q ^ 4 / a ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ ha.le (by linarith) 3)
      calc C₂ ^ 4 * a ^ 3 ≤ 116352 * Q ^ 4 / a ^ 3 * a ^ 3 :=
            mul_le_mul_of_nonneg_right (hC₂.trans h1) (by positivity)
        _ = 116352 * Q ^ 4 := by field_simp
        _ ≤ (19 * Q) ^ 4 := by nlinarith [pow_nonneg hQ 4]
    have := le_of_pow_four_le (by positivity) (by positivity) h
    rw [le_div_iff₀ (by positivity)]; exact this
  have h9 : 8 * a + r ≤ 9 * q ^ 4 := by rw [h4]; linarith
  have hBC : B * (C₁ + C₂) ≤ 2 / q ^ 3 * (2 * N * q / r + 19 * Q / q ^ 3) :=
    mul_le_mul hB' (add_le_add hC₁' hC₂') (by positivity) (by positivity)
  calc A + (8 * a + r) * B * (C₁ + C₂) = A + (8 * a + r) * (B * (C₁ + C₂)) := by ring
    _ ≤ 7 / q ^ 2 + 9 * q ^ 4 * (2 / q ^ 3 * (2 * N * q / r + 19 * Q / q ^ 3)) :=
        add_le_add hA' (mul_le_mul h9 hBC (by positivity) (by positivity))
    _ = (7 + 342 * Q) * (1 / q ^ 2) + 36 * N * (q ^ 2 / r) := by field_simp; ring
    _ ≤ (7 + 342 * Q + 36 * N) * (1 / q ^ 2 + q ^ 2 / r) := by
        have h1 : 0 ≤ 1 / q ^ 2 := by positivity
        have h2 : 0 ≤ q ^ 2 / r := by positivity
        nlinarith

end PocketKernelArith

section PocketKernelArith2

/-- `uv³ ≤ (u + v)⁴` and `v⁴ ≤ (u + v)⁴` for `u, v ≥ 0`. -/
lemma mixed_pow_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    16 * u * v ^ 3 + 32 * v ^ 4 ≤ (3 * (u + v)) ^ 4 := by
  have h1 : u ≤ u + v := by linarith
  have h2 : v ≤ u + v := by linarith
  have h3 : v ^ 3 ≤ (u + v) ^ 3 := pow_le_pow_left₀ hv h2 3
  have h4 : v ^ 4 ≤ (u + v) ^ 4 := pow_le_pow_left₀ hv h2 4
  have h5 : u * v ^ 3 ≤ (u + v) * (u + v) ^ 3 := mul_le_mul h1 h3 (by positivity) (by positivity)
  have e : (3 * (u + v)) ^ 4 = 81 * (u + v) ^ 4 := by ring
  have e2 : (u + v) * (u + v) ^ 3 = (u + v) ^ 4 := by ring
  rw [e]; rw [e2] at h5
  nlinarith [pow_nonneg (add_nonneg hu hv) 4]

/-- The thermal rows: `‖k‖⁴ ≤ 16/r³ + 32a/r⁴` gives `‖k‖ ≤ 3(a^{-3/4} + a^{1/4}/r)`. -/
lemma therm_row_arith {a r k : ℝ} (ha : 0 < a) (hr : 0 < r) (hk : 0 ≤ k)
    (h : k ^ 4 ≤ 16 / r ^ 3 + 32 * a / r ^ 4) :
    k ≤ 3 * (1 / Real.sqrt (Real.sqrt (a ^ 3)) + Real.sqrt (Real.sqrt a) / r) := by
  obtain ⟨hq, h4, -, h3⟩ := qpow_facts ha
  rw [h3]
  set q := Real.sqrt (Real.sqrt a) with hqd
  have hu : 0 ≤ 1 / q ^ 3 := by positivity
  have hv : 0 ≤ q / r := by positivity
  have e1 : 16 / r ^ 3 + 32 * a / r ^ 4 = 16 * (1 / q ^ 3) * (q / r) ^ 3 + 32 * (q / r) ^ 4 := by
    rw [← h4]; field_simp
  rw [e1] at h
  exact le_of_pow_four_le hk (by positivity) (h.trans (mixed_pow_le hu hv))

/-- The fuel rows: `‖k₁‖⁴ ≤ 5aN⁴/r⁴`, `‖k₂‖⁴ ≤ 116352Q⁴/(a + r)³` give
`‖k₁‖ + ‖k₂‖ ≤ (2N + 19Q)(a^{-3/4} + a^{1/4}/r)`. -/
lemma fuel_row_arith {a r k₁ k₂ N Q : ℝ} (ha : 0 < a) (hr : 0 < r) (hN : 0 ≤ N) (hQ : 0 ≤ Q)
    (hk₁0 : 0 ≤ k₁) (hk₂0 : 0 ≤ k₂) (hk₁ : k₁ ^ 4 ≤ 5 * a * N ^ 4 / r ^ 4)
    (hk₂ : k₂ ^ 4 ≤ 116352 * Q ^ 4 / (a + r) ^ 3) :
    k₁ + k₂ ≤ (2 * N + 19 * Q) * (1 / Real.sqrt (Real.sqrt (a ^ 3)) +
      Real.sqrt (Real.sqrt a) / r) := by
  obtain ⟨hq, h4, -, h3⟩ := qpow_facts ha
  rw [h3]
  set q := Real.sqrt (Real.sqrt a) with hqd
  have hC₁' : k₁ ≤ 2 * N * q / r := by
    have h : (k₁ * r) ^ 4 ≤ (2 * N * q) ^ 4 := by
      have e : (2 * N * q) ^ 4 = 16 * a * N ^ 4 := by rw [← h4]; ring
      rw [e, mul_pow]
      calc k₁ ^ 4 * r ^ 4 ≤ 5 * a * N ^ 4 / r ^ 4 * r ^ 4 :=
            mul_le_mul_of_nonneg_right hk₁ (by positivity)
        _ = 5 * a * N ^ 4 := by field_simp
        _ ≤ 16 * a * N ^ 4 := by nlinarith [pow_nonneg hN 4]
    have := le_of_pow_four_le (by positivity) (by positivity) h
    rw [le_div_iff₀ hr]; exact this
  have hC₂' : k₂ ≤ 19 * Q / q ^ 3 := by
    have h : (k₂ * q ^ 3) ^ 4 ≤ (19 * Q) ^ 4 := by
      have e : (k₂ * q ^ 3) ^ 4 = k₂ ^ 4 * a ^ 3 := by rw [← h4]; ring
      rw [e]
      have h1 : 116352 * Q ^ 4 / (a + r) ^ 3 ≤ 116352 * Q ^ 4 / a ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ ha.le (by linarith) 3)
      calc k₂ ^ 4 * a ^ 3 ≤ 116352 * Q ^ 4 / a ^ 3 * a ^ 3 :=
            mul_le_mul_of_nonneg_right (hk₂.trans h1) (by positivity)
        _ = 116352 * Q ^ 4 := by field_simp
        _ ≤ (19 * Q) ^ 4 := by nlinarith [pow_nonneg hQ 4]
    have := le_of_pow_four_le (by positivity) (by positivity) h
    rw [le_div_iff₀ (by positivity)]; exact this
  have h1 : 0 ≤ 1 / q ^ 3 := by positivity
  have h2 : 0 ≤ q / r := by positivity
  calc k₁ + k₂ ≤ 2 * N * q / r + 19 * Q / q ^ 3 := add_le_add hC₁' hC₂'
    _ = 2 * N * (q / r) + 19 * Q * (1 / q ^ 3) := by ring
    _ ≤ (2 * N + 19 * Q) * (1 / q ^ 3 + q / r) := by nlinarith

/-- The thermal point value: `A + (8a + r)BC ≤ 29(a^{-1/2} + a^{1/2}/r)` from `A⁸ ≤ 2⁷/a⁴`,
`B⁴ ≤ 1/a³`, `C⁴ ≤ 16/r³ + 32a/r⁴`, `r ≤ a/32`. -/
lemma therm_point_arith {a r A B C : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r ≤ a / 32)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hA : A ^ 8 ≤ 2 ^ 7 / a ^ 4) (hB : B ^ 4 ≤ 1 / a ^ 3)
    (hC : C ^ 4 ≤ 16 / r ^ 3 + 32 * a / r ^ 4) :
    A + (8 * a + r) * B * C ≤ 29 * (1 / Real.sqrt a + Real.sqrt a / r) := by
  obtain ⟨hq, h4, h2, -⟩ := qpow_facts ha
  rw [h2]
  set q := Real.sqrt (Real.sqrt a) with hqd
  have hA' : A ≤ 2 / q ^ 2 := by
    have h : (A * q ^ 2) ^ 8 ≤ 2 ^ 8 := by
      have e : (A * q ^ 2) ^ 8 = A ^ 8 * a ^ 4 := by rw [← h4]; ring
      rw [e]
      calc A ^ 8 * a ^ 4 ≤ 2 ^ 7 / a ^ 4 * a ^ 4 := mul_le_mul_of_nonneg_right hA (by positivity)
        _ = 2 ^ 7 := by field_simp
        _ ≤ 2 ^ 8 := by norm_num
    have := le_of_pow_eight_le (by positivity) (by norm_num) h
    rw [le_div_iff₀ (by positivity)]; exact this
  have hB' : B ≤ 1 / q ^ 3 := by
    have h : (B * q ^ 3) ^ 4 ≤ 1 ^ 4 := by
      have e : (B * q ^ 3) ^ 4 = B ^ 4 * a ^ 3 := by rw [← h4]; ring
      rw [e]
      calc B ^ 4 * a ^ 3 ≤ 1 / a ^ 3 * a ^ 3 := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = 1 ^ 4 := by field_simp
    have := le_of_pow_four_le (by positivity) (by norm_num) h
    rw [le_div_iff₀ (by positivity)]; exact this
  -- `qC ≤ 3(u + v)` with `u = 1/q²`, `v = q²/r`
  have hu : 0 ≤ 1 / q ^ 2 := by positivity
  have hv : 0 ≤ q ^ 2 / r := by positivity
  have hqC : q * C ≤ 3 * (1 / q ^ 2 + q ^ 2 / r) := by
    have h : (q * C) ^ 4 ≤ 16 * (1 / q ^ 2) * (q ^ 2 / r) ^ 3 + 32 * (q ^ 2 / r) ^ 4 := by
      have e : 16 * (1 / q ^ 2) * (q ^ 2 / r) ^ 3 + 32 * (q ^ 2 / r) ^ 4 =
          q ^ 4 * (16 / r ^ 3 + 32 * a / r ^ 4) := by rw [← h4]; field_simp
      rw [e, mul_pow]
      exact mul_le_mul_of_nonneg_left hC (by positivity)
    exact le_of_pow_four_le (by positivity) (by positivity) (h.trans (mixed_pow_le hu hv))
  have h9 : 8 * a + r ≤ 9 * q ^ 4 := by rw [h4]; linarith
  calc A + (8 * a + r) * B * C ≤ 2 / q ^ 2 + 9 * q ^ 4 * (1 / q ^ 3) * C := by
        have := mul_le_mul (mul_le_mul h9 hB' hB0 (by positivity)) (le_refl C) hC0
          (by positivity)
        linarith
    _ = 2 * (1 / q ^ 2) + 9 * (q * C) := by field_simp
    _ ≤ 2 * (1 / q ^ 2) + 9 * (3 * (1 / q ^ 2 + q ^ 2 / r)) := by linarith
    _ ≤ 29 * (1 / q ^ 2 + q ^ 2 / r) := by nlinarith

end PocketKernelArith2

section PocketKernelArith3

/-- The local thermal point value from the explicit residue split. -/
lemma therm_local_arith {a A B C D E W G R c' : ℝ} (ha : 1 ≤ a) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hC0 : 0 ≤ C) (hD0 : 0 ≤ D) (hE0 : 0 ≤ E) (hA : A ^ 8 ≤ 2 ^ 7 / a ^ 4)
    (hB : B ^ 4 ≤ 1 / a ^ 3) (hC : C ^ 4 ≤ 640 / a ^ 3) (hD : D ^ 4 ≤ 10 / a ^ 3)
    (hE : E ^ 4 ≤ 10 / a ^ 3) (hW0 : 0 ≤ W) (hW : W ≤ Real.sqrt a)
    (hG : G ≤ A + 17 * a / 2 * B * C + 2 / a * W + a * D * E) (hc' : 0 ≤ c') (hR : R ≤ c' / a) :
    G + R ≤ (59 + c') / Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  obtain ⟨hq, h4, h2, -⟩ := qpow_facts ha0
  rw [h2] at hW ⊢
  set q := Real.sqrt (Real.sqrt a) with hqd
  have hq1 : 1 ≤ q := by
    by_contra h; push_neg at h
    have : q ^ 4 < 1 := by
      calc q ^ 4 < 1 ^ 4 := pow_lt_pow_left₀ h hq.le (by norm_num)
        _ = 1 := by norm_num
    linarith
  have b3 : ∀ {X c : ℝ}, 0 ≤ X → 0 ≤ c → X ^ 4 ≤ c ^ 4 / a ^ 3 → X ≤ c / q ^ 3 := by
    intro X c hX hc h
    have h' : (X * q ^ 3) ^ 4 ≤ c ^ 4 := by
      have e : (X * q ^ 3) ^ 4 = X ^ 4 * a ^ 3 := by rw [← h4]; ring
      rw [e]
      calc X ^ 4 * a ^ 3 ≤ c ^ 4 / a ^ 3 * a ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = c ^ 4 := by field_simp
    have := le_of_pow_four_le (by positivity) hc h'
    rw [le_div_iff₀ (by positivity)]; exact this
  have hA' : A ≤ 2 / q ^ 2 := by
    have h : (A * q ^ 2) ^ 8 ≤ 2 ^ 8 := by
      have e : (A * q ^ 2) ^ 8 = A ^ 8 * a ^ 4 := by rw [← h4]; ring
      rw [e]
      calc A ^ 8 * a ^ 4 ≤ 2 ^ 7 / a ^ 4 * a ^ 4 := mul_le_mul_of_nonneg_right hA (by positivity)
        _ = 2 ^ 7 := by field_simp
        _ ≤ 2 ^ 8 := by norm_num
    have := le_of_pow_eight_le (by positivity) (by norm_num) h
    rw [le_div_iff₀ (by positivity)]; exact this
  have hB' : B ≤ 1 / q ^ 3 := b3 hB0 (by norm_num) (by rw [one_pow]; exact hB)
  have hC' : C ≤ 6 / q ^ 3 := b3 hC0 (by norm_num) (hC.trans (by
    apply div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  have hD' : D ≤ 2 / q ^ 3 := b3 hD0 (by norm_num) (hD.trans (by
    apply div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  have hE' : E ≤ 2 / q ^ 3 := b3 hE0 (by norm_num) (hE.trans (by
    apply div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  rw [← h4] at hG hR
  have t1 : 17 * q ^ 4 / 2 * B * C ≤ 51 / q ^ 2 := by
    calc 17 * q ^ 4 / 2 * B * C ≤ 17 * q ^ 4 / 2 * (1 / q ^ 3) * (6 / q ^ 3) := by gcongr
      _ = 51 / q ^ 2 := by field_simp; ring
  have t2 : 2 / q ^ 4 * W ≤ 2 / q ^ 2 := by
    calc 2 / q ^ 4 * W ≤ 2 / q ^ 4 * q ^ 2 := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 2 / q ^ 2 := by field_simp
  have t3 : q ^ 4 * D * E ≤ 4 / q ^ 2 := by
    calc q ^ 4 * D * E ≤ q ^ 4 * (2 / q ^ 3) * (2 / q ^ 3) := by gcongr
      _ = 4 / q ^ 2 := by field_simp; ring
  have t4 : c' / q ^ 4 ≤ c' / q ^ 2 :=
    div_le_div_of_nonneg_left hc' (by positivity) (pow_le_pow_right₀ hq1 (by norm_num))
  have e : (59 + c') / q ^ 2 = 2 / q ^ 2 + 51 / q ^ 2 + 2 / q ^ 2 + 4 / q ^ 2 + c' / q ^ 2 := by
    field_simp; ring
  rw [e]
  linarith

/-- The residue of the thermal kernel at the cold edge: for `x, y ≥ x_c` and `|z| ≥ ca²/P`,
`|z|⁻¹w(x)w(y) ≤ 24/(ca)`, using `P ≤ 8√ae^{a/2}` and `a(Z + |c₀|) ≤ P`. -/
lemma residue_arith {a Ps Z c₀ c r x y : ℝ} (ha : 1 ≤ a) (hPs : 0 < Ps)
    (hPup : Ps ≤ 8 * Real.sqrt a * Real.exp (a / 2)) (hwin : a * (Z + |c₀|) ≤ Ps) (hZ : 0 ≤ Z)
    (hc : 0 < c) (hr : c * a ^ 2 / Ps ≤ r) (hx : xof Ps c₀ (-Z) ≤ x)
    (hy : xof Ps c₀ (-Z) ≤ y) :
    r⁻¹ * (resWeight a x * resWeight a y) ≤ 24 / c / a := by
  have ha0 : 0 < a := by linarith
  set xc := xof Ps c₀ (-Z) with hxcd
  have ht : (Z + |c₀|) / Ps ≤ 1 / a := by
    rw [div_le_div_iff₀ hPs ha0]; linarith
  have hxc : 1 - (Z + |c₀|) / Ps ≤ xc := by
    rw [hxcd]; unfold xof
    have : -(Z + |c₀|) / Ps ≤ (-Z - c₀) / Ps :=
      div_le_div_of_nonneg_right (by linarith [le_abs_self c₀]) hPs.le
    have e : -(Z + |c₀|) / Ps = -((Z + |c₀|) / Ps) := by ring
    linarith
  have ht0 : 0 ≤ (Z + |c₀|) / Ps := by positivity
  have h1a : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have hxc0 : 0 ≤ xc := by linarith
  -- the weights at `x_c`
  have hwx := resWeight_anti ha0 hxc0 hx
  have hwy := resWeight_anti ha0 hxc0 hy
  have hw0 := resWeight_nonneg ha0 x
  have hwc0 := resWeight_nonneg ha0 xc
  have hww : resWeight a x * resWeight a y ≤ resWeight a xc * resWeight a xc :=
    mul_le_mul hwx hwy (resWeight_nonneg ha0 y) hwc0
  have hsq : resWeight a xc * resWeight a xc =
      Real.exp (-(a * xc ^ 2) / 2) * (hermC a 0)⁻¹ ^ 2 := by
    unfold resWeight
    rw [show Real.exp (-(a * xc ^ 2) / 2) = Real.exp (-(a * xc ^ 2) / 4) *
      Real.exp (-(a * xc ^ 2) / 4) by rw [← Real.exp_add]; ring_nf]
    ring
  have hexp : Real.exp (-(a * xc ^ 2) / 2) ≤ Real.exp 1 * Real.exp (-(a / 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h2 : (1 - (Z + |c₀|) / Ps) ^ 2 ≤ xc ^ 2 :=
      pow_le_pow_left₀ (by linarith) hxc 2
    have h3 : 1 - 2 * ((Z + |c₀|) / Ps) ≤ (1 - (Z + |c₀|) / Ps) ^ 2 := by
      nlinarith [sq_nonneg ((Z + |c₀|) / Ps)]
    have h4 : a * ((Z + |c₀|) / Ps) ≤ 1 := by
      calc a * ((Z + |c₀|) / Ps) ≤ a * (1 / a) := mul_le_mul_of_nonneg_left ht ha0.le
        _ = 1 := by field_simp
    nlinarith
  have hh := hermC_zero_inv_sq_le ha
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hrinv : r⁻¹ ≤ Ps / (c * a ^ 2) := by
    rw [inv_le_comm₀ hr0 (by positivity), inv_div]; exact hr
  have he3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  have hea : Real.exp (a / 2) * Real.exp (-(a / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hsa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  calc r⁻¹ * (resWeight a x * resWeight a y)
      ≤ Ps / (c * a ^ 2) * (Real.exp 1 * Real.exp (-(a / 2)) * Real.sqrt a) := by
        apply mul_le_mul hrinv _ (mul_nonneg hw0 (resWeight_nonneg ha0 y)) (by positivity)
        rw [hsq] at hww
        refine hww.trans ?_
        exact mul_le_mul hexp hh (by positivity) (by positivity)
    _ ≤ 8 * Real.sqrt a * Real.exp (a / 2) / (c * a ^ 2) *
          (Real.exp 1 * Real.exp (-(a / 2)) * Real.sqrt a) := by
        gcongr
    _ = 8 * Real.exp 1 / (c * a) := by
        field_simp
        rw [show Real.sqrt a ^ 2 = a by rw [sq]; exact hsa]
        have : Real.exp (a / 2) * Real.exp (-(a / 2)) = 1 := hea
        nlinarith [this]
    _ ≤ 24 / c / a := by
        rw [div_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The window `a(KL + |c₀|) ≤ e^L` once `L ≥ 18(K + |c₀|) + 1` and `a ≤ 3L`. -/
lemma window_log_arith {a L Kz c₀ : ℝ} (hL : 18 * (Kz + |c₀|) + 1 ≤ L) (hKz : 0 ≤ Kz)
    (ha : a ≤ 3 * L) (ha0 : 0 ≤ a) : a * (Kz * L + |c₀|) ≤ Real.exp L := by
  have hc := abs_nonneg c₀
  have hL1 : 1 ≤ L := by linarith
  have h3 : L ^ 3 / 6 ≤ Real.exp L := by
    have := Real.pow_div_factorial_le_exp L (by linarith) 3
    simpa [Nat.factorial] using this
  have h1 : a * (Kz * L + |c₀|) ≤ 3 * L * (Kz * L + |c₀|) :=
    mul_le_mul_of_nonneg_right ha (by positivity)
  have h2 : 18 * Kz * L + 18 * |c₀| ≤ L ^ 2 := by nlinarith
  nlinarith

end PocketKernelArith3

section PocketKernelFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **Lemma `pocketv4:kernels` for the constructed family**: for fixed `ν ∈ [1/2, 1)`, `c > 0`
and `K_Z > 0` there is `C` such that for all large `β`, with the coupled profile, the scalar
resolvents `Γ`, `Φ` and the maximum scale `P`, at every `0 < |z| ≤ a/32`:
* (equation `pocketv4:globalrows`) the conjugated rows `k_x = Φ̂_z(x, ·)`, `Γ̂_z(x, ·)` and columns
  `j_y = Φ̂_z(·, y)`, `Γ̂_z(·, y)` have `L²` norms `≤ C(a^{-3/4} + a^{1/4}/|z|)`;
* (equation `pocketv4:globalpoint`) the kernel values `Φ̂_z(x, y) = √m(x)ĵ_y(x)`, `Γ̂_z(x, y)`
  are `≤ C(a^{-1/2} + a^{1/2}/|z|)`;
* (equation `pocketv4:localthermal`) if `|z| ≥ ca²/P`, then `|Γ̂_z(x, y)| ≤ Ca^{-1/2}` for
  `x, y ≥ x_c = x(-K_Z log P)`. -/
theorem pocketv4_kernels_family (hF : ColdFamily K K') {ν c Kz : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hc : 0 < c) (hKz : 0 < Kz) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ (mZero K K' β ν).2.2.2.1 / 32 →
          (∀ x, 0 ≤ x → ∃ kΦ kΓ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
            ‖kΦ‖ + ‖kΓ‖ ≤ C * (1 / Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) +
              Real.sqrt (Real.sqrt (mZero K K' β ν).2.2.2.1) / ‖z‖) ∧
            ∀ g, conjRep ha (Φ z g) x = inner ℂ kΦ g ∧ conjRep ha (Γ z g) x = inner ℂ kΓ g) ∧
          (∀ y, 0 ≤ y → ∃ jΦ jΓ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
            jΦ ∈ formDomain ha ∧ jΓ ∈ formDomain ha ∧
            ‖jΦ‖ + ‖jΓ‖ ≤ C * (1 / Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) +
              Real.sqrt (Real.sqrt (mZero K K' β ν).2.2.2.1) / ‖z‖) ∧
            (∀ g, conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y = inner ℂ jΦ g ∧
              conjRep ha (ContinuousLinearMap.adjoint (Γ z) g) y = inner ℂ jΓ g) ∧
            ∀ x, 0 ≤ x →
              ‖conjRep ha jΦ x‖ + ‖conjRep ha jΓ x‖ ≤
                C * (1 / Real.sqrt (mZero K K' β ν).2.2.2.1 +
                  Real.sqrt (mZero K K' β ν).2.2.2.1 / ‖z‖) ∧
              (c * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps ≤ ‖z‖ →
                xof Ps innerC0 (-(Kz * Real.log Ps)) ≤ x →
                xof Ps innerC0 (-(Kz * Real.log Ps)) ≤ y →
                ‖conjRep ha jΓ x‖ ≤ C / Real.sqrt (mZero K K' β ν).2.2.2.1)) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨μ₀, hμ₀d⟩ : ∃ μ₀ : ℝ, μ₀ = (1 - ν) / 400 := ⟨_, rfl⟩
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  have hμ₀s : μ₀ ≤ (1 - ν) / 400 := hμ₀d.le
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ :=
    lowAnnulus_facts (ρ := 1) (B := 3 / 2) (by norm_num) le_rfl le_rfl
  obtain ⟨β₁, Kc₀, -, hmain⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 1 (by norm_num)
  obtain ⟨C₀, hC₀, β₂, hdat⟩ := hdata (KN + 96) (by linarith)
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = (2 * C₁ + 19 * (1 + C₁)) + 3 +
      ((7 + 342 * (1 + C₁) + 36 * C₁) + 29) + (59 + 24 / c) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCd]; positivity
  have hcabs := abs_nonneg innerC0
  refine ⟨C, hC0, max (max (max β₁ β₂) (max β₃ β₄))
    (Real.exp (max 64 (18 * (Kz + |innerC0|) + 1))), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : max 64 (18 * (Kz + |innerC0|) + 1) ≤ Real.log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  simp only [max_le_iff] at hlogβ
  obtain ⟨hl64, hlL⟩ := hlogβ
  obtain ⟨ha, Pr, Γ, Φ, -, hPE, hPμ, hPμ0, hPF, -, -, -, HΓ, HΦ, -, -⟩ := hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, -, hla, ha3, hPstar, -⟩ :=
    hdat β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have hlogP : Real.log β ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    Real.log_le_log hβ0 hβP
  -- the scale `P ≤ 2P_*`
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    have h1 := hmax ξm' hξm'
    have h2 := hmax' ξm hξm
    simp only [asmP]
    rw [le_antisymm h1 h2]
  have hcz : 1 ≤ cutZ β := by
    unfold cutZ; have := Fa.hlog; linarith
  have hsmall := Fa.hsmall
  have hε0 := Fa.hε0
  have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have : 10 ^ 25 * asmEps K K' β ν ≤ 1 / 1000 := by
      have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz5 (by positivity)
      linarith
    linarith
  have hPup : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at this
    linarith
  have ha64 : 64 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  obtain ⟨-, hPhi⟩ := Pstar_bounds ha1
  have hPup8 : asmP K K' β ν (mZero K K' β ν) ξm ≤
      8 * Real.sqrt (mZero K K' β ν).2.2.2.1 * Real.exp ((mZero K K' β ν).2.2.2.1 / 2) := by
    linarith
  have hLw : 18 * (Kz + |innerC0|) + 1 ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := by
    linarith
  have hwinZ : (mZero K K' β ν).2.2.2.1 *
      (Kz * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) + |innerC0|) ≤
      asmP K K' β ν (mZero K K' β ν) ξm := by
    have := window_log_arith hLw hKz.le ha3 (by linarith)
    rwa [Real.exp_log hPs0] at this
  have hZ0 : 0 ≤ Kz * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := by
    have : 0 ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := by linarith
    positivity
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show Pr.μ - Pr.E x = _
    rw [hPE, hPμ]
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hP4 : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ^ 4 ≤ C₁ ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hPf' 4
  have hQ4 : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ^ 4 ≤ (1 + C₁) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hr 4
  refine ⟨ha, Pr, Γ, Φ, asmP K K' β ν (mZero K K' β ν) ξm, hPs0, hPE, hPμ, hPF, HΓ, HΦ,
    ⟨ξm, hξm, hmax, rfl⟩, fun z hz0 hzs => ?_⟩
  -- the point `z`
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hzre := (abs_le.mp (Complex.abs_re_le_norm z)).1
  have hz16 : -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re := by linarith
  have hz8 : -((mZero K K' β ν).2.2.2.1 / 8) ≤ z.re := by linarith
  have hzs2 : ‖z‖ ≤ (mZero K K' β ν).2.2.2.1 / 2 := by linarith
  have hzΓ : z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha hz8 hz0
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz16 hz0
  have hΓeq : Γ z = freeResolvent ha hz8 hz0 := resolvent_eq_freeResolvent ha HΓ hzΓ hz8 hz0
  have hΦeq := fuel_resolvent_eq H Pr.Vm hVm HΦ hzΦ hz0 hz16
  have hC1 : 2 * C₁ + 19 * (1 + C₁) + 3 ≤ C := by
    rw [hCd]; have : 0 ≤ 24 / c := by positivity
    nlinarith
  have hC2 : (7 + 342 * (1 + C₁) + 36 * C₁) + 29 ≤ C := by
    rw [hCd]; have : 0 ≤ 24 / c := by positivity
    nlinarith
  have hC3 : 59 + 24 / c ≤ C := by
    rw [hCd]; nlinarith
  have hu3 : 0 ≤ 1 / Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) +
      Real.sqrt (Real.sqrt (mZero K K' β ν).2.2.2.1) / ‖z‖ := by positivity
  have hu2 : 0 ≤ 1 / Real.sqrt (mZero K K' β ν).2.2.2.1 +
      Real.sqrt (mZero K K' β ν).2.2.2.1 / ‖z‖ := by positivity
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · -- the rows
    obtain ⟨k₁, k₂, hk₁, hk₂, hkg⟩ := H.fuel_kernel_row hz0 hz16 hx
    obtain ⟨k, hk, hkg'⟩ := freeResolvent_kernel_row ha hz8 hz0 hx
    refine ⟨k₁ + k₂, k, ?_, fun g => ⟨?_, ?_⟩⟩
    · have hf := fuel_row_arith ha hzn hC₁0 (by linarith : (0 : ℝ) ≤ 1 + C₁) (norm_nonneg k₁)
        (norm_nonneg k₂) (hk₁.trans (by gcongr)) (hk₂.trans (by gcongr))
      have ht := therm_row_arith ha hzn (norm_nonneg k) hk
      calc ‖k₁ + k₂‖ + ‖k‖ ≤ (‖k₁‖ + ‖k₂‖) + ‖k‖ := by linarith [norm_add_le k₁ k₂]
        _ ≤ (2 * C₁ + 19 * (1 + C₁)) * _ + 3 * _ := add_le_add hf ht
        _ = (2 * C₁ + 19 * (1 + C₁) + 3) * _ := by ring
        _ ≤ C * _ := mul_le_mul_of_nonneg_right hC1 hu3
    · rw [hΦeq, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact hkg g
    · rw [hΓeq]; exact hkg' g
  · -- the columns and the point values
    obtain ⟨k₁, k₂, hk₁, hk₂, hkg⟩ := H.fuel_kernel_col hz0 hz16 hy
    obtain ⟨k, hk, hkg'⟩ := freeResolvent_kernel_col ha hz8 hz0 hy
    obtain ⟨jΦ, hjΦf, hjΦg, hjΦb⟩ := H.fuel_point_kernel hz0 hz16 hy
    obtain ⟨jΓ, hjΓf, hjΓg, hjΓb⟩ := thermal_point_kernel ha hz8 hz0 hy
    obtain ⟨jL, -, hjLg, hjLb⟩ := thermal_local_kernel ha hz8 hz0 hzs2 hy
    have eΦ : jΦ = k₁ + k₂ := ext_inner_right ℂ fun g => by rw [← hjΦg g, hkg g]
    have eΓ : jΓ = k := ext_inner_right ℂ fun g => by rw [← hjΓg g, hkg' g]
    have eL : jL = jΓ := ext_inner_right ℂ fun g => by rw [← hjLg g, hjΓg g]
    refine ⟨jΦ, jΓ, hjΦf, hjΓf, ?_, fun g => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
    · rw [eΦ, eΓ]
      have hf := fuel_row_arith ha hzn hC₁0 (by linarith : (0 : ℝ) ≤ 1 + C₁) (norm_nonneg k₁)
        (norm_nonneg k₂) (hk₁.trans (by gcongr)) (hk₂.trans (by gcongr))
      have ht := therm_row_arith ha hzn (norm_nonneg k) hk
      calc ‖k₁ + k₂‖ + ‖k‖ ≤ (‖k₁‖ + ‖k₂‖) + ‖k‖ := by linarith [norm_add_le k₁ k₂]
        _ ≤ (2 * C₁ + 19 * (1 + C₁)) * _ + 3 * _ := add_le_add hf ht
        _ = (2 * C₁ + 19 * (1 + C₁) + 3) * _ := by ring
        _ ≤ C * _ := mul_le_mul_of_nonneg_right hC1 hu3
    · rw [hΦeq]; exact hjΦg g
    · rw [hΓeq]; exact hjΓg g
    · obtain ⟨A, B, D₁, D₂, hA0, hB0, hD₁0, hD₂0, hA, hB, hD₁, hD₂, hbd⟩ := hjΦb x hx
      obtain ⟨A', B', C', hA'0, hB'0, hC'0, hA', hB', hC', hbd'⟩ := hjΓb x hx
      have hf := fuel_point_arith ha hzn hzs hC₁0 (by linarith : (0 : ℝ) ≤ 1 + C₁) hA0 hB0 hD₁0
        hD₂0 hA hB (hD₁.trans (by gcongr)) (hD₂.trans (by gcongr))
      have ht := therm_point_arith ha hzn hzs hA'0 hB'0 hC'0 hA' hB' hC'
      calc ‖conjRep ha jΦ x‖ + ‖conjRep ha jΓ x‖
          ≤ (7 + 342 * (1 + C₁) + 36 * C₁) * _ + 29 * _ := add_le_add (hbd.trans hf) (hbd'.trans ht)
        _ = ((7 + 342 * (1 + C₁) + 36 * C₁) + 29) * _ := by ring
        _ ≤ C * _ := mul_le_mul_of_nonneg_right hC2 hu2
    · intro hzc hxc hyc
      obtain ⟨A, B, C', D, E, hA0, hB0, hC'0, hD0, hE0, hA, hB, hC', hD, hE, hbd⟩ := hjLb x hx
      rw [eL] at hbd
      have hW0 : 0 ≤ resWeight (mZero K K' β ν).2.2.2.1 x * resWeight (mZero K K' β ν).2.2.2.1 y :=
        mul_nonneg (resWeight_nonneg ha x) (resWeight_nonneg ha y)
      have hW : resWeight (mZero K K' β ν).2.2.2.1 x * resWeight (mZero K K' β ν).2.2.2.1 y ≤
          Real.sqrt (mZero K K' β ν).2.2.2.1 := by
        have h1 := resWeight_le ha x
        have h2 := resWeight_le ha y
        have h3 := hermC_zero_inv_sq_le ha1
        have h0 := inv_nonneg.mpr (hermC_pos ha 0).le
        calc _ ≤ (hermC (mZero K K' β ν).2.2.2.1 0)⁻¹ * (hermC (mZero K K' β ν).2.2.2.1 0)⁻¹ :=
              mul_le_mul h1 h2 (resWeight_nonneg ha y) h0
          _ = (hermC (mZero K K' β ν).2.2.2.1 0)⁻¹ ^ 2 := by ring
          _ ≤ _ := h3
      have hres := residue_arith ha1 hPs0 hPup8 hwinZ hZ0 hc hzc hxc hyc
      have hRn : ‖z⁻¹ * ((resWeight (mZero K K' β ν).2.2.2.1 x *
          resWeight (mZero K K' β ν).2.2.2.1 y : ℝ) : ℂ)‖ =
          ‖z‖⁻¹ * (resWeight (mZero K K' β ν).2.2.2.1 x * resWeight (mZero K K' β ν).2.2.2.1 y) := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0]
      have hfin := therm_local_arith ha1 hA0 hB0 hC'0 hD0 hE0 hA hB hC' hD hE hW0 hW hbd
        (by positivity : (0 : ℝ) ≤ 24 / c) (hRn ▸ hres)
      have htri := norm_le_insert' (conjRep ha jΓ x) (z⁻¹ * ((resWeight (mZero K K' β ν).2.2.2.1 x *
          resWeight (mZero K K' β ν).2.2.2.1 y : ℝ) : ℂ))
      calc ‖conjRep ha jΓ x‖ ≤ _ := htri
        _ ≤ (59 + 24 / c) / Real.sqrt (mZero K K' β ν).2.2.2.1 := by
            rw [add_comm]; exact hfin
        _ ≤ C / Real.sqrt (mZero K K' β ν).2.2.2.1 :=
            div_le_div_of_nonneg_right hC3 (Real.sqrt_nonneg _)

end PocketKernelFamily

end ThermoBlowup
