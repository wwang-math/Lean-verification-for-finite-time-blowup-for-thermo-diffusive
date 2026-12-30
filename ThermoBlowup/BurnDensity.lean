/-
Copyright (c) 2026. All rights reserved.

# Theorem `fimiv7:burningdensity` under the regional inputs (N1)–(N5)

At one fixed chart time, with the Gaussian weight `m = e^{−ax²/2}` of `X = L²(m; (0, ∞))`,
the burning density
`h_χ = χ√E{(f + u)e^{v + Q_B(y_h + v)} − f − u − fv}`,
`Q_B(z) = B[(1 + z/(ρB))^ρ − 1] − z`, `E = e^{w₀}`, `d = w_f − w₀`, `y_h = A₀ − d`,
satisfies, under the regional inputs (N1)–(N5) of the paper,
`‖χu‖_X ≤ N(a)PΔ`, `‖√E χu‖_X ≤ N(a)Δ`, `‖h_χ‖_X ≤ N(a)(Δ² + B⁻¹)` and
`|h_χ(x)| ≤ N(a)P²(Δ² + B⁻¹)(1 + x)`.

This file contains the pointwise steps.
-/
import ThermoBlowup.FimiDensity
import ThermoBlowup.ColdTraj
import ThermoBlowup.UC8PairFam

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- `Q_B(z) = B[(1 + z/(ρB))^ρ − 1] − z`. -/
noncomputable def QBf (ρ B z : ℝ) : ℝ := B * ((1 + z / (ρ * B)) ^ ρ - 1) - z

/-- `(1 + t)^{ρ−1} ≤ 2` for `0 ≤ t ≤ 1/(2ρ)`. -/
lemma one_add_rpow_le_two {ρ t : ℝ} (hρ : 2 ≤ ρ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / (2 * ρ)) :
    (1 + t) ^ (ρ - 1) ≤ 2 := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : (1 + t) ^ (ρ - 1) ≤ (Real.exp t) ^ (ρ - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp t]) (by linarith)
  have h2 : (Real.exp t) ^ (ρ - 1) = Real.exp (t * (ρ - 1)) := by
    rw [← Real.exp_mul]
  have h3 : t * (ρ - 1) ≤ 1 / 2 := by
    have : t * (ρ - 1) ≤ 1 / (2 * ρ) * (ρ - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
    have e : 1 / (2 * ρ) * (ρ - 1) = 1 / 2 - 1 / (2 * ρ) := by field_simp
    have : 0 ≤ 1 / (2 * ρ) := by positivity
    linarith
  have h4 : Real.exp (t * (ρ - 1)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h3
  have h5 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h6 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  linarith

/-- **The exponent difference** `g(v) = v + Q_B(y + v) − Q_B(y) = B[s₁^ρ − s₀^ρ]`
(`s₀ = 1 + y/(ρB)`, `s₁ = 1 + (y + v)/(ρB)`). -/
lemma QBf_diff (ρ B y v : ℝ) :
    v + QBf ρ B (y + v) - QBf ρ B y =
      B * ((1 + (y + v) / (ρ * B)) ^ ρ - (1 + y / (ρ * B)) ^ ρ) := by
  unfold QBf; ring

/-- **`|g(v)| ≤ 2|v|`** when both `|y|` and `|y + v|` are at most `B/2`. -/
lemma QBf_diff_le {ρ B y v : ℝ} (hρ : 2 ≤ ρ) (hB : 0 < B) (hy : |y| ≤ B / 2)
    (hyv : |y + v| ≤ B / 2) :
    |v + QBf ρ B (y + v) - QBf ρ B y| ≤ 2 * |v| := by
  have hρ0 : 0 < ρ := by linarith
  have hρB : 0 < ρ * B := mul_pos hρ0 hB
  -- the two bases lie in `[1 − 1/(2ρ), 1 + 1/(2ρ)]`
  have hb : ∀ z, |z| ≤ B / 2 → 1 - 1 / (2 * ρ) ≤ 1 + z / (ρ * B) ∧
      1 + z / (ρ * B) ≤ 1 + 1 / (2 * ρ) := by
    intro z hz
    have h1 : |z / (ρ * B)| ≤ 1 / (2 * ρ) := by
      rw [abs_div, abs_of_pos hρB, div_le_iff₀ hρB]
      have : 1 / (2 * ρ) * (ρ * B) = B / 2 := by field_simp
      linarith
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
  obtain ⟨h0l, h0u⟩ := hb y hy
  obtain ⟨h1l, h1u⟩ := hb (y + v) hyv
  have hlow : 0 < 1 - 1 / (2 * ρ) := by
    have : 1 / (2 * ρ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set s₀ := 1 + y / (ρ * B) with hs₀
  set s₁ := 1 + (y + v) / (ρ * B) with hs₁
  have hdiff : s₁ - s₀ = v / (ρ * B) := by rw [hs₀, hs₁]; field_simp; ring
  rw [QBf_diff]
  -- the larger base raised to `ρ − 1` is at most `2`
  have hpow : ∀ s, 0 < s → s ≤ 1 + 1 / (2 * ρ) → s ^ (ρ - 1) ≤ 2 := by
    intro s hs hsu
    rcases le_or_gt s 1 with hs1 | hs1
    · have : s ^ (ρ - 1) ≤ 1 := Real.rpow_le_one hs.le hs1 (by linarith)
      linarith
    · have ht := one_add_rpow_le_two (t := s - 1) hρ (by linarith) (by linarith)
      rw [show 1 + (s - 1) = s by ring] at ht
      exact ht
  rcases le_total s₀ s₁ with h | h
  · have hm := rpow_sub_rpow_le_mul (lt_of_lt_of_le hlow h0l) h (by linarith : (1 : ℝ) ≤ ρ)
    have hm0 : 0 ≤ s₁ ^ ρ - s₀ ^ ρ := by
      have := Real.rpow_le_rpow (lt_of_lt_of_le hlow h0l).le h hρ0.le
      linarith
    have hv : 0 ≤ v := by
      have e : v = (s₁ - s₀) * (ρ * B) := by rw [hdiff]; field_simp
      rw [e]; exact mul_nonneg (by linarith) hρB.le
    have hp := hpow s₁ (lt_of_lt_of_le hlow h1l) h1u
    rw [abs_of_nonneg (mul_nonneg hB.le hm0), abs_of_nonneg hv]
    calc B * (s₁ ^ ρ - s₀ ^ ρ) ≤ B * (ρ * s₁ ^ (ρ - 1) * (s₁ - s₀)) :=
          mul_le_mul_of_nonneg_left hm hB.le
      _ = s₁ ^ (ρ - 1) * v := by rw [hdiff]; field_simp
      _ ≤ 2 * v := mul_le_mul_of_nonneg_right hp hv
  · have hm := rpow_sub_rpow_le_mul (lt_of_lt_of_le hlow h1l) h (by linarith : (1 : ℝ) ≤ ρ)
    have hm0 : 0 ≤ s₀ ^ ρ - s₁ ^ ρ := by
      have := Real.rpow_le_rpow (lt_of_lt_of_le hlow h1l).le h hρ0.le
      linarith
    have hv : v ≤ 0 := by
      have e : v = (s₁ - s₀) * (ρ * B) := by rw [hdiff]; field_simp
      rw [e]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hρB.le
    have hp := hpow s₀ (lt_of_lt_of_le hlow h0l) h0u
    rw [show B * (s₁ ^ ρ - s₀ ^ ρ) = -(B * (s₀ ^ ρ - s₁ ^ ρ)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hB.le hm0), abs_of_nonpos hv]
    calc B * (s₀ ^ ρ - s₁ ^ ρ) ≤ B * (ρ * s₀ ^ (ρ - 1) * (s₀ - s₁)) :=
          mul_le_mul_of_nonneg_left hm hB.le
      _ = s₀ ^ (ρ - 1) * (-v) := by
          rw [show s₀ - s₁ = -(s₁ - s₀) by ring, hdiff]; field_simp
      _ ≤ 2 * (-v) := mul_le_mul_of_nonneg_right hp (by linarith)

/-- `Q_B(z) ≥ 0` for `z ≥ −ρB` (`ρ ≥ 1`). -/
lemma QBf_nonneg {ρ B z : ℝ} (hρ : 1 ≤ ρ) (hB : 0 < B) (hz : -(ρ * B) ≤ z) : 0 ≤ QBf ρ B z :=
  QB_nonneg hB hρ hz

/-- `Q_B(z) ≤ K_ρz²/B` for `|z| ≤ ρB/2`, `K_ρ = ρ(ρ−1)M_ρ/ρ²`. -/
noncomputable def Kρ (ρ : ℝ) : ℝ :=
  ρ * (ρ - 1) * ((1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2)) / ρ ^ 2

lemma Kρ_nonneg {ρ : ℝ} (hρ : 1 ≤ ρ) : 0 ≤ Kρ ρ := by
  unfold Kρ
  have : 0 ≤ ρ - 1 := by linarith
  positivity

lemma QBf_le {ρ B z : ℝ} (hρ : 1 ≤ ρ) (hB : 0 < B) (hz : |z| ≤ ρ * B / 2) :
    QBf ρ B z ≤ Kρ ρ * z ^ 2 / B := by
  have h := QB_bound hρ hB hz
  have hρ0 : 0 < ρ := by linarith
  have e : ρ * (ρ - 1) * ((1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2)) * z ^ 2 / (ρ ^ 2 * B) =
      Kρ ρ * z ^ 2 / B := by
    unfold Kρ; field_simp
  rw [e] at h
  exact le_trans (le_abs_self _) h

/-- **The Taylor bound on the cold and strip regions** (`fimiv7:taylor`): with `Q = Q_B`,
`z = y + v`, `Q(y), Q(z) ≥ 0`, `|v + Q(z) − Q(y)| ≤ 2|v|` and `f ≥ 0`,
`|(f + u)e^{v + Q(z)} − f − u − fv| ≤ e^{2|v|}e^{Q(y)}(|u||v| + fv² + (f + |u|)Q(z))`. -/
lemma burn_taylor {f u v Qy Qz : ℝ} (hf : 0 ≤ f) (hQy : 0 ≤ Qy) (hQz : 0 ≤ Qz)
    (hg : |v + Qz - Qy| ≤ 2 * |v|) :
    |(f + u) * Real.exp (v + Qz) - f - u - f * v| ≤
      Real.exp (2 * |v|) * Real.exp Qy * (|u| * |v| + f * v ^ 2 + (f + |u|) * Qz) := by
  rw [burning_decomposition f u v Qz]
  have hE1 : Real.exp |v| ≤ Real.exp (2 * |v|) * Real.exp Qy := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith [abs_nonneg v]
  have hE2 : Real.exp (v + Qz) ≤ Real.exp (2 * |v|) * Real.exp Qy := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith [(abs_le.mp hg).2]
  have hC := Real.exp_pos (2 * |v|)
  have hD := Real.exp_pos Qy
  have t1 : |u * (Real.exp v - 1)| ≤ Real.exp (2 * |v|) * Real.exp Qy * (|u| * |v|) := by
    rw [abs_mul]
    calc |u| * |Real.exp v - 1| ≤ |u| * (|v| * Real.exp |v|) :=
          mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_mul_exp v) (abs_nonneg u)
      _ = |u| * |v| * Real.exp |v| := by ring
      _ ≤ |u| * |v| * (Real.exp (2 * |v|) * Real.exp Qy) :=
          mul_le_mul_of_nonneg_left hE1 (by positivity)
      _ = _ := by ring
  have t2 : |f * (Real.exp v - 1 - v)| ≤ Real.exp (2 * |v|) * Real.exp Qy * (f * v ^ 2) := by
    rw [abs_mul, abs_of_nonneg hf]
    calc f * |Real.exp v - 1 - v| ≤ f * (v ^ 2 * Real.exp |v|) :=
          mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le v) hf
      _ = f * v ^ 2 * Real.exp |v| := by ring
      _ ≤ f * v ^ 2 * (Real.exp (2 * |v|) * Real.exp Qy) :=
          mul_le_mul_of_nonneg_left hE1 (by positivity)
      _ = _ := by ring
  have t3 : |(f + u) * Real.exp v * (Real.exp Qz - 1)| ≤
      Real.exp (2 * |v|) * Real.exp Qy * ((f + |u|) * Qz) := by
    obtain ⟨hq0, hq1⟩ := exp_sub_one_bounds hQz
    have hfu : |f + u| ≤ f + |u| := by
      calc |f + u| ≤ |f| + |u| := abs_add_le f u
        _ = f + |u| := by rw [abs_of_nonneg hf]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos v), abs_of_nonneg hq0]
    calc |f + u| * Real.exp v * (Real.exp Qz - 1) ≤ (f + |u|) * Real.exp v * (Qz * Real.exp Qz) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfu (Real.exp_pos v).le) hq1 hq0
            (by positivity)
      _ = (f + |u|) * Qz * Real.exp (v + Qz) := by rw [Real.exp_add]; ring
      _ ≤ (f + |u|) * Qz * (Real.exp (2 * |v|) * Real.exp Qy) :=
          mul_le_mul_of_nonneg_left hE2 (by positivity)
      _ = _ := by ring
  calc |u * (Real.exp v - 1) + f * (Real.exp v - 1 - v) +
        (f + u) * Real.exp v * (Real.exp Qz - 1)|
      ≤ |u * (Real.exp v - 1)| + |f * (Real.exp v - 1 - v)| +
          |(f + u) * Real.exp v * (Real.exp Qz - 1)| := abs_add_three _ _ _
    _ ≤ _ := by nlinarith [t1, t2, t3]

/-- **The hot exponent bound**: under the physical cap `0 ≤ T ≤ 2Θ`
(`−ρB ≤ y + v ≤ ρB`), with `y ≥ −B` and `v ≤ 2δ`, `v + Q_B(y + v) − Q_B(y) ≤ 2^ρδ`. -/
lemma QBf_diff_hot {ρ B y v δ : ℝ} (hρ : 2 ≤ ρ) (hB : 0 < B) (hδ : 0 ≤ δ) (hy : -B ≤ y)
    (hcap0 : -(ρ * B) ≤ y + v) (hcap1 : y + v ≤ ρ * B) (hv : v ≤ 2 * δ) :
    v + QBf ρ B (y + v) - QBf ρ B y ≤ 2 ^ ρ * δ := by
  have hρ0 : 0 < ρ := by linarith
  have hρB : 0 < ρ * B := mul_pos hρ0 hB
  rw [QBf_diff]
  set s₀ := 1 + y / (ρ * B) with hs₀
  set s₁ := 1 + (y + v) / (ρ * B) with hs₁
  have hdiff : s₁ - s₀ = v / (ρ * B) := by rw [hs₀, hs₁]; field_simp; ring
  have hs₀l : 1 / 2 ≤ s₀ := by
    have h1 : -(1 / ρ) ≤ y / (ρ * B) := by
      rw [le_div_iff₀ hρB]
      have : -(1 / ρ) * (ρ * B) = -B := by field_simp
      linarith
    have h2 : 1 / ρ ≤ 1 / 2 := by rw [div_le_div_iff₀ hρ0 (by norm_num)]; linarith
    linarith
  have hs₁0 : 0 ≤ s₁ := by
    have : -1 ≤ (y + v) / (ρ * B) := by rw [le_div_iff₀ hρB]; linarith
    linarith
  have hs₁2 : s₁ ≤ 2 := by
    have : (y + v) / (ρ * B) ≤ 1 := by rw [div_le_iff₀ hρB]; linarith
    linarith
  have h2ρ : (0 : ℝ) ≤ 2 ^ ρ * δ := by positivity
  rcases le_total v 0 with hv0 | hv0
  · have hle : s₁ ≤ s₀ := by
      have : v / (ρ * B) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv0 hρB.le
      linarith
    have := Real.rpow_le_rpow hs₁0 hle hρ0.le
    have : B * (s₁ ^ ρ - s₀ ^ ρ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB.le (by linarith)
    linarith
  · have hle : s₀ ≤ s₁ := by
      have : 0 ≤ v / (ρ * B) := div_nonneg hv0 hρB.le
      linarith
    have hm := rpow_sub_rpow_le_mul (lt_of_lt_of_le (by norm_num) hs₀l) hle
      (by linarith : (1 : ℝ) ≤ ρ)
    have hp : s₁ ^ (ρ - 1) ≤ 2 ^ (ρ - 1) := Real.rpow_le_rpow hs₁0 hs₁2 (by linarith)
    have e2 : (2 : ℝ) ^ ρ = 2 ^ (ρ - 1) * 2 := by
      rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
    calc B * (s₁ ^ ρ - s₀ ^ ρ) ≤ B * (ρ * s₁ ^ (ρ - 1) * (s₁ - s₀)) :=
          mul_le_mul_of_nonneg_left hm hB.le
      _ = s₁ ^ (ρ - 1) * v := by rw [hdiff]; field_simp
      _ ≤ 2 ^ (ρ - 1) * (2 * δ) := mul_le_mul hp hv (by linarith) (by positivity)
      _ = 2 ^ ρ * δ := by rw [e2]; ring

/-- **The hot region, pointwise** (proof of `fimiv7:burningdensity`, coarse fuel, weighted fuel
and hot remainder). With `S = √E`, `F̄ = C_*aδ²P^{−J}(b_h/x)^{1/2}/E₀`, `E₀ = Ee^{Q_B(y)}`,
`P²/(Nx²) ≤ E`, `0 ≤ f, f + u ≤ F̄`, `−Nδ(x/b_h)^{1/2} ≤ v ≤ 2δ` and the physical cap:
`|u| ≤ N⁴δ²x²`, `S|u| ≤ N³δ²x` and `S·|(f + u)e^{v + Q_B(y + v)} − f − u − fv| ≤
N³(e^{2^ρ} + N + 3)δ²x`. -/
lemma burn_hot_pt {ρ B N a δ P J bh x y v f u w0 : ℝ} (hρ : 2 ≤ ρ) (hN : 1 ≤ N)
    (ha0 : 0 ≤ a) (ha : a ≤ N) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hP : 1 ≤ P) (hJ : 0 ≤ J)
    (hbh : 0 < bh) (hx : bh ≤ x) (hB : 0 < B) (hy0 : -B ≤ y) (hcap0 : -(ρ * B) ≤ y + v)
    (hcap1 : y + v ≤ ρ * B) (hvl : -(N * δ * √(x / bh)) ≤ v) (hvu : v ≤ 2 * δ)
    (hE : P ^ 2 / (N * x ^ 2) ≤ Real.exp w0) (hf0 : 0 ≤ f) (hF0 : 0 ≤ f + u)
    (hFb : f + u ≤ N * a * δ ^ 2 * P ^ (-J) * √(bh / x) /
      (Real.exp w0 * Real.exp (QBf ρ B y)))
    (hfb : f ≤ N * a * δ ^ 2 * P ^ (-J) * √(bh / x) /
      (Real.exp w0 * Real.exp (QBf ρ B y))) :
    |u| ≤ N ^ 4 * δ ^ 2 * x ^ 2 ∧ √(Real.exp w0) * |u| ≤ N ^ 3 * δ ^ 2 * x ∧
    √(Real.exp w0) * |(f + u) * Real.exp (v + QBf ρ B (y + v)) - f - u - f * v| ≤
      N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * δ ^ 2 * x := by
  have hρ1 : (1 : ℝ) ≤ ρ := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le hbh hx
  have hQy : 0 ≤ QBf ρ B y := QBf_nonneg hρ1 hB (by nlinarith)
  set Qy := QBf ρ B y with hQydef
  set S := √(Real.exp w0) with hSdef
  have hS0 : 0 < S := Real.sqrt_pos.mpr (Real.exp_pos _)
  have hS2 : S ^ 2 = Real.exp w0 := Real.sq_sqrt (Real.exp_pos _).le
  set r := √(bh / x) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos hbh hx0)
  have hr1 : r ≤ 1 := by
    rw [hrdef, Real.sqrt_le_one]; rw [div_le_one hx0]; exact hx
  -- `1/S ≤ Nx/P`
  have hSlow : P / (N * x) ≤ S := by
    have h1 : (P / (N * x)) ^ 2 ≤ S ^ 2 := by
      rw [hS2]
      refine le_trans ?_ hE
      rw [div_pow, mul_pow]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : N ≤ N ^ 2 := by nlinarith
      nlinarith [sq_nonneg x]
    exact (pow_le_pow_iff_left₀ (by positivity) hS0.le (by norm_num)).mp h1
  have hinvS : 1 / S ≤ N * x / P := by
    rw [div_le_div_iff₀ hS0 (by linarith)]
    rw [div_le_iff₀ (by positivity)] at hSlow
    linarith
  have hPJ : P ^ (-J) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
  have hPJ0 : 0 ≤ P ^ (-J) := by positivity
  -- `G = S e^{Q_y} F̄ = Naδ²P^{−J}r/S ≤ N³δ²rx`
  set Fb := N * a * δ ^ 2 * P ^ (-J) * r / (Real.exp w0 * Real.exp Qy) with hFbdef
  have hG : S * Real.exp Qy * Fb = N * a * δ ^ 2 * P ^ (-J) * r * (1 / S) := by
    rw [hFbdef, ← hS2]; field_simp
  have hGle : S * Real.exp Qy * Fb ≤ N ^ 3 * δ ^ 2 * r * x := by
    rw [hG]
    have h1 : N * a * δ ^ 2 * P ^ (-J) * r ≤ N * N * δ ^ 2 * 1 * r := by
      have : N * a ≤ N * N := mul_le_mul_of_nonneg_left ha (by linarith)
      have h2 : 0 ≤ δ ^ 2 * r := by positivity
      calc N * a * δ ^ 2 * P ^ (-J) * r = (N * a) * (δ ^ 2 * r) * P ^ (-J) := by ring
        _ ≤ (N * N) * (δ ^ 2 * r) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right this h2) hPJ hPJ0 (by positivity)
        _ = _ := by ring
    have h3 : N * x / P ≤ N * x := div_le_self (by positivity) hP
    calc N * a * δ ^ 2 * P ^ (-J) * r * (1 / S) ≤ N * N * δ ^ 2 * 1 * r * (N * x) :=
          mul_le_mul h1 (hinvS.trans h3) (by positivity) (by positivity)
      _ = N ^ 3 * δ ^ 2 * r * x := by ring
  have hFb0 : 0 ≤ Fb := le_trans hf0 hfb
  have hexpQ : 1 ≤ Real.exp Qy := Real.one_le_exp hQy
  have hSFb : S * Fb ≤ S * Real.exp Qy * Fb := by
    have := mul_le_mul_of_nonneg_left hexpQ (mul_nonneg hS0.le hFb0)
    linarith [show S * Fb * Real.exp Qy = S * Real.exp Qy * Fb by ring]
  -- `|u| ≤ F̄`
  have hu : |u| ≤ Fb := by
    rw [abs_le]; constructor <;> linarith
  have hrx : r * x ≤ x := by nlinarith
  have hN3 : 0 ≤ N ^ 3 * δ ^ 2 := by positivity
  have hGx : S * Real.exp Qy * Fb ≤ N ^ 3 * δ ^ 2 * x := by
    have : N ^ 3 * δ ^ 2 * r * x ≤ N ^ 3 * δ ^ 2 * x := by
      have := mul_le_mul_of_nonneg_left hrx hN3
      linarith [show N ^ 3 * δ ^ 2 * (r * x) = N ^ 3 * δ ^ 2 * r * x by ring]
    exact hGle.trans this
  have hSFb' : S * Fb ≤ N ^ 3 * δ ^ 2 * x := hSFb.trans hGx
  refine ⟨?_, ?_, ?_⟩
  · -- `|u| ≤ F̄ = (S F̄)/S`
    have h1 : Fb = S * Fb * (1 / S) := by field_simp
    have h2 : N * x / P ≤ N * x := div_le_self (by positivity) hP
    calc |u| ≤ Fb := hu
      _ = S * Fb * (1 / S) := h1
      _ ≤ N ^ 3 * δ ^ 2 * x * (N * x) :=
          mul_le_mul hSFb' (hinvS.trans h2) (by positivity) (by positivity)
      _ = N ^ 4 * δ ^ 2 * x ^ 2 := by ring
  · calc S * |u| ≤ S * Fb := mul_le_mul_of_nonneg_left hu hS0.le
      _ ≤ N ^ 3 * δ ^ 2 * x := hSFb'
  · -- the hot remainder
    have hg := QBf_diff_hot hρ hB hδ0 hy0 hcap0 hcap1 hvu
    have hexp : Real.exp (v + QBf ρ B (y + v)) ≤ Real.exp (2 ^ ρ) * Real.exp Qy := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : 2 ^ ρ * δ ≤ 2 ^ ρ := by
        have : (0 : ℝ) ≤ 2 ^ ρ := by positivity
        nlinarith
      linarith
    have hv : |v| ≤ (N + 2) * δ / r := by
      have h1 : √(x / bh) = 1 / r := by
        rw [hrdef, one_div, ← Real.sqrt_inv, inv_div]
      rw [h1] at hvl
      have h2 : 2 * δ ≤ 2 * δ / r := by
        rw [le_div_iff₀ hr0]
        have := mul_le_mul_of_nonneg_left hr1 (by linarith : (0 : ℝ) ≤ 2 * δ)
        linarith
      rw [abs_le]; constructor
      · have : N * δ * (1 / r) ≤ (N + 2) * δ / r := by
          rw [show N * δ * (1 / r) = N * δ / r by ring]
          exact div_le_div_of_nonneg_right (by linarith) hr0.le
        linarith
      · have hNδ : 0 ≤ N * δ := mul_nonneg (by linarith) hδ0
        have : 2 * δ / r ≤ (N + 2) * δ / r :=
          div_le_div_of_nonneg_right (by linarith) hr0.le
        linarith
    have hF := hF0
    set F := f + u with hFdef
    have hbr : |F * Real.exp (v + QBf ρ B (y + v)) - f - u - f * v| ≤
        F * Real.exp (v + QBf ρ B (y + v)) + F + f * |v| := by
      have e : F * Real.exp (v + QBf ρ B (y + v)) - f - u - f * v =
          F * Real.exp (v + QBf ρ B (y + v)) - F - f * v := by rw [hFdef]; ring
      rw [e]
      have h1 : 0 ≤ F * Real.exp (v + QBf ρ B (y + v)) := mul_nonneg hF (Real.exp_pos _).le
      calc |F * Real.exp (v + QBf ρ B (y + v)) - F - f * v|
          ≤ |F * Real.exp (v + QBf ρ B (y + v))| + |F| + |f * v| := by
            have := abs_sub (F * Real.exp (v + QBf ρ B (y + v)) - F) (f * v)
            have h2 := abs_sub (F * Real.exp (v + QBf ρ B (y + v))) F
            linarith
        _ = _ := by rw [abs_of_nonneg h1, abs_of_nonneg hF, abs_mul, abs_of_nonneg hf0]
    have t1 : S * (F * Real.exp (v + QBf ρ B (y + v))) ≤
        Real.exp (2 ^ ρ) * (N ^ 3 * δ ^ 2 * x) := by
      calc S * (F * Real.exp (v + QBf ρ B (y + v)))
          ≤ S * (Fb * (Real.exp (2 ^ ρ) * Real.exp Qy)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hFb hexp (Real.exp_pos _).le hFb0) hS0.le
        _ = Real.exp (2 ^ ρ) * (S * Real.exp Qy * Fb) := by ring
        _ ≤ Real.exp (2 ^ ρ) * (N ^ 3 * δ ^ 2 * x) :=
            mul_le_mul_of_nonneg_left hGx (Real.exp_pos _).le
    have t2 : S * F ≤ N ^ 3 * δ ^ 2 * x := by
      calc S * F ≤ S * Fb := mul_le_mul_of_nonneg_left hFb hS0.le
        _ ≤ N ^ 3 * δ ^ 2 * x := hSFb'
    have t3 : S * (f * |v|) ≤ N ^ 3 * (N + 2) * δ ^ 2 * x := by
      calc S * (f * |v|) ≤ S * (Fb * ((N + 2) * δ / r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hfb hv (abs_nonneg _) hFb0) hS0.le
        _ ≤ S * Real.exp Qy * Fb * ((N + 2) * δ / r) := by
            have hc : 0 ≤ (N + 2) * δ / r := by positivity
            have := mul_le_mul_of_nonneg_right hSFb hc
            calc S * (Fb * ((N + 2) * δ / r)) = S * Fb * ((N + 2) * δ / r) := by ring
              _ ≤ _ := this
        _ ≤ N ^ 3 * δ ^ 2 * r * x * ((N + 2) * δ / r) :=
            mul_le_mul_of_nonneg_right hGle (by positivity)
        _ = N ^ 3 * (N + 2) * δ ^ 2 * δ * x := by field_simp
        _ ≤ N ^ 3 * (N + 2) * δ ^ 2 * 1 * x := by
            have hc : 0 ≤ N ^ 3 * (N + 2) * δ ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ1 hc) hx0.le
        _ = _ := by ring
    calc S * |F * Real.exp (v + QBf ρ B (y + v)) - f - u - f * v|
        ≤ S * (F * Real.exp (v + QBf ρ B (y + v)) + F + f * |v|) :=
          mul_le_mul_of_nonneg_left hbr hS0.le
      _ = S * (F * Real.exp (v + QBf ρ B (y + v))) + S * F + S * (f * |v|) := by ring
      _ ≤ Real.exp (2 ^ ρ) * (N ^ 3 * δ ^ 2 * x) + N ^ 3 * δ ^ 2 * x +
          N ^ 3 * (N + 2) * δ ^ 2 * x := by linarith
      _ = N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * δ ^ 2 * x := by ring

/-! ### The regional inputs (N1)–(N5) -/

/-- The burning density `h_χ = χ√E{(f + u)e^{v + Q_B(y_h + v)} − f − u − fv}` with `E = e^{w₀}`,
`d = w_f − w₀` and `y_h = A₀ − d`. -/
noncomputable def hChi (ρ B A0 wf : ℝ) (χ f u v w0 : ℝ → ℝ) (x : ℝ) : ℝ :=
  χ x * √(Real.exp (w0 x)) *
    ((f x + u x) * Real.exp (v x + QBf ρ B (A0 - (wf - w0 x) + v x)) - f x - u x - f x * v x)

/-- **The regional inputs (N1)–(N5)** of Theorem `fimiv7:burningdensity` at one chart time,
with one polynomial bound `N = N(a)` for all of them, together with the standing scale relations
of the chart used in the proof (`e^{a/2} ≤ N(a)P`, `μP^L ≤ N(a)`, `e^{w_f/2} = √(ν/2)P ≤ N(a)P`,
`|A₀| ≤ N(a)`) and the smallness `Nδ ≤ 1/16`, `Λ(1 + d) ≤ B` that the paper writes as
`δ → 0` and `N(a)(1 + d)/B = o(1)`. Here `δ = N_δ(a)Δ` with `N_δ` the depth-envelope
polynomial, so the cold bound of (N1) reads `|v| ≤ δ(1 + d)`; `F̄ = C_*aδ²P^{−J}E₀⁻¹(b_h/x)^{1/2}`
with `C_* ≤ N`, `E₀ = Ee^{Q_B(y_h)}`; the physical cap `T ≥ 0` is `y_h + v ≥ −ρB`. -/
structure BurnInputs (ρ N Λ a P Δ δ B μ L ζ bh Xe J S0 wf A0 : ℝ)
    (u u' v f w0 χ : ℝ → ℝ) : Prop where
  ha1 : 1 ≤ a
  haN : a ≤ N
  hP : 1 ≤ P
  hΔ : 0 < Δ
  hΔδ : Δ ≤ δ
  hδN : δ ≤ N * Δ
  hδs : N * δ ≤ 1 / 16
  hΛB : Λ ≤ B
  hμ : 0 ≤ μ
  hL1 : 1 ≤ L
  hL2 : L ≤ 2
  hJ : 0 ≤ J
  hS0 : 2 ≤ S0
  hea : Real.exp (a / 2) ≤ N * P
  hμP : μ * P ^ L ≤ N
  hwf : Real.exp (wf / 2) ≤ N * P
  hA0 : |A0| ≤ N
  hζ0 : 0 ≤ ζ
  hζ1 : ζ ≤ 1
  hbh1 : 1 ≤ bh
  hbh2 : bh ≤ 2
  hstrip : bh - ζ ≤ N / P
  hXe : bh ≤ Xe
  mu : Measurable u
  mv : Measurable v
  mf : Measurable f
  mw : Measurable w0
  mχ : Measurable χ
  hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  hχsupp : ∀ x, Xe < x → χ x = 0
  hu' : ∀ x ∈ Icc 0 ζ, HasDerivAt u (u' x) x
  hd : ∀ x, 0 ≤ x → w0 x ≤ wf
  hf0 : ∀ x, 0 ≤ x → 0 ≤ f x
  /-- (N1) cold: `|v| ≤ δ(1 + d)`, `m_ν|u_x| ≤ N(a)μPΔ`, `E ≤ P^{−S₀}`, `f ≤ C β ≤ N(a)P`. -/
  N1 : ∀ x ∈ Icc 0 ζ, |v x| ≤ δ * (1 + (wf - w0 x)) ∧ gw (a * L) x * |u' x| ≤ N * μ * P * Δ ∧
    Real.exp (w0 x) ≤ P ^ (-S0) ∧ f x ≤ N * P
  /-- (N2) strip: `|u| + |v| ≤ N(a)Δ`, `m ≤ N(a)/P`, `E ≤ CP²`, `f ≤ N(a)` (and
  `|strip| ≤ N(a)/P`, the field `hstrip`). -/
  N2 : ∀ x ∈ Icc ζ bh, |u x| + |v x| ≤ N * Δ ∧ gw a x ≤ N / P ∧ Real.exp (w0 x) ≤ N * P ^ 2 ∧
    f x ≤ N
  /-- (N3) hot: `0 ≤ 𝓕 = f + u ≤ F̄`, `f ≤ F̄`, `cP²x^{−2} ≤ E`,
  `−N(a)δ(x/b_h)^{1/2} ≤ v ≤ 2δ`, and the physical cap `T ≥ 0`. -/
  N3 : ∀ x ∈ Icc bh Xe, 0 ≤ f x + u x ∧
    f x + u x ≤ N * a * δ ^ 2 * P ^ (-J) * √(bh / x) /
      (Real.exp (w0 x) * Real.exp (QBf ρ B (A0 - (wf - w0 x)))) ∧
    f x ≤ N * a * δ ^ 2 * P ^ (-J) * √(bh / x) /
      (Real.exp (w0 x) * Real.exp (QBf ρ B (A0 - (wf - w0 x)))) ∧
    P ^ 2 / (N * x ^ 2) ≤ Real.exp (w0 x) ∧
    -(N * δ * √(x / bh)) ≤ v x ∧ v x ≤ 2 * δ ∧ -(ρ * B) ≤ A0 - (wf - w0 x) + v x
  /-- (N4) the depth observation `ω_{2,2} ≤ N(a)√E + P^{−1}` on `supp χ`. -/
  N4 : ∀ x ∈ Icc 0 bh, χ x ≠ 0 →
    √(Real.exp (w0 x)) * Real.exp (QBf ρ B (A0 - (wf - w0 x))) * (1 + (wf - w0 x)) ^ 2 *
      Real.exp (2 * δ * (wf - w0 x)) ≤ N * √(Real.exp (w0 x)) + 1 / P
  /-- the scalar-depth input of (N4): `y_h ≥ −B` on `supp χ`. -/
  N4y : ∀ x, 0 ≤ x → χ x ≠ 0 → -B ≤ A0 - (wf - w0 x)
  /-- (N5) reference fuel. -/
  N5f : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0)
  N5fb : ∫ x in Ioi 0, f x ^ 2 * gw a x ≤ (N * P) ^ 2
  N5E : IntegrableOn (fun x => Real.exp (w0 x) * f x ^ 2 * gw a x) (Ioi 0)
  N5Eb : ∫ x in Ioi 0, Real.exp (w0 x) * f x ^ 2 * gw a x ≤ N ^ 2
  N5y : ∀ x ∈ Icc 0 bh, χ x ≠ 0 → |A0 - (wf - w0 x) + v x| ≤ N * (1 + (wf - w0 x)) ∧
    Λ * (1 + (wf - w0 x)) ≤ B

namespace BurnInputs

variable {ρ N Λ a P Δ δ B μ L ζ bh Xe J S0 wf A0 : ℝ} {u u' v f w0 χ : ℝ → ℝ}

/-- **Coarse fuel, cold part**: `|u| ≤ |u(ζ)| + sup|u_x| ≤ N(a)Δ + N(a)⁴PΔ`. -/
lemma cold_u (H : BurnInputs ρ N Λ a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ)
    (hN : 1 ≤ N) : ∀ x ∈ Icc 0 ζ, |u x| ≤ 2 * N ^ 4 * P * Δ := by
  have hP0 : 0 < P := by linarith [H.hP]
  have hN0 : 0 < N := by linarith
  -- the derivative bound
  have hder : ∀ t ∈ Icc 0 ζ, |u' t| ≤ N ^ 4 * P * Δ := by
    intro t ht
    obtain ⟨-, h2, -, -⟩ := H.N1 t ht
    have hg : 0 < gw (a * L) t := gw_pos _ _
    have h1 : |u' t| ≤ N * μ * P * Δ / gw (a * L) t := by rw [le_div_iff₀ hg]; linarith
    have hgl : Real.exp (-(a * L) / 2) ≤ gw (a * L) t := by
      unfold gw; apply Real.exp_le_exp.mpr
      have ht1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2, H.hζ1]
      have haL : 0 ≤ a * L := mul_nonneg (by linarith [H.ha1]) (by linarith [H.hL1])
      nlinarith
    have hinv : 1 / gw (a * L) t ≤ (N * P) ^ L := by
      rw [div_le_iff₀ hg]
      have h3 : (N * P) ^ L * Real.exp (-(a * L) / 2) ≥ 1 := by
        have h4 : Real.exp (a / 2) ^ L ≤ (N * P) ^ L :=
          Real.rpow_le_rpow (Real.exp_pos _).le H.hea (by linarith [H.hL1])
        have h5 : Real.exp (a / 2) ^ L * Real.exp (-(a * L) / 2) = 1 := by
          rw [← Real.exp_mul, ← Real.exp_add]; ring_nf; simp
        nlinarith [Real.exp_pos (-(a * L) / 2)]
      nlinarith [Real.rpow_nonneg (by positivity : (0:ℝ) ≤ N * P) L]
    have hNL : (N * P) ^ L = N ^ L * P ^ L := Real.mul_rpow hN0.le hP0.le
    have hNL2 : N ^ L ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN H.hL2
    have hN2 : N ^ (2 : ℝ) = N ^ 2 := by norm_cast
    have hμ0 := H.hμ
    have hΔ0 := H.hΔ.le
    calc |u' t| ≤ N * μ * P * Δ / gw (a * L) t := h1
      _ = N * P * Δ * μ * (1 / gw (a * L) t) := by ring
      _ ≤ N * P * Δ * μ * (N ^ L * P ^ L) := by
          rw [← hNL]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = N * P * Δ * N ^ L * (μ * P ^ L) := by ring
      _ ≤ N * P * Δ * N ^ 2 * N := by
          have h6 : N ^ L ≤ N ^ 2 := hN2 ▸ hNL2
          apply mul_le_mul (mul_le_mul_of_nonneg_left h6 (by positivity)) H.hμP
            (by positivity) (by positivity)
      _ ≤ N ^ 4 * P * Δ := by
          have : N * N ^ 2 * N = N ^ 4 := by ring
          nlinarith [mul_pos hP0 H.hΔ]
  intro x hx
  -- mean value inequality on `[x, ζ]`
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := u) (f' := u') (a := x) (b := ζ)
    (C := N ^ 4 * P * Δ)
    (fun t ht => (H.hu' t ⟨le_trans hx.1 ht.1, ht.2⟩).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hder t ⟨le_trans hx.1 ht.1, ht.2.le⟩) ζ
    ⟨hx.2, le_rfl⟩
  rw [Real.norm_eq_abs] at hmv
  have hζs : ζ ∈ Icc ζ bh := ⟨le_rfl, le_trans H.hζ1 H.hbh1⟩
  have hu0 : |u ζ| ≤ N * Δ := by
    obtain ⟨h1, -⟩ := H.N2 ζ hζs
    linarith [abs_nonneg (v ζ)]
  have hlen : ζ - x ≤ 1 := by linarith [hx.1, H.hζ1]
  have hC0 : 0 ≤ N ^ 4 * P * Δ := mul_nonneg (mul_nonneg (by positivity) hP0.le) H.hΔ.le
  have h1 : N ^ 4 * P * Δ * (ζ - x) ≤ N ^ 4 * P * Δ := by
    have := mul_le_mul_of_nonneg_left hlen hC0
    linarith
  have h2 : N * Δ ≤ N ^ 4 * P * Δ := by
    have : N ≤ N ^ 4 * P := by
      have : N ≤ N ^ 4 := by
        calc N = N ^ 1 := (pow_one N).symm
          _ ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
      nlinarith [H.hP]
    exact mul_le_mul_of_nonneg_right this H.hΔ.le
  have h3 : |u x| ≤ |u ζ| + |u ζ - u x| := by
    have := abs_sub_abs_le_abs_sub (u x) (u ζ)
    rw [abs_sub_comm] at this
    linarith [abs_sub_comm (u x) (u ζ)]
  linarith

/-- **Coarse fuel on `[0, b_h]`**: `|u| ≤ 2N(a)⁴PΔ`. -/
lemma u_le (H : BurnInputs ρ N Λ a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ)
    (hN : 1 ≤ N) : ∀ x ∈ Icc 0 bh, |u x| ≤ 2 * N ^ 4 * P * Δ := by
  intro x hx
  rcases le_or_gt x ζ with h | h
  · exact H.cold_u hN x ⟨hx.1, h⟩
  · obtain ⟨h1, -⟩ := H.N2 x ⟨h.le, hx.2⟩
    have h2 : N * Δ ≤ 2 * N ^ 4 * P * Δ := by
      have : N ≤ 2 * N ^ 4 * P := by
        have : N ≤ N ^ 4 := by
          calc N = N ^ 1 := (pow_one N).symm
            _ ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
        nlinarith [H.hP]
      exact mul_le_mul_of_nonneg_right this H.hΔ.le
    linarith [abs_nonneg (v x)]

end BurnInputs

/-- **The cold and strip bracket** (`fimiv7:taylor`): with `|v| ≤ Nδ(1 + d)`,
`2|v| ≤ 2 + 2δd`, `|y + v| ≤ N(1 + d)` and `4N(1 + d) ≤ B`,
`|(f + u)e^{v + Q_B(y + v)} − f − u − fv| ≤
e²e^{2δd}e^{Q_B(y)}(1 + d)²[Nδ|u| + N²δ²f + K_ρN²B⁻¹(f + |u|)]`. -/
lemma cs_bracket {ρ B N δ d y v f u : ℝ} (hρ : 2 ≤ ρ) (hN : 1 ≤ N) (hB : 0 < B)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hd : 0 ≤ d) (hf : 0 ≤ f) (hy0 : -B ≤ y)
    (hv : |v| ≤ N * δ * (1 + d)) (hv2 : 2 * |v| ≤ 2 + 2 * δ * d) (hz : |y + v| ≤ N * (1 + d))
    (hBd : 4 * N * (1 + d) ≤ B) :
    |(f + u) * Real.exp (v + QBf ρ B (y + v)) - f - u - f * v| ≤
      Real.exp 2 * Real.exp (2 * δ * d) * Real.exp (QBf ρ B y) * (1 + d) ^ 2 *
        (N * δ * |u| + N ^ 2 * δ ^ 2 * f + Kρ ρ * N ^ 2 / B * (f + |u|)) := by
  have hρ1 : (1 : ℝ) ≤ ρ := by linarith
  have hN0 : 0 ≤ N := by linarith
  have h1d : 1 ≤ 1 + d := by linarith
  have hNd : 0 ≤ N * (1 + d) := by positivity
  have hNδd : N * δ * (1 + d) ≤ N * (1 + d) := by
    have := mul_le_mul_of_nonneg_left hδ1 hN0
    nlinarith
  have hy : |y| ≤ B / 2 := by
    have h := abs_sub (y + v) v
    rw [show y + v - v = y by ring] at h
    linarith
  have hyv : |y + v| ≤ B / 2 := by linarith
  have hg := QBf_diff_le hρ hB hy hyv
  have hQy : 0 ≤ QBf ρ B y := QBf_nonneg hρ1 hB (by nlinarith)
  have hQz : 0 ≤ QBf ρ B (y + v) :=
    QBf_nonneg hρ1 hB (by nlinarith [(abs_le.mp hyv).1])
  have h := burn_taylor (u := u) hf hQy hQz hg
  have hQzle : QBf ρ B (y + v) ≤ Kρ ρ * N ^ 2 / B * (1 + d) ^ 2 := by
    have h1 := QBf_le hρ1 hB (z := y + v) (by nlinarith)
    have h2 : (y + v) ^ 2 ≤ (N * (1 + d)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    have hK := Kρ_nonneg hρ1
    calc QBf ρ B (y + v) ≤ Kρ ρ * (y + v) ^ 2 / B := h1
      _ ≤ Kρ ρ * (N * (1 + d)) ^ 2 / B := by
          apply div_le_div_of_nonneg_right _ hB.le
          exact mul_le_mul_of_nonneg_left h2 hK
      _ = Kρ ρ * N ^ 2 / B * (1 + d) ^ 2 := by ring
  have hexp : Real.exp (2 * |v|) ≤ Real.exp 2 * Real.exp (2 * δ * d) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hv2
  have hsq : 1 + d ≤ (1 + d) ^ 2 := by nlinarith
  have hb : |u| * |v| + f * v ^ 2 + (f + |u|) * QBf ρ B (y + v) ≤
      (1 + d) ^ 2 * (N * δ * |u| + N ^ 2 * δ ^ 2 * f + Kρ ρ * N ^ 2 / B * (f + |u|)) := by
    have t1 : |u| * |v| ≤ (1 + d) ^ 2 * (N * δ * |u|) := by
      have : |v| ≤ N * δ * (1 + d) ^ 2 :=
        hv.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      have := mul_le_mul_of_nonneg_left this (abs_nonneg u)
      linarith [show |u| * (N * δ * (1 + d) ^ 2) = (1 + d) ^ 2 * (N * δ * |u|) by ring]
    have t2 : f * v ^ 2 ≤ (1 + d) ^ 2 * (N ^ 2 * δ ^ 2 * f) := by
      have : v ^ 2 ≤ (N * δ * (1 + d)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
      have := mul_le_mul_of_nonneg_left this hf
      linarith [show f * (N * δ * (1 + d)) ^ 2 = (1 + d) ^ 2 * (N ^ 2 * δ ^ 2 * f) by ring]
    have t3 : (f + |u|) * QBf ρ B (y + v) ≤ (1 + d) ^ 2 * (Kρ ρ * N ^ 2 / B * (f + |u|)) := by
      have := mul_le_mul_of_nonneg_left hQzle (by positivity : (0 : ℝ) ≤ f + |u|)
      linarith [show (f + |u|) * (Kρ ρ * N ^ 2 / B * (1 + d) ^ 2) =
        (1 + d) ^ 2 * (Kρ ρ * N ^ 2 / B * (f + |u|)) by ring]
    linarith
  have hb0 : 0 ≤ |u| * |v| + f * v ^ 2 + (f + |u|) * QBf ρ B (y + v) := by positivity
  calc |(f + u) * Real.exp (v + QBf ρ B (y + v)) - f - u - f * v|
      ≤ Real.exp (2 * |v|) * Real.exp (QBf ρ B y) *
          (|u| * |v| + f * v ^ 2 + (f + |u|) * QBf ρ B (y + v)) := h
    _ ≤ Real.exp 2 * Real.exp (2 * δ * d) * Real.exp (QBf ρ B y) *
          ((1 + d) ^ 2 * (N * δ * |u| + N ^ 2 * δ ^ 2 * f + Kρ ρ * N ^ 2 / B * (f + |u|))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le) hb hb0 (by positivity)
    _ = _ := by ring

/-- `(1 + d)² ≤ 66e^{d/4}` for `d ≥ 0`. -/
lemma one_add_sq_le_66exp {d : ℝ} (hd : 0 ≤ d) : (1 + d) ^ 2 ≤ 66 * Real.exp (d / 4) := by
  have h := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ d / 4)
  nlinarith

/-- **The envelope prefactor** on `[0, b_h]`: with `√E = e^{w_f/2}e^{−d/2} ≤ N(a)Pe^{−d/2}`,
`Q_B(y_h) ≤ (1 + d)/8` and `δ ≤ 1/16`, `√E e^{Q_B(y_h)}(1 + d)²e^{2δd} ≤ 66e^{1/8}N(a)P`. -/
lemma cs_prefactor {ρ B N δ d y wf w0 P : ℝ} (hρ : 2 ≤ ρ) (hN : 1 ≤ N) (hB : 0 < B)
    (hδ0 : 0 ≤ δ) (hδs : δ ≤ 1 / 16) (hd : d = wf - w0) (hd0 : 0 ≤ d)
    (hwf : Real.exp (wf / 2) ≤ N * P) (hP : 0 ≤ P) (hy : |y| ≤ 2 * N * (1 + d))
    (hBd : (32 * Kρ ρ + 4) * N ^ 2 * (1 + d) ≤ B) :
    √(Real.exp w0) * Real.exp (QBf ρ B y) * (1 + d) ^ 2 * Real.exp (2 * δ * d) ≤
      66 * Real.exp (1 / 8) * (N * P) := by
  have hρ1 : (1 : ℝ) ≤ ρ := by linarith
  have hK := Kρ_nonneg hρ1
  have hN0 : 0 ≤ N := by linarith
  have hS : √(Real.exp w0) = Real.exp (wf / 2) * Real.exp (-(d / 2)) := by
    rw [← Real.exp_add, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le,
      ← Real.exp_add, hd]
    congr 1; ring
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hyB : |y| ≤ ρ * B / 2 := by
    have h1 : 2 * N * (1 + d) ≤ B / 2 := by
      have : 4 * N * (1 + d) ≤ (32 * Kρ ρ + 4) * N ^ 2 * (1 + d) := by
        have h1d : 0 ≤ 1 + d := by linarith
        have : 4 * N ≤ (32 * Kρ ρ + 4) * N ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right this h1d
      linarith
    have : B / 2 ≤ ρ * B / 2 := by nlinarith
    linarith
  have hQ : QBf ρ B y ≤ (1 + d) / 8 := by
    have h1 := QBf_le hρ1 hB hyB
    have h2 : y ^ 2 ≤ (2 * N * (1 + d)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    have h3 : Kρ ρ * y ^ 2 ≤ Kρ ρ * (2 * N * (1 + d)) ^ 2 := mul_le_mul_of_nonneg_left h2 hK
    have h4 : Kρ ρ * (2 * N * (1 + d)) ^ 2 * 8 ≤ (1 + d) * B := by
      have h1d : 0 ≤ 1 + d := by linarith
      have h5 : 0 ≤ 4 * N ^ 2 * (1 + d) := by positivity
      have h6 : 32 * Kρ ρ * N ^ 2 * (1 + d) ≤ B := by linarith
      have h7 := mul_le_mul_of_nonneg_left h6 h1d
      have e : Kρ ρ * (2 * N * (1 + d)) ^ 2 * 8 = (1 + d) * (32 * Kρ ρ * N ^ 2 * (1 + d)) := by
        ring
      linarith
    calc QBf ρ B y ≤ Kρ ρ * y ^ 2 / B := h1
      _ ≤ (1 + d) / 8 := by
          rw [div_le_div_iff₀ hB (by norm_num)]; nlinarith
  have hsq := one_add_sq_le_66exp hd0
  have hδd : Real.exp (2 * δ * d) ≤ Real.exp (d / 8) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have hQe : Real.exp (QBf ρ B y) ≤ Real.exp ((1 + d) / 8) := Real.exp_le_exp.mpr hQ
  rw [hS]
  calc Real.exp (wf / 2) * Real.exp (-(d / 2)) * Real.exp (QBf ρ B y) * (1 + d) ^ 2 *
        Real.exp (2 * δ * d)
      ≤ (N * P) * Real.exp (-(d / 2)) * Real.exp ((1 + d) / 8) * (66 * Real.exp (d / 4)) *
          Real.exp (d / 8) := by gcongr
    _ = 66 * (N * P) * Real.exp (-(d / 2) + (1 + d) / 8 + d / 4 + d / 8) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    _ = 66 * Real.exp (1 / 8) * (N * P) := by ring_nf

/-- The smallness constant `Λ = (32K_ρ + 4)N² + N + 2` of (N5). -/
noncomputable def burnΛ (ρ N : ℝ) : ℝ := (32 * Kρ ρ + 4) * N ^ 2 + N + 2

namespace BurnInputs

variable {ρ N a P Δ δ B μ L ζ bh Xe J S0 wf A0 : ℝ} {u u' v f w0 χ : ℝ → ℝ}

lemma basic (H : BurnInputs ρ N (burnΛ ρ N) a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ)
    (hρ : 2 ≤ ρ) (hN : 1 ≤ N) :
    0 < P ∧ 0 < δ ∧ δ ≤ 1 / 16 ∧ Δ ≤ 1 ∧ N + 2 ≤ B ∧ 0 < B ∧ 0 ≤ Kρ ρ := by
  have hK := Kρ_nonneg (by linarith : (1 : ℝ) ≤ ρ)
  have hP := H.hP
  have hδ : 0 < δ := lt_of_lt_of_le H.hΔ H.hΔδ
  have hδs : δ ≤ 1 / 16 := by nlinarith [H.hδs]
  have hΛ : N + 2 ≤ burnΛ ρ N := by
    unfold burnΛ; nlinarith [sq_nonneg N]
  refine ⟨by linarith, hδ, hδs, by linarith [H.hΔδ], le_trans hΛ H.hΛB, by linarith [H.hΛB], hK⟩

/-- At a point of `[0, b_h] ∩ supp χ`: `|v| ≤ Nδ(1 + d)`, `2|v| ≤ 2 + 2δd`, `|y_h| ≤ 2N(1 + d)`,
the size of `B`, and the bracket bound `(fimiv7:taylor)`. -/
lemma cs_pt (H : BurnInputs ρ N (burnΛ ρ N) a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ)
    (hρ : 2 ≤ ρ) (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc 0 bh) (hχ : χ x ≠ 0) :
    0 ≤ wf - w0 x ∧ |A0 - (wf - w0 x)| ≤ 2 * N * (1 + (wf - w0 x)) ∧
    (32 * Kρ ρ + 4) * N ^ 2 * (1 + (wf - w0 x)) ≤ B ∧
    |(f x + u x) * Real.exp (v x + QBf ρ B (A0 - (wf - w0 x) + v x)) - f x - u x - f x * v x| ≤
      Real.exp 2 * Real.exp (2 * δ * (wf - w0 x)) * Real.exp (QBf ρ B (A0 - (wf - w0 x))) *
        (1 + (wf - w0 x)) ^ 2 *
        (N * δ * |u x| + N ^ 2 * δ ^ 2 * f x + Kρ ρ * N ^ 2 / B * (f x + |u x|)) := by
  obtain ⟨hP0, hδ0, hδs, hΔ1, hNB, hB0, hK⟩ := H.basic hρ hN
  set d := wf - w0 x with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith [H.hd x hx.1]
  have h1d : 0 ≤ 1 + d := by linarith
  obtain ⟨hz, hΛd⟩ := H.N5y x hx hχ
  have hy0 := H.N4y x hx.1 hχ
  have hN0 : 0 ≤ N := by linarith
  -- `|v| ≤ Nδ(1 + d)` and `2|v| ≤ 2 + 2δd`
  have hv : |v x| ≤ N * δ * (1 + d) ∧ 2 * |v x| ≤ 2 + 2 * δ * d := by
    rcases le_or_gt x ζ with h | h
    · obtain ⟨h1, -⟩ := H.N1 x ⟨hx.1, h⟩
      constructor
      · have : δ * (1 + d) ≤ N * δ * (1 + d) := by
          have := mul_le_mul_of_nonneg_right hN (mul_nonneg hδ0.le h1d)
          linarith [show N * (δ * (1 + d)) = N * δ * (1 + d) by ring]
        linarith
      · have : δ ≤ 1 := by linarith
        nlinarith
    · obtain ⟨h1, -⟩ := H.N2 x ⟨h.le, hx.2⟩
      have h2 : |v x| ≤ N * Δ := by linarith [abs_nonneg (u x)]
      have h3 : N * Δ ≤ N * δ := mul_le_mul_of_nonneg_left H.hΔδ hN0
      constructor
      · have : N * δ ≤ N * δ * (1 + d) := by
          have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 1 + d)
            (mul_nonneg hN0 hδ0.le)
          linarith
        linarith
      · have := H.hδs
        nlinarith [mul_nonneg hδ0.le hd0]
  obtain ⟨hv1, hv2⟩ := hv
  have hΛ4 : 4 * N ≤ burnΛ ρ N := by unfold burnΛ; nlinarith [sq_nonneg N]
  have hBd : 4 * N * (1 + d) ≤ B := le_trans (mul_le_mul_of_nonneg_right hΛ4 h1d) hΛd
  have hy : |A0 - d| ≤ 2 * N * (1 + d) := by
    have h := abs_sub (A0 - d + v x) (v x)
    rw [show A0 - d + v x - v x = A0 - d by ring] at h
    have : N * δ * (1 + d) ≤ N * (1 + d) := by
      have := mul_le_mul_of_nonneg_left (by linarith : δ ≤ 1) (mul_nonneg hN0 h1d)
      nlinarith
    linarith
  have hB2 : (32 * Kρ ρ + 4) * N ^ 2 * (1 + d) ≤ B := by
    have : (32 * Kρ ρ + 4) * N ^ 2 ≤ burnΛ ρ N := by unfold burnΛ; linarith
    exact le_trans (mul_le_mul_of_nonneg_right this h1d) hΛd
  refine ⟨hd0, hy, hB2, ?_⟩
  exact cs_bracket hρ hN hB0 hδ0.le (by linarith) hd0 (H.hf0 x hx.1) hy0 hv1 hv2 hz hBd

/-- At a point of `[b_h, X_e] ∩ supp χ`: the hot bounds of `burn_hot_pt`. -/
lemma hot_pt (H : BurnInputs ρ N (burnΛ ρ N) a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ)
    (hρ : 2 ≤ ρ) (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc bh Xe) (hχ : χ x ≠ 0) :
    |u x| ≤ N ^ 4 * δ ^ 2 * x ^ 2 ∧ √(Real.exp (w0 x)) * |u x| ≤ N ^ 3 * δ ^ 2 * x ∧
    √(Real.exp (w0 x)) *
      |(f x + u x) * Real.exp (v x + QBf ρ B (A0 - (wf - w0 x) + v x)) - f x - u x - f x * v x| ≤
      N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * δ ^ 2 * x := by
  obtain ⟨hP0, hδ0, hδs, hΔ1, hNB, hB0, hK⟩ := H.basic hρ hN
  have hx0 : 0 ≤ x := by linarith [hx.1, H.hbh1]
  obtain ⟨hF0, hFb, hfb, hE, hvl, hvu, hcap⟩ := H.N3 x hx
  have hy0 := H.N4y x hx0 hχ
  have hd0 : 0 ≤ wf - w0 x := by linarith [H.hd x hx0]
  have hcap1 : A0 - (wf - w0 x) + v x ≤ ρ * B := by
    have h1 : A0 ≤ N := le_trans (le_abs_self _) H.hA0
    have h2 : B ≤ ρ * B := by nlinarith
    linarith
  exact burn_hot_pt hρ hN (by linarith [H.ha1]) H.haN hδ0.le (by linarith) H.hP H.hJ
    (by linarith [H.hbh1]) hx.1 hB0 hy0 hcap hcap1 hvl hvu hE (H.hf0 x hx0) hF0 hFb hfb

end BurnInputs

namespace BurnInputs

variable {ρ N a P Δ δ B μ L ζ bh Xe J S0 wf A0 : ℝ} {u u' v f w0 χ : ℝ → ℝ}

lemma chi_sq_le {c w : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) : (c * w) ^ 2 ≤ w ^ 2 := by
  have : c ^ 2 ≤ 1 := by nlinarith
  rw [mul_pow]; nlinarith [sq_nonneg w]

lemma pow_four_le {x : ℝ} (hx : 0 ≤ x) {k : ℝ} (hk : 0 ≤ k) (h : k ≤ (1 + x) ^ 2) :
    k ^ 2 ≤ (1 + x) ^ 4 := by
  have := pow_le_pow_left₀ hk h 2
  calc k ^ 2 ≤ ((1 + x) ^ 2) ^ 2 := this
    _ = (1 + x) ^ 4 := by ring

/-- **Coarse fuel, pointwise envelope** on `(0, ∞)`. -/
lemma pt_u (H : BurnInputs ρ N (burnΛ ρ N) a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ)
    (hρ : 2 ≤ ρ) (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    (χ x * u x) ^ 2 * gw a x ≤
      (2 * N ^ 4 * P * Δ) ^ 2 * gw a x + (N ^ 4 * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x) := by
  have hg := (gw_pos a x).le
  have h2 : 0 ≤ (N ^ 4 * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x) := by positivity
  by_cases hχ : χ x = 0
  · rw [hχ, zero_mul]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul]; positivity
  have hsq := chi_sq_le (w := u x) (H.hχ x)
  rcases le_or_gt x bh with h | h
  · have hu := H.u_le hN x ⟨hx.le, h⟩
    have : u x ^ 2 ≤ (2 * N ^ 4 * P * Δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    nlinarith [mul_le_mul_of_nonneg_right (hsq.trans this) hg]
  · rcases le_or_gt x Xe with h' | h'
    · obtain ⟨hu, -, -⟩ := H.hot_pt hρ hN ⟨h.le, h'⟩ hχ
      have h3 : u x ^ 2 ≤ (N ^ 4 * δ ^ 2) ^ 2 * (1 + x) ^ 4 := by
        have h4 : u x ^ 2 ≤ (N ^ 4 * δ ^ 2 * x ^ 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
        have h5 : (x ^ 2) ^ 2 ≤ (1 + x) ^ 4 := pow_four_le hx.le (by positivity) (by nlinarith)
        calc u x ^ 2 ≤ (N ^ 4 * δ ^ 2 * x ^ 2) ^ 2 := h4
          _ = (N ^ 4 * δ ^ 2) ^ 2 * (x ^ 2) ^ 2 := by ring
          _ ≤ (N ^ 4 * δ ^ 2) ^ 2 * (1 + x) ^ 4 :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
      have := mul_le_mul_of_nonneg_right (hsq.trans h3) hg
      have h6 : 0 ≤ (2 * N ^ 4 * P * Δ) ^ 2 * gw a x := by positivity
      nlinarith
    · exact absurd (H.hχsupp x h') hχ

/-- **Weighted fuel, pointwise envelope** on `(0, ∞)`. -/
lemma pt_Eu (H : BurnInputs ρ N (burnΛ ρ N) a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ)
    (hρ : 2 ≤ ρ) (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x ≤
      (2 * N ^ 4 * Δ) ^ 2 * gw a x + (Icc ζ bh).indicator (fun _ => N ^ 4 * P * Δ ^ 2) x +
        (N ^ 3 * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x) := by
  obtain ⟨hP0, hδ0, hδs, hΔ1, hNB, hB0, hK⟩ := H.basic hρ hN
  have hg := (gw_pos a x).le
  have hE0 := (Real.exp_pos (w0 x)).le
  have h1 : 0 ≤ (2 * N ^ 4 * Δ) ^ 2 * gw a x := by positivity
  have h2 : 0 ≤ (Icc ζ bh).indicator (fun _ => N ^ 4 * P * Δ ^ 2) x := by
    apply Set.indicator_nonneg; intro _ _; have := H.hΔ; positivity
  have h3 : 0 ≤ (N ^ 3 * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x) := by positivity
  by_cases hχ : χ x = 0
  · rw [hχ]; simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]; linarith
  have hsq := chi_sq_le (w := u x) (H.hχ x)
  have hEsq : Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x ≤ Real.exp (w0 x) * u x ^ 2 * gw a x := by
    have := mul_le_mul_of_nonneg_left hsq hE0
    exact mul_le_mul_of_nonneg_right this hg
  rcases le_or_gt x ζ with hc | hc
  · obtain ⟨-, -, hE, -⟩ := H.N1 x ⟨hx.le, hc⟩
    have hPS : P ^ (-S0) ≤ 1 / P ^ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le H.hP (show -S0 ≤ (-2 : ℝ) by linarith [H.hS0])
      have e : P ^ (-2 : ℝ) = 1 / P ^ 2 := by
        rw [Real.rpow_neg (by linarith), Real.rpow_two, one_div]
      rw [e] at h
      exact h
    have hu := H.u_le hN x ⟨hx.le, le_trans hc (le_trans H.hζ1 H.hbh1)⟩
    have hu2 : u x ^ 2 ≤ (2 * N ^ 4 * P * Δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have h4 : Real.exp (w0 x) * u x ^ 2 ≤ (2 * N ^ 4 * Δ) ^ 2 := by
      calc Real.exp (w0 x) * u x ^ 2 ≤ 1 / P ^ 2 * (2 * N ^ 4 * P * Δ) ^ 2 :=
            mul_le_mul (hE.trans hPS) hu2 (sq_nonneg _) (by positivity)
        _ = (2 * N ^ 4 * Δ) ^ 2 := by field_simp
    have := mul_le_mul_of_nonneg_right h4 hg
    linarith
  · rcases le_or_gt x bh with hs | hs
    · obtain ⟨h5, hm, hE, -⟩ := H.N2 x ⟨hc.le, hs⟩
      have hu : |u x| ≤ N * Δ := by linarith [abs_nonneg (v x)]
      have hu2 : u x ^ 2 ≤ (N * Δ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have hind : (Icc ζ bh).indicator (fun _ => N ^ 4 * P * Δ ^ 2) x = N ^ 4 * P * Δ ^ 2 :=
        Set.indicator_of_mem (show x ∈ Icc ζ bh from ⟨hc.le, hs⟩) _
      have h6 : Real.exp (w0 x) * u x ^ 2 * gw a x ≤ N * P ^ 2 * (N * Δ) ^ 2 * (N / P) :=
        mul_le_mul (mul_le_mul hE hu2 (sq_nonneg _) (by positivity)) hm hg (by positivity)
      have e : N * P ^ 2 * (N * Δ) ^ 2 * (N / P) = N ^ 4 * P * Δ ^ 2 := by field_simp
      rw [hind]
      linarith
    · rcases le_or_gt x Xe with h' | h'
      · obtain ⟨-, hSu, -⟩ := H.hot_pt hρ hN ⟨hs.le, h'⟩ hχ
        have hS2 : √(Real.exp (w0 x)) ^ 2 = Real.exp (w0 x) := Real.sq_sqrt hE0
        have h7 : Real.exp (w0 x) * u x ^ 2 ≤ (N ^ 3 * δ ^ 2) ^ 2 * (1 + x) ^ 4 := by
          have h8 : (√(Real.exp (w0 x)) * |u x|) ^ 2 ≤ (N ^ 3 * δ ^ 2 * x) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hSu 2
          rw [mul_pow, hS2, sq_abs] at h8
          have h9 : x ^ 2 ≤ (1 + x) ^ 4 := by nlinarith [sq_nonneg x, sq_nonneg (x * x)]
          calc Real.exp (w0 x) * u x ^ 2 ≤ (N ^ 3 * δ ^ 2 * x) ^ 2 := h8
            _ = (N ^ 3 * δ ^ 2) ^ 2 * x ^ 2 := by ring
            _ ≤ (N ^ 3 * δ ^ 2) ^ 2 * (1 + x) ^ 4 :=
                mul_le_mul_of_nonneg_left h9 (by positivity)
        have := mul_le_mul_of_nonneg_right h7 hg
        nlinarith
      · exact absurd (H.hχsupp x h') hχ

end BurnInputs

lemma add_sq_le_two (p q : ℝ) : (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by
  nlinarith [sq_nonneg (p - q)]

/-- The scalar bracket of the envelope: `Nδ|u| + N²δ²f + K_ρN²B⁻¹(f + |u|) ≤
3(1 + K_ρ)N⁶P(Δ² + B⁻¹)` when `|u| ≤ 2N⁴PΔ`, `f ≤ NP`, `δ ≤ NΔ`, `Δ ≤ 1`. -/
lemma bracket_scalar {N K P Δ δ B uabs f : ℝ} (hN : 1 ≤ N) (hK : 0 ≤ K) (hP : 1 ≤ P)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ N * Δ) (hB : 0 < B)
    (hu0 : 0 ≤ uabs) (hu : uabs ≤ 2 * N ^ 4 * P * Δ) (hf0 : 0 ≤ f) (hf : f ≤ N * P) :
    N * δ * uabs + N ^ 2 * δ ^ 2 * f + K * N ^ 2 / B * (f + uabs) ≤
      3 * (1 + K) * N ^ 6 * P * (Δ ^ 2 + 1 / B) := by
  have hN0 : 0 ≤ N := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hN4 : N ≤ N ^ 4 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
  have hN56 : N ^ 5 ≤ N ^ 6 := pow_le_pow_right₀ hN (by norm_num)
  have t1 : N * δ * uabs ≤ 2 * N ^ 6 * P * Δ ^ 2 := by
    calc N * δ * uabs ≤ N * (N * Δ) * (2 * N ^ 4 * P * Δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hδ hN0) hu hu0 (by positivity)
      _ = 2 * N ^ 6 * P * Δ ^ 2 := by ring
  have t2 : N ^ 2 * δ ^ 2 * f ≤ N ^ 6 * P * Δ ^ 2 := by
    have hδ2 : δ ^ 2 ≤ (N * Δ) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
    calc N ^ 2 * δ ^ 2 * f ≤ N ^ 2 * (N * Δ) ^ 2 * (N * P) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hδ2 (by positivity)) hf hf0 (by positivity)
      _ = N ^ 5 * P * Δ ^ 2 := by ring
      _ ≤ N ^ 6 * P * Δ ^ 2 := by
          have : 0 ≤ P * Δ ^ 2 := by positivity
          nlinarith
  have t3 : K * N ^ 2 / B * (f + uabs) ≤ 3 * K * N ^ 6 * P * (1 / B) := by
    have h1 : f + uabs ≤ 3 * N ^ 4 * P := by
      have : N * P ≤ N ^ 4 * P := mul_le_mul_of_nonneg_right hN4 hP0
      have : 2 * N ^ 4 * P * Δ ≤ 2 * N ^ 4 * P := by
        have : 0 ≤ 2 * N ^ 4 * P := by positivity
        nlinarith
      linarith
    have h2 : 0 ≤ K * N ^ 2 / B := by positivity
    calc K * N ^ 2 / B * (f + uabs) ≤ K * N ^ 2 / B * (3 * N ^ 4 * P) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = 3 * K * N ^ 6 * P * (1 / B) := by field_simp
  have hB1 : 0 ≤ 1 / B := by positivity
  have e : 3 * (1 + K) * N ^ 6 * P * (Δ ^ 2 + 1 / B) =
      3 * N ^ 6 * P * Δ ^ 2 + 3 * K * N ^ 6 * P * Δ ^ 2 + 3 * N ^ 6 * P * (1 / B) +
        3 * K * N ^ 6 * P * (1 / B) := by ring
  have h3 : 0 ≤ 3 * K * N ^ 6 * P * Δ ^ 2 := by positivity
  have h4 : 0 ≤ 3 * N ^ 6 * P * (1 / B) := by positivity
  linarith

namespace BurnInputs

variable {ρ N a P Δ δ B μ L ζ bh Xe J S0 wf A0 : ℝ} {u u' v f w0 χ : ℝ → ℝ}

lemma hChi_abs (χ f u v w0 : ℝ → ℝ) (ρ B A0 wf x : ℝ) (hχ : 0 ≤ χ x) :
    |hChi ρ B A0 wf χ f u v w0 x| = χ x * √(Real.exp (w0 x)) *
      |(f x + u x) * Real.exp (v x + QBf ρ B (A0 - (wf - w0 x) + v x)) - f x - u x - f x * v x| := by
  unfold hChi
  rw [abs_mul, abs_mul, abs_of_nonneg hχ, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma hChi_zero (χ f u v w0 : ℝ → ℝ) (ρ B A0 wf x : ℝ) (hχ : χ x = 0) :
    hChi ρ B A0 wf χ f u v w0 x = 0 := by
  unfold hChi; rw [hχ]; ring

set_option maxHeartbeats 1000000 in
/-- **The burning density, pointwise square envelope** on `(0, ∞)`. -/
lemma pt_h (H : BurnInputs ρ N (burnΛ ρ N) a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ)
    (hρ : 2 ≤ ρ) (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    hChi ρ B A0 wf χ f u v w0 x ^ 2 * gw a x ≤
      4 * Real.exp 4 * ((N ^ 2 * Real.exp (w0 x) + 1 / P ^ 2) *
        ((N * δ + Kρ ρ * N ^ 2 / B) ^ 2 * (χ x * u x) ^ 2 +
          (N ^ 2 * δ ^ 2 + Kρ ρ * N ^ 2 / B) ^ 2 * f x ^ 2)) * gw a x +
      (N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x) := by
  obtain ⟨hP0, hδ0, hδs, hΔ1, hNB, hB0, hK⟩ := H.basic hρ hN
  have hg := (gw_pos a x).le
  have hE0 := Real.exp_pos (w0 x)
  set α := N * δ + Kρ ρ * N ^ 2 / B with hα
  set β := N ^ 2 * δ ^ 2 + Kρ ρ * N ^ 2 / B with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hR1 : 0 ≤ 4 * Real.exp 4 * ((N ^ 2 * Real.exp (w0 x) + 1 / P ^ 2) *
      (α ^ 2 * (χ x * u x) ^ 2 + β ^ 2 * f x ^ 2)) * gw a x := by positivity
  have hR2 : 0 ≤ (N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x) := by
    positivity
  by_cases hχ : χ x = 0
  · rw [hChi_zero χ f u v w0 ρ B A0 wf x hχ]; simp only [ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul]; linarith
  obtain ⟨hχ0, hχ1⟩ := H.hχ x
  set S := √(Real.exp (w0 x)) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = Real.exp (w0 x) := Real.sq_sqrt hE0.le
  rcases le_or_gt x bh with h | h
  · obtain ⟨hd0, -, -, hbr⟩ := H.cs_pt hρ hN ⟨hx.le, h⟩ hχ
    have hobs := H.N4 x ⟨hx.le, h⟩ hχ
    set d := wf - w0 x with hd
    set Qy := QBf ρ B (A0 - d) with hQy
    have hf0 := H.hf0 x hx.le
    -- `|h| ≤ e²(NS + 1/P)(α|χu| + βf)`
    have hbound : |hChi ρ B A0 wf χ f u v w0 x| ≤
        Real.exp 2 * (N * S + 1 / P) * (α * |χ x * u x| + β * f x) := by
      rw [hChi_abs χ f u v w0 ρ B A0 wf x hχ0]
      have hbr0 := abs_nonneg ((f x + u x) * Real.exp (v x + QBf ρ B (A0 - d + v x)) - f x - u x -
        f x * v x)
      have hχu : |χ x * u x| = χ x * |u x| := by rw [abs_mul, abs_of_nonneg hχ0]
      have hin : χ x * (N * δ * |u x| + N ^ 2 * δ ^ 2 * f x + Kρ ρ * N ^ 2 / B * (f x + |u x|)) ≤
          α * |χ x * u x| + β * f x := by
        rw [hχu]
        have h1 : χ x * f x ≤ f x := by
          have := mul_le_mul_of_nonneg_right hχ1 hf0
          linarith
        have e : χ x * (N * δ * |u x| + N ^ 2 * δ ^ 2 * f x + Kρ ρ * N ^ 2 / B * (f x + |u x|)) =
            α * (χ x * |u x|) + β * (χ x * f x) := by rw [hα, hβ]; ring
        rw [e]
        have := mul_le_mul_of_nonneg_left h1 hβ0
        linarith
      have hbr' : χ x * S * |(f x + u x) * Real.exp (v x + QBf ρ B (A0 - d + v x)) - f x - u x -
          f x * v x| ≤ χ x * S * (Real.exp 2 * Real.exp (2 * δ * d) * Real.exp Qy * (1 + d) ^ 2 *
            (N * δ * |u x| + N ^ 2 * δ ^ 2 * f x + Kρ ρ * N ^ 2 / B * (f x + |u x|))) :=
        mul_le_mul_of_nonneg_left hbr (by positivity)
      have e2 : χ x * S * (Real.exp 2 * Real.exp (2 * δ * d) * Real.exp Qy * (1 + d) ^ 2 *
            (N * δ * |u x| + N ^ 2 * δ ^ 2 * f x + Kρ ρ * N ^ 2 / B * (f x + |u x|))) =
          Real.exp 2 * (S * Real.exp Qy * (1 + d) ^ 2 * Real.exp (2 * δ * d)) *
            (χ x * (N * δ * |u x| + N ^ 2 * δ ^ 2 * f x + Kρ ρ * N ^ 2 / B * (f x + |u x|))) := by
        ring
      have hbr0' : 0 ≤ χ x * (N * δ * |u x| + N ^ 2 * δ ^ 2 * f x +
          Kρ ρ * N ^ 2 / B * (f x + |u x|)) := by positivity
      calc _ ≤ _ := hbr'
        _ = _ := e2
        _ ≤ Real.exp 2 * (N * S + 1 / P) * (α * |χ x * u x| + β * f x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hobs (Real.exp_pos _).le) hin hbr0'
              (by positivity)
    have hsq : hChi ρ B A0 wf χ f u v w0 x ^ 2 ≤
        (Real.exp 2 * (N * S + 1 / P) * (α * |χ x * u x| + β * f x)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
    have hexp4 : Real.exp 2 ^ 2 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hsq2 : (Real.exp 2 * (N * S + 1 / P) * (α * |χ x * u x| + β * f x)) ^ 2 ≤
        4 * Real.exp 4 * ((N ^ 2 * Real.exp (w0 x) + 1 / P ^ 2) *
          (α ^ 2 * (χ x * u x) ^ 2 + β ^ 2 * f x ^ 2)) := by
      have h1 : (N * S + 1 / P) ^ 2 ≤ 2 * (N ^ 2 * Real.exp (w0 x) + 1 / P ^ 2) := by
        have e1 : (N * S) ^ 2 + (1 / P) ^ 2 = N ^ 2 * Real.exp (w0 x) + 1 / P ^ 2 := by
          rw [mul_pow, hS2, div_pow, one_pow]
        rw [← e1]; exact add_sq_le_two _ _
      have h2 : (α * |χ x * u x| + β * f x) ^ 2 ≤ 2 * (α ^ 2 * (χ x * u x) ^ 2 + β ^ 2 * f x ^ 2) := by
        have e1 : (α * |χ x * u x|) ^ 2 + (β * f x) ^ 2 = α ^ 2 * (χ x * u x) ^ 2 + β ^ 2 * f x ^ 2 := by
          rw [mul_pow, sq_abs]; ring
        rw [← e1]; exact add_sq_le_two _ _
      have e : (Real.exp 2 * (N * S + 1 / P) * (α * |χ x * u x| + β * f x)) ^ 2 =
          Real.exp 2 ^ 2 * ((N * S + 1 / P) ^ 2 * (α * |χ x * u x| + β * f x) ^ 2) := by ring
      rw [e, hexp4]
      have h3 : (N * S + 1 / P) ^ 2 * (α * |χ x * u x| + β * f x) ^ 2 ≤
          (2 * (N ^ 2 * Real.exp (w0 x) + 1 / P ^ 2)) *
            (2 * (α ^ 2 * (χ x * u x) ^ 2 + β ^ 2 * f x ^ 2)) :=
        mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos 4).le
      linarith
    have := mul_le_mul_of_nonneg_right (hsq.trans hsq2) hg
    linarith
  · rcases le_or_gt x Xe with h' | h'
    · obtain ⟨-, -, hSb⟩ := H.hot_pt hρ hN ⟨h.le, h'⟩ hχ
      have hbound : |hChi ρ B A0 wf χ f u v w0 x| ≤
          N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * δ ^ 2 * x := by
        rw [hChi_abs χ f u v w0 ρ B A0 wf x hχ0, mul_assoc]
        have h0 : 0 ≤ S * |(f x + u x) * Real.exp (v x + QBf ρ B (A0 - (wf - w0 x) + v x)) -
            f x - u x - f x * v x| := by positivity
        calc χ x * (S * |(f x + u x) * Real.exp (v x + QBf ρ B (A0 - (wf - w0 x) + v x)) -
              f x - u x - f x * v x|) ≤ 1 * (S * |(f x + u x) *
              Real.exp (v x + QBf ρ B (A0 - (wf - w0 x) + v x)) - f x - u x - f x * v x|) :=
              mul_le_mul_of_nonneg_right hχ1 h0
          _ ≤ _ := by rw [one_mul]; exact hSb
      have hsq : hChi ρ B A0 wf χ f u v w0 x ^ 2 ≤
          (N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * δ ^ 2) ^ 2 * (1 + x) ^ 4 := by
        have h1 : hChi ρ B A0 wf χ f u v w0 x ^ 2 ≤
            (N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * δ ^ 2 * x) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
        have h9 : x ^ 2 ≤ (1 + x) ^ 4 := by nlinarith [sq_nonneg x, sq_nonneg (x * x)]
        calc _ ≤ _ := h1
          _ = (N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * δ ^ 2) ^ 2 * x ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)
      have := mul_le_mul_of_nonneg_right hsq hg
      nlinarith
    · exact absurd (H.hχsupp x h') hχ

set_option maxHeartbeats 1000000 in
/-- **The envelope `(fimiv7:henvelope)`**: `|h_χ(x)| ≤ c₄P²(Δ² + B⁻¹)(1 + x)` on `[0, ∞)`. -/
lemma pt_env (H : BurnInputs ρ N (burnΛ ρ N) a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ)
    (hρ : 2 ≤ ρ) (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    |hChi ρ B A0 wf χ f u v w0 x| ≤
      (198 * Real.exp 2 * Real.exp (1 / 8) * (1 + Kρ ρ) * N ^ 7 +
        N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * N ^ 2) * P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x) := by
  obtain ⟨hP0, hδ0, hδs, hΔ1, hNB, hB0, hK⟩ := H.basic hρ hN
  have hT : 0 ≤ Δ ^ 2 + 1 / B := by positivity
  have hR : 0 ≤ (198 * Real.exp 2 * Real.exp (1 / 8) * (1 + Kρ ρ) * N ^ 7 +
      N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * N ^ 2) * P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x) := by
    have : 0 ≤ N := by linarith
    positivity
  by_cases hχ : χ x = 0
  · rw [hChi_zero χ f u v w0 ρ B A0 wf x hχ, abs_zero]; exact hR
  obtain ⟨hχ0, hχ1⟩ := H.hχ x
  obtain ⟨c4a, hc4a⟩ : ∃ c, c = 198 * Real.exp 2 * Real.exp (1 / 8) * (1 + Kρ ρ) * N ^ 7 :=
    ⟨_, rfl⟩
  obtain ⟨c4b, hc4b⟩ : ∃ c, c = N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * N ^ 2 := ⟨_, rfl⟩
  rw [← hc4a, ← hc4b]
  have hN0' : 0 ≤ N := by linarith
  have hc4a0 : 0 ≤ c4a := by rw [hc4a]; positivity
  have hc4b0 : 0 ≤ c4b := by rw [hc4b]; positivity
  have hP1 : 1 ≤ P ^ 2 := one_le_pow₀ H.hP
  have hx1 : 1 ≤ 1 + x := by linarith
  set S := √(Real.exp (w0 x)) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  rw [hChi_abs χ f u v w0 ρ B A0 wf x hχ0, mul_assoc]
  set br := |(f x + u x) * Real.exp (v x + QBf ρ B (A0 - (wf - w0 x) + v x)) - f x - u x -
    f x * v x| with hbr
  have hbr00 : 0 ≤ br := by rw [hbr]; exact abs_nonneg _
  have hχSb : χ x * (S * br) ≤ S * br := by
    have := mul_le_mul_of_nonneg_right hχ1 (mul_nonneg hS0 hbr00)
    linarith
  refine hχSb.trans ?_
  rcases le_or_gt x bh with h | h
  · obtain ⟨hd0, hy, hB2, hbr'⟩ := H.cs_pt hρ hN ⟨hx, h⟩ hχ
    have hpre := cs_prefactor hρ hN hB0 hδ0.le hδs (d := wf - w0 x) (w0 := w0 x) (wf := wf)
      (P := P) rfl hd0 H.hwf hP0.le hy hB2
    have hf : f x ≤ N * P := by
      rcases le_or_gt x ζ with hc | hc
      · exact (H.N1 x ⟨hx, hc⟩).2.2.2
      · have := (H.N2 x ⟨hc.le, h⟩).2.2.2
        have : N ≤ N * P := le_mul_of_one_le_right (by linarith) H.hP
        linarith
    have hbs := bracket_scalar hN hK H.hP H.hΔ.le hΔ1 hδ0.le H.hδN hB0 (abs_nonneg (u x))
      (H.u_le hN x ⟨hx, h⟩) (H.hf0 x hx) hf
    set d := wf - w0 x with hd
    have hbr0 : 0 ≤ N * δ * |u x| + N ^ 2 * δ ^ 2 * f x + Kρ ρ * N ^ 2 / B * (f x + |u x|) := by
      have := H.hf0 x hx
      positivity
    calc S * br ≤ S * (Real.exp 2 * Real.exp (2 * δ * d) * Real.exp (QBf ρ B (A0 - d)) *
          (1 + d) ^ 2 * (N * δ * |u x| + N ^ 2 * δ ^ 2 * f x + Kρ ρ * N ^ 2 / B *
            (f x + |u x|))) := mul_le_mul_of_nonneg_left hbr' hS0
      _ = Real.exp 2 * (S * Real.exp (QBf ρ B (A0 - d)) * (1 + d) ^ 2 *
            Real.exp (2 * δ * d)) * (N * δ * |u x| + N ^ 2 * δ ^ 2 * f x +
              Kρ ρ * N ^ 2 / B * (f x + |u x|)) := by ring
      _ ≤ Real.exp 2 * (66 * Real.exp (1 / 8) * (N * P)) *
            (3 * (1 + Kρ ρ) * N ^ 6 * P * (Δ ^ 2 + 1 / B)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpre (Real.exp_pos _).le) hbs hbr0
            (by positivity)
      _ = c4a * P ^ 2 * (Δ ^ 2 + 1 / B) := by rw [hc4a]; ring
      _ ≤ (c4a + c4b) * P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x) := by
          have h1 : c4a * P ^ 2 * (Δ ^ 2 + 1 / B) ≤ (c4a + c4b) * P ^ 2 * (Δ ^ 2 + 1 / B) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
              (by positivity)) hT
          have h2 : 0 ≤ (c4a + c4b) * P ^ 2 * (Δ ^ 2 + 1 / B) := by positivity
          nlinarith
  · rcases le_or_gt x Xe with h' | h'
    · obtain ⟨-, -, hSb⟩ := H.hot_pt hρ hN ⟨h.le, h'⟩ hχ
      have hδ2 : δ ^ 2 ≤ N ^ 2 * Δ ^ 2 := by
        have := pow_le_pow_left₀ hδ0.le H.hδN 2
        linarith [show (N * Δ) ^ 2 = N ^ 2 * Δ ^ 2 by ring]
      have hCh : 0 ≤ N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) := by
        have : 0 ≤ N := by linarith
        positivity
      calc S * br ≤ N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * δ ^ 2 * x := hSb
        _ ≤ N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) * (N ^ 2 * Δ ^ 2) * x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 hCh) hx
        _ = c4b * Δ ^ 2 * x := by rw [hc4b]; ring
        _ ≤ (c4a + c4b) * P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x) := by
            have h1 : c4b * Δ ^ 2 ≤ (c4a + c4b) * P ^ 2 * (Δ ^ 2 + 1 / B) := by
              have h2 : c4b ≤ (c4a + c4b) * P ^ 2 := by nlinarith
              have h3 : Δ ^ 2 ≤ Δ ^ 2 + 1 / B := by have : 0 ≤ 1 / B := by positivity
                                                    linarith
              exact mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
            have h4 : 0 ≤ (c4a + c4b) * P ^ 2 * (Δ ^ 2 + 1 / B) := by positivity
            nlinarith [mul_le_mul h1 (show x ≤ 1 + x by linarith) hx h4]
    · exact absurd (H.hχsupp x h') hχ

end BurnInputs

/-! ### Integration of the envelopes -/

lemma measurable_gw' (a : ℝ) : Measurable (gw a) := by
  unfold gw; fun_prop

lemma int_env {g e : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x)
    (hle : ∀ x ∈ Ioi (0 : ℝ), g x ≤ e x) (he : IntegrableOn e (Ioi 0)) :
    IntegrableOn g (Ioi 0) ∧ ∫ x in Ioi 0, g x ≤ ∫ x in Ioi 0, e x := by
  have hI : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' he hg.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x hx)]; exact hle x hx
  exact ⟨hI, setIntegral_mono_on hI he measurableSet_Ioi hle⟩

/-- `∫_0^∞(1 + x)⁴m ≤ 2M₄` and `∫_0^∞m ≤ 2M₄` for `a ≥ 1`, `M₄ = ∫_0^∞(1 + x)⁴e^{−x²/2}`. -/
lemma burn_moments {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun x => (1 + x) ^ 4 * gw a x) (Ioi 0) ∧
    ∫ x in Ioi 0, (1 + x) ^ 4 * gw a x ≤ 2 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x ∧
    IntegrableOn (gw a) (Ioi 0) ∧
    ∫ x in Ioi 0, gw a x ≤ 2 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := by
  obtain ⟨h1, h2⟩ := ext_moment ha le_rfl zero_le_one 4
  have hg0 : gw a 0 = 1 := by unfold gw; simp
  rw [hg0, mul_one] at h2
  have hgI : IntegrableOn (gw a) (Ioi 0) := integrableOn_gw (by linarith)
  have h3 : ∫ x in Ioi 0, gw a x ≤ ∫ x in Ioi 0, (1 + x) ^ 4 * gw a x := by
    refine setIntegral_mono_on hgI h1 measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith [gw_pos a x]
  exact ⟨h1, h2, hgI, h3.trans h2⟩

lemma int_indicator_Icc {c p q : ℝ} (hc : 0 ≤ c) (hpq : p ≤ q) :
    IntegrableOn ((Icc p q).indicator (fun _ => c)) (Ioi 0) ∧
    ∫ x in Ioi 0, (Icc p q).indicator (fun _ => c) x ≤ c * (q - p) := by
  have hfin : volume (Icc p q) < ⊤ := measure_Icc_lt_top
  have hI : Integrable ((Icc p q).indicator (fun _ : ℝ => c)) :=
    (integrableOn_const (C := c) hfin.ne).integrable_indicator measurableSet_Icc
  refine ⟨hI.integrableOn, ?_⟩
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
  have h1 : (volume.restrict (Ioi (0 : ℝ))) (Icc p q) ≤ volume (Icc p q) :=
    Measure.restrict_le_self _
  have h2 : ((volume.restrict (Ioi (0 : ℝ))) (Icc p q)).toReal ≤ q - p := by
    have := ENNReal.toReal_mono hfin.ne h1
    rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h2 hc

lemma sq_le_of_coef {c X K : ℝ} (hc : 0 ≤ c) (hK : 1 + c ≤ K) : c * X ^ 2 ≤ (K * X) ^ 2 := by
  have h1 : c ≤ K ^ 2 := by nlinarith
  rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg X)

/-! ### The final arithmetic -/

lemma burn_fin1 {N M P Δ δ : ℝ} (hN : 1 ≤ N) (hM : 0 ≤ M) (hP : 1 ≤ P) (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ N * Δ) :
    (2 * N ^ 4 * P * Δ) ^ 2 * (2 * M) + (N ^ 4 * δ ^ 2) ^ 2 * (2 * M) ≤
      2 * M * (4 * N ^ 8 + N ^ 12) * (P * Δ) ^ 2 := by
  have hδ2 : δ ^ 2 ≤ N ^ 2 * Δ ^ 2 := by
    have := pow_le_pow_left₀ hδ0 hδ 2; linarith [show (N * Δ) ^ 2 = N ^ 2 * Δ ^ 2 by ring]
  have hδ4 : (N ^ 4 * δ ^ 2) ^ 2 ≤ N ^ 12 * (P * Δ) ^ 2 := by
    have h1 : (N ^ 4 * δ ^ 2) ^ 2 ≤ (N ^ 4 * (N ^ 2 * Δ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hδ2 (by positivity)) 2
    have h2 : Δ ^ 4 ≤ Δ ^ 2 := by
      have : Δ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg Δ]
    have h3 : Δ ^ 2 ≤ (P * Δ) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg Δ, one_le_pow₀ (n := 2) hP]
    have e : (N ^ 4 * (N ^ 2 * Δ ^ 2)) ^ 2 = N ^ 12 * Δ ^ 4 := by ring
    have hN12 : 0 ≤ N ^ 12 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3) hN12]
  have e : (2 * N ^ 4 * P * Δ) ^ 2 = 4 * N ^ 8 * (P * Δ) ^ 2 := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hδ4 (by linarith : (0 : ℝ) ≤ 2 * M)]

lemma burn_fin2 {N M P Δ δ ζ bh : ℝ} (hN : 1 ≤ N) (hM : 0 ≤ M) (hP : 0 < P) (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ N * Δ) (hstrip : bh - ζ ≤ N / P) :
    (2 * N ^ 4 * Δ) ^ 2 * (2 * M) + N ^ 4 * P * Δ ^ 2 * (bh - ζ) + (N ^ 3 * δ ^ 2) ^ 2 * (2 * M) ≤
      (8 * M * N ^ 8 + N ^ 5 + 2 * M * N ^ 10) * Δ ^ 2 := by
  have hδ2 : δ ^ 2 ≤ N ^ 2 * Δ ^ 2 := by
    have := pow_le_pow_left₀ hδ0 hδ 2; linarith [show (N * Δ) ^ 2 = N ^ 2 * Δ ^ 2 by ring]
  have t2 : N ^ 4 * P * Δ ^ 2 * (bh - ζ) ≤ N ^ 5 * Δ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hstrip (by positivity : (0 : ℝ) ≤ N ^ 4 * P * Δ ^ 2)
    have e : N ^ 4 * P * Δ ^ 2 * (N / P) = N ^ 5 * Δ ^ 2 := by field_simp
    linarith
  have t3 : (N ^ 3 * δ ^ 2) ^ 2 ≤ N ^ 10 * Δ ^ 2 := by
    have h1 : (N ^ 3 * δ ^ 2) ^ 2 ≤ (N ^ 3 * (N ^ 2 * Δ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hδ2 (by positivity)) 2
    have h2 : Δ ^ 4 ≤ Δ ^ 2 := by
      have : Δ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg Δ]
    have e : (N ^ 3 * (N ^ 2 * Δ ^ 2)) ^ 2 = N ^ 10 * Δ ^ 4 := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ N ^ 10)]
  have e : (2 * N ^ 4 * Δ) ^ 2 = 4 * N ^ 8 * Δ ^ 2 := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right t3 (by linarith : (0 : ℝ) ≤ 2 * M)]

set_option maxHeartbeats 2000000 in
lemma burn_fin3 {N M P Δ δ B Kr Ch α β Iu IEu If IEf I4 c1 c2 : ℝ} (hN : 1 ≤ N) (hM : 0 ≤ M)
    (hP : 0 < P) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ N * Δ) (hB : 0 < B)
    (hKr : 0 ≤ Kr) (hCh : 0 ≤ Ch) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hα : α = N * δ + Kr * N ^ 2 / B) (hβ : β = N ^ 2 * δ ^ 2 + Kr * N ^ 2 / B)
    (hIu : Iu ≤ c1 * (P * Δ) ^ 2) (hIEu : IEu ≤ c2 * Δ ^ 2) (hIf : If ≤ (N * P) ^ 2)
    (hIEf : IEf ≤ N ^ 2) (hI4 : I4 ≤ 2 * M) :
    4 * Real.exp 4 * N ^ 2 * α ^ 2 * IEu + 4 * Real.exp 4 * N ^ 2 * β ^ 2 * IEf +
      4 * Real.exp 4 * α ^ 2 / P ^ 2 * Iu + 4 * Real.exp 4 * β ^ 2 / P ^ 2 * If +
      (Ch * δ ^ 2) ^ 2 * I4 ≤
    (4 * Real.exp 4 * (N ^ 2 * c2 + c1) * (N ^ 2 + Kr * N ^ 2) ^ 2 +
      8 * Real.exp 4 * N ^ 4 * (N ^ 4 + Kr * N ^ 2) ^ 2 + 2 * M * Ch ^ 2 * N ^ 4) *
      (Δ ^ 2 + 1 / B) ^ 2 := by
  set T := Δ ^ 2 + 1 / B with hT
  have hB1 : 0 ≤ 1 / B := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hN0 : 0 ≤ N := by linarith
  have he4 := (Real.exp_pos 4).le
  have hδ2 : δ ^ 2 ≤ N ^ 2 * Δ ^ 2 := by
    have := pow_le_pow_left₀ hδ0 hδ 2; linarith [show (N * Δ) ^ 2 = N ^ 2 * Δ ^ 2 by ring]
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hαΔ : α * Δ ≤ (N ^ 2 + Kr * N ^ 2) * T := by
    rw [hα, hT]
    have h1 : N * δ * Δ ≤ N ^ 2 * Δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hδ hN0
      nlinarith [mul_le_mul_of_nonneg_right this hΔ0]
    have h2 : Kr * N ^ 2 / B * Δ ≤ Kr * N ^ 2 / B := by
      have : 0 ≤ Kr * N ^ 2 / B := by positivity
      nlinarith
    have h3 : 0 ≤ Kr * N ^ 2 * Δ ^ 2 := by positivity
    have h4 : 0 ≤ N ^ 2 * (1 / B) := by positivity
    have e : (N ^ 2 + Kr * N ^ 2) * (Δ ^ 2 + 1 / B) =
        N ^ 2 * Δ ^ 2 + Kr * N ^ 2 * Δ ^ 2 + N ^ 2 * (1 / B) + Kr * N ^ 2 / B := by ring
    rw [e]; linarith
  have hβT : β ≤ (N ^ 4 + Kr * N ^ 2) * T := by
    rw [hβ, hT]
    have h1 : N ^ 2 * δ ^ 2 ≤ N ^ 4 * Δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ N ^ 2)
      linarith [show N ^ 2 * (N ^ 2 * Δ ^ 2) = N ^ 4 * Δ ^ 2 by ring]
    have h3 : 0 ≤ Kr * N ^ 2 * Δ ^ 2 := by positivity
    have h4 : 0 ≤ N ^ 4 * (1 / B) := by positivity
    have e : (N ^ 4 + Kr * N ^ 2) * (Δ ^ 2 + 1 / B) =
        N ^ 4 * Δ ^ 2 + Kr * N ^ 2 * Δ ^ 2 + N ^ 4 * (1 / B) + Kr * N ^ 2 / B := by ring
    rw [e]; linarith
  have hδ4 : δ ^ 4 ≤ N ^ 4 * T ^ 2 := by
    have h1 : δ ^ 2 ≤ N ^ 2 * T := by
      have : Δ ^ 2 ≤ T := by rw [hT]; linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ N ^ 2)
      linarith
    have := pow_le_pow_left₀ (sq_nonneg δ) h1 2
    calc δ ^ 4 = (δ ^ 2) ^ 2 := by ring
      _ ≤ (N ^ 2 * T) ^ 2 := this
      _ = N ^ 4 * T ^ 2 := by ring
  have hαΔ2 : (α * Δ) ^ 2 ≤ ((N ^ 2 + Kr * N ^ 2) * T) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hαΔ 2
  have hβ2 : β ^ 2 ≤ ((N ^ 4 + Kr * N ^ 2) * T) ^ 2 := pow_le_pow_left₀ hβ0 hβT 2
  have hP2 : 0 < P ^ 2 := by positivity
  -- the five terms
  have t1 : 4 * Real.exp 4 * N ^ 2 * α ^ 2 * IEu ≤
      4 * Real.exp 4 * N ^ 2 * c2 * ((N ^ 2 + Kr * N ^ 2) * T) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hIEu (by positivity : (0 : ℝ) ≤ 4 * Real.exp 4 * N ^ 2 * α ^ 2)
    have e : 4 * Real.exp 4 * N ^ 2 * α ^ 2 * (c2 * Δ ^ 2) =
        4 * Real.exp 4 * N ^ 2 * c2 * (α * Δ) ^ 2 := by ring
    have h2 := mul_le_mul_of_nonneg_left hαΔ2 (by positivity : (0 : ℝ) ≤ 4 * Real.exp 4 * N ^ 2 * c2)
    linarith
  have t2 : 4 * Real.exp 4 * N ^ 2 * β ^ 2 * IEf ≤
      4 * Real.exp 4 * N ^ 4 * ((N ^ 4 + Kr * N ^ 2) * T) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hIEf (by positivity : (0 : ℝ) ≤ 4 * Real.exp 4 * N ^ 2 * β ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hβ2 (by positivity : (0 : ℝ) ≤ 4 * Real.exp 4 * N ^ 4)
    have e : 4 * Real.exp 4 * N ^ 2 * β ^ 2 * N ^ 2 = 4 * Real.exp 4 * N ^ 4 * β ^ 2 := by ring
    linarith
  have t3 : 4 * Real.exp 4 * α ^ 2 / P ^ 2 * Iu ≤
      4 * Real.exp 4 * c1 * ((N ^ 2 + Kr * N ^ 2) * T) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hIu (by positivity : (0 : ℝ) ≤ 4 * Real.exp 4 * α ^ 2 / P ^ 2)
    have e : 4 * Real.exp 4 * α ^ 2 / P ^ 2 * (c1 * (P * Δ) ^ 2) =
        4 * Real.exp 4 * c1 * (α * Δ) ^ 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hαΔ2 (by positivity : (0 : ℝ) ≤ 4 * Real.exp 4 * c1)
    linarith
  have t4 : 4 * Real.exp 4 * β ^ 2 / P ^ 2 * If ≤
      4 * Real.exp 4 * N ^ 4 * ((N ^ 4 + Kr * N ^ 2) * T) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hIf (by positivity : (0 : ℝ) ≤ 4 * Real.exp 4 * β ^ 2 / P ^ 2)
    have e : 4 * Real.exp 4 * β ^ 2 / P ^ 2 * (N * P) ^ 2 = 4 * Real.exp 4 * N ^ 2 * β ^ 2 := by
      field_simp
    have hN2 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
    have h2 : 4 * Real.exp 4 * N ^ 2 * β ^ 2 ≤ 4 * Real.exp 4 * N ^ 4 * β ^ 2 := by
      have := mul_le_mul_of_nonneg_left hN2 (by positivity : (0 : ℝ) ≤ 4 * Real.exp 4)
      exact mul_le_mul_of_nonneg_right this (sq_nonneg β) |>.trans_eq' (by ring) |>.trans_eq
        (by ring)
    have h3 := mul_le_mul_of_nonneg_left hβ2 (by positivity : (0 : ℝ) ≤ 4 * Real.exp 4 * N ^ 4)
    linarith
  have t5 : (Ch * δ ^ 2) ^ 2 * I4 ≤ 2 * M * Ch ^ 2 * N ^ 4 * T ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hI4 (by positivity : (0 : ℝ) ≤ (Ch * δ ^ 2) ^ 2)
    have e : (Ch * δ ^ 2) ^ 2 * (2 * M) = 2 * M * Ch ^ 2 * δ ^ 4 := by ring
    have h2 := mul_le_mul_of_nonneg_left hδ4 (by positivity : (0 : ℝ) ≤ 2 * M * Ch ^ 2)
    nlinarith
  have e : (4 * Real.exp 4 * (N ^ 2 * c2 + c1) * (N ^ 2 + Kr * N ^ 2) ^ 2 +
      8 * Real.exp 4 * N ^ 4 * (N ^ 4 + Kr * N ^ 2) ^ 2 + 2 * M * Ch ^ 2 * N ^ 4) * T ^ 2 =
      4 * Real.exp 4 * N ^ 2 * c2 * ((N ^ 2 + Kr * N ^ 2) * T) ^ 2 +
      4 * Real.exp 4 * N ^ 4 * ((N ^ 4 + Kr * N ^ 2) * T) ^ 2 +
      4 * Real.exp 4 * c1 * ((N ^ 2 + Kr * N ^ 2) * T) ^ 2 +
      4 * Real.exp 4 * N ^ 4 * ((N ^ 4 + Kr * N ^ 2) * T) ^ 2 + 2 * M * Ch ^ 2 * N ^ 4 * T ^ 2 := by
    ring
  rw [e]
  linarith

/-! ### Theorem `fimiv7:burningdensity` -/

set_option maxHeartbeats 4000000 in
/-- **Theorem `fimiv7:burningdensity` (same-profile burning density).** Under the regional inputs
(N1)–(N5) (`BurnInputs`, with one polynomial `N = N(a) ≥ 1` for all of them and `Λ = burnΛ ρ N`),
with `m = e^{−ax²/2}` and `‖g‖_X² = ∫_0^∞ g²m`:
`‖χu‖_X ≤ KPΔ`, `‖√E χu‖_X ≤ KΔ`, `‖h_χ‖_X ≤ K(Δ² + B⁻¹)` and
`|h_χ(x)| ≤ KP²(Δ² + B⁻¹)(1 + x)` for `x ≥ 0`, where `K` depends only on `N` and `ρ`
(polynomially on `N`). -/
theorem burning_density {ρ N : ℝ} (hρ : 2 ≤ ρ) (hN : 1 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a P Δ δ B μ L ζ bh Xe J S0 wf A0 : ℝ} {u u' v f w0 χ : ℝ → ℝ},
      BurnInputs ρ N (burnΛ ρ N) a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ →
      (IntegrableOn (fun x => (χ x * u x) ^ 2 * gw a x) (Ioi 0) ∧
        ∫ x in Ioi 0, (χ x * u x) ^ 2 * gw a x ≤ (K * P * Δ) ^ 2) ∧
      (IntegrableOn (fun x => Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) (Ioi 0) ∧
        ∫ x in Ioi 0, Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x ≤ (K * Δ) ^ 2) ∧
      (IntegrableOn (fun x => hChi ρ B A0 wf χ f u v w0 x ^ 2 * gw a x) (Ioi 0) ∧
        ∫ x in Ioi 0, hChi ρ B A0 wf χ f u v w0 x ^ 2 * gw a x ≤ (K * (Δ ^ 2 + 1 / B)) ^ 2) ∧
      (∀ x, 0 ≤ x → |hChi ρ B A0 wf χ f u v w0 x| ≤ K * P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x)) := by
  have hρ1 : (1 : ℝ) ≤ ρ := by linarith
  have hN0 : 0 ≤ N := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    have : 0 < 1 + x := by linarith [show (0 : ℝ) < x from hx]
    exact mul_nonneg (by positivity) (gw_pos 1 x).le
  have hKr0 := Kρ_nonneg hρ1
  obtain ⟨Kr, hKr⟩ : ∃ k, k = Kρ ρ := ⟨_, rfl⟩
  rw [← hKr] at hKr0
  obtain ⟨Ch, hCh⟩ : ∃ c, c = N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) := ⟨_, rfl⟩
  have hCh0 : 0 ≤ Ch := by rw [hCh]; positivity
  obtain ⟨c1, hc1⟩ : ∃ c, c = 2 * M * (4 * N ^ 8 + N ^ 12) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = 8 * M * N ^ 8 + N ^ 5 + 2 * M * N ^ 10 := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  have hc20 : 0 ≤ c2 := by rw [hc2]; positivity
  obtain ⟨c3, hc3⟩ : ∃ c, c = 4 * Real.exp 4 * (N ^ 2 * c2 + c1) * (N ^ 2 + Kr * N ^ 2) ^ 2 +
      8 * Real.exp 4 * N ^ 4 * (N ^ 4 + Kr * N ^ 2) ^ 2 + 2 * M * Ch ^ 2 * N ^ 4 := ⟨_, rfl⟩
  have hc30 : 0 ≤ c3 := by rw [hc3]; positivity
  obtain ⟨c4, hc4⟩ : ∃ c, c = 198 * Real.exp 2 * Real.exp (1 / 8) * (1 + Kr) * N ^ 7 + Ch * N ^ 2 :=
    ⟨_, rfl⟩
  have hc40 : 0 ≤ c4 := by rw [hc4]; positivity
  refine ⟨(1 + c1) + (1 + c2) + (1 + c3) + c4, by positivity, ?_⟩
  intro a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ H
  obtain ⟨hP0, hδ0, hδs, hΔ1, hNB, hB0, -⟩ := H.basic hρ hN
  obtain ⟨hm4I, hm4, hgI, hg2⟩ := burn_moments H.ha1
  rw [← hM] at hm4 hg2
  have mχ := H.mχ
  have mu := H.mu
  have mv := H.mv
  have mf := H.mf
  have mw := H.mw
  have mg := measurable_gw' a
  -- (1) coarse fuel
  have hmeas1 : Measurable (fun x => (χ x * u x) ^ 2 * gw a x) := by fun_prop
  have hE1I : IntegrableOn (fun x => (2 * N ^ 4 * P * Δ) ^ 2 * gw a x +
      (N ^ 4 * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) (Ioi 0) :=
    (hgI.const_mul _).add (hm4I.const_mul _)
  obtain ⟨hI1, hI1b⟩ := int_env hmeas1 (fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
    (fun x hx => H.pt_u hρ hN hx) hE1I
  have hI1v : ∫ x in Ioi 0, (χ x * u x) ^ 2 * gw a x ≤ c1 * (P * Δ) ^ 2 := by
    have e : ∫ x in Ioi 0, ((2 * N ^ 4 * P * Δ) ^ 2 * gw a x +
        (N ^ 4 * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) =
        (2 * N ^ 4 * P * Δ) ^ 2 * (∫ x in Ioi 0, gw a x) +
          (N ^ 4 * δ ^ 2) ^ 2 * (∫ x in Ioi 0, (1 + x) ^ 4 * gw a x) := by
      rw [integral_add (hgI.const_mul _) (hm4I.const_mul _), integral_const_mul,
        integral_const_mul]
    rw [e] at hI1b
    have h1 := mul_le_mul_of_nonneg_left hg2 (sq_nonneg (2 * N ^ 4 * P * Δ))
    have h2 := mul_le_mul_of_nonneg_left hm4 (sq_nonneg (N ^ 4 * δ ^ 2))
    have h3 := burn_fin1 hN hM0 H.hP H.hΔ.le hΔ1 hδ0.le H.hδN
    rw [← hc1] at h3
    linarith
  -- (2) weighted fuel
  have hmeas2 : Measurable (fun x => Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) := by fun_prop
  obtain ⟨hindI, hindb⟩ := int_indicator_Icc (c := N ^ 4 * P * Δ ^ 2) (by have := H.hΔ; positivity)
    (le_trans H.hζ1 H.hbh1)
  have hE2I : IntegrableOn (fun x => (2 * N ^ 4 * Δ) ^ 2 * gw a x +
      (Icc ζ bh).indicator (fun _ => N ^ 4 * P * Δ ^ 2) x +
      (N ^ 3 * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) (Ioi 0) :=
    ((hgI.const_mul _).add hindI).add (hm4I.const_mul _)
  obtain ⟨hI2, hI2b⟩ := int_env hmeas2
    (fun x _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (gw_pos a x).le)
    (fun x hx => H.pt_Eu hρ hN hx) hE2I
  have hI2v : ∫ x in Ioi 0, Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x ≤ c2 * Δ ^ 2 := by
    have e : ∫ x in Ioi 0, ((2 * N ^ 4 * Δ) ^ 2 * gw a x +
        (Icc ζ bh).indicator (fun _ => N ^ 4 * P * Δ ^ 2) x +
        (N ^ 3 * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) =
        (2 * N ^ 4 * Δ) ^ 2 * (∫ x in Ioi 0, gw a x) +
          (∫ x in Ioi 0, (Icc ζ bh).indicator (fun _ => N ^ 4 * P * Δ ^ 2) x) +
          (N ^ 3 * δ ^ 2) ^ 2 * (∫ x in Ioi 0, (1 + x) ^ 4 * gw a x) := by
      have i1 : IntegrableOn (fun x => (2 * N ^ 4 * Δ) ^ 2 * gw a x) (Ioi 0) := hgI.const_mul _
      have i3 : IntegrableOn (fun x => (N ^ 3 * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) (Ioi 0) :=
        hm4I.const_mul _
      have i12 : IntegrableOn (fun x => (2 * N ^ 4 * Δ) ^ 2 * gw a x +
          (Icc ζ bh).indicator (fun _ => N ^ 4 * P * Δ ^ 2) x) (Ioi 0) := i1.add hindI
      rw [integral_add i12 i3, integral_add i1 hindI, integral_const_mul, integral_const_mul]
    rw [e] at hI2b
    have h1 := mul_le_mul_of_nonneg_left hg2 (sq_nonneg (2 * N ^ 4 * Δ))
    have h2 := mul_le_mul_of_nonneg_left hm4 (sq_nonneg (N ^ 3 * δ ^ 2))
    have h3 := burn_fin2 hN hM0 hP0 H.hΔ.le hΔ1 hδ0.le H.hδN H.hstrip
    rw [← hc2] at h3
    linarith
  -- (3) the burning density
  have hmeas3 : Measurable (fun x => hChi ρ B A0 wf χ f u v w0 x ^ 2 * gw a x) := by
    unfold hChi QBf; fun_prop
  set α := N * δ + Kρ ρ * N ^ 2 / B with hα
  set β := N ^ 2 * δ ^ 2 + Kρ ρ * N ^ 2 / B with hβ
  have hE3I : IntegrableOn (fun x => 4 * Real.exp 4 * N ^ 2 * α ^ 2 *
      (Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) +
      4 * Real.exp 4 * N ^ 2 * β ^ 2 * (Real.exp (w0 x) * f x ^ 2 * gw a x) +
      4 * Real.exp 4 * α ^ 2 / P ^ 2 * ((χ x * u x) ^ 2 * gw a x) +
      4 * Real.exp 4 * β ^ 2 / P ^ 2 * (f x ^ 2 * gw a x) +
      (Ch * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) (Ioi 0) :=
    ((((hI2.const_mul _).add (H.N5E.const_mul _)).add (hI1.const_mul _)).add
      (H.N5f.const_mul _)).add (hm4I.const_mul _)
  obtain ⟨hI3, hI3b⟩ := int_env hmeas3 (fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
    (fun x hx => by
      have h := H.pt_h hρ hN hx
      rw [← hCh] at h
      refine h.trans (le_of_eq ?_)
      ring) hE3I
  have hI3v : ∫ x in Ioi 0, hChi ρ B A0 wf χ f u v w0 x ^ 2 * gw a x ≤
      c3 * (Δ ^ 2 + 1 / B) ^ 2 := by
    have e : ∫ x in Ioi 0, (4 * Real.exp 4 * N ^ 2 * α ^ 2 *
        (Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) +
        4 * Real.exp 4 * N ^ 2 * β ^ 2 * (Real.exp (w0 x) * f x ^ 2 * gw a x) +
        4 * Real.exp 4 * α ^ 2 / P ^ 2 * ((χ x * u x) ^ 2 * gw a x) +
        4 * Real.exp 4 * β ^ 2 / P ^ 2 * (f x ^ 2 * gw a x) +
        (Ch * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) =
        4 * Real.exp 4 * N ^ 2 * α ^ 2 *
          (∫ x in Ioi 0, Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) +
        4 * Real.exp 4 * N ^ 2 * β ^ 2 * (∫ x in Ioi 0, Real.exp (w0 x) * f x ^ 2 * gw a x) +
        4 * Real.exp 4 * α ^ 2 / P ^ 2 * (∫ x in Ioi 0, (χ x * u x) ^ 2 * gw a x) +
        4 * Real.exp 4 * β ^ 2 / P ^ 2 * (∫ x in Ioi 0, f x ^ 2 * gw a x) +
        (Ch * δ ^ 2) ^ 2 * (∫ x in Ioi 0, (1 + x) ^ 4 * gw a x) := by
      have j1 : IntegrableOn (fun x => 4 * Real.exp 4 * N ^ 2 * α ^ 2 *
          (Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x)) (Ioi 0) := hI2.const_mul _
      have j2 : IntegrableOn (fun x => 4 * Real.exp 4 * N ^ 2 * β ^ 2 *
          (Real.exp (w0 x) * f x ^ 2 * gw a x)) (Ioi 0) := H.N5E.const_mul _
      have j3 : IntegrableOn (fun x => 4 * Real.exp 4 * α ^ 2 / P ^ 2 *
          ((χ x * u x) ^ 2 * gw a x)) (Ioi 0) := hI1.const_mul _
      have j4 : IntegrableOn (fun x => 4 * Real.exp 4 * β ^ 2 / P ^ 2 *
          (f x ^ 2 * gw a x)) (Ioi 0) := H.N5f.const_mul _
      have j5 : IntegrableOn (fun x => (Ch * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) (Ioi 0) :=
        hm4I.const_mul _
      have j12 : IntegrableOn (fun x => 4 * Real.exp 4 * N ^ 2 * α ^ 2 *
          (Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) +
          4 * Real.exp 4 * N ^ 2 * β ^ 2 * (Real.exp (w0 x) * f x ^ 2 * gw a x)) (Ioi 0) :=
        j1.add j2
      have j123 : IntegrableOn (fun x => 4 * Real.exp 4 * N ^ 2 * α ^ 2 *
          (Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) +
          4 * Real.exp 4 * N ^ 2 * β ^ 2 * (Real.exp (w0 x) * f x ^ 2 * gw a x) +
          4 * Real.exp 4 * α ^ 2 / P ^ 2 * ((χ x * u x) ^ 2 * gw a x)) (Ioi 0) := j12.add j3
      have j1234 : IntegrableOn (fun x => 4 * Real.exp 4 * N ^ 2 * α ^ 2 *
          (Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) +
          4 * Real.exp 4 * N ^ 2 * β ^ 2 * (Real.exp (w0 x) * f x ^ 2 * gw a x) +
          4 * Real.exp 4 * α ^ 2 / P ^ 2 * ((χ x * u x) ^ 2 * gw a x) +
          4 * Real.exp 4 * β ^ 2 / P ^ 2 * (f x ^ 2 * gw a x)) (Ioi 0) := j123.add j4
      rw [integral_add j1234 j5, integral_add j123 j4, integral_add j12 j3, integral_add j1 j2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul]
    rw [e] at hI3b
    have h := burn_fin3 (α := α) (β := β) (Kr := Kr) hN hM0 hP0 H.hΔ.le hΔ1 hδ0.le H.hδN hB0
      hKr0 hCh0 hc10 hc20 (by rw [hα, hKr]) (by rw [hβ, hKr]) hI1v hI2v H.N5fb H.N5Eb hm4
    rw [← hc3] at h
    linarith
  -- assemble
  have hK1 : 1 + c1 ≤ (1 + c1) + (1 + c2) + (1 + c3) + c4 := by linarith
  have hK2 : 1 + c2 ≤ (1 + c1) + (1 + c2) + (1 + c3) + c4 := by linarith
  have hK3 : 1 + c3 ≤ (1 + c1) + (1 + c2) + (1 + c3) + c4 := by linarith
  refine ⟨⟨hI1, ?_⟩, ⟨hI2, ?_⟩, ⟨hI3, ?_⟩, ?_⟩
  · have := sq_le_of_coef (X := P * Δ) hc10 hK1
    rw [show (((1 + c1) + (1 + c2) + (1 + c3) + c4) * (P * Δ)) ^ 2 =
      (((1 + c1) + (1 + c2) + (1 + c3) + c4) * P * Δ) ^ 2 by ring] at this
    linarith
  · have := sq_le_of_coef (X := Δ) hc20 hK2
    linarith
  · have := sq_le_of_coef (X := Δ ^ 2 + 1 / B) hc30 hK3
    linarith
  · intro x hx
    have h := H.pt_env hρ hN hx
    rw [← hKr, ← hCh, ← hc4] at h
    refine h.trans ?_
    have hT : 0 ≤ P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x) := by positivity
    have : c4 ≤ (1 + c1) + (1 + c2) + (1 + c3) + c4 := by linarith
    calc c4 * P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x) = c4 * (P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x)) := by
          ring
      _ ≤ ((1 + c1) + (1 + c2) + (1 + c3) + c4) * (P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x)) :=
          mul_le_mul_of_nonneg_right this hT
      _ = _ := by ring

end ThermoBlowup
