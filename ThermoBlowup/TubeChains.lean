import ThermoBlowup.UnstableForcing

/-!
# Consequences of the tube and the column chains: `rc9:tubeimplies`, `rc9:fast`, `uc8:hY`,
`uc8:Fanorm`

* `abs_log_one_add_le_tube`, `tube_b_bound`, `tube_h_bound`, `tube_V_bound`, `tube_dhG`
  (Lemma `rc9:tubeimplies`): `b = k + Σcᵢ'qᵢ'` gives `|b| ≤ |k| + Σ|cᵢ'||qᵢ'| ≤ (3/2)Δ`;
  `|log(1 + x)| ≤ |x|/(1 - |x|)` for `|x| < 1`, so `h = ½log(1 + 2b)` has `|h| ≤ (4/3)|b| ≤ 2Δ`
  when `|2b| ≤ 1/4`; `V = W + Σqᵢ'χᵢ'` gives the field bound; and `∂_hG ≥ 1/2` when the
  perturbations of `A ≥ 1 - 2|b|` are at most `1/4`.
* `fast_remainder` (Corollary `rc9:fast`): `|χ_f| = |φ_f - c_fF_a| ≤ |φ_f| + |c_f||F_a|` turns the
  bounds of `uc8:fastcol`, `rc9:fastloc` and of `F_a` into `θ_f = N(a)P` bounds.
* `hY_bound` (Lemma `uc8:hY`): `‖h[Y]‖ ≤ ‖h_strip‖ + ‖h_cold‖ + ‖h_hot‖` with the three regional
  bounds gives `‖h[Y]‖_X ≤ N(a)‖Y‖_{Y₀} + P⁻³‖(1+x)Y‖_{X²}`.
* `Fanorm_bound` (Lemma `uc8:Fanorm`): `‖F_a‖² = I_cold + I_hot` with `I_cold ≤ NP`,
  `I_hot ≤ NP` gives `‖F_a‖_{X²} ≤ √(2N)√P`.

> **Lemma `rc9:tubeimplies`.** (a) `|b| ≤ (3/2)Δ`, `|h| ≤ 2Δ`, …; (b)
> `sup_{I_M}|V| + a^{-1/4}‖√EV_u‖_X ≤ (3/2)Δ`; …; (d) `∂_hG ≥ 1/2`.

> **Corollary `rc9:fast`.** With `θ_f = N(a)P`: on `[0, x_c]`, `|χ_{f,u}| ≤ θ_f ≤ θ_ff`, … .

> **Lemma `uc8:hY`.** `‖h[Y]‖_X ≤ N(a)‖Y‖_{Y₀} + P⁻³‖(1+x)Y‖_{X²}` and `‖Ḃ‖_{L^∞} ≤ N(a)P²`.

> **Lemma `uc8:Fanorm`.** `‖F_a‖_{X²} ≤ N(a)√P`.
-/

namespace ThermoBlowup

/-! ### `rc9:tubeimplies` -/

/-- `|log(1 + x)| ≤ |x|/(1 - |x|)` for `|x| < 1`. -/
theorem abs_log_one_add_le_tube {x : ℝ} (hx : |x| < 1) : |Real.log (1 + x)| ≤ |x| / (1 - |x|) := by
  have h1 : 0 < 1 + x := by have := neg_abs_le x; linarith
  have hd : 0 < 1 - |x| := by linarith
  have hup : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos h1
    linarith
  have hlow : x / (1 + x) ≤ Real.log (1 + x) := by
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [e] at h2
    exact h2
  have hx1 : |x| ≤ |x| / (1 - |x|) := by
    rw [le_div_iff₀ hd]
    nlinarith [abs_nonneg x]
  have hx2 : -(|x| / (1 - |x|)) ≤ x / (1 + x) := by
    rw [neg_le, ← neg_div, div_le_div_iff₀ h1 hd]
    have h3 := neg_abs_le x
    have h4 := le_abs_self x
    nlinarith [abs_nonneg x]
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self x]

/-- **Lemma `rc9:tubeimplies` (a), the gauge.** `b = k + Σcᵢqᵢ` with `|k| ≤ Δ` and
`Σ|cᵢ||qᵢ| ≤ Δ/2` gives `|b| ≤ (3/2)Δ`. -/
theorem tube_b_bound {ι : Type*} (S : Finset ι) (c q : ι → ℝ) {k b Δ : ℝ}
    (hb : b = k + ∑ i ∈ S, c i * q i) (hk : |k| ≤ Δ) (hcq : ∑ i ∈ S, |c i| * |q i| ≤ Δ / 2) :
    |b| ≤ 3 / 2 * Δ := by
  rw [hb]
  have h := initialstate_k_bound S c q k
  have e : ∑ i ∈ S, c i * q i + k = k + ∑ i ∈ S, c i * q i := add_comm _ _
  rw [e] at h
  linarith

/-- **Lemma `rc9:tubeimplies` (a), the phase.** If `h = ½log(1 + 2b)`, `|b| ≤ (3/2)Δ` and
`|2b| ≤ 1/4`, then `|h| ≤ (4/3)|b| ≤ 2Δ`. -/
theorem tube_h_bound {b h Δ : ℝ} (hh : h = 1 / 2 * Real.log (1 + 2 * b)) (hb : |b| ≤ 3 / 2 * Δ)
    (hsmall : |2 * b| ≤ 1 / 4) : |h| ≤ 4 / 3 * |b| ∧ |h| ≤ 2 * Δ := by
  have hlt : |2 * b| < 1 := by linarith
  have hlog := abs_log_one_add_le_tube hlt
  have h2b : |2 * b| = 2 * |b| := by rw [abs_mul, abs_two]
  have hden : 3 / 4 ≤ 1 - |2 * b| := by linarith
  have h1 : |2 * b| / (1 - |2 * b|) ≤ 4 / 3 * |2 * b| := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (2 * b)]
  have hh' : |h| = 1 / 2 * |Real.log (1 + 2 * b)| := by
    rw [hh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  constructor
  · rw [hh']
    nlinarith [abs_nonneg b]
  · rw [hh']
    nlinarith [abs_nonneg b]

/-- **Lemma `rc9:tubeimplies` (b), the field.** If `V = W + Σqᵢχᵢ` in a seminormed space,
`‖W‖ ≤ Δ` and `Σ|qᵢ|‖χᵢ‖ ≤ Δ/2`, then `‖V‖ ≤ (3/2)Δ`. -/
theorem tube_V_bound {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}
    (S : Finset ι) (q : ι → ℝ) (χ : ι → X) {V W : X} {Δ : ℝ}
    (hV : V = W + ∑ i ∈ S, q i • χ i) (hW : ‖W‖ ≤ Δ) (hq : ∑ i ∈ S, |q i| * ‖χ i‖ ≤ Δ / 2) :
    ‖V‖ ≤ 3 / 2 * Δ := by
  have h := initialstate_W_norm S q χ W (0 : X) (0 : ℝ)
  simp only [smul_zero, sub_zero, abs_zero, zero_mul, add_zero] at h
  rw [hV, add_comm]
  linarith

/-- **Lemma `rc9:tubeimplies` (d).** If `∂_hG = A + σ(DV) - 2b(1 - δ_G) + r` with `A ≥ 1 - 2|b|`,
`2|b| ≤ 1/8`, `|σ(DV)| + 2|b||1 - δ_G| + |r| ≤ 3/8`, then `∂_hG ≥ 1/2`. -/
theorem tube_dhG {dG A σDV b δG r : ℝ} (hdG : dG = A + σDV - 2 * b * (1 - δG) + r)
    (hA : 1 - 2 * |b| ≤ A) (hb : 2 * |b| ≤ 1 / 8)
    (hsmall : |σDV| + 2 * |b| * |1 - δG| + |r| ≤ 3 / 8) : 1 / 2 ≤ dG := by
  have h1 : -|σDV| ≤ σDV := neg_abs_le _
  have h2 : 2 * b * (1 - δG) ≤ 2 * |b| * |1 - δG| := by
    have := le_abs_self (2 * b * (1 - δG))
    rw [abs_mul, abs_mul, abs_two] at this
    linarith
  have h3 : -|r| ≤ r := neg_abs_le _
  rw [hdG]
  linarith

/-! ### `rc9:fast` -/

/-- **Corollary `rc9:fast`.** If `|φ| ≤ A`, `|c| ≤ N` and `|F| ≤ B`, then `|φ - cF| ≤ A + NB`;
with `A, B ≤ NP` this is a `θ_f = N(N + 1)P` bound, applied region by region to `χ_f` and its
weighted derivatives. -/
theorem fast_remainder {φ c F A N B : ℝ} (hφ : |φ| ≤ A) (hc : |c| ≤ N) (hF : |F| ≤ B)
    (hN : 0 ≤ N) : |φ - c * F| ≤ A + N * B := by
  calc |φ - c * F| ≤ |φ| + |c * F| := abs_sub _ _
    _ = |φ| + |c| * |F| := by rw [abs_mul]
    _ ≤ A + N * B := add_le_add hφ (mul_le_mul hc hF (abs_nonneg _) hN)

/-! ### `uc8:hY` -/

/-- **Lemma `uc8:hY`.** If `h[Y] = h_s + h_c + h_h` (strip, cold and hot pieces) with
`‖h_s‖ ≤ Na^{1/4}‖Y‖_{Y₀}`, `‖h_c‖ ≤ N‖Y‖_{Y₀}` and `‖h_h‖ ≤ C‖Y‖_{Y₀} + P⁻³‖(1+x)Y‖`, then
`‖h[Y]‖ ≤ (Na^{1/4} + N + C)‖Y‖_{Y₀} + P⁻³‖(1+x)Y‖`. -/
theorem hY_bound {X : Type*} [SeminormedAddCommGroup X] {hs hc hh : X} {Yn Yx N C a4 P3 : ℝ}
    (h1 : ‖hs‖ ≤ N * a4 * Yn) (h2 : ‖hc‖ ≤ N * Yn) (h3 : ‖hh‖ ≤ C * Yn + P3 * Yx) :
    ‖hs + hc + hh‖ ≤ (N * a4 + N + C) * Yn + P3 * Yx := by
  have e1 := norm_add_le (hs + hc) hh
  have e2 := norm_add_le hs hc
  nlinarith

/-! ### `uc8:Fanorm` -/

/-- **Lemma `uc8:Fanorm`.** If `‖F_a‖² = I_c + I_h` with `I_c ≤ NP`, `I_h ≤ NP` (`N ≥ 0`), then
`‖F_a‖ ≤ √(2N)·√P`. -/
theorem Fanorm_bound {F Ic Ih N P : ℝ} (hF : 0 ≤ F) (hsq : F ^ 2 = Ic + Ih)
    (hc : Ic ≤ N * P) (hh : Ih ≤ N * P) (hN : 0 ≤ N) :
    F ≤ Real.sqrt (2 * N) * Real.sqrt P := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hF]
  exact Real.sqrt_le_sqrt (by nlinarith)

end ThermoBlowup
