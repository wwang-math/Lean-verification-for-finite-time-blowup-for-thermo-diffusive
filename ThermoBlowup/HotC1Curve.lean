/-
# The hot half-line along curves of parameters, VI: the derivatives

Steps 4 and 5 of the proof of Lemma `hotv3:construction`: along every curve
`t ↦ (a, μ, λ, s)(t)` differentiable at `t₀` and staying in the regime of `hot_region_bvp`, every
family of hot solutions is differentiable at `t₀` in the fixed coordinate `y = x - R`, uniformly
in `y ≥ 0` in the weighted norms `sup x₀²|τ|` (`τ = ω'`) and `sup x₀|ρ|` (`ρ = -f'/f`), and the
derivatives satisfy `hotv3:derivativebounds` (first part) and `hotv3:rhoparameter`:

> `‖∂ω‖_* = sup x²|∂ω'| ≤ CZb_*H`, `|∂ρ| ≤ CPZH/x`, with `H = |a'| + |μ'| + |λ'| + |s'|`

(`C = 10¹⁰`, `b_* = P²A/a`). The proof combines the derivative candidates (`hot_cand_exists`)
with the first-difference (`HotTwo.lip`) and remainder (`HotTwo.rem`) estimates, whose constants
are `O(δ)` and `o(δ)` (`hotA0_le`, `hotGr0_le`, `hotAr0_le`).
-/
import ThermoBlowup.HotC1Regime

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- The remainder of a derivative is eventually `≤ e|δ|`. -/
lemma rem_le_of_hasDerivAt {f : ℝ → ℝ} {f' t₀ : ℝ} (h : HasDerivAt f f' t₀) {e : ℝ} (he : 0 < e) :
    ∀ᶠ t in 𝓝 t₀, |f t - f t₀ - (t - t₀) * f'| ≤ e * |t - t₀| := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at h
  filter_upwards [h he] with t ht
  simpa [Real.norm_eq_abs, smul_eq_mul] using ht

/-- The difference is eventually `≤ (|f'| + 1)|δ|`. -/
lemma diff_le_of_hasDerivAt {f : ℝ → ℝ} {f' t₀ : ℝ} (h : HasDerivAt f f' t₀) :
    ∀ᶠ t in 𝓝 t₀, |f t - f t₀| ≤ (|f'| + 1) * |t - t₀| := by
  filter_upwards [rem_le_of_hasDerivAt h one_pos] with t ht
  have h1 := abs_add_le (f t - f t₀ - (t - t₀) * f') ((t - t₀) * f')
  rw [sub_add_cancel, abs_mul] at h1
  nlinarith [abs_nonneg (t - t₀), abs_nonneg f']

/-- `r X ≤ r X²` for `X ≥ 1`, `r ≥ 0`. -/
lemma mul_le_mul_sq {r X : ℝ} (hr : 0 ≤ r) (hX : 1 ≤ X) : r * X ≤ r * X ^ 2 :=
  mul_le_mul_of_nonneg_left (by nlinarith) hr

set_option maxHeartbeats 4000000 in
/-- **The candidate constants in the paper's form**: `C_ρ̇⁰ ≤ 1008PZH`,
`C_τ̇ ≤ 10¹⁰Zb_*H` and `C_ρ̇ ≤ 1009PZH`. -/
lemma hot_cand_consts {ν a₀ P₀ A₀ Z c₀ a' RD μ' lD CW lam' s' : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (ha : 1 ≤ a₀) (haP : a₀ ≤ P₀) (hA : 0 < A₀) (hZ : 1 ≤ Z) (hc₀ : |c₀| ≤ Z)
    (hRD : |RD| ≤ (Z + |c₀|) * |a'| / P₀) (hlD : |lD| ≤ (Z + 2) * (|lam'| + |s'|))
    (hCW0 : 0 ≤ CW) (hCW : CW ≤ 5 * (|a'| + |μ'| + |lam'| + |s'|))
    (hb : P₀ ^ 2 * A₀ / a₀ ≤ 1 / (8 * 10 ^ 20)) :
    candCρ0 ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (6 * P₀ ^ 2) CW a' RD μ' ≤
        1008 * P₀ * Z * (|a'| + |μ'| + |lam'| + |s'|) ∧
      candCτ ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (11 * (P₀ ^ 2 * A₀ / a₀)) (6 * P₀ ^ 2)
          (2 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) P₀ CW a' RD μ' lD ≤
        10 ^ 10 * Z * (P₀ ^ 2 * A₀ / a₀) * (|a'| + |μ'| + |lam'| + |s'|) ∧
      candCρ0 ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (6 * P₀ ^ 2) CW a' RD μ' +
          6 * P₀ ^ 2 * candCτ ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (11 * (P₀ ^ 2 * A₀ / a₀))
            (6 * P₀ ^ 2) (2 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) P₀ CW a' RD μ' lD / (ν * (P₀ / 16)) ≤
        1009 * P₀ * Z * (|a'| + |μ'| + |lam'| + |s'|) := by
  have hν : 0 < ν := by linarith
  have ha0 : 0 < a₀ := by linarith
  have hP0 : 0 < P₀ := by linarith
  have hP1 : 1 ≤ P₀ := by linarith
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = |a'| + |μ'| + |lam'| + |s'| := ⟨_, rfl⟩
  rw [← hH]
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  have ha'H : |a'| ≤ H := by rw [hH]; linarith [abs_nonneg μ', abs_nonneg lam', abs_nonneg s']
  have hμ'H : |μ'| ≤ H := by rw [hH]; linarith [abs_nonneg a', abs_nonneg lam', abs_nonneg s']
  have hls : |lam'| + |s'| ≤ H := by rw [hH]; linarith [abs_nonneg a', abs_nonneg μ']
  rw [← hH] at hCW
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = P₀ ^ 2 * A₀ / a₀ := ⟨_, rfl⟩
  rw [← hbdef] at hb ⊢
  have hb0 : 0 ≤ b := by rw [hbdef]; positivity
  have hCr : 2 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν = 2 * 10 ^ 6 * a₀ * b / ν := by
    rw [hbdef]; field_simp
  rw [hCr]
  -- `|a'| + a₀|Ṙ| ≤ 3ZH`
  have hc0 := abs_nonneg c₀
  have hRD' : a₀ * |RD| ≤ 2 * Z * H := by
    have h1 : a₀ * |RD| ≤ a₀ * ((Z + |c₀|) * |a'| / P₀) := mul_le_mul_of_nonneg_left hRD ha0.le
    have h2 : a₀ * ((Z + |c₀|) * |a'| / P₀) ≤ (Z + |c₀|) * |a'| := by
      rw [mul_div_assoc', div_le_iff₀ hP0]
      have := mul_le_mul_of_nonneg_left haP (by positivity : (0 : ℝ) ≤ (Z + |c₀|) * |a'|)
      linarith
    have h3 : (Z + |c₀|) * |a'| ≤ 2 * Z * H := by
      have := mul_le_mul (by linarith : Z + |c₀| ≤ 2 * Z) ha'H (abs_nonneg _) (by positivity)
      linarith
    linarith
  have haR : |a'| + a₀ * |RD| ≤ 3 * Z * H := by nlinarith
  -- the fuel constant
  have hC0 : candCρ0 ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (6 * P₀ ^ 2) CW a' RD μ' ≤
      1008 * P₀ * Z * H := by
    unfold candCρ0
    have e1 : (|a'| + a₀ * |RD|) * (5 * P₀) / (ν * (a₀ / (3 * ν))) =
        15 * P₀ * (|a'| + a₀ * |RD|) / a₀ := by field_simp; ring
    have e2 : 6 * P₀ ^ 2 * CW / (ν * (P₀ / 16)) = 96 * P₀ * CW / ν := by field_simp; ring
    have e3 : |μ'| / (ν * (a₀ / (3 * ν))) = 3 * |μ'| / a₀ := by field_simp
    rw [e1, e2, e3]
    have t1 : 15 * P₀ * (|a'| + a₀ * |RD|) / a₀ ≤ 45 * P₀ * Z * H := by
      rw [div_le_iff₀ ha0]
      have h1 : 15 * P₀ * (|a'| + a₀ * |RD|) ≤ 15 * P₀ * (3 * Z * H) :=
        mul_le_mul_of_nonneg_left haR (by positivity)
      have h2 : 0 ≤ 45 * P₀ * Z * H := by positivity
      nlinarith
    have t2 : 96 * P₀ * CW / ν ≤ 960 * P₀ * Z * H := by
      rw [div_le_iff₀ hν]
      have h1 : 96 * P₀ * CW ≤ 96 * P₀ * (5 * H) := mul_le_mul_of_nonneg_left hCW (by positivity)
      have h2 : 0 ≤ P₀ * H := by positivity
      have h3 : P₀ * H ≤ P₀ * H * Z := le_mul_of_one_le_right h2 hZ
      nlinarith
    have t3 : 3 * |μ'| / a₀ ≤ 3 * P₀ * Z * H := by
      rw [div_le_iff₀ ha0]
      have h1 : |μ'| ≤ P₀ * Z * H * a₀ := by
        have h2 : 1 ≤ P₀ * Z * a₀ := by
          have := mul_le_mul hP1 hZ zero_le_one hP0.le
          nlinarith
        nlinarith
      nlinarith
    linarith
  have hCτ : candCτ ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (11 * b) (6 * P₀ ^ 2)
      (2 * 10 ^ 6 * a₀ * b / ν) P₀ CW a' RD μ' lD ≤ 10 ^ 10 * Z * b * H := by
    unfold candCτ
    obtain ⟨C0, hC0def⟩ : ∃ C0 : ℝ,
        C0 = candCρ0 ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (6 * P₀ ^ 2) CW a' RD μ' := ⟨_, rfl⟩
    rw [← hC0def] at hC0 ⊢
    have hC00 : 0 ≤ C0 := by rw [hC0def]; unfold candCρ0; positivity
    have hl : |lD| ≤ (Z + 2) * H := le_trans hlD (mul_le_mul_of_nonneg_left hls (by positivity))
    have h1 : C0 / P₀ ≤ 1008 * Z * H := by
      rw [div_le_iff₀ hP0]; linarith
    have h2 : CW + |lD| + C0 / P₀ ≤ 1016 * Z * H := by
      have h3 : H ≤ Z * H := le_mul_of_one_le_left hH0 hZ
      have h4 : (Z + 2) * H = Z * H + 2 * H := by ring
      linarith
    have t1 : 2 / a₀ * ((|a'| + a₀ * |RD|) * (11 * b)) ≤ 66 * Z * b * H := by
      have h3 : (|a'| + a₀ * |RD|) * (11 * b) ≤ 3 * Z * H * (11 * b) :=
        mul_le_mul_of_nonneg_right haR (by positivity)
      have h4 : 2 / a₀ ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
      have h5 := mul_le_mul h4 h3 (by positivity) (by norm_num)
      linarith
    have t2 : 2 / a₀ * (2 * 10 ^ 6 * a₀ * b / ν * (CW + |lD| + C0 / P₀)) ≤
        8128000000 * Z * b * H := by
      have e : 2 / a₀ * (2 * 10 ^ 6 * a₀ * b / ν * (CW + |lD| + C0 / P₀)) =
          4 * 10 ^ 6 * b / ν * (CW + |lD| + C0 / P₀) := by
        field_simp; ring
      rw [e]
      have h3 : 4 * 10 ^ 6 * b / ν ≤ 8 * 10 ^ 6 * b := by
        rw [div_le_iff₀ hν]; nlinarith
      have h4 := mul_le_mul h3 h2 (by positivity) (by positivity)
      have e2 : 8 * 10 ^ 6 * b * (1016 * Z * H) = 8128000000 * Z * b * H := by ring
      linarith
    have e : 2 / a₀ * ((|a'| + a₀ * |RD|) * (11 * b) + 2 * 10 ^ 6 * a₀ * b / ν * (CW + |lD| +
        C0 / P₀)) = 2 / a₀ * ((|a'| + a₀ * |RD|) * (11 * b)) +
          2 / a₀ * (2 * 10 ^ 6 * a₀ * b / ν * (CW + |lD| + C0 / P₀)) := by ring
    rw [e]
    have h6 : 0 ≤ Z * b * H := by positivity
    linarith
  refine ⟨hC0, hCτ, ?_⟩
  have e : 6 * P₀ ^ 2 * candCτ ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (11 * b) (6 * P₀ ^ 2)
      (2 * 10 ^ 6 * a₀ * b / ν) P₀ CW a' RD μ' lD / (ν * (P₀ / 16)) =
      96 * P₀ * candCτ ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (11 * b) (6 * P₀ ^ 2)
        (2 * 10 ^ 6 * a₀ * b / ν) P₀ CW a' RD μ' lD / ν := by field_simp; ring
  rw [e]
  have h1 : 96 * P₀ * candCτ ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (11 * b) (6 * P₀ ^ 2)
      (2 * 10 ^ 6 * a₀ * b / ν) P₀ CW a' RD μ' lD / ν ≤ P₀ * Z * H := by
    rw [div_le_iff₀ hν]
    have h2 : 96 * P₀ * candCτ ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (11 * b) (6 * P₀ ^ 2)
        (2 * 10 ^ 6 * a₀ * b / ν) P₀ CW a' RD μ' lD ≤ 96 * P₀ * (10 ^ 10 * Z * b * H) :=
      mul_le_mul_of_nonneg_left hCτ (by positivity)
    have h3 : 96 * P₀ * (10 ^ 10 * Z * b * H) ≤ P₀ * Z * H * ν := by
      have h4 : 96 * 10 ^ 10 * b ≤ 1 / 2 := by
        have : (96 * 10 ^ 10 : ℝ) * (1 / (8 * 10 ^ 20)) ≤ 1 / 2 := by norm_num
        nlinarith
      have h5 : 0 ≤ P₀ * Z * H := by positivity
      nlinarith
    linarith
  linarith
/-- The contraction constants of the regime are small. -/
lemma hot_kappa {ν a₀ a₁ P₀ A₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha₀ : 0 < a₀)
    (ha₁ : 11 / 12 * a₀ ≤ a₁) (hP : 0 < P₀) (hA : 0 < A₀)
    (hb : P₀ ^ 2 * A₀ / a₀ ≤ 1 / (8 * 10 ^ 20)) :
    2 * (32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) / a₁ * (1 + 96 * P₀ ^ 2 / (ν * (P₀ / 32) * P₀)) ≤ 1 / 2 ∧
    2 * (32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) / a₁ *
      (1 + 2 * (96 * P₀ ^ 2) / (ν * (P₀ / 32) * P₀)) ≤ 1 / 2 ∧
    2 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν / a₀ * (1 + 6 * P₀ ^ 2 / (ν * (P₀ / 16) * P₀)) ≤ 1 / 2 := by
  have hν : 0 < ν := by linarith
  have ha₁0 : 0 < a₁ := by linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = P₀ ^ 2 * A₀ / a₀ := ⟨_, rfl⟩
  rw [← hbdef] at hb
  have hb0 : 0 ≤ b := by rw [hbdef]; positivity
  have e1 : 96 * P₀ ^ 2 / (ν * (P₀ / 32) * P₀) = 3072 / ν := by field_simp; ring
  have e2 : 2 * (96 * P₀ ^ 2) / (ν * (P₀ / 32) * P₀) = 6144 / ν := by field_simp; ring
  have e3 : 6 * P₀ ^ 2 / (ν * (P₀ / 16) * P₀) = 96 / ν := by field_simp; ring
  have hinv : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν]; linarith
  have h1 : 2 * (32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) / a₁ ≤ 768 / 11 * 10 ^ 6 * b * 2 := by
    rw [hbdef, div_le_iff₀ ha₁0]
    have h2 : 2 * (32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) = 64 * 10 ^ 6 * (P₀ ^ 2 * A₀) * (1 / ν) := by
      field_simp; ring
    rw [h2]
    have h3 : 0 ≤ P₀ ^ 2 * A₀ := by positivity
    have h4 : 64 * 10 ^ 6 * (P₀ ^ 2 * A₀) * (1 / ν) ≤ 64 * 10 ^ 6 * (P₀ ^ 2 * A₀) * 2 :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    have h5 : 768 / 11 * 10 ^ 6 * (P₀ ^ 2 * A₀ / a₀) * 2 * a₁ ≥
        768 / 11 * 10 ^ 6 * (P₀ ^ 2 * A₀ / a₀) * 2 * (11 / 12 * a₀) :=
      mul_le_mul_of_nonneg_left ha₁ (by positivity)
    have e4 : 768 / 11 * 10 ^ 6 * (P₀ ^ 2 * A₀ / a₀) * 2 * (11 / 12 * a₀) =
        64 * 10 ^ 6 * (P₀ ^ 2 * A₀) * 2 := by field_simp; ring
    linarith
  have hbs : b ≤ 1 / (8 * 10 ^ 20) := hb
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    have h2 : 1 + 3072 / ν ≤ 6145 := by
      have : 3072 / ν ≤ 6144 := by rw [div_le_iff₀ hν]; linarith
      linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : 768 / 11 * 10 ^ 6 * b * 2 * 6145 ≤ 1 / 2 := by
      have : (768 / 11 * 10 ^ 6 * 2 * 6145 : ℝ) * (1 / (8 * 10 ^ 20)) ≤ 1 / 2 := by norm_num
      nlinarith
    linarith
  · rw [e2]
    have h2 : 1 + 6144 / ν ≤ 12289 := by
      have : 6144 / ν ≤ 12288 := by rw [div_le_iff₀ hν]; linarith
      linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : 768 / 11 * 10 ^ 6 * b * 2 * 12289 ≤ 1 / 2 := by
      have : (768 / 11 * 10 ^ 6 * 2 * 12289 : ℝ) * (1 / (8 * 10 ^ 20)) ≤ 1 / 2 := by norm_num
      nlinarith
    linarith
  · rw [e3]
    have h2 : 1 + 96 / ν ≤ 193 := by
      have : 96 / ν ≤ 192 := by rw [div_le_iff₀ hν]; linarith
      linarith
    have h1' : 2 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν / a₀ ≤ 4 * 10 ^ 6 * b := by
      rw [hbdef]
      have e4 : 2 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν / a₀ = 2 * 10 ^ 6 * (P₀ ^ 2 * A₀ / a₀) * (1 / ν) := by
        field_simp
      rw [e4]
      have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 6 * (P₀ ^ 2 * A₀ / a₀))
      linarith
    have h3 := mul_le_mul h1' h2 (by positivity) (by positivity)
    have h4 : 4 * 10 ^ 6 * b * 193 ≤ 1 / 2 := by
      have : (4 * 10 ^ 6 * 193 : ℝ) * (1 / (8 * 10 ^ 20)) ≤ 1 / 2 := by norm_num
      nlinarith
    linarith

/-! ### The constants of one step -/

/-- `M_G⁰` (first differences, pair constants `k₁ = P₀/32`, `k₂ = a₀/(16ν)`, `C_ρ = 20P₀`,
`C_E = 96P₀²`). -/
noncomputable def hotMG0 (ν a₀ P₀ : ℝ) : ℝ :=
  (2 + a₀) * (20 * P₀) / (ν * (a₀ / (16 * ν))) + 96 * P₀ ^ 2 / (ν * (P₀ / 32)) +
    1 / (ν * (a₀ / (16 * ν)))

/-- `M_A⁰` (`δ_τ = 1`, `C_r = 32·10⁶P₀²A₀/ν`, `Λ = P₀`). -/
noncomputable def hotMA0 (ν a₀ P₀ A₀ : ℝ) : ℝ :=
  2 * ((2 + a₀) * 1 + 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν * (2 + hotMG0 ν a₀ P₀ / P₀))

/-- The common `O(δ)` constant `K` of the first differences. -/
noncomputable def hotKK (ν a₀ P₀ A₀ K₀ : ℝ) : ℝ :=
  4 * (K₀ + 2 * (K₀ * hotMA0 ν a₀ P₀ A₀) +
    (K₀ * hotMG0 ν a₀ P₀ + 96 * P₀ ^ 2 * (2 * (K₀ * hotMA0 ν a₀ P₀ A₀)) / (ν * (P₀ / 32))))

/-- `M_G` of the fuel remainder. -/
noncomputable def hotMG (ν a₀ P₀ K Cρd : ℝ) : ℝ :=
  2 * Cρd ^ 2 / (P₀ / 32) + 2 * (2 + a₀) * K * Cρd / (ν * (a₀ / (16 * ν))) +
    2 * (1 + a₀ + K ^ 2) * (20 * P₀) / (ν * (a₀ / (16 * ν))) +
      2 * (96 * P₀ ^ 2) * (2 * K ^ 2 + 1) / (ν * (P₀ / 32)) + 2 / (ν * (a₀ / (16 * ν)))

/-- `M_A` of the temperature remainder. -/
noncomputable def hotMA (ν a₀ P₀ A₀ K Cτd MG : ℝ) : ℝ :=
  2 * ((2 + a₀) * K * Cτd + (1 + a₀ + K ^ 2) * 1 + 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν * K ^ 2 / 2 +
    32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν * (2 + MG / P₀))

set_option maxHeartbeats 16000000 in
/-- **One step of the derivative estimate**: for two nearby solutions in the regime, with data
differences `≤ K₀|δ|` and data remainders `≤ e|δ|` (`|δ| ≤ e`), the remainders of `τ` and `ρ` with
respect to the candidates are `≤ 2M_A e|δ|` and `≤ (M_G + 4C_E M_A/(νk₁))e|δ|`. -/
theorem hot_step {C₀ c₀ β ν a₁ μ₁ lam₁ s₁ a₀ μ₀ lam₀ s₀ : ℝ}
    {f₁ f₁' w₁ w₁' f₀ f₀' w₀ w₀' : ℝ → ℝ}
    (hreg₁ : HotReg C₀ c₀ β ν a₁ μ₁ lam₁ s₁) (hS₁ : HotRegionSol ν a₁ μ₁ c₀ β lam₁ s₁ f₁ f₁' w₁ w₁')
    (hreg₀ : HotReg C₀ c₀ β ν a₀ μ₀ lam₀ s₀) (hS₀ : HotRegionSol ν a₀ μ₀ c₀ β lam₀ s₀ f₀ f₀' w₀ w₀')
    {aD RD μD lD : ℝ} {WD ρD τD : ℝ → ℝ}
    (hC : HotCand ν (1 / ν) a₀ (hotR c₀ β a₀) μ₀ (log (hotA β lam₀ s₀)) aD RD μD lD
      (hotWY a₀ (hotR c₀ β a₀) (hotwp ν a₀ β lam₀ s₀)) WD (hotRhoY f₀ f₀' (hotR c₀ β a₀))
      (hotTauY a₀ w₀' (hotR c₀ β a₀)) ρD τD)
    {Cρd Cτd : ℝ} (hCρd : 0 ≤ Cρd) (hCτd : 0 ≤ Cτd)
    (hρd : ∀ y ≥ (0 : ℝ), |ρD y| ≤ Cρd / (hotR c₀ β a₀ + y))
    (hτd : ∀ y ≥ (0 : ℝ), |τD y| ≤ Cτd / (hotR c₀ β a₀ + y) ^ 2)
    (hda : |a₁ - a₀| ≤ a₀ / 12) (hdR : |hotR c₀ β a₁ - hotR c₀ β a₀| ≤ 1 / 12)
    (hP1 : Pstar a₁ ≤ 2 * Pstar a₀) (hP2 : Pstar a₀ ≤ 2 * Pstar a₁)
    (hA : hotA β lam₁ s₁ ≤ 2 * hotA β lam₀ s₀)
    {δ K₀ e : ℝ} (hK₀ : 0 ≤ K₀) (he : 0 ≤ e) (hδe : |δ| ≤ e)
    (hΔa : |a₁ - a₀| ≤ K₀ * |δ|) (hΔR : |hotR c₀ β a₁ - hotR c₀ β a₀| ≤ K₀ * |δ|)
    (hΔμ : |μ₁ - μ₀| ≤ K₀ * |δ|)
    (hΔl : |log (hotA β lam₁ s₁) - log (hotA β lam₀ s₀)| ≤ K₀ * |δ|)
    (hΔW : ∀ y ≥ (0 : ℝ), |hotWY a₁ (hotR c₀ β a₁) (hotwp ν a₁ β lam₁ s₁) y -
      hotWY a₀ (hotR c₀ β a₀) (hotwp ν a₀ β lam₀ s₀) y| ≤ K₀ * |δ|)
    (hεa : |a₁ - a₀ - δ * aD| ≤ e * |δ|)
    (hεR : |hotR c₀ β a₁ - hotR c₀ β a₀ - δ * RD| ≤ e * |δ|)
    (hεμ : |μ₁ - μ₀ - δ * μD| ≤ e * |δ|)
    (hεl : |log (hotA β lam₁ s₁) - log (hotA β lam₀ s₀) - δ * lD| ≤ e * |δ|)
    (hεW : ∀ y ≥ (0 : ℝ), |hotWY a₁ (hotR c₀ β a₁) (hotwp ν a₁ β lam₁ s₁) y -
      hotWY a₀ (hotR c₀ β a₀) (hotwp ν a₀ β lam₀ s₀) y - δ * WD y| ≤ e * |δ|)
    (hδk₁ : |δ| * Cρd ≤ Pstar a₀ / 32 / 2) (hδk₂ : |δ| * Cρd ≤ a₀ / (16 * ν) / 2) :
    ∀ y ≥ (0 : ℝ),
      (hotR c₀ β a₀ + y) ^ 2 * |hotTauY a₁ w₁' (hotR c₀ β a₁) y -
          hotTauY a₀ w₀' (hotR c₀ β a₀) y - δ * τD y| ≤
        2 * (e * |δ| * hotMA ν a₀ (Pstar a₀) (hotA β lam₀ s₀)
          (hotKK ν a₀ (Pstar a₀) (hotA β lam₀ s₀) K₀) Cτd
          (hotMG ν a₀ (Pstar a₀) (hotKK ν a₀ (Pstar a₀) (hotA β lam₀ s₀) K₀) Cρd)) ∧
      (hotR c₀ β a₀ + y) * |hotRhoY f₁ f₁' (hotR c₀ β a₁) y -
          hotRhoY f₀ f₀' (hotR c₀ β a₀) y - δ * ρD y| ≤
        e * |δ| * hotMG ν a₀ (Pstar a₀) (hotKK ν a₀ (Pstar a₀) (hotA β lam₀ s₀) K₀) Cρd +
          2 * (96 * Pstar a₀ ^ 2) * (2 * (e * |δ| * hotMA ν a₀ (Pstar a₀) (hotA β lam₀ s₀)
            (hotKK ν a₀ (Pstar a₀) (hotA β lam₀ s₀) K₀) Cτd
            (hotMG ν a₀ (Pstar a₀) (hotKK ν a₀ (Pstar a₀) (hotA β lam₀ s₀) K₀) Cρd))) /
            (ν * (Pstar a₀ / 32)) := by
  obtain ⟨hν1, hν2, ha5₁, -, hR1₁, -, hA0₁, -, -, -, -, -⟩ := hreg₁.facts
  obtain ⟨-, -, ha5₀, hP2₀, hR1₀, -, hA0₀, -, -, -, -, hsm₀⟩ := hreg₀.facts
  have hν0 : 0 < ν := by linarith
  have ha₁0 : 0 < a₁ := by linarith
  have ha₀0 : 0 < a₀ := by linarith
  have hS₁' := hS₁
  have hS₀' := hS₀
  obtain ⟨hsys₁, hfR₁, hwR₁, -, -, -, -, hfpos₁, -⟩ := hS₁'
  obtain ⟨hsys₀, hfR₀, hwR₀, -, -, -, -, hfpos₀, -⟩ := hS₀'
  have hT := hotTwo_of_sys hν0 ha₁0 ha₀0 hR1₁ hR1₀ hsys₁ hfR₁ hwR₁ hfpos₁ hsys₀ hfR₀ hwR₀ hfpos₀
  obtain ⟨hK, hρb, hτb, hEb, hrb2⟩ := hot_pair_bounds hreg₁ hS₁ hreg₀ hS₀ hda hdR hP1 hP2 hA
  set P₀ := Pstar a₀ with hP₀def
  set A₀ := hotA β lam₀ s₀ with hA₀def
  set R₀ := hotR c₀ β a₀ with hR₀def
  have hP0 : 0 < P₀ := by nlinarith
  have hP1' : 1 ≤ P₀ := by nlinarith
  have hrb : ∀ y ≥ (0 : ℝ),
      1 / ν * exp (hotWY a₁ (hotR c₀ β a₁) (hotwp ν a₁ β lam₁ s₁) y +
          ∫ u in (0 : ℝ)..y, hotTauY a₁ w₁' (hotR c₀ β a₁) u) *
        exp (log (hotA β lam₁ s₁) - ∫ u in (0 : ℝ)..y, hotRhoY f₁ f₁' (hotR c₀ β a₁) u) *
          (1 + P₀ * log ((R₀ + y) / R₀)) ≤ 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν / (R₀ + y) ∧
      1 / ν * exp (hotWY a₀ R₀ (hotwp ν a₀ β lam₀ s₀) y +
          ∫ u in (0 : ℝ)..y, hotTauY a₀ w₀' R₀ u) *
        exp (log A₀ - ∫ u in (0 : ℝ)..y, hotRhoY f₀ f₀' R₀ u) *
          (1 + P₀ * log ((R₀ + y) / R₀)) ≤ 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν / (R₀ + y) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hrb2 y hy
    have hl0 : 0 ≤ log ((R₀ + y) / R₀) := (log_ratio_le hR1₀ hR1₀ hy (by simp)).1
    have hX : 1 ≤ 1 + P₀ * log ((R₀ + y) / R₀) := by nlinarith [mul_nonneg hP0.le hl0]
    exact ⟨(mul_le_mul_sq (by positivity) hX).trans h1, (mul_le_mul_sq (by positivity) hX).trans h2⟩
  have ha₁' : 11 / 12 * a₀ ≤ a₁ := by have := (abs_le.mp hda).1; linarith
  have hκ := hot_kappa hν1 hν2 ha₀0 ha₁' hP0 hA0₀ hsm₀
  have hdR2 : |hotR c₀ β a₁ - R₀| ≤ 1 / 2 := hdR.trans (by norm_num)
  -- first differences
  obtain ⟨hNL, hGρl⟩ := hT.lip (k₁ := P₀ / 32) (k₂ := a₀ / (16 * ν)) (Cρ := 20 * P₀) (δτ := 1)
    (CE := 96 * P₀ ^ 2) (Cr := 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) (Λ := P₀)
    (Δa := |a₁ - a₀|) (ΔR := |hotR c₀ β a₁ - R₀|) (Δμ := |μ₁ - μ₀|)
    (Δl := |log (hotA β lam₁ s₁) - log A₀|) (ΔW := K₀ * |δ|)
    (by positivity) (by positivity) hP0 (by positivity) (by positivity) zero_le_one
    (by positivity) hK hρb hτb hEb hrb le_rfl le_rfl hdR2 le_rfl le_rfl hΔW hκ.1
  have hd0 := abs_nonneg δ
  have hKd : 0 ≤ K₀ * |δ| := by positivity
  have hA0b := hotA0_le (ν := ν) (a₁ := a₁) (a₀ := a₀) (k₁ := P₀ / 32) (k₂ := a₀ / (16 * ν))
    (Cρ := 20 * P₀) (δτ := 1) (CE := 96 * P₀ ^ 2) (Cr := 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) (Λ := P₀)
    hν0 (by positivity) (by positivity) (by linarith) ha₀0.le (by positivity) (by positivity)
    zero_le_one (by positivity) hP0 hKd hΔa hΔR hΔμ hΔl le_rfl (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) (abs_nonneg _) hKd
  have hG0b := hotG0_le (ν := ν) (a₀ := a₀) (k₁ := P₀ / 32) (k₂ := a₀ / (16 * ν))
    (Cρ := 20 * P₀) (CE := 96 * P₀ ^ 2) hν0 (by positivity) (by positivity) ha₀0.le
    (by positivity) (by positivity) hΔa hΔR hΔμ (le_refl (K₀ * |δ|))
  have eMA0 : K₀ * |δ| * (2 * ((2 + a₀) * 1 + 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν *
      (2 + ((2 + a₀) * (20 * P₀) / (ν * (a₀ / (16 * ν))) + 96 * P₀ ^ 2 / (ν * (P₀ / 32)) +
        1 / (ν * (a₀ / (16 * ν)))) / P₀))) = K₀ * |δ| * hotMA0 ν a₀ P₀ A₀ := by
    unfold hotMA0 hotMG0; ring
  have eMG0 : K₀ * |δ| * ((2 + a₀) * (20 * P₀) / (ν * (a₀ / (16 * ν))) +
      96 * P₀ ^ 2 / (ν * (P₀ / 32)) + 1 / (ν * (a₀ / (16 * ν)))) =
      K₀ * |δ| * hotMG0 ν a₀ P₀ := by unfold hotMG0; ring
  rw [eMA0] at hA0b
  rw [eMG0] at hG0b
  set NL := 2 * hotA0 ν a₁ a₀ (P₀ / 32) (a₀ / (16 * ν)) (20 * P₀) 1 (96 * P₀ ^ 2)
    (32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) P₀ |a₁ - a₀| |hotR c₀ β a₁ - R₀| |μ₁ - μ₀|
    |log (hotA β lam₁ s₁) - log A₀| (K₀ * |δ|) with hNLdef
  set Gρl := hotG0 ν a₀ (P₀ / 32) (a₀ / (16 * ν)) (20 * P₀) (96 * P₀ ^ 2) |a₁ - a₀|
    |hotR c₀ β a₁ - R₀| |μ₁ - μ₀| (K₀ * |δ|) + 96 * P₀ ^ 2 * NL / (ν * (P₀ / 32)) with hGρldef
  have hMA00 : 0 ≤ hotMA0 ν a₀ P₀ A₀ := by unfold hotMA0 hotMG0; positivity
  have hMG00 : 0 ≤ hotMG0 ν a₀ P₀ := by unfold hotMG0; positivity
  have hA00 : 0 ≤ hotA0 ν a₁ a₀ (P₀ / 32) (a₀ / (16 * ν)) (20 * P₀) 1 (96 * P₀ ^ 2)
      (32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) P₀ |a₁ - a₀| |hotR c₀ β a₁ - R₀| |μ₁ - μ₀|
      |log (hotA β lam₁ s₁) - log A₀| (K₀ * |δ|) := by unfold hotA0 hotG0; positivity
  have hG00 : 0 ≤ hotG0 ν a₀ (P₀ / 32) (a₀ / (16 * ν)) (20 * P₀) (96 * P₀ ^ 2) |a₁ - a₀|
      |hotR c₀ β a₁ - R₀| |μ₁ - μ₀| (K₀ * |δ|) := by unfold hotG0; positivity
  have hNL0 : 0 ≤ NL := by rw [hNLdef]; positivity
  have hNLb : NL ≤ 2 * (K₀ * |δ| * hotMA0 ν a₀ P₀ A₀) := by rw [hNLdef]; linarith
  have hGρlb : Gρl ≤ K₀ * |δ| * hotMG0 ν a₀ P₀ +
      96 * P₀ ^ 2 * (2 * (K₀ * |δ| * hotMA0 ν a₀ P₀ A₀)) / (ν * (P₀ / 32)) := by
    rw [hGρldef]
    have : 96 * P₀ ^ 2 * NL / (ν * (P₀ / 32)) ≤
        96 * P₀ ^ 2 * (2 * (K₀ * |δ| * hotMA0 ν a₀ P₀ A₀)) / (ν * (P₀ / 32)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNLb (by positivity)) (by positivity)
    linarith
  have hGρl0 : 0 ≤ Gρl := by rw [hGρldef]; positivity
  -- the common constant `K`
  set K := hotKK ν a₀ P₀ A₀ K₀ with hKdef
  have hK4 : K₀ * |δ| + NL + K₀ * |δ| + Gρl ≤ K * |δ| := by
    rw [hKdef]
    unfold hotKK
    have e : 4 * (K₀ + 2 * (K₀ * hotMA0 ν a₀ P₀ A₀) + (K₀ * hotMG0 ν a₀ P₀ +
        96 * P₀ ^ 2 * (2 * (K₀ * hotMA0 ν a₀ P₀ A₀)) / (ν * (P₀ / 32)))) * |δ| =
        4 * (K₀ * |δ|) + 4 * (2 * (K₀ * |δ| * hotMA0 ν a₀ P₀ A₀)) +
          4 * (K₀ * |δ| * hotMG0 ν a₀ P₀ +
            96 * P₀ ^ 2 * (2 * (K₀ * |δ| * hotMA0 ν a₀ P₀ A₀)) / (ν * (P₀ / 32))) := by
      ring
    rw [e]
    have h1 : 0 ≤ K₀ * |δ| * hotMA0 ν a₀ P₀ A₀ := by positivity
    have h2 : 0 ≤ K₀ * |δ| * hotMG0 ν a₀ P₀ +
        96 * P₀ ^ 2 * (2 * (K₀ * |δ| * hotMA0 ν a₀ P₀ A₀)) / (ν * (P₀ / 32)) := by positivity
    linarith
  have hK0 : 0 ≤ K := by rw [hKdef]; unfold hotKK; positivity
  have hKΔa : |a₁ - a₀| ≤ K * |δ| := by linarith
  have hKΔR : |hotR c₀ β a₁ - R₀| ≤ K * |δ| := by linarith
  have hKΔW : K₀ * |δ| ≤ K * |δ| := by linarith
  have hKNL : NL ≤ K * |δ| := by linarith
  have hML : |K₀ * |δ| + NL + |log (hotA β lam₁ s₁) - log A₀| + Gρl / P₀| ≤ K * |δ| := by
    have h1 : Gρl / P₀ ≤ Gρl := div_le_self hGρl0 hP1'
    rw [abs_of_nonneg (by positivity)]
    linarith
  -- the remainders
  obtain ⟨hτr, hρr⟩ := hT.rem hC (k₁ := P₀ / 32) (k₂ := a₀ / (16 * ν)) (Cρ := 20 * P₀) (δτ := 1)
    (CE := 96 * P₀ ^ 2) (Cr := 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν)
    (Cr₂ := 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) (Λ := P₀) (Cρd := Cρd) (Cτd := Cτd) (δ := δ)
    (Δa := |a₁ - a₀|) (ΔR := |hotR c₀ β a₁ - R₀|) (Δl := |log (hotA β lam₁ s₁) - log A₀|)
    (ΔW := K₀ * |δ|) (NL := NL) (Gρl := Gρl) (εa := e * |δ|) (εR := e * |δ|) (εμ := e * |δ|)
    (εl := e * |δ|) (εW := e * |δ|)
    (by positivity) (by positivity) hP0 (by positivity) (by positivity) (by positivity)
    zero_le_one (by positivity) hCρd hCτd hK (fun y hy => (hρb y hy).2)
    (fun y hy => (hτb y hy).2) hEb (fun y hy => (hrb y hy).2) hrb2 le_rfl le_rfl hdR2 le_rfl hΔW
    hNL hGρl hεa hεR hεμ hεl hεW hρd hτd hδk₁ hδk₂ hκ.2.1
  have hGr := hotGr0_le (ν := ν) (a₀ := a₀) (k₁ := P₀ / 32) (k₂ := a₀ / (16 * ν))
    (Cρ := 20 * P₀) (CE := 96 * P₀ ^ 2) (δ := δ) (Cρd := Cρd) (Δa := |a₁ - a₀|)
    (ΔR := |hotR c₀ β a₁ - R₀|) (ΔW := K₀ * |δ|) (NL := NL) (εa := e * |δ|) (εR := e * |δ|)
    (εμ := e * |δ|) (εW := e * |δ|) (K := K) (e := e) hν0 (by positivity) (by positivity)
    ha₀0.le (by positivity) (by positivity) hCρd hK0 he hδe hKΔa hKΔR hKΔW hKNL (abs_nonneg _)
    (abs_nonneg _) hKd hNL0 le_rfl le_rfl le_rfl le_rfl
  have eMG : e * |δ| * (2 * Cρd ^ 2 / (P₀ / 32) + 2 * (2 + a₀) * K * Cρd / (ν * (a₀ / (16 * ν))) +
      2 * (1 + a₀ + K ^ 2) * (20 * P₀) / (ν * (a₀ / (16 * ν))) +
        2 * (96 * P₀ ^ 2) * (2 * K ^ 2 + 1) / (ν * (P₀ / 32)) + 2 / (ν * (a₀ / (16 * ν)))) =
      e * |δ| * hotMG ν a₀ P₀ K Cρd := by unfold hotMG; ring
  rw [eMG] at hGr
  have hGr0 : 0 ≤ hotGr0 ν a₀ (P₀ / 32) (a₀ / (16 * ν)) (20 * P₀) (96 * P₀ ^ 2) δ Cρd |a₁ - a₀|
      |hotR c₀ β a₁ - R₀| (K₀ * |δ|) NL (e * |δ|) (e * |δ|) (e * |δ|) (e * |δ|) := by
    unfold hotGr0; positivity
  have hAr := hotAr0_le (a₁ := a₁) (a₀ := a₀) (δτ := 1) (Cr := 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν)
    (Cr₂ := 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) (Λ := P₀) (δ := δ) (Cτd := Cτd) (Δa := |a₁ - a₀|)
    (ΔR := |hotR c₀ β a₁ - R₀|) (εa := e * |δ|) (εR := e * |δ|) (εl := e * |δ|)
    (εW := e * |δ|) (ML := K₀ * |δ| + NL + |log (hotA β lam₁ s₁) - log A₀| + Gρl / P₀)
    (K := K) (e := e) (MG := hotMG ν a₀ P₀ K Cρd) (by linarith) ha₀0.le zero_le_one
    (by positivity) (by positivity) hP0 hCτd hK0 he hδe hKΔa hKΔR (abs_nonneg _) (abs_nonneg _)
    hML le_rfl le_rfl le_rfl le_rfl (by positivity) (by positivity) (by positivity)
    (by positivity) hGr hGr0
  have eMA : e * |δ| * (2 * ((2 + a₀) * K * Cτd + (1 + a₀ + K ^ 2) * 1 +
      32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν * K ^ 2 / 2 + 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν *
        (2 + hotMG ν a₀ P₀ K Cρd / P₀))) =
      e * |δ| * hotMA ν a₀ P₀ A₀ K Cτd (hotMG ν a₀ P₀ K Cρd) := by unfold hotMA; ring
  rw [eMA] at hAr
  intro y hy
  constructor
  · exact (hτr y hy).trans (by linarith)
  · refine (hρr y hy).trans ?_
    have h1 : 2 * (96 * P₀ ^ 2) * (2 * hotAr0 a₁ a₀ 1 (32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν)
        (32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) P₀ δ Cτd |a₁ - a₀| |hotR c₀ β a₁ - R₀| (e * |δ|)
        (e * |δ|) (e * |δ|) (e * |δ|) (K₀ * |δ| + NL + |log (hotA β lam₁ s₁) - log A₀| + Gρl / P₀)
        (hotGr0 ν a₀ (P₀ / 32) (a₀ / (16 * ν)) (20 * P₀) (96 * P₀ ^ 2) δ Cρd |a₁ - a₀|
          |hotR c₀ β a₁ - R₀| (K₀ * |δ|) NL (e * |δ|) (e * |δ|) (e * |δ|) (e * |δ|))) /
        (ν * (P₀ / 32)) ≤ 2 * (96 * P₀ ^ 2) * (2 * (e * |δ| * hotMA ν a₀ P₀ A₀ K Cτd
          (hotMG ν a₀ P₀ K Cρd))) / (ν * (P₀ / 32)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith

set_option maxHeartbeats 32000000 in
/-- **The parameter derivatives of the hot half-line** (Steps 4 and 5 of Lemma
`hotv3:construction`, `hotv3:derivativebounds` for `ω` and `hotv3:rhoparameter`). Along every
curve `t ↦ (a, μ, λ, s)(t)` differentiable at `t₀` and staying in the regime of
`hot_region_bvp` near `t₀`, every family of hot solutions has, in the fixed coordinate
`y = x - R`, derivatives `τ̇ = ∂ω'` and `ρ̇ = ∂(-f'/f)` at `t₀`, uniformly in `y ≥ 0` in the
weighted norms `x₀²|·|` and `x₀|·|`, with `‖∂ω‖_* ≤ 10¹⁰Zb_*H` and `|∂ρ| ≤ 1009PZH/x`,
`H = |a'| + |μ'| + |λ'| + |s'|`, `b_* = P²A/a`. -/
theorem hot_region_C1 {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {t₀ a' μ' lam' s' : ℝ}
    (ha : HasDerivAt a a' t₀) (hμ : HasDerivAt μ μ' t₀) (hl : HasDerivAt lam lam' t₀)
    (hs : HasDerivAt s s' t₀) {F F' V V' : ℝ → ℝ → ℝ}
    (hreg : ∀ᶠ t in 𝓝 t₀, HotReg C₀ c₀ β ν (a t) (μ t) (lam t) (s t))
    (hsol : ∀ᶠ t in 𝓝 t₀,
      HotRegionSol ν (a t) (μ t) c₀ β (lam t) (s t) (F t) (F' t) (V t) (V' t)) :
    ∃ ρD τD : ℝ → ℝ,
      UDeriv (Ici (0 : ℝ))
        (fun y t => (hotR c₀ β (a t₀) + y) ^ 2 * hotTauY (a t) (V' t) (hotR c₀ β (a t)) y)
        (fun y => (hotR c₀ β (a t₀) + y) ^ 2 * τD y) t₀ ∧
      UDeriv (Ici (0 : ℝ))
        (fun y t => (hotR c₀ β (a t₀) + y) * hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y)
        (fun y => (hotR c₀ β (a t₀) + y) * ρD y) t₀ ∧
      (∀ y ≥ (0 : ℝ), (hotR c₀ β (a t₀) + y) ^ 2 * |τD y| ≤
        10 ^ 10 * cutZ β * (Pstar (a t₀) ^ 2 * hotA β (lam t₀) (s t₀) / a t₀) *
          (|a'| + |μ'| + |lam'| + |s'|)) ∧
      (∀ y ≥ (0 : ℝ), (hotR c₀ β (a t₀) + y) * |ρD y| ≤
        1009 * Pstar (a t₀) * cutZ β * (|a'| + |μ'| + |lam'| + |s'|)) ∧
      HotCand ν (1 / ν) (a t₀) (hotR c₀ β (a t₀)) (μ t₀) (log (hotA β (lam t₀) (s t₀))) a'
        (hotRD c₀ β (a t₀) a') μ' (hotAD β (lam t₀) (s t₀) lam' s' / hotA β (lam t₀) (s t₀))
        (hotWY (a t₀) (hotR c₀ β (a t₀)) (hotwp ν (a t₀) β (lam t₀) (s t₀)))
        (fun y => hotwpD β (a t₀) (lam t₀) (s t₀) a' lam' s' +
          (hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') y -
            hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') 0))
        (hotRhoY (F t₀) (F' t₀) (hotR c₀ β (a t₀))) (hotTauY (a t₀) (V' t₀) (hotR c₀ β (a t₀)))
        ρD τD ∧
      (∀ y ≥ (0 : ℝ), |hotwpD β (a t₀) (lam t₀) (s t₀) a' lam' s' +
          (hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') y -
            hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') 0)| ≤
        5 * (|a'| + |μ'| + |lam'| + |s'|)) := by
  have hreg0 := hreg.self_of_nhds
  have hS0 := hsol.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  have hreg0' := hreg0
  obtain ⟨hβ, -, haβ, -, -, -, -, hlam, hsab⟩ := hreg0'
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a t₀ := by linarith
  have hlam0 : 0 < lam t₀ := by have := (abs_le.mp hlam).1; linarith
  -- derivatives of the data
  have hRd := hasDerivAt_hotR_curve (c₀ := c₀) (β := β) ha ha0
  have hAd := hasDerivAt_hotA_curve (β := β) hl hs
  have hld := hAd.log hA0.ne'
  have hPd := hasDerivAt_Pstar_curve ha ha0
  have ha1 : ∀ᶠ t in 𝓝 t₀, 1 ≤ a t := hreg.mono fun t ht => by
    obtain ⟨-, -, h, -⟩ := ht.facts; linarith
  have hR1e : ∀ᶠ t in 𝓝 t₀, 1 ≤ hotR c₀ β (a t) := hreg.mono fun t ht => by
    obtain ⟨-, -, -, -, h, -⟩ := ht.facts; exact h
  have hW := ud_freeW (c₀ := c₀) (β := β) hν0 ha ha1 hl hs hlam0 hR1e
  set WD : ℝ → ℝ := fun y => hotwpD β (a t₀) (lam t₀) (s t₀) a' lam' s' +
    (hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') y -
      hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') 0) with hWDdef
  have hWDc : ContinuousOn WD (Ici 0) :=
    hW.continuousOn (ha1.mono fun t ht => (continuous_hotWY (by linarith) _ _).continuousOn)
  set CW := |hotwpD β (a t₀) (lam t₀) (s t₀) a' lam' s'| + 2 * |a'| +
    8 * |hotRD c₀ β (a t₀) a'| with hCWdef
  have hCW0 : 0 ≤ CW := by rw [hCWdef]; positivity
  have hCWb : ∀ y ≥ (0 : ℝ), |WD y| ≤ CW := fun y hy => abs_freeWD_le (by linarith) hR1 hy
  -- the derivative candidates
  have hS0' := hS0
  obtain ⟨hsys0, hfR0, hwR0, -, -, -, -, hfpos0, -⟩ := hS0'
  have hT0 := hotTwo_of_sys hν0 ha0 ha0 hR1 hR1 hsys0 hfR0 hwR0 hfpos0 hsys0 hfR0 hwR0 hfpos0
  obtain ⟨hcK, hcτ, hcr⟩ := hot_cand_bounds hreg0 hS0
  obtain ⟨hyρ, -, -, hyE, -⟩ := hot_y_bounds hreg0 hS0
  have hP0 : 0 < Pstar (a t₀) := by nlinarith
  obtain ⟨-, -, hκc⟩ := hot_kappa hν1 hν2 ha0 (by linarith : 11 / 12 * a t₀ ≤ a t₀) hP0 hA0 hsm
  obtain ⟨ρD, τD, hC, hρDb, hτDb⟩ := hot_cand_exists hT0 hWDc hCWb
    (k₁ := Pstar (a t₀) / 16) (k₂ := a t₀ / (3 * ν)) (Cρ := 5 * Pstar (a t₀))
    (δτ := 11 * (Pstar (a t₀) ^ 2 * hotA β (lam t₀) (s t₀) / a t₀))
    (CE := 6 * Pstar (a t₀) ^ 2)
    (Cr := 2 * 10 ^ 6 * Pstar (a t₀) ^ 2 * hotA β (lam t₀) (s t₀) / ν) (Λ := Pstar (a t₀))
    (aD := a') (RD := hotRD c₀ β (a t₀) a') (μD := μ')
    (lD := hotAD β (lam t₀) (s t₀) lam' s' / hotA β (lam t₀) (s t₀))
    (by positivity) (by positivity) hP0 (by positivity) (by positivity) (by positivity)
    (by positivity) hcK hyρ hcτ (fun y hy => (hyE y hy).2) hcr hκc
  set P₀ := Pstar (a t₀) with hP₀def
  set A₀ := hotA β (lam t₀) (s t₀) with hA₀def
  set R₀ := hotR c₀ β (a t₀) with hR₀def
  set a₀ := a t₀ with ha₀def
  set Cτd := candCτ ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (11 * (P₀ ^ 2 * A₀ / a₀)) (6 * P₀ ^ 2)
    (2 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) P₀ CW a' (hotRD c₀ β a₀ a') μ'
    (hotAD β (lam t₀) (s t₀) lam' s' / A₀) with hCτddef
  set Cρd := candCρ0 ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (6 * P₀ ^ 2) CW a'
    (hotRD c₀ β a₀ a') μ' + 6 * P₀ ^ 2 * Cτd / (ν * (P₀ / 16)) with hCρddef
  have hCτd0 : 0 ≤ Cτd := by rw [hCτddef]; unfold candCτ candCρ0; positivity
  have hCρd0 : 0 ≤ Cρd := by rw [hCρddef]; unfold candCρ0; positivity
  -- the paper's constants
  have hZ : cutZ β = 6 * log β := rfl
  have hZ1 : 1 ≤ cutZ β := by rw [hZ]; linarith [abs_nonneg C₀, abs_nonneg c₀]
  have hc₀Z : |c₀| ≤ cutZ β := by rw [hZ]; linarith [abs_nonneg C₀, abs_nonneg c₀]
  have haa : a₀ * 1 ≤ a₀ * (1000 * a₀) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
  have haP : a₀ ≤ P₀ := by linarith
  have hP4 : 4 ≤ P₀ := by linarith
  have hRD : |hotRD c₀ β a₀ a'| ≤ (cutZ β + |c₀|) * |a'| / P₀ := by
    have h := abs_hotRD_le (c₀ := c₀) (β := β) (a' := a') (by linarith) hP4
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ cutZ β)] at h
  have hlD : |hotAD β (lam t₀) (s t₀) lam' s' / A₀| ≤ (cutZ β + 2) * (|lam'| + |s'|) := by
    rw [abs_div, abs_of_pos hA0, div_le_iff₀ hA0]
    have := abs_hotAD_le (β := β) (lam' := lam') (s' := s') hlam hsab (by linarith)
    linarith
  have hAZ : hotA β (lam t₀) (s t₀) * (cutZ β + 2) ≤ 1 := by
    have h1 : P₀ ^ 2 * A₀ ≤ a₀ / (8 * 10 ^ 20) := by
      have := (div_le_iff₀ ha0).mp hsm
      linarith
    have h2 : cutZ β + 2 ≤ 8 * a₀ := by rw [hZ]; linarith
    have h3 : A₀ * (cutZ β + 2) ≤ A₀ * (8 * a₀) := mul_le_mul_of_nonneg_left h2 hA0.le
    have h4 : A₀ * (8 * a₀) * P₀ ^ 2 ≤ 1 * P₀ ^ 2 := by
      have h5 : A₀ * (8 * a₀) * P₀ ^ 2 = 8 * a₀ * (P₀ ^ 2 * A₀) := by ring
      rw [h5]
      have h6 : 8 * a₀ * (P₀ ^ 2 * A₀) ≤ 8 * a₀ * (a₀ / (8 * 10 ^ 20)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h7 : 8 * a₀ * (a₀ / (8 * 10 ^ 20)) = a₀ ^ 2 / 10 ^ 20 := by ring
      have h8 : a₀ ^ 2 ≤ P₀ ^ 2 := pow_le_pow_left₀ ha0.le haP 2
      have h9 : a₀ ^ 2 / 10 ^ 20 ≤ a₀ ^ 2 := div_le_self (by positivity) (by norm_num)
      linarith
    have h10 : A₀ * (8 * a₀) ≤ 1 := le_of_mul_le_mul_right h4 (by positivity)
    linarith
  have hCW5 : CW ≤ 5 * (|a'| + |μ'| + |lam'| + |s'|) := by
    have h1 := abs_hotwpD_le (β := β) (a := a₀) (a' := a') (lam' := lam') (s' := s')
      (by linarith) hP4 hlam hsab (by linarith) hAZ
    have h2 : 8 * |hotRD c₀ β a₀ a'| ≤ |a'| := by
      have h3 : 8 * ((cutZ β + |c₀|) * |a'| / P₀) ≤ |a'| := by
        rw [mul_div_assoc', div_le_iff₀ hP0]
        have h4 : 8 * (cutZ β + |c₀|) ≤ P₀ := by
          have h5 : 8 * (cutZ β + |c₀|) ≤ 56 * a₀ := by rw [hZ]; linarith [abs_nonneg C₀]
          have h6 : 56 * a₀ ≤ a₀ * (1000 * a₀) := by nlinarith
          linarith
        nlinarith [abs_nonneg a']
      linarith
    rw [hCWdef]
    linarith [abs_nonneg μ', abs_nonneg lam', abs_nonneg s']
  obtain ⟨-, hCτb, hCρb⟩ := hot_cand_consts (c₀ := c₀) (lD := hotAD β (lam t₀) (s t₀) lam' s' / A₀)
    (CW := CW) hν1 hν2 (by linarith) haP hA0 hZ1 hc₀Z hRD hlD hCW0 hCW5 hsm
  -- the step constants
  set K₀ := |a'| + |hotRD c₀ β a₀ a'| + |μ'| + |hotAD β (lam t₀) (s t₀) lam' s' / A₀| + CW + 5
    with hK₀def
  have hK₀ : 0 ≤ K₀ := by rw [hK₀def]; positivity
  set Kc := hotKK ν a₀ P₀ A₀ K₀ with hKcdef
  set MGc := hotMG ν a₀ P₀ Kc Cρd with hMGcdef
  set MAc := hotMA ν a₀ P₀ A₀ Kc Cτd MGc with hMAcdef
  have hKc0 : 0 ≤ Kc := by rw [hKcdef]; unfold hotKK hotMA0 hotMG0; positivity
  have hMGc0 : 0 ≤ MGc := by rw [hMGcdef]; unfold hotMG; positivity
  have hMAc0 : 0 ≤ MAc := by rw [hMAcdef]; unfold hotMA; positivity
  set M := 2 * MAc + (MGc + 2 * (96 * P₀ ^ 2) * (2 * MAc) / (ν * (P₀ / 32))) + 1 with hMdef
  have hMpos : 0 ≤ 2 * (96 * P₀ ^ 2) * (2 * MAc) / (ν * (P₀ / 32)) := by positivity
  have hM : 1 ≤ M := by rw [hMdef]; linarith
  -- the main estimate
  have hmain : ∀ c > 0, ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Ici (0 : ℝ),
      (R₀ + y) ^ 2 * |hotTauY (a t) (V' t) (hotR c₀ β (a t)) y - hotTauY a₀ (V' t₀) R₀ y -
        (t - t₀) * τD y| ≤ c * |t - t₀| ∧
      (R₀ + y) * |hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y - hotRhoY (F t₀) (F' t₀) R₀ y -
        (t - t₀) * ρD y| ≤ c * |t - t₀| := by
    intro c hc
    set e := min 1 (c / M) with hedef
    have he : 0 < e := lt_min one_pos (div_pos hc (by linarith))
    have heM : e * M ≤ c := by
      have h1 : e ≤ c / M := min_le_right _ _
      rwa [le_div_iff₀ (by linarith)] at h1
    set η := min e (min (P₀ / 32 / 2 / (Cρd + 1)) (a₀ / (16 * ν) / 2 / (Cρd + 1))) with hηdef
    have hη : 0 < η := lt_min he (lt_min (by positivity) (by positivity))
    have hcl_a := Metric.tendsto_nhds.mp ha.continuousAt.tendsto (a₀ / 12) (by positivity)
    have hcl_R := Metric.tendsto_nhds.mp hRd.continuousAt.tendsto (1 / 12) (by norm_num)
    have hcl_P := Metric.tendsto_nhds.mp hPd.continuousAt.tendsto (P₀ / 2) (by positivity)
    have hcl_A := Metric.tendsto_nhds.mp hAd.continuousAt.tendsto A₀ hA0
    filter_upwards [hreg, hsol, hcl_a, hcl_R, hcl_P, hcl_A, diff_le_of_hasDerivAt ha,
      diff_le_of_hasDerivAt hRd, diff_le_of_hasDerivAt hμ, diff_le_of_hasDerivAt hld, hW 1 one_pos,
      rem_le_of_hasDerivAt ha he, rem_le_of_hasDerivAt hRd he, rem_le_of_hasDerivAt hμ he,
      rem_le_of_hasDerivAt hld he, hW e he, Metric.ball_mem_nhds t₀ hη] with t hrt hst hat hRt hPt
      hAt hda hdR hdμ hdl hdW hea heR heμ hel heW hball
    rw [Real.dist_eq] at hat hRt hPt hAt
    rw [Metric.mem_ball, Real.dist_eq] at hball
    have hδη : |t - t₀| ≤ η := hball.le
    have hδe : |t - t₀| ≤ e := hδη.trans (min_le_left _ _)
    have hδk : |t - t₀| * Cρd ≤ P₀ / 32 / 2 ∧ |t - t₀| * Cρd ≤ a₀ / (16 * ν) / 2 := by
      have h1 : |t - t₀| ≤ P₀ / 32 / 2 / (Cρd + 1) :=
        hδη.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : |t - t₀| ≤ a₀ / (16 * ν) / 2 / (Cρd + 1) :=
        hδη.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by linarith)] at h1 h2
      constructor <;> nlinarith [abs_nonneg (t - t₀)]
    have hd0 := abs_nonneg (t - t₀)
    -- closeness
    have hPt' := abs_lt.mp hPt
    have hAt' := abs_lt.mp hAt
    -- differences `≤ K₀|δ|`
    have hK1 : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ K₀ → (x + 1) * |t - t₀| ≤ K₀ * |t - t₀| :=
      fun x _ h => mul_le_mul_of_nonneg_right h hd0
    have hn1 := abs_nonneg a'
    have hn2 := abs_nonneg (hotRD c₀ β a₀ a')
    have hn3 := abs_nonneg μ'
    have hn4 := abs_nonneg (hotAD β (lam t₀) (s t₀) lam' s' / A₀)
    have hka : |a'| + 1 ≤ K₀ := by
      rw [hK₀def]; linarith
    have hkR : |hotRD c₀ β a₀ a'| + 1 ≤ K₀ := by
      rw [hK₀def]; linarith
    have hkμ : |μ'| + 1 ≤ K₀ := by
      rw [hK₀def]; linarith
    have hkl : |hotAD β (lam t₀) (s t₀) lam' s' / A₀| + 1 ≤ K₀ := by
      rw [hK₀def]; linarith
    have hkW : CW + 1 ≤ K₀ := by
      rw [hK₀def]; linarith
    have hΔW : ∀ y ≥ (0 : ℝ), |hotWY (a t) (hotR c₀ β (a t)) (hotwp ν (a t) β (lam t) (s t)) y -
        hotWY a₀ R₀ (hotwp ν a₀ β (lam t₀) (s t₀)) y| ≤ K₀ * |t - t₀| := by
      intro y hy
      have h1 := hdW y hy
      have h2 : |(t - t₀) * WD y| ≤ CW * |t - t₀| := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hCWb y hy) hd0
      have h3 := abs_add_le (Wfree (a t) (hotR c₀ β (a t)) (hotwp ν (a t) β (lam t) (s t))
          (hotR c₀ β (a t) + y) - Wfree (a t₀) (hotR c₀ β (a t₀))
          (hotwp ν (a t₀) β (lam t₀) (s t₀)) (hotR c₀ β (a t₀) + y) - (t - t₀) * WD y)
        ((t - t₀) * WD y)
      rw [sub_add_cancel] at h3
      have h4 := hK1 CW hCW0 hkW
      unfold hotWY
      linarith
    have hstep := hot_step hrt hst hreg0 hS0 hC hCρd0 hCτd0 hρDb hτDb hat.le hRt.le
      (by linarith) (by linarith) (by linarith) (δ := t - t₀) (K₀ := K₀) (e := e) hK₀ he.le hδe
      ((hda).trans (hK1 _ (abs_nonneg _) hka)) ((hdR).trans (hK1 _ (abs_nonneg _) hkR))
      ((hdμ).trans (hK1 _ (abs_nonneg _) hkμ)) ((hdl).trans (hK1 _ (abs_nonneg _) hkl)) hΔW
      hea heR heμ hel heW hδk.1 hδk.2
    intro y hy
    obtain ⟨h1, h2⟩ := hstep y hy
    constructor
    · refine h1.trans ?_
      have e1 : 2 * (e * |t - t₀| * MAc) = e * (2 * MAc) * |t - t₀| := by ring
      rw [e1]
      apply mul_le_mul_of_nonneg_right _ hd0
      have h3 : 2 * MAc ≤ M := by rw [hMdef]; linarith
      have : e * (2 * MAc) ≤ e * M := mul_le_mul_of_nonneg_left h3 he.le
      linarith
    · refine h2.trans ?_
      have e1 : e * |t - t₀| * MGc + 2 * (96 * P₀ ^ 2) * (2 * (e * |t - t₀| * MAc)) /
          (ν * (P₀ / 32)) = e * (MGc + 2 * (96 * P₀ ^ 2) * (2 * MAc) / (ν * (P₀ / 32))) *
            |t - t₀| := by field_simp
      rw [e1]
      apply mul_le_mul_of_nonneg_right _ hd0
      have : e * (MGc + 2 * (96 * P₀ ^ 2) * (2 * MAc) / (ν * (P₀ / 32))) ≤ e * M :=
        mul_le_mul_of_nonneg_left (by rw [hMdef]; linarith) he.le
      linarith
  refine ⟨ρD, τD, ?_, ?_, ?_, ?_, hC, fun y hy => (hCWb y hy).trans hCW5⟩
  · intro c hc
    filter_upwards [hmain c hc] with t ht y hy
    have e1 : (R₀ + y) ^ 2 * hotTauY (a t) (V' t) (hotR c₀ β (a t)) y -
        (R₀ + y) ^ 2 * hotTauY a₀ (V' t₀) R₀ y - (t - t₀) * ((R₀ + y) ^ 2 * τD y) =
        (R₀ + y) ^ 2 * (hotTauY (a t) (V' t) (hotR c₀ β (a t)) y - hotTauY a₀ (V' t₀) R₀ y -
          (t - t₀) * τD y) := by ring
    rw [e1, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (ht y hy).1
  · intro c hc
    filter_upwards [hmain c hc] with t ht y hy
    have hy0 : (0 : ℝ) ≤ y := hy
    have e1 : (R₀ + y) * hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y -
        (R₀ + y) * hotRhoY (F t₀) (F' t₀) R₀ y - (t - t₀) * ((R₀ + y) * ρD y) =
        (R₀ + y) * (hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y - hotRhoY (F t₀) (F' t₀) R₀ y -
          (t - t₀) * ρD y) := by ring
    rw [e1, abs_mul, abs_of_nonneg (by linarith)]
    exact (ht y hy).2
  · intro y hy
    have hx : 0 < R₀ + y := by linarith
    have h1 := mul_le_mul_of_nonneg_left (hτDb y hy) (by positivity : (0 : ℝ) ≤ (R₀ + y) ^ 2)
    have e1 : (R₀ + y) ^ 2 * (Cτd / (R₀ + y) ^ 2) = Cτd := by field_simp
    rw [e1] at h1
    exact h1.trans hCτb
  · intro y hy
    have hx : 0 < R₀ + y := by linarith
    have h1 := mul_le_mul_of_nonneg_left (hρDb y hy) hx.le
    have e1 : (R₀ + y) * (Cρd / (R₀ + y)) = Cρd := by field_simp
    rw [e1] at h1
    exact h1.trans hCρb

end ThermoBlowup
