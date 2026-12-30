/-
# Task F, part 12: the operator of Theorem `nativesectorv4:green` (equation
`nativesectorv4:operator`) and its rotated coercivity

`Native` bundles the data of the theorem: the inner variable `η ∈ [-Z, ∞)`,
`x(η) = 1 + (η - c₀)/P`, `H = P + c₀`, the potential `q ≥ 0` (measurable, `q ≥ c_h > 0` on
`[h, H]`), `z` in the sector `Re z ≥ -σ|z|` (`σ ≤ 1/16`) with `R = |z| ≥ 4a²`, `a ≥ 1`,
`ν ∈ [1/2, 1]`, `μ ∈ [0, 1]`, and the Robin coefficient `θ_c` with
`Re(e^{-iα}θ_c) ≥ c_θκ` (`κ = √R/P`, `e^{-iα} = conj(z^{1/2})/√R`), the shape of
`native_robin_bound`.

The operator `𝓕_z = -∂² + q + (z - μ - a/2)/(νP²) + a²x²/(4ν²P²)`, `u'(-Z) = θ_c u(-Z)`, is the
`Problem` `N.prob` with `W₀ = q + κ² + a²x²/P²`, so that `∫W₀|u|² + ‖u'‖² + κ|u(-Z)|²` is the
paper's energy `𝓔[u]`. We verify (`omega_norm`, `omega_re`, `re_omega_W`, `coerW`, `boundW`):
`|e^{-iα}| = 1`, `cos α ≥ 2/3`, `Re(e^{-iα}W) = cos α (W_r + R/(νP²))`, `Re(e^{-iα}W) ≥ W₀/6`,
`|W| ≤ 4W₀`. Hence (`native_coercive`) `min(1/6, c_θ) 𝓔[u] ≤ Re(e^{-iα}𝔞(u, u))`, and the
Green kernel `N.green` exists, solves the weak Robin problem, is symmetric and continuous
(`native_green_weak`, `native_green_symm`, `native_green_continuous`).
-/
import ThermoBlowup.SectorGreen5

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.SectorGreen

/-- **The data of Theorem `nativesectorv4:green`.** -/
structure Native where
  P : ℝ
  c₀ : ℝ
  a : ℝ
  ν : ℝ
  μ : ℝ
  σ : ℝ
  z : ℂ
  θc : ℂ
  cθ : ℝ
  q : ℝ → ℝ
  h : ℝ
  ch : ℝ
  ha : 1 ≤ a
  hν1 : 1 / 2 ≤ ν
  hν2 : ν ≤ 1
  hμ0 : 0 ≤ μ
  hμ1 : μ ≤ 1
  hσ0 : 0 ≤ σ
  hσ : σ ≤ 1 / 16
  hre : -(σ * ‖z‖) ≤ z.re
  hR : 4 * a ^ 2 ≤ ‖z‖
  hP : 0 < P
  hq : Measurable q
  hq0 : ∀ t, 0 ≤ q t
  hch : 0 < ch
  hqh : ∀ t ∈ Icc h (P + c₀), ch ≤ q t
  hcθ : 0 < cθ
  hθ : cθ * (√‖z‖ / P) ≤ (conj (z ^ (2⁻¹ : ℂ)) / ((√‖z‖ : ℝ) : ℂ) * θc).re

namespace Native

variable (N : Native)

/-- `R = |z|`. -/
noncomputable def R : ℝ := ‖N.z‖

/-- `κ = √R/P`. -/
noncomputable def κ : ℝ := √N.R / N.P

/-- `x(η) = 1 + (η - c₀)/P`. -/
noncomputable def xx (η : ℝ) : ℝ := 1 + (η - N.c₀) / N.P

/-- `H = P + c₀`, i.e. `x(H) = 2`. -/
noncomputable def H : ℝ := N.P + N.c₀

/-- The confining weight `W₀ = q + κ² + a²x²/P²`. -/
noncomputable def W₀ (η : ℝ) : ℝ := N.q η + N.κ ^ 2 + N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2

/-- The real part of the potential apart from `z/(νP²)`. -/
noncomputable def Wr (η : ℝ) : ℝ :=
  N.q η - (N.μ + N.a / 2) / (N.ν * N.P ^ 2) + N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2)

/-- **The potential** `W = q + (z - μ - a/2)/(νP²) + a²x²/(4ν²P²)`. -/
noncomputable def W (η : ℝ) : ℂ := (N.Wr η : ℂ) + N.z / ((N.ν * N.P ^ 2 : ℝ) : ℂ)

/-- **The rotation** `e^{-iα} = conj(z^{1/2})/√R`. -/
noncomputable def ω : ℂ := conj (N.z ^ (2⁻¹ : ℂ)) / ((√N.R : ℝ) : ℂ)

lemma W_eq (η : ℝ) : N.W η = (N.q η : ℂ) + (N.z - N.μ - N.a / 2) / (N.ν * N.P ^ 2) +
    N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) := by
  have hν : (N.ν : ℂ) ≠ 0 := by exact_mod_cast (show N.ν ≠ 0 by linarith [N.hν1])
  have hP : (N.P : ℂ) ≠ 0 := by exact_mod_cast N.hP.ne'
  simp only [W, Wr]
  push_cast
  field_simp
  ring

lemma ν_pos : 0 < N.ν := by linarith [N.hν1]

lemma R_ge : 4 ≤ N.R := by
  have := N.ha; unfold R; nlinarith [N.hR]

lemma R_pos : 0 < N.R := by linarith [N.R_ge]

lemma two_a_le_R : 2 + N.a ≤ N.R := by
  have := N.ha; unfold R; nlinarith [N.hR]

lemma sqrtR_pos : 0 < √N.R := Real.sqrt_pos.mpr N.R_pos

lemma κ_pos : 0 < N.κ := div_pos N.sqrtR_pos N.hP

lemma κ_sq : N.κ ^ 2 = N.R / N.P ^ 2 := by
  rw [κ, div_pow, Real.sq_sqrt N.R_pos.le]

lemma xx_le_two {η : ℝ} (hη : η ≤ N.H) : N.xx η ≤ 2 := by
  have : (η - N.c₀) / N.P ≤ 1 := by
    rw [div_le_one N.hP]; unfold H at hη; linarith
  unfold xx; linarith

lemma two_lt_xx {η : ℝ} (hη : N.H < η) : 2 < N.xx η := by
  have : 1 < (η - N.c₀) / N.P := by
    rw [lt_div_iff₀ N.hP]; unfold H at hη; linarith
  unfold xx; linarith

/-! ### The square root of `z` -/

lemma zeta_sq : (N.z ^ (2⁻¹ : ℂ)) ^ 2 = N.z := by simp

lemma zeta_norm : ‖N.z ^ (2⁻¹ : ℂ)‖ = √N.R := by
  have h : ‖N.z ^ (2⁻¹ : ℂ)‖ ^ 2 = N.R := by rw [← norm_pow, N.zeta_sq]; rfl
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

lemma zeta_re : 2 / 3 * √N.R ≤ (N.z ^ (2⁻¹ : ℂ)).re := by
  rw [Complex.cpow_inv_two_re]
  have h1 : 15 / 32 * N.R ≤ (‖N.z‖ + N.z.re) / 2 := by
    have := N.hre; have := N.hσ; have := N.hσ0
    unfold R; nlinarith [norm_nonneg N.z]
  have h2 : (2 / 3 * √N.R) ^ 2 ≤ (‖N.z‖ + N.z.re) / 2 := by
    rw [mul_pow, Real.sq_sqrt N.R_pos.le]; nlinarith [N.R_pos]
  calc 2 / 3 * √N.R = √((2 / 3 * √N.R) ^ 2) := by
        rw [Real.sqrt_sq (by positivity)]
    _ ≤ √((‖N.z‖ + N.z.re) / 2) := Real.sqrt_le_sqrt h2

/-- `|e^{-iα}| = 1`. -/
theorem omega_norm : ‖N.ω‖ = 1 := by
  rw [ω, norm_div, Complex.norm_conj, N.zeta_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos N.sqrtR_pos, div_self N.sqrtR_pos.ne']

lemma omega_re_eq : N.ω.re = (N.z ^ (2⁻¹ : ℂ)).re / √N.R := by
  rw [ω, Complex.div_ofReal_re, Complex.conj_re]

/-- **`cos α ≥ 2/3`** in the sector. -/
theorem omega_re : 2 / 3 ≤ N.ω.re := by
  rw [omega_re_eq, le_div_iff₀ N.sqrtR_pos]
  exact N.zeta_re

lemma omega_re_le_one : N.ω.re ≤ 1 :=
  (Complex.re_le_norm _).trans N.omega_norm.le

/-- `Re(ωz) = R Re ω`. -/
lemma re_omega_z : (N.ω * N.z).re = N.R * N.ω.re := by
  set ζ := N.z ^ (2⁻¹ : ℂ) with hζ
  have hz : N.z = ζ * ζ := by rw [← sq, hζ, N.zeta_sq]
  have hconj : conj ζ * ζ = ((N.R : ℝ) : ℂ) := by
    rw [Complex.conj_mul', N.zeta_norm, ← Complex.ofReal_pow, Real.sq_sqrt N.R_pos.le]
  have e : N.ω * N.z = ((N.R : ℝ) : ℂ) * ζ / ((√N.R : ℝ) : ℂ) := by
    rw [ω, ← hζ, hz, ← hconj]; ring
  rw [e, Complex.div_ofReal_re, omega_re_eq, ← hζ]
  rw [Complex.re_ofReal_mul]
  ring

/-- **`Re(e^{-iα}W) = cos α (W_r + R/(νP²))`**. -/
theorem re_omega_W (η : ℝ) :
    (N.ω * N.W η).re = N.ω.re * (N.Wr η + N.R / (N.ν * N.P ^ 2)) := by
  rw [W, mul_add, Complex.add_re, Complex.re_mul_ofReal, ← mul_div_assoc,
    Complex.div_ofReal_re, re_omega_z]
  ring

lemma xsq_nonneg (η : ℝ) : 0 ≤ N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2 := by positivity

/-- `W_r + R/(νP²) ≥ q + κ²/2 + a²x²/(4ν²P²)`. -/
lemma Lam_ge (η : ℝ) : N.q η + N.κ ^ 2 / 2 + N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) ≤
    N.Wr η + N.R / (N.ν * N.P ^ 2) := by
  have hν := N.ν_pos
  have hP2 : 0 < N.P ^ 2 := by have := N.hP; positivity
  have e : N.Wr η + N.R / (N.ν * N.P ^ 2) = N.q η + (N.R - N.μ - N.a / 2) / (N.ν * N.P ^ 2) +
      N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) := by
    unfold Wr; field_simp; ring
  rw [e, N.κ_sq]
  have h1 : N.R / N.P ^ 2 / 2 ≤ (N.R - N.μ - N.a / 2) / (N.ν * N.P ^ 2) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := N.two_a_le_R; have := N.hμ1; have := N.hν2; have := N.R_pos
    have h2 : N.R / 2 ≤ N.R - N.μ - N.a / 2 := by linarith
    have h3 : N.R * (N.ν * N.P ^ 2) ≤ N.R * (N.P ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ N.R_pos.le; nlinarith
    nlinarith
  linarith

lemma W₀_le_four_Lam (η : ℝ) : N.W₀ η ≤ 4 * (N.Wr η + N.R / (N.ν * N.P ^ 2)) := by
  have h := N.Lam_ge η
  have hq := N.hq0 η
  have hν := N.ν_pos
  have hx : N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2 ≤
      4 * (N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2)) := by
    have hP2 : 0 < N.P ^ 2 := by have := N.hP; positivity
    rw [← mul_div_assoc, div_le_div_iff₀ hP2 (by positivity)]
    have : N.ν ^ 2 ≤ 1 := by nlinarith [N.hν2]
    have h0 : 0 ≤ N.a ^ 2 * N.xx η ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h0 hP2.le)]
  have hk : 0 ≤ N.κ ^ 2 := sq_nonneg _
  unfold W₀; nlinarith

/-- **`Re(e^{-iα}W) ≥ W₀/6`**. -/
theorem coerW (η : ℝ) : 1 / 6 * N.W₀ η ≤ (N.ω * N.W η).re := by
  rw [re_omega_W]
  have h1 := N.W₀_le_four_Lam η
  have h2 := N.omega_re
  have h3 : 0 ≤ N.Wr η + N.R / (N.ν * N.P ^ 2) := by
    have := N.Lam_ge η; have := N.hq0 η
    have : 0 ≤ N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) := by
      have := N.ν_pos; have := N.hP; positivity
    have := sq_nonneg N.κ
    linarith
  nlinarith

/-- **`|W| ≤ 4W₀`**. -/
theorem boundW (η : ℝ) : ‖N.W η‖ ≤ 4 * N.W₀ η := by
  have hν := N.ν_pos
  have hP2 : 0 < N.P ^ 2 := by have := N.hP; positivity
  have hq := N.hq0 η
  have e1 : ‖N.W η‖ ≤ |N.Wr η| + N.R / (N.ν * N.P ^ 2) := by
    rw [W]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hν hP2)]
    rfl
  have e2 : |N.Wr η| ≤ N.q η + (N.μ + N.a / 2) / (N.ν * N.P ^ 2) +
      N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) := by
    unfold Wr
    have h1 : 0 ≤ (N.μ + N.a / 2) / (N.ν * N.P ^ 2) := by
      have := N.hμ0; have := N.ha; positivity
    have h2 : 0 ≤ N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) := by positivity
    rw [abs_le]; constructor <;> linarith
  -- `(μ + a/2 + R)/(νP²) ≤ 4κ²`
  have e3 : (N.μ + N.a / 2) / (N.ν * N.P ^ 2) + N.R / (N.ν * N.P ^ 2) ≤ 4 * N.κ ^ 2 := by
    rw [N.κ_sq, ← add_div, div_le_iff₀ (by positivity)]
    have := N.two_a_le_R; have := N.hμ1; have := N.hν1
    have hP0 : N.P ≠ 0 := N.hP.ne'
    have h4 : 4 * (N.R / N.P ^ 2) * (N.ν * N.P ^ 2) = 4 * N.R * N.ν := by
      field_simp
    rw [h4]; nlinarith [N.R_pos]
  have e4 : N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) ≤ N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) hP2
    have : 1 ≤ 4 * N.ν ^ 2 := by nlinarith [N.hν1]
    nlinarith
  have := N.xsq_nonneg η
  unfold W₀; linarith [sq_nonneg N.κ]

lemma measurable_W₀ : Measurable N.W₀ := by
  unfold W₀ xx; exact (N.hq.add_const _).add (by fun_prop)

lemma measurable_W : Measurable N.W := by
  unfold W Wr xx
  exact (Complex.measurable_ofReal.comp ((N.hq.sub_const _).add (by fun_prop))).add_const _

lemma κsq_le_W₀ (η : ℝ) : N.κ ^ 2 ≤ N.W₀ η := by
  have := N.hq0 η; have := N.xsq_nonneg η; unfold W₀; linarith

/-! ### The Robin problem of the theorem -/

/-- The form domain on `[-Z, ∞)` with `W₀ = q + κ² + a²x²/P² ≥ κ²`. -/
noncomputable def robin (Z : ℝ) : Robin where
  L := -Z
  W₀ := N.W₀
  meas := N.measurable_W₀
  κ₀ := N.κ ^ 2
  pos := pow_pos N.κ_pos 2
  low := N.κsq_le_W₀

/-- **The operator `𝓕_z` with the Robin condition `u'(-Z) = θ_c u(-Z)`** as a `Problem`. -/
noncomputable def prob (Z : ℝ) : Problem where
  S := N.robin Z
  W := N.W
  measW := N.measurable_W
  CW := 4
  boundW := N.boundW
  θ := N.θc
  ω := N.ω
  normω := N.omega_norm
  cω := 2 / 3
  cω_pos := by norm_num
  reω := N.omega_re
  cW := 1 / 6
  cW_pos := by norm_num
  coerW := N.coerW
  cθ := N.cθ * N.κ
  cθ_pos := mul_pos N.hcθ N.κ_pos
  coerθ := N.hθ

/-- **Rotated coercivity** (`nativesectorv4:green`, first step): with
`𝓔[u] = ‖u'‖² + ∫(q + κ² + a²x²/P²)|u|² + κ|u(-Z)|²`,
`min(1/6, c_θ) 𝓔[u] ≤ Re(e^{-iα}𝔞(u, u))`. -/
theorem native_coercive (Z : ℝ) (v : (N.robin Z).H) :
    min (1 / 6) N.cθ * (‖Robin.dw v‖ ^ 2 + ‖Robin.fn v‖ ^ 2 + N.κ * ‖Robin.bv v‖ ^ 2) ≤
      (N.ω * inner ℂ ((N.prob Z).opT v) v).re := by
  have h := (N.prob Z).re_form_ge v
  have e1 : min (1 / 6) N.cθ ≤ 2 / 3 := (min_le_left _ _).trans (by norm_num)
  have e2 : min (1 / 6) N.cθ ≤ 1 / 6 := min_le_left _ _
  have e3 : min (1 / 6) N.cθ ≤ N.cθ := min_le_right _ _
  have hk := N.κ_pos
  have h0 : 0 ≤ min (1 / 6) N.cθ := le_min (by norm_num) N.hcθ.le
  change 2 / 3 * ‖Robin.dw v‖ ^ 2 + 1 / 6 * ‖Robin.fn v‖ ^ 2 +
    N.cθ * N.κ * ‖Robin.bv v‖ ^ 2 ≤ (N.ω * inner ℂ ((N.prob Z).opT v) v).re at h
  have f1 := mul_le_mul_of_nonneg_right e1 (sq_nonneg ‖Robin.dw v‖)
  have f2 := mul_le_mul_of_nonneg_right e2 (sq_nonneg ‖Robin.fn v‖)
  have f3 := mul_le_mul_of_nonneg_right e3 (mul_nonneg hk.le (sq_nonneg ‖Robin.bv v‖))
  nlinarith

/-- **The Green kernel** `G_z(η, y)` of `𝓕_z` on `[-Z, ∞)` with the Robin condition. -/
noncomputable def green (Z η y : ℝ) : ℂ := (N.prob Z).kernel η y

lemma prob_L (Z : ℝ) : (N.prob Z).S.L = -Z := rfl

/-- **The weak equation**: for every `v` in the form domain,
`∫ ∂_ηG(·, y) v' + ∫ W G(·, y) v + θ_c G(-Z, y) v(-Z) = v(y)`. -/
theorem native_green_weak (Z : ℝ) {y : ℝ} (hy : -Z ≤ y) (v : (N.prob Z).S.V) :
    (∫ t, conj ((Robin.dw (((N.prob Z).green y : (N.prob Z).S.V) : (N.prob Z).S.H) :
        ℝ → ℂ) t) * (Robin.dw (v : (N.prob Z).S.H) : ℝ → ℂ) t ∂(N.prob Z).S.μ₁) +
      (∫ t, N.W t * (N.green Z t y * (Robin.fn (v : (N.prob Z).S.H) : ℝ → ℂ) t)
        ∂(N.prob Z).S.μ₁) + N.θc * (N.green Z (-Z) y * Robin.bv (v : (N.prob Z).S.H)) =
      Robin.rep (v : (N.prob Z).S.H) y :=
  (N.prob Z).kernel_weak (by rw [prob_L]; exact hy) v

/-- **Transposition symmetry** of the Green kernel. -/
theorem native_green_symm (Z : ℝ) {η y : ℝ} (hη : -Z ≤ η) (hy : -Z ≤ y) :
    N.green Z η y = N.green Z y η :=
  (N.prob Z).kernel_symm (by rw [prob_L]; exact hη) (by rw [prob_L]; exact hy)

/-- **Continuity** of the Green kernel on `[-Z, ∞)²`. -/
theorem native_green_continuous (Z : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => N.green Z p.1 p.2) (Ici (-Z) ×ˢ Ici (-Z)) := by
  have := (N.prob Z).continuousOn_kernel
  rw [prob_L] at this
  exact this

end Native

end ThermoBlowup.SectorGreen
