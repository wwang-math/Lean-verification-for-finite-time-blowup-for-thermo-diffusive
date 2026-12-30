/-
Copyright (c) 2026. All rights reserved.

# The native Green function on the low contour (`LowNative`)

The analog of `Native` (`SectorGreen6.lean`, Theorem `nativesectorv4:green`) for the low
contour `|z| ≤ a/32` used in Lemmas `burnlowv4:scalar`, `burnlowv4:frame`,
`centralspacev4:local` and the fixed-low proof ("the cut-half-line native Green function from the
transition and low-annulus proofs"). The operator is the same,
`𝓕_z = -∂² + q + (z - μ - a/2)/(νP²) + a²x²/(4ν²P²)` on `[-Z, ∞)` with `u'(-Z) = θ_c u(-Z)`,
`x(η) = 1 + (η - c₀)/P`, but no rotation is needed: on the cut `x ≥ 1/2` the term
`a²x²/(4ν²P²)` dominates `|z| + μ + a/2` (the paper's `Re Q_β - q_β ≥ ca²/P²`), and below the cut
the potential `q` is taken `≥ a²/P²` (its values there do not enter the problem on `[-Z, ∞)`).
With `ω = 1`, `κ = a/(4P)` and `W₀ = q + κ² + a²x²/P²`: `W₀/6 ≤ Re W` (`low_coerW`),
`|W| ≤ 4W₀` (`low_boundW`), so `N.prob Z` is a coercive Robin `Problem` and the Green kernel
`N.green` exists, solves the weak problem, is symmetric and continuous; the anchored trace and the
core bound `|G(η, y)| ≤ 6C_tr√(ℓ(η)ℓ(y))` (`low_native_core`) follow from the generic
`Problem` estimates.
-/
import ThermoBlowup.SectorGreen9

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.SectorGreen

/-- **The data of the native Green function on the low contour.** -/
structure LowNative where
  P : ℝ
  c₀ : ℝ
  a : ℝ
  ν : ℝ
  μ : ℝ
  z : ℂ
  θc : ℂ
  cθ : ℝ
  q : ℝ → ℝ
  h : ℝ
  ch : ℝ
  Zc : ℝ
  ha : 400 ≤ a
  hν1 : 1 / 2 ≤ ν
  hν2 : ν ≤ 1
  hμ0 : 0 ≤ μ
  hμ1 : μ ≤ 1
  hzs : ‖z‖ ≤ a / 32
  hP : 0 < P
  hq : Measurable q
  hq0 : ∀ t, 0 ≤ q t
  hch : 0 < ch
  hqh : ∀ t ∈ Icc h (P - |c₀|), ch ≤ q t
  hcut : 1 / 2 ≤ 1 + (-Zc - c₀) / P
  hqoff : ∀ t, t < -Zc → a ^ 2 / P ^ 2 ≤ q t
  hcθ : 0 < cθ
  hθ : cθ * (a / (4 * P)) ≤ θc.re

namespace LowNative

variable (N : LowNative)

/-- `κ = a/(4P)`. -/
noncomputable def κ : ℝ := N.a / (4 * N.P)

/-- `x(η) = 1 + (η - c₀)/P`. -/
noncomputable def xx (η : ℝ) : ℝ := 1 + (η - N.c₀) / N.P

/-- `H = P - |c₀|`, so that `x(H) ≤ 2`. -/
noncomputable def H : ℝ := N.P - |N.c₀|

/-- The weight `W₀ = q + κ² + a²x²/P²`. -/
noncomputable def W₀ (η : ℝ) : ℝ := N.q η + N.κ ^ 2 + N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2

/-- The real part of the potential apart from `z/(νP²)`. -/
noncomputable def Wr (η : ℝ) : ℝ :=
  N.q η - (N.μ + N.a / 2) / (N.ν * N.P ^ 2) + N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2)

/-- **The potential** `W = q + (z - μ - a/2)/(νP²) + a²x²/(4ν²P²)`. -/
noncomputable def W (η : ℝ) : ℂ := (N.Wr η : ℂ) + N.z / ((N.ν * N.P ^ 2 : ℝ) : ℂ)

lemma ν_pos : 0 < N.ν := by linarith [N.hν1]

lemma a_pos : 0 < N.a := by linarith [N.ha]

lemma κ_pos : 0 < N.κ := by unfold κ; have := N.a_pos; have := N.hP; positivity

lemma κ_sq : N.κ ^ 2 = N.a ^ 2 / (16 * N.P ^ 2) := by
  unfold κ; field_simp; ring

lemma xx_mono {η₀ η₁ : ℝ} (h : η₀ ≤ η₁) : N.xx η₀ ≤ N.xx η₁ := by
  unfold xx
  have := div_le_div_of_nonneg_right (sub_le_sub_right h N.c₀) N.hP.le
  linarith

lemma xx_ge_half {η : ℝ} (hη : -N.Zc ≤ η) : 1 / 2 ≤ N.xx η := by
  have := N.xx_mono hη
  have e : N.xx (-N.Zc) = 1 + (-N.Zc - N.c₀) / N.P := rfl
  linarith [N.hcut]

lemma xx_le_two {η : ℝ} (hη : η ≤ N.H) : N.xx η ≤ 2 := by
  have : (η - N.c₀) / N.P ≤ 1 := by
    rw [div_le_one N.hP]; unfold H at hη; have := neg_abs_le N.c₀; linarith
  unfold xx; linarith

lemma xsq_nonneg (η : ℝ) : 0 ≤ N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2 := by
  have := N.hP; positivity

lemma re_W (η : ℝ) : (N.W η).re = N.Wr η + N.z.re / (N.ν * N.P ^ 2) := by
  rw [W, Complex.add_re, Complex.ofReal_re, Complex.div_ofReal_re]

/-- The negative constants are dominated: `(μ + a/2 + |z|)/ν ≤ 2 + 17a/16`. -/
lemma const_le : (N.μ + N.a / 2) / N.ν + ‖N.z‖ / N.ν ≤ 2 + 17 * N.a / 16 := by
  have hν := N.ν_pos
  have h1 : (N.μ + N.a / 2) / N.ν ≤ 2 * (N.μ + N.a / 2) := by
    rw [div_le_iff₀ hν]; have := N.hμ0; have := N.a_pos; nlinarith [N.hν1]
  have h2 : ‖N.z‖ / N.ν ≤ 2 * ‖N.z‖ := by
    rw [div_le_iff₀ hν]; nlinarith [N.hν1, norm_nonneg N.z]
  have := N.hzs; have := N.hμ1
  linarith

/-- **`W₀/6 ≤ Re W`** on the whole line (the cut and the large off-cut potential). -/
theorem low_coerW (η : ℝ) : 1 / 6 * N.W₀ η ≤ ((1 : ℂ) * N.W η).re := by
  rw [one_mul, re_W]
  have hν := N.ν_pos
  have hP2 : 0 < N.P ^ 2 := by have := N.hP; positivity
  have ha := N.ha
  have hq := N.hq0 η
  -- `Re z/(νP²) ≥ -|z|/(νP²)`
  have hzre : -(‖N.z‖ / (N.ν * N.P ^ 2)) ≤ N.z.re / (N.ν * N.P ^ 2) := by
    rw [neg_div', div_le_div_iff_of_pos_right (by positivity)]
    linarith [(abs_le.mp (Complex.abs_re_le_norm N.z)).1]
  -- the two `a²x²` coefficients
  have hx4 : N.a ^ 2 * N.xx η ^ 2 / (4 * N.P ^ 2) ≤
      N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : N.ν ^ 2 ≤ 1 := by nlinarith [N.hν2]
    nlinarith
  have hc := N.const_le
  have e1 : (N.μ + N.a / 2) / (N.ν * N.P ^ 2) + ‖N.z‖ / (N.ν * N.P ^ 2) =
      ((N.μ + N.a / 2) / N.ν + ‖N.z‖ / N.ν) / N.P ^ 2 := by
    field_simp
  have hcP : (N.μ + N.a / 2) / (N.ν * N.P ^ 2) + ‖N.z‖ / (N.ν * N.P ^ 2) ≤
      (2 + 17 * N.a / 16) / N.P ^ 2 := by
    rw [e1]; exact div_le_div_of_nonneg_right hc hP2.le
  unfold W₀ Wr
  rw [N.κ_sq]
  rcases le_or_gt (-N.Zc) η with hcut | hoff
  · -- on the cut: `x ≥ 1/2`
    have hx := N.xx_ge_half hcut
    have hx2 : 1 / 4 ≤ N.xx η ^ 2 := by nlinarith
    have hbig : (2 + 17 * N.a / 16) / N.P ^ 2 + N.a ^ 2 / (16 * N.P ^ 2) / 6 ≤
        N.a ^ 2 * N.xx η ^ 2 / (4 * N.P ^ 2) - 1 / 6 * (N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2) := by
      have e : N.a ^ 2 * N.xx η ^ 2 / (4 * N.P ^ 2) - 1 / 6 * (N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2) =
          (N.a ^ 2 * N.xx η ^ 2 / 12) / N.P ^ 2 := by field_simp; ring
      have e' : (2 + 17 * N.a / 16) / N.P ^ 2 + N.a ^ 2 / (16 * N.P ^ 2) / 6 =
          (2 + 17 * N.a / 16 + N.a ^ 2 / 96) / N.P ^ 2 := by field_simp; ring
      rw [e, e']
      apply div_le_div_of_nonneg_right _ hP2.le
      have h1 : N.a ^ 2 / 48 ≤ N.a ^ 2 * N.xx η ^ 2 / 12 := by nlinarith
      have h2 : 2 + 17 * N.a / 16 + N.a ^ 2 / 96 ≤ N.a ^ 2 / 48 := by nlinarith
      linarith
    nlinarith
  · -- off the cut: `q ≥ a²/P²`
    have hqo := N.hqoff η hoff
    have hbig : (2 + 17 * N.a / 16) / N.P ^ 2 + N.a ^ 2 / (16 * N.P ^ 2) / 6 ≤
        5 / 6 * (N.a ^ 2 / N.P ^ 2) := by
      have e' : (2 + 17 * N.a / 16) / N.P ^ 2 + N.a ^ 2 / (16 * N.P ^ 2) / 6 =
          (2 + 17 * N.a / 16 + N.a ^ 2 / 96) / N.P ^ 2 := by field_simp; ring
      have e : 5 / 6 * (N.a ^ 2 / N.P ^ 2) = (5 / 6 * N.a ^ 2) / N.P ^ 2 := by ring
      rw [e', e]
      apply div_le_div_of_nonneg_right _ hP2.le
      nlinarith
    have hx4' : 1 / 6 * (N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2) ≤
        N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) := by
      have : N.a ^ 2 * N.xx η ^ 2 / (6 * N.P ^ 2) ≤ N.a ^ 2 * N.xx η ^ 2 / (4 * N.P ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      have e : 1 / 6 * (N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2) = N.a ^ 2 * N.xx η ^ 2 / (6 * N.P ^ 2) := by
        field_simp
      linarith
    nlinarith

/-- **`|W| ≤ 4W₀`**. -/
theorem low_boundW (η : ℝ) : ‖N.W η‖ ≤ 4 * N.W₀ η := by
  have hν := N.ν_pos
  have hP2 : 0 < N.P ^ 2 := by have := N.hP; positivity
  have hq := N.hq0 η
  have ha := N.ha
  have e1 : ‖N.W η‖ ≤ |N.Wr η| + ‖N.z‖ / (N.ν * N.P ^ 2) := by
    rw [W]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hν hP2)]
  have h1 : 0 ≤ (N.μ + N.a / 2) / (N.ν * N.P ^ 2) := by
    have := N.hμ0; have := N.a_pos; positivity
  have h2 : 0 ≤ N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) := by positivity
  have e2 : |N.Wr η| ≤ N.q η + (N.μ + N.a / 2) / (N.ν * N.P ^ 2) +
      N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) := by
    unfold Wr
    rw [abs_le]; constructor <;> linarith
  have e4 : N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) ≤ N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) hP2
    have : 1 ≤ 4 * N.ν ^ 2 := by nlinarith [N.hν1]
    nlinarith
  have hc := N.const_le
  have e3 : (N.μ + N.a / 2) / (N.ν * N.P ^ 2) + ‖N.z‖ / (N.ν * N.P ^ 2) ≤ 4 * N.κ ^ 2 := by
    have e : (N.μ + N.a / 2) / (N.ν * N.P ^ 2) + ‖N.z‖ / (N.ν * N.P ^ 2) =
        ((N.μ + N.a / 2) / N.ν + ‖N.z‖ / N.ν) / N.P ^ 2 := by field_simp
    rw [e, N.κ_sq, div_le_iff₀ hP2]
    have hP0 : N.P ≠ 0 := N.hP.ne'
    have : 4 * (N.a ^ 2 / (16 * N.P ^ 2)) * N.P ^ 2 = N.a ^ 2 / 4 := by field_simp; ring
    rw [this]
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

/-! ### The Robin problem -/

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
  boundW := N.low_boundW
  θ := N.θc
  ω := 1
  normω := norm_one
  cω := 2 / 3
  cω_pos := by norm_num
  reω := by norm_num
  cW := 1 / 6
  cW_pos := by norm_num
  coerW := N.low_coerW
  cθ := N.cθ * N.κ
  cθ_pos := mul_pos N.hcθ N.κ_pos
  coerθ := by rw [one_mul]; exact N.hθ

/-- **The Green kernel** `G_z(η, y)` of `𝓕_z` on `[-Z, ∞)` with the Robin condition. -/
noncomputable def green (Z η y : ℝ) : ℂ := (N.prob Z).kernel η y

lemma prob_L (Z : ℝ) : (N.prob Z).S.L = -Z := rfl

/-- **The weak equation** for the Green kernel. -/
theorem low_green_weak (Z : ℝ) {y : ℝ} (hy : -Z ≤ y) (v : (N.prob Z).S.V) :
    (∫ t, conj ((Robin.dw (((N.prob Z).green y : (N.prob Z).S.V) : (N.prob Z).S.H) :
        ℝ → ℂ) t) * (Robin.dw (v : (N.prob Z).S.H) : ℝ → ℂ) t ∂(N.prob Z).S.μ₁) +
      (∫ t, N.W t * (N.green Z t y * (Robin.fn (v : (N.prob Z).S.H) : ℝ → ℂ) t)
        ∂(N.prob Z).S.μ₁) + N.θc * (N.green Z (-Z) y * Robin.bv (v : (N.prob Z).S.H)) =
      Robin.rep (v : (N.prob Z).S.H) y :=
  (N.prob Z).kernel_weak (by rw [prob_L]; exact hy) v

/-- **Transposition symmetry** of the Green kernel. -/
theorem low_green_symm (Z : ℝ) {η y : ℝ} (hη : -Z ≤ η) (hy : -Z ≤ y) :
    N.green Z η y = N.green Z y η :=
  (N.prob Z).kernel_symm (by rw [prob_L]; exact hη) (by rw [prob_L]; exact hy)

/-- **Continuity** of the Green kernel on `[-Z, ∞)²`. -/
theorem low_green_continuous (Z : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => N.green Z p.1 p.2) (Ici (-Z) ×ˢ Ici (-Z)) := by
  have := (N.prob Z).continuousOn_kernel
  rw [prob_L] at this
  exact this

/-! ### The core pointwise bound -/

open Robin

/-- `C_tr = 6 + 4/c_h`. -/
noncomputable def Ctr : ℝ := 6 + 4 / N.ch

lemma Ctr_pos : 0 < N.Ctr := by unfold Ctr; have := N.hch; positivity

/-- `b₀ = a(1 - ν)/(4ν)`. -/
noncomputable def b₀ : ℝ := N.a * (1 - N.ν) / (4 * N.ν)

/-- **The common-weight kernel** `𝔑_z(η, y) = exp{b₀[x(η)² - x(y)²]} G_z(η, y)`. -/
noncomputable def frak (Z η y : ℝ) : ℂ :=
  (Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) : ℂ) * N.green Z η y

lemma norm_frak (Z η y : ℝ) :
    ‖N.frak Z η y‖ = Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) * ‖N.green Z η y‖ := by
  rw [frak, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- The hypotheses on the cut. -/
structure Cut (Z : ℝ) : Prop where
  hZh : |N.h| + 2 < Z
  hZP : Z + |N.c₀| ≤ N.P / 2

variable {N}
variable {Z : ℝ}

lemma Cut.Lh (hc : N.Cut Z) : -Z ≤ N.h := by
  have := hc.hZh; have := neg_abs_le N.h; linarith

lemma Cut.ZH (hc : N.Cut Z) : Z ≤ N.H := by
  have := hc.hZP; have := neg_abs_le N.c₀; have := abs_nonneg N.c₀; have := N.hP
  unfold H; linarith

lemma Cut.hH (hc : N.Cut Z) : N.h + 1 ≤ N.H := by
  have := hc.hZh; have := le_abs_self N.h; have := hc.ZH; linarith

lemma Cut.Z_pos (hc : N.Cut Z) : 2 < Z := by
  have := hc.hZh; have := abs_nonneg N.h; linarith

lemma W₀_ge_ch {r : ℝ} (hr : r ∈ Icc N.h N.H) : N.ch ≤ N.W₀ r := by
  have := N.hqh r hr; have := sq_nonneg N.κ; have := N.xsq_nonneg r; unfold W₀; linarith

lemma Cut.ell_le (hc : N.Cut Z) {t : ℝ} (ht : -Z ≤ t) : ell0 N.h t ≤ 2 * Z := by
  have := hc.hZh; have := le_abs_self N.h; have := abs_nonneg N.h
  unfold ell0
  rcases le_total (N.h - t) 0 with h1 | h1
  · rw [max_eq_right h1]; linarith
  · rw [max_eq_left h1]; linarith

lemma mE_prob (Z : ℝ) : (N.prob Z).mE = 1 / 6 := by
  show min (2 / 3 : ℝ) (1 / 6) = 1 / 6
  norm_num

/-- **The anchored trace** for the low native operator. -/
theorem low_anchored_trace (hc : N.Cut Z) {v : (N.prob Z).S.H} (hv : v ∈ (N.prob Z).S.V)
    {t : ℝ} (ht : -Z ≤ t) (htH : t ≤ N.H) :
    ‖rep v t‖ ^ 2 ≤ N.Ctr * ell0 N.h t * (‖dw v‖ ^ 2 + ‖fn v‖ ^ 2) :=
  anchored_trace hv hc.Lh hc.hH N.hch (fun _ hr => W₀_ge_ch hr) ht htH

/-- **The core bound**: `|G(η, y)| ≤ 6 C_tr √(ℓ(η)ℓ(y))` on `[-Z, H]²`. -/
theorem low_native_core (hc : N.Cut Z) {η y : ℝ} (hη : -Z ≤ η) (hηH : η ≤ N.H) (hy : -Z ≤ y)
    (hyH : y ≤ N.H) : ‖N.green Z η y‖ ≤ 6 * N.Ctr * √(ell0 N.h η * ell0 N.h y) := by
  have := (N.prob Z).kernel_core hc.Lh hc.hH N.hch (fun _ hr => W₀_ge_ch hr) hη hηH hy hyH
  rw [mE_prob] at this
  unfold green Ctr
  calc ‖(N.prob Z).kernel η y‖ ≤ (6 + 4 / N.ch) * √(ell0 N.h η * ell0 N.h y) / (1 / 6) := this
    _ = _ := by ring

/-- `|g_y(y)| ≤ 6 C_tr ℓ(y)`. -/
lemma low_green_at (hc : N.Cut Z) {y : ℝ} (hy : -Z ≤ y) (hyH : y ≤ N.H) :
    ‖rep (((N.prob Z).green y : (N.prob Z).S.V) : (N.prob Z).S.H) y‖ ≤ 6 * N.Ctr * ell0 N.h y := by
  have := ((N.prob Z).green_energy hc.Lh hc.hH N.hch (fun _ hr => W₀_ge_ch hr) hy hyH).1
  rw [mE_prob] at this
  unfold Ctr
  calc _ ≤ (6 + 4 / N.ch) * ell0 N.h y / (1 / 6) := this
    _ = _ := by ring

end LowNative

end ThermoBlowup.SectorGreen
