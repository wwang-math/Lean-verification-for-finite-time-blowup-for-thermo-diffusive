/-
Copyright (c) 2026. All rights reserved.

# Track B, Part 5a: Strip Native Green Function and Lemma `burntransitionv4:scalar`

This file proves Lemma `burntransitionv4:scalar` (paper lines 13250–13262) for the constructed
family (`hF : ColdFamily K K'`), and provides the reusable `StripNative` native Green machinery
valid across the full strip `Re z ≥ -(a/4)`, `‖z‖ ≤ Kz · a²` (used here and in `BurnRows5.lean`
for `burncompactv4:rows`):

1. **`StripNative` (Section 1)**:
   generalizes `SectorGreen.LowNative` from `‖z‖ ≤ a/32` to `Re z ≥ -(a/4)`, `‖z‖ ≤ Kz · a²`
   (`1 ≤ Kz`). Coercivity (`1/6 * W₀ ≤ Re W`) holds with the EXACT same constant `1/6`, so
   `strip_native_core`, `strip_row_energy`, `strip_green_solution`, `strip_local_row`, and
   `strip_window_diag_bound` hold with constants completely independent of `Kz`.
2. **Exact Transition Cold Robin & Cold Gaussian Decay (Section 2)**:
   `transition_cold_robin_and_decay` applies `EvenSol.exists`, `TransitionRiccati.transition_logDeriv_bounds`,
   `fuel_sol_classical_loc`, and `cold_exact_robin_ode` to any fuel resolvent solution whose source
   vanishes on `[0, X₁)` (`1/2 ≤ X < X₁`, `X ≤ 1`), obtaining the exact Robin condition (`δ = 0`,
   `‖Hc‖ ≤ 14 a + 36 √‖z‖`) AND the exact cold decay `‖conjRep ha u y‖ ≤ ‖conjRep ha u X‖` on
   `[0, X]`.
3. **Transition Frame Kernel Master Estimate & Local Frame Bound (Section 3)**:
   `trans_frameQ_master` extends `AgmonFrameK4.frameQ_master` to all `4225 ≤ ‖z‖ ≤ Kz · a²` on
   `(thermalData ha).Good z`, giving `∫ (1 + y)^k m(y) |Q(y)|² dy ≤ C(Kz, k)(1 + x)^{k+4} a^{5/2}`.
   Combined with `AgmonFrameK5.frame_identity`, cold decay on `(0, b]`, strip local bounds on
   `[b, x(Z)]`, and `E(y) ≥ P²/(800(1 + y)²)` on `(x(Z), ∞)`, `trans_conjRep_frame_bound` bounds
   `‖conjRep ha (B_z u) x‖` uniformly for `x ∈ [x(-Z), x(Z)]`.
4. **Lemma `burntransitionv4:scalar` (Section 4, `burntransitionv4_scalar_family`)**:
   complete family theorem for `0 < c_strip ≤ 1/32`, `0 < Astar`, `0 ≤ M`, establishing all five
   displays (`energy-E`, `energy-r` in exact `BasisTrace.IsHS` form, `local-E`, `local-r`,
   `feedback`) together with `‖frameOp‖ ≤ 7/2` and `frameOp_eq_kOp` on
   `Re z ≥ -c_strip * a`, `576 * a ≤ ‖z‖ ≤ 2 * Astar * a ^ 2`.
-/
import ThermoBlowup.BurnRows4a
import ThermoBlowup.TransRed1
import ThermoBlowup.TransitionRiccati
import ThermoBlowup.BurnLowLocal

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal Nat Interval

namespace ThermoBlowup.BurnRows

open AgmonScalar SectorGreen SectorGreen.Robin CutIdent GreenIdent SectorFrame SpecChain

/-! ### Section 1: `StripNative` — native Green function on `Re z ≥ -(a/4), ‖z‖ ≤ Kz · a²` -/

section StripNativeSec

/-- **Native Green data on the wide strip `Re z ≥ -(a/4)`, `‖z‖ ≤ Kz · a²`** (`1 ≤ Kz`). -/
structure StripNative where
  P : ℝ
  c₀ : ℝ
  a : ℝ
  ν : ℝ
  μ : ℝ
  z : ℂ
  Kz : ℝ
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
  hKz : 1 ≤ Kz
  hre : -(a / 4) ≤ z.re
  hzhi : ‖z‖ ≤ Kz * a ^ 2
  hP : 0 < P
  hq : Measurable q
  hq0 : ∀ t, 0 ≤ q t
  hch : 0 < ch
  hqh : ∀ t ∈ Icc h (P - |c₀|), ch ≤ q t
  hcut : 1 / 2 ≤ 1 + (-Zc - c₀) / P
  hqoff : ∀ t, t < -Zc → a ^ 2 / P ^ 2 ≤ q t
  hcθ : 0 < cθ
  hθ : cθ * (a / (4 * P)) ≤ θc.re

namespace StripNative

variable (N : StripNative)

noncomputable def κ : ℝ := N.a / (4 * N.P)
noncomputable def xx (η : ℝ) : ℝ := 1 + (η - N.c₀) / N.P
noncomputable def H : ℝ := N.P - |N.c₀|
noncomputable def W₀ (η : ℝ) : ℝ := N.q η + N.κ ^ 2 + N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2
noncomputable def Wr (η : ℝ) : ℝ :=
  N.q η - (N.μ + N.a / 2) / (N.ν * N.P ^ 2) + N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2)
noncomputable def W (η : ℝ) : ℂ := (N.Wr η : ℂ) + N.z / ((N.ν * N.P ^ 2 : ℝ) : ℂ)
noncomputable def Ctr : ℝ := 6 + 4 / N.ch
noncomputable def b₀ : ℝ := N.a * (1 - N.ν) / (4 * N.ν)

lemma ν_pos : 0 < N.ν := by linarith [N.hν1]
lemma a_pos : 0 < N.a := by linarith [N.ha]
lemma κ_pos : 0 < N.κ := by unfold κ; have := N.a_pos; have := N.hP; positivity
lemma Ctr_pos : 0 < N.Ctr := by unfold Ctr; have := N.hch; positivity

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

lemma measurable_W₀ : Measurable N.W₀ := by
  unfold W₀ xx; exact (N.hq.add_const _).add (by fun_prop)

lemma measurable_W : Measurable N.W := by
  unfold W Wr xx
  exact (Complex.measurable_ofReal.comp ((N.hq.sub_const _).add (by fun_prop))).add_const _

lemma κsq_le_W₀ (η : ℝ) : N.κ ^ 2 ≤ N.W₀ η := by
  have := N.hq0 η; have := N.xsq_nonneg η; unfold W₀; linarith

lemma W₀_pos (η : ℝ) : 0 < N.W₀ η := lt_of_lt_of_le (pow_pos N.κ_pos 2) (N.κsq_le_W₀ η)

/-- **`W₀/6 ≤ Re W`** across the entire wide strip `Re z ≥ -(a/4)`. -/
theorem strip_coerW (η : ℝ) : 1 / 6 * N.W₀ η ≤ ((1 : ℂ) * N.W η).re := by
  rw [one_mul, re_W]
  have hν := N.ν_pos
  have hP2 : 0 < N.P ^ 2 := by have := N.hP; positivity
  have ha := N.ha
  have hq := N.hq0 η
  have hre_div : -(N.a / 4 / (N.ν * N.P ^ 2)) ≤ N.z.re / (N.ν * N.P ^ 2) := by
    rw [neg_div', div_le_div_iff_of_pos_right (by positivity)]
    exact N.hre
  have hx4 : N.a ^ 2 * N.xx η ^ 2 / (4 * N.P ^ 2) ≤
      N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : N.ν ^ 2 ≤ 1 := by nlinarith [N.hν2]
    nlinarith
  have hc : (N.μ + N.a / 2) / N.ν + (N.a / 4) / N.ν ≤ 2 + 3 * N.a / 2 := by
    have h1 : (N.μ + N.a / 2) / N.ν ≤ 2 * (N.μ + N.a / 2) := by
      rw [div_le_iff₀ hν]; have := N.hμ0; have := N.a_pos; nlinarith [N.hν1]
    have h2 : (N.a / 4) / N.ν ≤ 2 * (N.a / 4) := by
      rw [div_le_iff₀ hν]; have := N.a_pos; nlinarith [N.hν1]
    linarith [N.hμ1]
  have e1 : (N.μ + N.a / 2) / (N.ν * N.P ^ 2) + (N.a / 4) / (N.ν * N.P ^ 2) =
      ((N.μ + N.a / 2) / N.ν + (N.a / 4) / N.ν) / N.P ^ 2 := by field_simp
  have hcP : (N.μ + N.a / 2) / (N.ν * N.P ^ 2) + (N.a / 4) / (N.ν * N.P ^ 2) ≤
      (2 + 3 * N.a / 2) / N.P ^ 2 := by
    rw [e1]; exact div_le_div_of_nonneg_right hc hP2.le
  unfold W₀ Wr
  rw [N.κ_sq]
  rcases le_or_gt (-N.Zc) η with hcut | hoff
  · have hx := N.xx_ge_half hcut
    have hx2 : 1 / 4 ≤ N.xx η ^ 2 := by nlinarith
    have hbig : (2 + 3 * N.a / 2) / N.P ^ 2 + N.a ^ 2 / (16 * N.P ^ 2) / 6 ≤
        N.a ^ 2 * N.xx η ^ 2 / (4 * N.P ^ 2) - 1 / 6 * (N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2) := by
      have e : N.a ^ 2 * N.xx η ^ 2 / (4 * N.P ^ 2) - 1 / 6 * (N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2) =
          (N.a ^ 2 * N.xx η ^ 2 / 12) / N.P ^ 2 := by field_simp; ring
      have e' : (2 + 3 * N.a / 2) / N.P ^ 2 + N.a ^ 2 / (16 * N.P ^ 2) / 6 =
          (2 + 3 * N.a / 2 + N.a ^ 2 / 96) / N.P ^ 2 := by field_simp; ring
      rw [e, e']
      apply div_le_div_of_nonneg_right _ hP2.le
      have h1 : N.a ^ 2 / 48 ≤ N.a ^ 2 * N.xx η ^ 2 / 12 := by nlinarith
      have h2 : 2 + 3 * N.a / 2 + N.a ^ 2 / 96 ≤ N.a ^ 2 / 48 := by nlinarith
      linarith
    nlinarith
  · have hqo := N.hqoff η hoff
    have hbig : (2 + 3 * N.a / 2) / N.P ^ 2 + N.a ^ 2 / (16 * N.P ^ 2) / 6 ≤
        5 / 6 * (N.a ^ 2 / N.P ^ 2) := by
      have e' : (2 + 3 * N.a / 2) / N.P ^ 2 + N.a ^ 2 / (16 * N.P ^ 2) / 6 =
          (2 + 3 * N.a / 2 + N.a ^ 2 / 96) / N.P ^ 2 := by field_simp; ring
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

/-- **`|W| ≤ (4 + 32 Kz) W₀`** across `‖z‖ ≤ Kz · a²`. -/
theorem strip_boundW (η : ℝ) : ‖N.W η‖ ≤ (4 + 32 * N.Kz) * N.W₀ η := by
  have hν := N.ν_pos
  have hP2 : 0 < N.P ^ 2 := by have := N.hP; positivity
  have hq := N.hq0 η
  have ha := N.ha
  have hKz := N.hKz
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
    unfold Wr; rw [abs_le]; constructor <;> linarith
  have e4 : N.a ^ 2 * N.xx η ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) ≤ N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) hP2
    have : 1 ≤ 4 * N.ν ^ 2 := by nlinarith [N.hν1]
    nlinarith
  have e3 : (N.μ + N.a / 2) / (N.ν * N.P ^ 2) ≤ 4 * N.κ ^ 2 := by
    have hμa : (N.μ + N.a / 2) / N.ν ≤ 2 + N.a := by
      rw [div_le_iff₀ hν]; have := N.hμ0; have := N.hμ1; have := N.a_pos; nlinarith [N.hν1]
    have e : (N.μ + N.a / 2) / (N.ν * N.P ^ 2) = ((N.μ + N.a / 2) / N.ν) / N.P ^ 2 := by field_simp
    rw [e, N.κ_sq, div_le_iff₀ hP2]
    have hP0 : N.P ≠ 0 := N.hP.ne'
    have : 4 * (N.a ^ 2 / (16 * N.P ^ 2)) * N.P ^ 2 = N.a ^ 2 / 4 := by field_simp; ring
    rw [this]; nlinarith
  have ez : ‖N.z‖ / (N.ν * N.P ^ 2) ≤ 32 * N.Kz * N.κ ^ 2 := by
    have h1z : ‖N.z‖ / (N.ν * N.P ^ 2) ≤ (2 * N.Kz * N.a ^ 2) / N.P ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hν hP2) hP2]
      have h1' : ‖N.z‖ ≤ 2 * N.Kz * N.a ^ 2 * N.ν := by
        have h0 : 0 ≤ N.Kz * N.a ^ 2 := by positivity
        nlinarith [N.hzhi, N.hν1]
      nlinarith [h1', hP2]
    rw [N.κ_sq]
    have e : 32 * N.Kz * (N.a ^ 2 / (16 * N.P ^ 2)) = (2 * N.Kz * N.a ^ 2) / N.P ^ 2 := by
      field_simp; ring
    linarith
  have hxs := N.xsq_nonneg η
  have hκ2 := sq_nonneg N.κ
  unfold W₀; nlinarith

noncomputable def robin (Z : ℝ) : Robin where
  L := -Z
  W₀ := N.W₀
  meas := N.measurable_W₀
  κ₀ := N.κ ^ 2
  pos := pow_pos N.κ_pos 2
  low := N.κsq_le_W₀

noncomputable def prob (Z : ℝ) : Problem where
  S := N.robin Z
  W := N.W
  measW := N.measurable_W
  CW := 4 + 32 * N.Kz
  boundW := N.strip_boundW
  θ := N.θc
  ω := 1
  normω := norm_one
  cω := 2 / 3
  cω_pos := by norm_num
  reω := by norm_num
  cW := 1 / 6
  cW_pos := by norm_num
  coerW := N.strip_coerW
  cθ := N.cθ * N.κ
  cθ_pos := mul_pos N.hcθ N.κ_pos
  coerθ := by rw [one_mul]; exact N.hθ

noncomputable def green (Z η y : ℝ) : ℂ := (N.prob Z).kernel η y

lemma prob_L (Z : ℝ) : (N.prob Z).S.L = -Z := rfl

lemma mE_prob (Z : ℝ) : (N.prob Z).mE = 1 / 6 := by
  show min (2 / 3 : ℝ) (1 / 6) = 1 / 6; norm_num

theorem strip_green_symm (Z : ℝ) {η y : ℝ} (hη : -Z ≤ η) (hy : -Z ≤ y) :
    N.green Z η y = N.green Z y η :=
  (N.prob Z).kernel_symm (by rw [prob_L]; exact hη) (by rw [prob_L]; exact hy)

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

/-- **Core pointwise bound**: `|G_z(η, y)| ≤ 6 C_tr √(ℓ(η)ℓ(y))` (independent of `Kz`). -/
theorem strip_native_core (hc : N.Cut Z) {η y : ℝ} (hη : -Z ≤ η) (hηH : η ≤ N.H) (hy : -Z ≤ y)
    (hyH : y ≤ N.H) : ‖N.green Z η y‖ ≤ 6 * N.Ctr * √(ell0 N.h η * ell0 N.h y) := by
  have := (N.prob Z).kernel_core hc.Lh hc.hH N.hch (fun _ hr => W₀_ge_ch hr) hη hηH hy hyH
  rw [mE_prob] at this
  unfold green Ctr
  calc ‖(N.prob Z).kernel η y‖ ≤ (6 + 4 / N.ch) * √(ell0 N.h η * ell0 N.h y) / (1 / 6) := this
    _ = _ := by ring

/-- **Row energy**: `∫_{-Z}^∞ W₀ |G_z(η, t)|² dt ≤ 36 C_tr ℓ(η)` (independent of `Kz`). -/
theorem strip_row_energy (hc : N.Cut Z) {η : ℝ} (hη : -Z ≤ η) (hηH : η ≤ N.H) :
    IntegrableOn (fun t => N.W₀ t * ‖N.green Z η t‖ ^ 2) (Ioi (-Z)) ∧
      ∫ t in Ioi (-Z), N.W₀ t * ‖N.green Z η t‖ ^ 2 ≤ 36 * N.Ctr * ell0 N.h η := by
  let g : (N.prob Z).S.H := (((N.prob Z).green η : (N.prob Z).S.V) : (N.prob Z).S.H)
  have hgV : g ∈ (N.prob Z).S.V := ((N.prob Z).green η).2
  have hE := ((N.prob Z).green_energy hc.Lh hc.hH N.hch (fun _ hr => W₀_ge_ch hr) hη hηH).2.1
  rw [mE_prob] at hE
  have hae : (fun t => (N.robin Z).W₀ t * ‖(fn g : ℝ → ℂ) t‖ ^ 2) =ᵐ[(N.robin Z).μ₁]
      fun t => N.W₀ t * ‖N.green Z η t‖ ^ 2 := by
    filter_upwards [fn_ae_rep hgV, ae_gt_L (S := N.robin Z)] with t h1 h2
    have h2' : -Z < t := h2
    have hk : ‖N.green Z η t‖ = ‖rep g t‖ := by
      rw [N.strip_green_symm Z hη h2'.le]
      show ‖(N.prob Z).kernel t η‖ = _
      rw [Problem.kernel, Complex.norm_conj]
    have h1' : ‖(fn g : ℝ → ℂ) t‖ = ‖rep g t‖ := congrArg norm h1
    rw [hk]
    exact congrArg (fun r => N.W₀ t * r ^ 2) h1'
  have hint : Integrable (fun t => (N.robin Z).W₀ t * ‖(fn g : ℝ → ℂ) t‖ ^ 2) (N.robin Z).μ₁ := by
    have hsq : Integrable (fun t => ‖(fn g : ℝ → ℂ) t‖ ^ 2) (N.robin Z).μ₂ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    have := (integrable_μ₂_iff _).mp hsq
    simpa only [smul_eq_mul] using this
  refine ⟨hint.congr hae, ?_⟩
  have hnorm := norm_sq_μ₂ (fn g)
  have e : ∫ t in Ioi (-Z), N.W₀ t * ‖N.green Z η t‖ ^ 2 = ‖fn g‖ ^ 2 := by
    rw [hnorm]; exact (integral_congr_ae hae).symm
  rw [e]
  have hdw := sq_nonneg ‖dw g‖
  have : (6 + 4 / N.ch) * ell0 N.h η / (1 / 6) ^ 2 = 36 * N.Ctr * ell0 N.h η := by
    unfold StripNative.Ctr; ring
  linarith

/-- **Green identity** for `StripNative`. -/
theorem strip_green_solution (N : StripNative) {Z : ℝ} {R DR Wc s : ℝ → ℂ} {θ' : ℂ}
    (hR2 : MemLp R 2 (N.robin Z).μ₂) (hDR2 : MemLp DR 2 (N.robin Z).μ₁)
    (hftc : ∀ t, -Z ≤ t → R t = R (-Z) + ∫ r in (-Z)..t, DR r)
    (hflux : ∀ t, -Z ≤ t → DR t = DR (-Z) + ∫ r in (-Z)..t, (Wc r * R r - s r))
    (hloc : ∀ t, -Z ≤ t → IntervalIntegrable (fun r => Wc r * R r - s r) volume (-Z) t)
    (hrobin : DR (-Z) = θ' * R (-Z)) (hs : MemLp s 2 (N.robin Z).μ₁)
    (hf : MemLp (fun t => (N.W t - Wc t) * R t) 2 (N.robin Z).μ₁) {η : ℝ} (hη : -Z ≤ η) :
    R η - ∫ t in Ioi (-Z), N.green Z η t * s t =
      (∫ t in Ioi (-Z), N.green Z η t * ((N.W t - Wc t) * R t)) +
        (N.θc - θ') * R (-Z) * N.green Z η (-Z) := by
  let p : (N.robin Z).H := trip (hDR2.toLp _) (hR2.toLp _) (R (-Z))
  have hrep : ∀ t, -Z ≤ t → rep p t = R t := by
    intro t ht
    rw [rep, dw_mk, bv_mk, intervalIntegral_congr_μ₁ hDR2.coeFn_toLp le_rfl ht]
    exact (hftc t ht).symm
  have hpV : p ∈ (N.robin Z).V := by
    refine mem_V_of_ae ?_
    have h1 : ((fn p : Lp ℂ 2 (N.robin Z).μ₂) : ℝ → ℂ) =ᵐ[(N.robin Z).μ₁] R := by
      rw [fn_mk]; exact μ₁_ac.ae_le hR2.coeFn_toLp
    filter_upwards [h1, ae_gt_L (S := N.robin Z)] with t ht1 ht3
    rw [ht1, hrep t ht3.le]
  let f : ℝ → ℂ := fun t => s t + (N.W t - Wc t) * R t
  have hfL : MemLp f 2 (N.robin Z).μ₁ := hs.add hf
  have hint_eq : ∀ t, -Z ≤ t →
      ∫ r in (-Z)..t, ((N.prob Z).W r * rep p r - f r) = ∫ r in (-Z)..t, (Wc r * R r - s r) :=
    fun t ht => intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le ht] at hr; rw [hrep r hr.1]
      show N.W r * R r - (s r + (N.W r - Wc r) * R r) = Wc r * R r - s r; ring
  have hw := weak_of_strong_robin (N.prob Z) hpV (Dp := DR) (f := f) (θ' := θ')
    hDR2.coeFn_toLp
    (fun t ht => by
      show DR t = DR (-Z) + ∫ r in (-Z)..t, ((N.prob Z).W r * rep p r - f r)
      rw [hint_eq t ht]; exact hflux t ht)
    (fun t ht => by
      refine (hloc t ht).congr fun r hr => ?_
      rw [uIoc_of_le ht] at hr
      show Wc r * R r - s r = (N.prob Z).W r * rep p r - f r
      rw [hrep r hr.1.le]
      show Wc r * R r - s r = N.W r * R r - (s r + (N.W r - Wc r) * R r); ring)
    hrobin hfL
  have hk := kernel_rep_gen (N.prob Z) (p := p) (f := f)
    (c₁ := 0) (c₂ := ((N.prob Z).θ - θ') * @bv (N.prob Z).S p) (y₀ := (N.prob Z).S.L) le_rfl
    (fun v hv => by rw [hw v hv]; ring) hη hpV
  have hrep' : @rep (N.prob Z).S p η = R η := hrep η hη
  rw [hrep'] at hk
  have hbv : @bv (N.prob Z).S p = R (-Z) := rfl
  have hrow := memLp_kernel_row (N.prob Z) hη
  have i1 : Integrable (fun t => (N.prob Z).kernel η t * s t) (N.prob Z).S.μ₁ :=
    hrow.integrable_mul hs
  have i2 : Integrable (fun t => (N.prob Z).kernel η t * ((N.W t - Wc t) * R t))
      (N.prob Z).S.μ₁ := hrow.integrable_mul hf
  have hsplit : ∫ t, (N.prob Z).kernel η t * f t ∂(N.prob Z).S.μ₁ =
      (∫ t, (N.prob Z).kernel η t * s t ∂(N.prob Z).S.μ₁) +
        ∫ t, (N.prob Z).kernel η t * ((N.W t - Wc t) * R t) ∂(N.prob Z).S.μ₁ := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_); dsimp only [f]; ring
  rw [hsplit] at hk
  change R η - ∫ t, (N.prob Z).kernel η t * s t ∂(N.prob Z).S.μ₁ =
    (∫ t, (N.prob Z).kernel η t * ((N.W t - Wc t) * R t) ∂(N.prob Z).S.μ₁) +
      ((N.prob Z).θ - θ') * R (-Z) * (N.prob Z).kernel η (N.prob Z).S.L
  rw [hk, hbv]; ring

end StripNative

/-! ### Native transform, local row, and window diagonal bound for `StripNative` -/

variable {a : ℝ}
local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

noncomputable def stripWEta (ha : 0 < a) (ν : ℝ) (N : StripNative) (u : 𝓗) (η : ℝ) : ℂ :=
  flatW ha ν u (N.xx η)

noncomputable def stripDEta (ha : 0 < a) (ν : ℝ) (N : StripNative) (u : 𝓗) (η : ℝ) : ℂ :=
  flatD ha ν u (N.xx η) / N.P

noncomputable def stripFEta (a ν : ℝ) (N : StripNative) (G₀ : ℝ → ℂ) (η : ℝ) : ℂ :=
  (Real.exp (-(gβ a ν * N.xx η ^ 2)) : ℂ) * G₀ (N.xx η) / ((ν * N.P ^ 2 : ℝ) : ℂ)

lemma strip_continuous_xx (N : StripNative) : Continuous N.xx := by unfold StripNative.xx; fun_prop

lemma strip_cut_xx_ge {N : StripNative} {Z : ℝ} (hc : N.Cut Z) : 1 / 2 ≤ N.xx (-Z) := by
  have h1 := hc.hZP; have h2 := le_abs_self N.c₀; have hP := N.hP
  have : -(1 / 2 : ℝ) ≤ (-Z - N.c₀) / N.P := by rw [le_div_iff₀ hP]; linarith
  unfold StripNative.xx; linarith

lemma strip_gauge_le {N : StripNative} {Z : ℝ} (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P)
    {η t : ℝ} (hη : η ∈ Icc (-Z) Z) (ht : -Z ≤ t) :
    N.b₀ * (N.xx η ^ 2 - N.xx t ^ 2) ≤ 1 := by
  have hP := N.hP; have hν0 := N.ν_pos; have ha0 := N.a_pos
  have hxc := strip_cut_xx_ge hc
  have hb0 : 0 ≤ N.b₀ := by
    unfold StripNative.b₀; have := N.hν2; apply div_nonneg _ (by positivity); nlinarith
  have hb4 : N.b₀ ≤ N.a / 4 := by
    unfold StripNative.b₀; rw [div_le_iff₀ (by positivity)]; have := N.hν1; nlinarith
  have hxt : 1 / 2 ≤ N.xx t := hxc.trans (N.xx_mono ht)
  have hxη : 1 / 2 ≤ N.xx η := hxc.trans (N.xx_mono hη.1)
  rcases le_or_gt η t with hηt | hηt
  · have := N.xx_mono hηt
    have : N.xx η ^ 2 - N.xx t ^ 2 ≤ 0 := by nlinarith
    nlinarith
  · have hd : N.xx η - N.xx t = (η - t) / N.P := by unfold StripNative.xx; ring
    have hd1 : (η - t) / N.P ≤ 2 * Z / N.P :=
      div_le_div_of_nonneg_right (by linarith [hη.2]) hP.le
    have hs : N.xx η ≤ 3 / 2 := by
      have h1 := hc.hZP; have h2 := neg_abs_le N.c₀
      have : (η - N.c₀) / N.P ≤ 1 / 2 := by rw [div_le_iff₀ hP]; linarith [hη.2]
      unfold StripNative.xx; linarith
    have htη : N.xx t ≤ N.xx η := N.xx_mono hηt.le
    have hZ0 : 0 ≤ Z := by have := hc.Z_pos; linarith
    have hsq : N.xx η ^ 2 - N.xx t ^ 2 ≤ 3 * (2 * Z / N.P) := by
      have e : N.xx η ^ 2 - N.xx t ^ 2 = (N.xx η - N.xx t) * (N.xx η + N.xx t) := by ring
      rw [e]
      calc (N.xx η - N.xx t) * (N.xx η + N.xx t) ≤ (2 * Z / N.P) * 3 :=
            mul_le_mul (by rw [hd]; exact hd1) (by linarith) (by linarith) (by positivity)
        _ = 3 * (2 * Z / N.P) := by ring
    have hfin : N.a / 4 * (3 * (2 * Z / N.P)) ≤ 1 := by
      have e : N.a / 4 * (3 * (2 * Z / N.P)) = 3 / 4 * (2 * N.a * Z / N.P) := by ring
      rw [e]
      have : 2 * N.a * Z / N.P ≤ 1 := by rw [div_le_one hP]; exact haZ
      nlinarith
    have hpos : 0 ≤ N.xx η ^ 2 - N.xx t ^ 2 := by nlinarith
    exact (mul_le_mul hb4 hsq hpos (by positivity)).trans hfin

lemma strip_gauge_exp_le {N : StripNative} {Z : ℝ} (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P)
    {η t : ℝ} (hη : η ∈ Icc (-Z) Z) (ht : -Z ≤ t) :
    Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx t ^ 2)) ≤ Real.exp 1 :=
  Real.exp_le_exp.mpr (strip_gauge_le hc haZ hη ht)

lemma strip_conjRep_eq {N : StripNative} (ha : 0 < a) {ν : ℝ} (hNa : N.a = a) (hNν : N.ν = ν)
    (u : 𝓗) (η : ℝ) :
    conjRep ha u (N.xx η) = (Real.exp (N.b₀ * N.xx η ^ 2) : ℂ) * stripWEta ha ν N u η := by
  have hν0 : N.ν ≠ 0 := N.ν_pos.ne'
  unfold conjRep stripWEta flatW
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  unfold StripNative.b₀ gβ
  rw [← hNa, ← hNν]; field_simp; ring

lemma strip_norm_fEta {N : StripNative} {ν : ℝ} (hν0 : 0 < ν) (G₀ : ℝ → ℂ) (t : ℝ) :
    ‖stripFEta a ν N G₀ t‖ = Real.exp (-(gβ a ν * N.xx t ^ 2)) * ‖G₀ (N.xx t)‖ / (ν * N.P ^ 2) := by
  have hP := N.hP
  unfold stripFEta
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma strip_memLp_dEta {N : StripNative} {Z : ℝ} (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1)
    (u : ouDomain ha) (hb : 0 ≤ N.xx (-Z)) :
    MemLp (stripDEta ha ν N (u : 𝓗)) 2 (N.robin Z).μ₁ := by
  change MemLp _ 2 (volume.restrict (Ioi (-Z)))
  have hcont : ContinuousOn (stripDEta ha ν N (u : 𝓗)) (Ici (-Z)) :=
    ((continuousOn_flatD ha u).comp (strip_continuous_xx N).continuousOn
      (fun _ hη => hb.trans (N.xx_mono hη))).div_const _
  have hmeas : AEStronglyMeasurable (stripDEta ha ν N (u : 𝓗)) (volume.restrict (Ioi (-Z))) :=
    (hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  let Hx : ℝ → ℝ := fun x => (2 * ‖conjRepD ha u x‖ ^ 2 +
    8 * gb₀ a ν ^ 2 * (x ^ 2 * ‖conjRep ha u x‖ ^ 2)) / N.P ^ 2
  have h1 : IntegrableOn Hx (Ioi (N.xx (-Z))) :=
    IntegrableOn.mono_set ((((integrableOn_conjRepD_sq ha u).const_mul 2).add
      ((integrableOn_sq_mul_conjRep_sq ha u).const_mul (8 * gb₀ a ν ^ 2))).div_const _)
      (Ioi_subset_Ioi hb)
  have h2 : IntegrableOn (fun η => Hx (N.xx η)) (Ioi (-Z)) :=
    (integrableOn_xOf_Ioi_iff Hx N.hP N.c₀ (-Z)).mpr h1
  refine Integrable.mono' h2 (hmeas.norm.pow 2) (ae_of_all _ fun η => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [stripDEta, Hx, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos N.hP, div_pow]
  exact div_le_div_of_nonneg_right (norm_flatD_sq_le ha hν0 hν2 _ _) (by positivity)

lemma strip_memLp_wEta {N : StripNative} {Z : ℝ} (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1)
    {V : ℝ → ℝ} {K : ℝ} (hK : ∀ x, |V x| ≤ K)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - V (N.xx η)) / (ν * N.P ^ 2))
    (u : ouDomain ha) (hb : 0 ≤ N.xx (-Z)) :
    MemLp (stripWEta ha ν N (u : 𝓗)) 2 (N.robin Z).μ₂ := by
  have hcont : ContinuousOn (stripWEta ha ν N (u : 𝓗)) (Ici (-Z)) :=
    (continuousOn_flatW ha u).comp (strip_continuous_xx N).continuousOn
      (fun _ hη => hb.trans (N.xx_mono hη))
  have hmeas₁ : AEStronglyMeasurable (stripWEta ha ν N (u : 𝓗)) (volume.restrict (Ioi (-Z))) :=
    (hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (stripWEta ha ν N (u : 𝓗)) (N.robin Z).μ₂ :=
    hmeas₁.mono_ac μ₂_ac
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  rw [integrable_μ₂_iff]
  change Integrable _ (volume.restrict (Ioi (-Z)))
  let C₀ : ℝ := (|N.μ| + K) / (ν * N.P ^ 2) + N.κ ^ 2
  let C₁ : ℝ := N.a ^ 2 / N.P ^ 2
  let Gx : ℝ → ℝ := fun x => (C₀ + C₁ * x ^ 2) * ‖conjRep ha u x‖ ^ 2
  have h1 : IntegrableOn Gx (Ioi (N.xx (-Z))) := by
    have := ((integrableOn_conjRep_sq ha u).const_mul C₀).add
      ((integrableOn_sq_mul_conjRep_sq ha u).const_mul C₁)
    refine IntegrableOn.mono_set (IntegrableOn.congr_fun this (fun x _ => ?_) measurableSet_Ioi)
      (Ioi_subset_Ioi hb)
    simp only [Gx, Pi.add_apply]; ring
  have h2 : IntegrableOn (fun η => Gx (N.xx η)) (Ioi (-Z)) :=
    (integrableOn_xOf_Ioi_iff Gx N.hP N.c₀ (-Z)).mpr h1
  refine Integrable.mono' h2 ((N.measurable_W₀.aestronglyMeasurable).smul (hmeas₁.norm.pow 2)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun η hη => ?_)
  have hW0 : 0 < N.W₀ η := (N.robin Z).W₀_pos η
  change ‖N.W₀ η • ‖stripWEta ha ν N (u : 𝓗) η‖ ^ 2‖ ≤ Gx (N.xx η)
  rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hqle : N.q η ≤ (|N.μ| + K) / (ν * N.P ^ 2) := by
    rw [hq η (le_of_lt hη)]
    have hP2 : 0 < ν * N.P ^ 2 := by have := N.hP; positivity
    refine div_le_div_of_nonneg_right ?_ hP2.le
    have := hK (N.xx η); have := le_abs_self N.μ; have := neg_abs_le (V (N.xx η))
    linarith
  have hW : N.W₀ η ≤ C₀ + C₁ * N.xx η ^ 2 := by
    simp only [StripNative.W₀, C₀, C₁]
    have : N.a ^ 2 * N.xx η ^ 2 / N.P ^ 2 = N.a ^ 2 / N.P ^ 2 * N.xx η ^ 2 := by ring
    linarith
  exact mul_le_mul hW (norm_flatW_sq_le ha hν0 hν2 (u : 𝓗) (N.xx η)) (sq_nonneg _) (by linarith)

lemma strip_memLp_fEta {N : StripNative} {Z : ℝ} (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν ≤ 1)
    {G₀ : ℝ → ℂ} (hG₀ : Measurable G₀) (hG2 : MemLp G₀ 2 (ouMeasure a)) (hb : 0 ≤ N.xx (-Z)) :
    MemLp (stripFEta a ν N G₀) 2 (N.robin Z).μ₁ := by
  change MemLp _ 2 (volume.restrict (Ioi (-Z)))
  have hmeas : AEStronglyMeasurable (stripFEta a ν N G₀) (volume.restrict (Ioi (-Z))) := by
    unfold stripFEta
    exact ((((by fun_prop : Continuous fun x : ℝ => ((Real.exp (-(gβ a ν * x ^ 2)) : ℝ) : ℂ)).comp
      (strip_continuous_xx N)).measurable.mul (hG₀.comp (strip_continuous_xx N).measurable)).div_const
      _).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hG2' := (memLp_two_iff_integrable_sq_norm hG2.aestronglyMeasurable).mp hG2
  let Jx : ℝ → ℝ := fun x => ouW a x * ‖G₀ x‖ ^ 2 / (ν * N.P ^ 2) ^ 2
  have h1 : IntegrableOn Jx (Ioi (N.xx (-Z))) :=
    IntegrableOn.mono_set ((integrableOn_ouW_mul ha hG2').div_const _) (Ioi_subset_Ioi hb)
  have h2 : IntegrableOn (fun η => Jx (N.xx η)) (Ioi (-Z)) :=
    (integrableOn_xOf_Ioi_iff Jx N.hP N.c₀ (-Z)).mpr h1
  refine Integrable.mono' h2 (hmeas.norm.pow 2) (ae_of_all _ fun η => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), strip_norm_fEta hν0 G₀ η]
  have hexp : Real.exp (-(gβ a ν * N.xx η ^ 2)) ^ 2 ≤ ouW a (N.xx η) := by
    rw [sq, ← Real.exp_add, ouW]
    refine Real.exp_le_exp.mpr ?_
    have := gβ_ge ha hν0 hν2; have := sq_nonneg (N.xx η); nlinarith
  dsimp only [Jx]; rw [div_pow, mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (sq_nonneg _)) (by positivity)

lemma strip_wEta_ftc {N : StripNative} {Z : ℝ} (ha : 0 < a) {ν : ℝ} (u : ouDomain ha)
    (hb : 0 ≤ N.xx (-Z)) {η : ℝ} (hη : -Z ≤ η) :
    stripWEta ha ν N (u : 𝓗) η =
      stripWEta ha ν N (u : 𝓗) (-Z) + ∫ t in (-Z)..η, stripDEta ha ν N (u : 𝓗) t := by
  have h1 := intervalIntegral_xOf (fun x => flatD ha ν (u : 𝓗) x / N.P) N.hP N.c₀ (-Z) η
  have h2 : ∫ t in (-Z)..η, stripDEta ha ν N (u : 𝓗) t =
      ∫ t in (-Z)..η, flatD ha ν (u : 𝓗) (xOf N.P N.c₀ t) / N.P := rfl
  rw [h2, h1, intervalIntegral.integral_div, real_smul_div_cancel N.hP.ne']
  exact flatW_ftc ha u hb (N.xx_mono hη)

lemma strip_dEta_flux (N : StripNative) {Z : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)
    (hNa : N.a = a) (hNν : N.ν = ν)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - V (N.xx η)) / (ν * N.P ^ 2))
    (hb : 0 ≤ N.xx (-Z)) (u : ouDomain ha) {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : N.z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) {η : ℝ} (hη : -Z ≤ η) :
    IntervalIntegrable (fun r => N.W r * stripWEta ha ν N (u : 𝓗) r - stripFEta a ν N G₀ r) volume (-Z) η ∧
      stripDEta ha ν N (u : 𝓗) η = stripDEta ha ν N (u : 𝓗) (-Z) +
        ∫ r in (-Z)..η, (N.W r * stripWEta ha ν N (u : 𝓗) r - stripFEta a ν N G₀ r) := by
  obtain ⟨hint, hflux⟩ := flat_flux ha hν1 hν2 V hV hK0 hK u heq hG hb (N.xx_mono hη)
  have hW_eq : ∀ r, -Z ≤ r → N.W r = cpot a ν V N.z (N.xx r) / ((ν * N.P ^ 2 : ℝ) : ℂ) := by
    intro r hr
    have hqr := hq r hr
    have hνc : (N.ν : ℂ) ≠ 0 := by exact_mod_cast N.ν_pos.ne'
    have hPc : (N.P : ℂ) ≠ 0 := by exact_mod_cast N.hP.ne'
    simp only [StripNative.W, StripNative.Wr, cpot, hqr, ← hNa, ← hNν]
    push_cast; field_simp; ring
  have hpt : ∀ r, -Z ≤ r → N.W r * stripWEta ha ν N (u : 𝓗) r - stripFEta a ν N G₀ r =
      (cpot a ν V N.z (xOf N.P N.c₀ r) * flatW ha ν (u : 𝓗) (xOf N.P N.c₀ r) -
        (Real.exp (-(gβ a ν * xOf N.P N.c₀ r ^ 2)) : ℂ) * G₀ (xOf N.P N.c₀ r)) /
        ((ν * N.P ^ 2 : ℝ) : ℂ) := fun r hr => by
    rw [hW_eq r hr]; simp only [stripWEta, stripFEta]
    rw [show N.xx r = xOf N.P N.c₀ r from rfl]; ring
  have hint' := (intervalIntegrable_xOf (F := fun x => cpot a ν V N.z x * flatW ha ν (u : 𝓗) x -
    (Real.exp (-(gβ a ν * x ^ 2)) : ℂ) * G₀ x) N.hP N.c₀ (-Z) η hint).div_const
    (((ν * N.P ^ 2 : ℝ) : ℂ))
  refine ⟨hint'.congr (fun r hr => by rw [uIoc_of_le hη] at hr; exact (hpt r hr.1.le).symm), ?_⟩
  have hcv := intervalIntegral_xOf (fun x => cpot a ν V N.z x * flatW ha ν (u : 𝓗) x -
      (Real.exp (-(gβ a ν * x ^ 2)) : ℂ) * G₀ x) N.hP N.c₀ (-Z) η
  have hfl : ∫ x in xOf N.P N.c₀ (-Z)..xOf N.P N.c₀ η, (cpot a ν V N.z x * flatW ha ν (u : 𝓗) x -
      (Real.exp (-(gβ a ν * x ^ 2)) : ℂ) * G₀ x) =
      (ν : ℂ) * flatD ha ν (u : 𝓗) (N.xx η) - (ν : ℂ) * flatD ha ν (u : 𝓗) (N.xx (-Z)) :=
    hflux.symm
  have hcongr : ∫ r in (-Z)..η, (N.W r * stripWEta ha ν N (u : 𝓗) r - stripFEta a ν N G₀ r) =
      ∫ r in (-Z)..η, (cpot a ν V N.z (xOf N.P N.c₀ r) * flatW ha ν (u : 𝓗) (xOf N.P N.c₀ r) -
        (Real.exp (-(gβ a ν * xOf N.P N.c₀ r ^ 2)) : ℂ) * G₀ (xOf N.P N.c₀ r)) /
          ((ν * N.P ^ 2 : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun r hr => by rw [uIcc_of_le hη] at hr; exact hpt r hr.1
  rw [hcongr, intervalIntegral.integral_div, hcv, hfl]
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast (show ν ≠ 0 by linarith)
  have hP : (N.P : ℂ) ≠ 0 := by exact_mod_cast N.hP.ne'
  simp only [stripDEta, Complex.real_smul]; push_cast; field_simp; ring

lemma strip_robin_theta {N : StripNative} (ha : 0 < a) {ν : ℝ} (u : 𝓗) {Z : ℝ} {Hc : ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hrob : ‖ouRepD ha u (N.xx (-Z)) - Hc * ouRep ha u (N.xx (-Z))‖ ≤
      δ * ‖ouRep ha u (N.xx (-Z))‖) (hxc : 0 ≤ N.xx (-Z)) (hβ : 0 ≤ gβ a ν) :
    ∃ θ' : ℂ, stripDEta ha ν N u (-Z) = θ' * stripWEta ha ν N u (-Z) ∧
      ‖θ'‖ ≤ (‖Hc‖ + δ + 2 * gβ a ν * N.xx (-Z)) / N.P := by
  have hP := N.hP
  let xc := N.xx (-Z)
  have hB : 0 ≤ (‖Hc‖ + δ + 2 * gβ a ν * xc) / N.P := by positivity
  by_cases h0 : ouRep ha u xc = 0
  · have hD : ouRepD ha u xc = 0 := by
      rw [h0, mul_zero, sub_zero, norm_zero, mul_zero] at hrob
      exact norm_le_zero_iff.mp hrob
    refine ⟨0, ?_, by rw [norm_zero]; exact hB⟩
    unfold stripDEta flatD
    rw [show N.xx (-Z) = xc from rfl, hD, h0, mul_zero, sub_zero, mul_zero, zero_div, zero_mul]
  · refine ⟨(ouRepD ha u xc / ouRep ha u xc - ((2 * gβ a ν * xc : ℝ) : ℂ)) / (N.P : ℂ), ?_, ?_⟩
    · unfold stripDEta flatD stripWEta flatW
      have hPc : (N.P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
      rw [show N.xx (-Z) = xc from rfl]
      push_cast; field_simp [h0, hPc]
    · have hD : ‖ouRepD ha u xc‖ ≤ (‖Hc‖ + δ) * ‖ouRep ha u xc‖ := by
        have h1 := norm_sub_norm_le (ouRepD ha u xc) (Hc * ouRep ha u xc)
        rw [norm_mul] at h1; nlinarith
      have hpos : 0 < ‖ouRep ha u xc‖ := norm_pos_iff.mpr h0
      have hq : ‖ouRepD ha u xc / ouRep ha u xc‖ ≤ ‖Hc‖ + δ := by
        rw [norm_div, div_le_iff₀ hpos]; exact hD
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP]
      refine div_le_div_of_nonneg_right ?_ hP.le
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith

lemma strip_source_energy {N : StripNative} (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν)
    (hNa : N.a = a) (hNν : N.ν = ν) {Z : ℝ} (hxc : 0 ≤ N.xx (-Z)) {E : ℝ → ℝ}
    (hq : ∀ η, -Z ≤ η → N.q η = E (N.xx η) / (ν * N.P ^ 2))
    {G₀ H₀ : ℝ → ℂ} (hG₀m : Measurable G₀) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hGH : ∀ x, N.xx (-Z) ≤ x → ‖G₀ x‖ ^ 2 ≤ Λ * E x * ‖H₀ x‖ ^ 2)
    (hHi : IntegrableOn (fun x => ouW a x * ‖H₀ x‖ ^ 2) (Ioi 0)) :
    IntegrableOn (fun t => (Real.exp (N.b₀ * N.xx t ^ 2) * ‖stripFEta a ν N G₀ t‖) ^ 2 / N.W₀ t)
        (Ioi (-Z)) ∧
      ∫ t in Ioi (-Z), (Real.exp (N.b₀ * N.xx t ^ 2) * ‖stripFEta a ν N G₀ t‖) ^ 2 / N.W₀ t ≤
        Λ / (ν * N.P) * ∫ x in Ioi 0, ouW a x * ‖H₀ x‖ ^ 2 := by
  have hP := N.hP
  let Fx : ℝ → ℝ := fun x => ouW a x * ‖H₀ x‖ ^ 2
  have hxx : N.xx = xOf N.P N.c₀ := rfl
  have hpt : ∀ t, -Z < t → (Real.exp (N.b₀ * N.xx t ^ 2) * ‖stripFEta a ν N G₀ t‖) ^ 2 / N.W₀ t ≤
      Λ / (ν * N.P ^ 2) * Fx (N.xx t) := by
    intro t ht
    let x := N.xx t
    have hx : N.xx (-Z) ≤ x := N.xx_mono ht.le
    have hW := N.W₀_pos t
    have hexp : (Real.exp (N.b₀ * x ^ 2) * Real.exp (-(gβ a ν * x ^ 2))) ^ 2 = ouW a x := by
      rw [← Real.exp_add, sq, ← Real.exp_add]; unfold ouW; congr 1
      unfold StripNative.b₀ gβ; rw [hNa, hNν]; field_simp; ring
    have hE : E x = N.q t * (ν * N.P ^ 2) := by
      dsimp only [x]; rw [hq t ht.le]; field_simp
    have hqW : N.q t ≤ N.W₀ t := by
      unfold StripNative.W₀; have := sq_nonneg N.κ; have := N.xsq_nonneg t; linarith
    have hq0 := N.hq0 t
    have hG2 : ‖G₀ x‖ ^ 2 ≤ Λ * (N.q t * (ν * N.P ^ 2)) * ‖H₀ x‖ ^ 2 := by
      rw [← hE]; exact hGH x hx
    rw [strip_norm_fEta hν0 G₀ t]
    have e1 : (Real.exp (N.b₀ * x ^ 2) * (Real.exp (-(gβ a ν * x ^ 2)) * ‖G₀ x‖ / (ν * N.P ^ 2))) ^ 2
        / N.W₀ t = (Real.exp (N.b₀ * x ^ 2) * Real.exp (-(gβ a ν * x ^ 2))) ^ 2 * ‖G₀ x‖ ^ 2 /
          (ν * N.P ^ 2) ^ 2 / N.W₀ t := by ring
    change _ ≤ _; rw [e1, hexp]
    have hw0 := (ouW_pos a x).le
    have hνP : 0 < ν * N.P ^ 2 := by positivity
    calc ouW a x * ‖G₀ x‖ ^ 2 / (ν * N.P ^ 2) ^ 2 / N.W₀ t
        ≤ ouW a x * (Λ * (N.q t * (ν * N.P ^ 2)) * ‖H₀ x‖ ^ 2) / (ν * N.P ^ 2) ^ 2 / N.W₀ t := by
          gcongr
      _ = Λ / (ν * N.P ^ 2) * Fx x * (N.q t / N.W₀ t) := by dsimp only [Fx]; field_simp
      _ ≤ Λ / (ν * N.P ^ 2) * Fx x * 1 :=
          mul_le_mul_of_nonneg_left (by rw [div_le_one hW]; exact hqW) (by dsimp only [Fx]; positivity)
      _ = Λ / (ν * N.P ^ 2) * Fx x := mul_one _
  have hFxI : IntegrableOn Fx (Ioi (N.xx (-Z))) := hHi.mono_set (Ioi_subset_Ioi hxc)
  have hFI : IntegrableOn (fun t => Fx (N.xx t)) (Ioi (-Z)) := by
    rw [hxx]; exact (integrableOn_xOf_Ioi_iff Fx hP N.c₀ (-Z)).mpr hFxI
  have hmeas : AEStronglyMeasurable
      (fun t => (Real.exp (N.b₀ * N.xx t ^ 2) * ‖stripFEta a ν N G₀ t‖) ^ 2 / N.W₀ t)
      (volume.restrict (Ioi (-Z))) := by
    have hf : Measurable (stripFEta a ν N G₀) := by
      unfold stripFEta
      exact (((by fun_prop : Continuous fun x : ℝ => ((Real.exp (-(gβ a ν * x ^ 2)) : ℝ) : ℂ)).comp
        (strip_continuous_xx N)).measurable.mul (hG₀m.comp (strip_continuous_xx N).measurable)).div_const _
    have h1 : Measurable fun t => Real.exp (N.b₀ * N.xx t ^ 2) :=
      (Real.continuous_exp.comp (continuous_const.mul ((strip_continuous_xx N).pow 2))).measurable
    exact (((h1.mul hf.norm).pow_const 2).div N.measurable_W₀).aestronglyMeasurable
  have hI : IntegrableOn
      (fun t => (Real.exp (N.b₀ * N.xx t ^ 2) * ‖stripFEta a ν N G₀ t‖) ^ 2 / N.W₀ t) (Ioi (-Z)) := by
    refine Integrable.mono' (hFI.const_mul (Λ / (ν * N.P ^ 2))) hmeas
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (N.W₀_pos t).le)]
    exact hpt t ht
  refine ⟨hI, ?_⟩
  have hFx0 : ∀ x, 0 ≤ Fx x := fun x => by dsimp only [Fx]; have := (ouW_pos a x).le; positivity
  calc ∫ t in Ioi (-Z), (Real.exp (N.b₀ * N.xx t ^ 2) * ‖stripFEta a ν N G₀ t‖) ^ 2 / N.W₀ t
      ≤ ∫ t in Ioi (-Z), Λ / (ν * N.P ^ 2) * Fx (N.xx t) :=
        setIntegral_mono_on hI (hFI.const_mul _) measurableSet_Ioi hpt
    _ = Λ / (ν * N.P ^ 2) * (N.P * ∫ x in Ioi (N.xx (-Z)), Fx x) := by
        rw [integral_const_mul]; congr 1
        have e := integral_xOf_Ioi Fx hP N.c₀ (-Z); rw [smul_eq_mul] at e; rw [hxx]; exact e
    _ ≤ Λ / (ν * N.P ^ 2) * (N.P * ∫ x in Ioi 0, Fx x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hHi (ae_of_all _ hFx0) (Eventually.of_forall (Ioi_subset_Ioi hxc)))
          hP.le) (by positivity)
    _ = Λ / (ν * N.P) * ∫ x in Ioi 0, Fx x := by field_simp

/-- **Solution-level local row on `StripNative`**:
abstract Robin hypothesis `‖ouRepD u (x(-Z)) - Hc * ouRep u (x(-Z))‖ ≤ δ * ‖ouRep u (x(-Z))‖`. -/
theorem strip_local_row (N : StripNative) (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hNa : N.a = a) (hNν : N.ν = ν) {Vm : Mult} {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = N.μ - E x)
    {Z : ℝ} (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P)
    (hq : ∀ η, -Z ≤ η → N.q η = E (N.xx η) / (ν * N.P ^ 2))
    (u : ouDomain ha) {g : 𝓗} {G₀ H₀ : ℝ → ℂ}
    (heq : N.z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) (hG₀m : Measurable G₀)
    {Hc : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hrob : ‖ouRepD ha (u : 𝓗) (N.xx (-Z)) - Hc * ouRep ha (u : 𝓗) (N.xx (-Z))‖ ≤
      δ * ‖ouRep ha (u : 𝓗) (N.xx (-Z))‖)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hGH : ∀ x, N.xx (-Z) ≤ x → ‖G₀ x‖ ^ 2 ≤ Λ * E x * ‖H₀ x‖ ^ 2)
    (hHi : IntegrableOn (fun x => ouW a x * ‖H₀ x‖ ^ 2) (Ioi 0))
    {M : ℝ} (hM : ∫ x in Ioi 0, ouW a x * ‖H₀ x‖ ^ 2 ≤ M)
    {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    ‖conjRep ha (u : 𝓗) (N.xx η)‖ ≤
      Real.exp 1 * √(72 * N.Ctr * Z) * √(Λ * M / (ν * N.P)) +
        12 * Real.exp 1 * N.Ctr * Z * (‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P) *
          ‖conjRep ha (u : 𝓗) (N.xx (-Z))‖ := by
  have hν0 : 0 < ν := by linarith
  have hP := N.hP
  have hZ := hc.Z_pos
  have hxc2 := strip_cut_xx_ge hc
  have hb : 0 ≤ N.xx (-Z) := by linarith
  have hCtr := N.Ctr_pos
  have hqV : ∀ t, -Z ≤ t → N.q t = (N.μ - Vm.f (N.xx t)) / (ν * N.P ^ 2) := fun t ht => by
    rw [hq t ht, hVm]; ring_nf
  have hG2 : MemLp G₀ 2 (ouMeasure a) := (Lp.memLp g).ae_eq hG
  let R := stripWEta ha ν N (u : 𝓗)
  let DR := stripDEta ha ν N (u : 𝓗)
  let s := stripFEta a ν N G₀
  have hR2 := strip_memLp_wEta (N := N) (Z := Z) ha hν0 hν2 Vm.bound hqV u hb
  have hDR2 := strip_memLp_dEta (N := N) (Z := Z) ha hν0 hν2 u hb
  have hs2 := strip_memLp_fEta (N := N) (Z := Z) ha hν0 hν2 hG₀m hG2 hb
  have heq' : N.z • (u : 𝓗) - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = g := heq
  have hfl := fun t (ht : -Z ≤ t) => strip_dEta_flux N ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
    hNa hNν hqV hb u heq' hG ht
  have hβ : 0 ≤ gβ a ν := by unfold gβ; positivity
  obtain ⟨θ', hθ', hθn⟩ := strip_robin_theta (N := N) ha (u : 𝓗) hδ hrob hb hβ
  have hzero : MemLp (fun t => (N.W t - N.W t) * R t) 2 (N.robin Z).μ₁ := by
    have e : (fun t => (N.W t - N.W t) * R t) = fun _ => (0 : ℂ) := funext fun t => by simp
    rw [e]; exact MemLp.zero
  have hid := N.strip_green_solution (Z := Z) (R := R) (DR := DR) (Wc := N.W) (s := s) (θ' := θ')
    hR2 hDR2 (fun t ht => strip_wEta_ftc ha u hb ht) (fun t ht => (hfl t ht).2)
    (fun t ht => (hfl t ht).1) hθ' hs2 hzero hη.1
  have hI0 : ∫ t in Ioi (-Z), N.green Z η t * ((N.W t - N.W t) * R t) = 0 := by
    simp only [sub_self, zero_mul, mul_zero, integral_zero]
  rw [hI0, zero_add] at hid
  have hRη : R η = (∫ t in Ioi (-Z), N.green Z η t * s t) +
      (N.θc - θ') * R (-Z) * N.green Z η (-Z) := by rw [← hid]; ring
  have hconj := strip_conjRep_eq (N := N) ha hNa hNν (u : 𝓗) η
  have hconjc := strip_conjRep_eq (N := N) ha hNa hNν (u : 𝓗) (-Z)
  let eη := Real.exp (N.b₀ * N.xx η ^ 2)
  have heη0 : 0 < eη := Real.exp_pos _
  -- Source integral bound via AM-GM / Cauchy-Schwarz
  obtain ⟨hREi, hRE⟩ := N.strip_row_energy hc hη.1 (hη.2.trans hc.ZH)
  obtain ⟨hSEi, hSE⟩ := strip_source_energy (N := N) ha hν0 hNa hNν hb hq hG₀m hΛ hGH hHi
  have hI_bound : eη * ‖∫ t in Ioi (-Z), N.green Z η t * s t‖ ≤
      Real.exp 1 * √(72 * N.Ctr * Z) * √(Λ * M / (ν * N.P)) := by
    let A : ℝ → ℝ := fun t => N.W₀ t * ‖N.green Z η t‖ ^ 2
    let B : ℝ → ℝ := fun t => (Real.exp (N.b₀ * N.xx t ^ 2) * ‖s t‖) ^ 2 / N.W₀ t
    have hM0 : 0 ≤ M :=
      (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (ouW_pos a x).le (sq_nonneg _)).trans hM
    have hB_le : ∫ t in Ioi (-Z), B t ≤ Λ * M / (ν * N.P) := by
      refine hSE.trans ?_
      calc Λ / (ν * N.P) * ∫ x in Ioi 0, ouW a x * ‖H₀ x‖ ^ 2
          ≤ Λ / (ν * N.P) * M := mul_le_mul_of_nonneg_left hM (by positivity)
        _ = Λ * M / (ν * N.P) := by ring
    have hA_le : ∫ t in Ioi (-Z), A t ≤ 72 * N.Ctr * Z := by
      refine hRE.trans ?_
      have := hc.ell_le hη.1
      calc 36 * N.Ctr * ell0 N.h η ≤ 36 * N.Ctr * (2 * Z) := by gcongr
        _ = 72 * N.Ctr * Z := by ring
    have hpt : ∀ t ∈ Ioi (-Z), eη * ‖N.green Z η t * s t‖ ≤ Real.exp 1 * (√(A t) * √(B t)) := by
      intro t ht
      have hW := N.W₀_pos t
      have hsqA : √(A t) = √(N.W₀ t) * ‖N.green Z η t‖ := by
        rw [Real.sqrt_mul hW.le, Real.sqrt_sq (norm_nonneg _)]
      have hsqB : √(B t) = Real.exp (N.b₀ * N.xx t ^ 2) * ‖s t‖ / √(N.W₀ t) := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hg := strip_gauge_exp_le hc haZ hη ht.le
      rw [hsqA, hsqB, norm_mul]
      have hWne : √(N.W₀ t) ≠ 0 := (Real.sqrt_pos.mpr hW).ne'
      have eprod : √(N.W₀ t) * ‖N.green Z η t‖ * (Real.exp (N.b₀ * N.xx t ^ 2) * ‖s t‖ / √(N.W₀ t)) =
          Real.exp (N.b₀ * N.xx t ^ 2) * (‖N.green Z η t‖ * ‖s t‖) := by field_simp
      rw [eprod]
      have he : eη = Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx t ^ 2)) * Real.exp (N.b₀ * N.xx t ^ 2) := by
        dsimp only [eη]; rw [← Real.exp_add]; congr 1; ring
      rw [he, mul_assoc]
      exact mul_le_mul_of_nonneg_right hg (by positivity)
    have hgs_int : IntegrableOn (fun t => N.green Z η t * s t) (Ioi (-Z)) :=
      (memLp_kernel_row (N.prob Z) hη.1).integrable_mul hs2
    have h1 : eη * ‖∫ t in Ioi (-Z), N.green Z η t * s t‖ ≤
        ∫ t in Ioi (-Z), eη * ‖N.green Z η t * s t‖ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) heη0.le
    by_cases hLM : Λ * M = 0
    · have hB0 : ∫ t in Ioi (-Z), B t = 0 :=
        le_antisymm (hB_le.trans (by rw [hLM, zero_div]))
          (setIntegral_nonneg measurableSet_Ioi fun t _ => div_nonneg (sq_nonneg _) (N.W₀_pos t).le)
      have hBae : ∀ᵐ t ∂(volume.restrict (Ioi (-Z))), B t = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t => div_nonneg (sq_nonneg _) (N.W₀_pos t).le)
          hSEi).mp hB0
      have hzero_int : ∫ t in Ioi (-Z), eη * ‖N.green Z η t * s t‖ ≤ 0 := by
        have hae0 : ∀ᵐ t ∂(volume.restrict (Ioi (-Z))), eη * ‖N.green Z η t * s t‖ = 0 := by
          filter_upwards [hBae, ae_restrict_mem measurableSet_Ioi] with t ht htI
          have hle := hpt t htI
          rw [ht, Real.sqrt_zero, mul_zero, mul_zero] at hle
          exact le_antisymm hle (by positivity)
        rw [integral_congr_ae hae0, integral_zero]
      exact (h1.trans hzero_int).trans (by positivity)
    · have hLMpos : 0 < Λ * M / (ν * N.P) :=
        div_pos (lt_of_le_of_ne (mul_nonneg hΛ hM0) (Ne.symm hLM)) (mul_pos hν0 hP)
      let α : ℝ := √(72 * N.Ctr * Z)
      let β : ℝ := √(Λ * M / (ν * N.P))
      have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
      have hβp : 0 < β := Real.sqrt_pos.mpr hLMpos
      have hpt2 : ∀ t ∈ Ioi (-Z), eη * ‖N.green Z η t * s t‖ ≤
          Real.exp 1 * (β / (2 * α) * A t + α / (2 * β) * B t) := fun t ht => by
        refine (hpt t ht).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        have hA0 : 0 ≤ A t := mul_nonneg (N.W₀_pos t).le (sq_nonneg _)
        have hB0 : 0 ≤ B t := div_nonneg (sq_nonneg _) (N.W₀_pos t).le
        have hsq := sq_nonneg (√(β / α) * √(A t) - √(α / β) * √(B t))
        have eA : (√(β / α) * √(A t)) ^ 2 = β / α * A t := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hA0]
        have eB : (√(α / β) * √(B t)) ^ 2 = α / β * B t := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hB0]
        have eAB : √(β / α) * √(α / β) = 1 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : β / α * (α / β) = 1 := by field_simp
          rw [this, Real.sqrt_one]
        have eCross : 2 * (√(β / α) * √(A t)) * (√(α / β) * √(B t)) = 2 * (√(A t) * √(B t)) := by
          calc _ = 2 * (√(β / α) * √(α / β)) * (√(A t) * √(B t)) := by ring
            _ = 2 * (√(A t) * √(B t)) := by rw [eAB, mul_one]
        have e1 : β / (2 * α) * A t = (β / α * A t) / 2 := by ring
        have e2 : α / (2 * β) * B t = (α / β * B t) / 2 := by ring
        nlinarith [eA, eB, eCross, hsq, e1, e2]
      have hdom_int : IntegrableOn (fun t => Real.exp 1 * (β / (2 * α) * A t + α / (2 * β) * B t))
          (Ioi (-Z)) := ((hREi.const_mul _).add (hSEi.const_mul _)).const_mul _
      have h2 := setIntegral_mono_on (hgs_int.norm.const_mul eη) hdom_int measurableSet_Ioi hpt2
      have h2rhs : ∫ t in Ioi (-Z), Real.exp 1 * (β / (2 * α) * A t + α / (2 * β) * B t) =
          Real.exp 1 * (β / (2 * α) * (∫ t in Ioi (-Z), A t) + α / (2 * β) * (∫ t in Ioi (-Z), B t)) := by
        rw [integral_const_mul, integral_add (hREi.const_mul _) (hSEi.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [h2rhs] at h2
      have h3 : Real.exp 1 * (β / (2 * α) * (∫ t in Ioi (-Z), A t) + α / (2 * β) * (∫ t in Ioi (-Z), B t)) ≤
          Real.exp 1 * (β / (2 * α) * α ^ 2 + α / (2 * β) * β ^ 2) := by
        have hα2 : α ^ 2 = 72 * N.Ctr * Z := Real.sq_sqrt (by positivity)
        have hβ2 : β ^ 2 = Λ * M / (ν * N.P) := Real.sq_sqrt hLMpos.le
        rw [hα2, hβ2]
        have h1' : β / (2 * α) * (∫ t in Ioi (-Z), A t) ≤ β / (2 * α) * (72 * N.Ctr * Z) :=
          mul_le_mul_of_nonneg_left hA_le (by positivity)
        have h2' : α / (2 * β) * (∫ t in Ioi (-Z), B t) ≤ α / (2 * β) * (Λ * M / (ν * N.P)) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
        exact mul_le_mul_of_nonneg_left (add_le_add h1' h2') (Real.exp_pos _).le
      have h4 : Real.exp 1 * (β / (2 * α) * α ^ 2 + α / (2 * β) * β ^ 2) =
          Real.exp 1 * α * β := by field_simp; ring
      exact h1.trans (h2.trans (h3.trans (le_of_eq h4)))
  -- Boundary mismatch term
  have hIV : ‖N.θc - θ'‖ ≤ ‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl (hθn.trans ?_))
    refine div_le_div_of_nonneg_right ?_ hP.le
    have hx2 : N.xx (-Z) ≤ 2 := N.xx_le_two (by linarith [hc.ZH])
    have : 2 * gβ a ν * N.xx (-Z) ≤ a / ν := by
      unfold gβ
      rw [show 2 * (a / (4 * ν)) * N.xx (-Z) = a / ν * (N.xx (-Z) / 2) by field_simp; ring]
      have : 0 ≤ a / ν := by positivity
      nlinarith
    linarith
  have hGc : ‖N.green Z η (-Z)‖ ≤ 12 * N.Ctr * Z := by
    have h1 := N.strip_native_core hc hη.1 (hη.2.trans hc.ZH) le_rfl (by linarith [hc.ZH])
    have hl1 := hc.ell_le hη.1
    have hl2 := hc.ell_le (le_refl (-Z))
    have hl0 : 0 ≤ ell0 N.h η := by unfold ell0; linarith [le_max_right (N.h - η) 0]
    have hl0' : 0 ≤ ell0 N.h (-Z) := by unfold ell0; linarith [le_max_right (N.h - -Z) 0]
    calc ‖N.green Z η (-Z)‖ ≤ 6 * N.Ctr * √(ell0 N.h η * ell0 N.h (-Z)) := h1
      _ ≤ 6 * N.Ctr * √((2 * Z) * (2 * Z)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul hl1 hl2 hl0' (by linarith)))
            (by positivity)
      _ = 12 * N.Ctr * Z := by rw [Real.sqrt_mul_self (by linarith)]; ring
  have hbd_bound : eη * ‖(N.θc - θ') * R (-Z) * N.green Z η (-Z)‖ ≤
      12 * Real.exp 1 * N.Ctr * Z * (‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P) *
        ‖conjRep ha (u : 𝓗) (N.xx (-Z))‖ := by
    have hnormc : ‖conjRep ha (u : 𝓗) (N.xx (-Z))‖ =
        Real.exp (N.b₀ * N.xx (-Z) ^ 2) * ‖R (-Z)‖ := by
      rw [hconjc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hg := strip_gauge_exp_le hc haZ hη le_rfl
    have he : eη = Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx (-Z) ^ 2)) *
        Real.exp (N.b₀ * N.xx (-Z) ^ 2) := by
      dsimp only [eη]; rw [← Real.exp_add]; congr 1; ring
    rw [norm_mul, norm_mul, he]
    calc Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx (-Z) ^ 2)) * Real.exp (N.b₀ * N.xx (-Z) ^ 2) *
          (‖N.θc - θ'‖ * ‖R (-Z)‖ * ‖N.green Z η (-Z)‖)
        = Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx (-Z) ^ 2)) * ‖N.green Z η (-Z)‖ * ‖N.θc - θ'‖ *
            (Real.exp (N.b₀ * N.xx (-Z) ^ 2) * ‖R (-Z)‖) := by ring
      _ = Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx (-Z) ^ 2)) * ‖N.green Z η (-Z)‖ * ‖N.θc - θ'‖ *
            ‖conjRep ha (u : 𝓗) (N.xx (-Z))‖ := by rw [← hnormc]
      _ ≤ Real.exp 1 * (12 * N.Ctr * Z) * (‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P) *
            ‖conjRep ha (u : 𝓗) (N.xx (-Z))‖ := by gcongr
      _ = _ := by ring
  rw [hconj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos heη0]
  change eη * ‖R η‖ ≤ _
  rw [hRη]
  calc eη * ‖(∫ t in Ioi (-Z), N.green Z η t * s t) + (N.θc - θ') * R (-Z) * N.green Z η (-Z)‖
      ≤ eη * (‖∫ t in Ioi (-Z), N.green Z η t * s t‖ + ‖(N.θc - θ') * R (-Z) * N.green Z η (-Z)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) heη0.le
    _ = eη * ‖∫ t in Ioi (-Z), N.green Z η t * s t‖ +
          eη * ‖(N.θc - θ') * R (-Z) * N.green Z η (-Z)‖ := by ring
    _ ≤ _ := add_le_add hI_bound hbd_bound

/-- **Window diagonal bound for `StripNative` delta approximants**:
with an abstract cold Robin bound at `x(-(Z + 1))` (with mismatch `hB ≤ 1/2`),
`‖conjRep ha (Φ z (deltaLp ha hy0 k)) (N.xx η)‖ ≤ 24 e N.Ctr (Z + 1) / (ν N.P)`. -/
theorem strip_delta_local_bound (N : StripNative) (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hNa : N.a = a) (hNν : N.ν = ν) {Vm : Mult} {E : ℝ → ℝ}
    (hVm : ∀ x, Vm.f x = N.μ - E x) {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ)
    (hzΦ : N.z ∈ nonEig (commonLin ha hν1 hν2 Vm))
    {Z : ℝ} (hc : N.Cut (Z + 1)) (haZ : 2 * N.a * (Z + 1) ≤ N.P)
    (hq : ∀ η, -(Z + 1) ≤ η → N.q η = E (N.xx η) / (ν * N.P ^ 2))
    {Hc : ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hB : 12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P) ≤ 1 / 2)
    {η : ℝ} (hη : η ∈ Icc (-Z) Z) (hy0 : 0 ≤ N.xx η) {k : ℕ} (hk : N.P ≤ (k : ℝ) + 1)
    (hrob : ‖ouRepD ha (Φ N.z (BurnLowREnergy.deltaLp ha hy0 k)) (N.xx (-(Z + 1))) -
      Hc * ouRep ha (Φ N.z (BurnLowREnergy.deltaLp ha hy0 k)) (N.xx (-(Z + 1)))‖ ≤
        δ * ‖ouRep ha (Φ N.z (BurnLowREnergy.deltaLp ha hy0 k)) (N.xx (-(Z + 1)))‖) :
    ‖conjRep ha (Φ N.z (BurnLowREnergy.deltaLp ha hy0 k)) (N.xx η)‖ ≤
      24 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P) := by
  have hν0 : 0 < ν := by linarith
  have hP := N.hP
  have hZ := hc.Z_pos
  have hxc2 := strip_cut_xx_ge hc
  have hb : 0 ≤ N.xx (-(Z + 1)) := by linarith
  have hCtr := N.Ctr_pos
  let y := N.xx η
  let xc := N.xx (-(Z + 1))
  let d := BurnLowREnergy.deltaLp ha hy0 k
  let u : ouDomain ha := ⟨Φ N.z d, HΦ.mem _ hzΦ d⟩
  have heq' : N.z • (u : 𝓗) - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = d :=
    HΦ.right _ hzΦ d
  let G₀ : ℝ → ℂ := BurnLowREnergy.deltaFn a y k
  have hG : (d : ℝ → ℂ) =ᵐ[ouMeasure a] G₀ := BurnLowREnergy.deltaLp_ae ha hy0 k
  have hG₀m : Measurable G₀ := BurnLowREnergy.measurable_deltaFn a y k
  have hqV : ∀ t, -(Z + 1) ≤ t → N.q t = (N.μ - Vm.f (N.xx t)) / (ν * N.P ^ 2) := fun t ht => by
    rw [hq t ht, hVm]; ring_nf
  have hG2 : MemLp G₀ 2 (ouMeasure a) := (Lp.memLp d).ae_eq hG
  let R := stripWEta ha ν N (u : 𝓗)
  let DR := stripDEta ha ν N (u : 𝓗)
  let s := stripFEta a ν N G₀
  have hR2 := strip_memLp_wEta (N := N) (Z := Z + 1) ha hν0 hν2 Vm.bound hqV u hb
  have hDR2 := strip_memLp_dEta (N := N) (Z := Z + 1) ha hν0 hν2 u hb
  have hs2 := strip_memLp_fEta (N := N) (Z := Z + 1) ha hν0 hν2 hG₀m hG2 hb
  have hfl := fun t (ht : -(Z + 1) ≤ t) => strip_dEta_flux N ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
    hNa hNν hqV hb u heq' hG ht
  have hβ : 0 ≤ gβ a ν := by unfold gβ; positivity
  obtain ⟨θ', hθ', hθn⟩ := strip_robin_theta (N := N) ha (u : 𝓗) hδ0 hrob hb hβ
  have hzero : MemLp (fun t => (N.W t - N.W t) * R t) 2 (N.robin (Z + 1)).μ₁ := by
    have e : (fun t => (N.W t - N.W t) * R t) = fun _ => (0 : ℂ) := funext fun t => by simp
    rw [e]; exact MemLp.zero
  have hconjc := strip_conjRep_eq (N := N) ha hNa hNν (u : 𝓗) (-(Z + 1))
  have hIV : ‖N.θc - θ'‖ ≤ ‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl (hθn.trans ?_))
    refine div_le_div_of_nonneg_right ?_ hP.le
    have hx2 : xc ≤ 2 := N.xx_le_two (by linarith [hc.ZH])
    have : 2 * gβ a ν * xc ≤ a / ν := by
      unfold gβ; rw [show 2 * (a / (4 * ν)) * xc = a / ν * (xc / 2) by field_simp; ring]
      have : 0 ≤ a / ν := by positivity
      nlinarith
    linarith
  let S_t : Set ℝ := Ioc η (η + N.P / ((k : ℝ) + 1))
  have hmem_iff : ∀ t : ℝ, N.xx t ∈ Ioc y (y + 1 / ((k : ℝ) + 1)) ↔ t ∈ S_t := fun t => by
    have hdx : N.xx t - y = (t - η) / N.P := by dsimp only [y]; unfold StripNative.xx; ring
    simp only [S_t, mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      have h1' : 0 < (t - η) / N.P := by linarith
      have h2' : (t - η) / N.P ≤ 1 / ((k : ℝ) + 1) := by linarith
      rw [div_pos_iff_of_pos_right hP] at h1'
      rw [div_le_iff₀ hP] at h2'
      refine ⟨by linarith, ?_⟩
      have : 1 / ((k : ℝ) + 1) * N.P = N.P / ((k : ℝ) + 1) := by ring
      linarith
    · intro ⟨h1, h2⟩
      have h1' : 0 < (t - η) / N.P := div_pos (by linarith) hP
      have h2' : (t - η) / N.P ≤ 1 / ((k : ℝ) + 1) := by
        rw [div_le_iff₀ hP]
        have : 1 / ((k : ℝ) + 1) * N.P = N.P / ((k : ℝ) + 1) := by ring
        linarith
      exact ⟨by linarith, by linarith⟩
  have hS_sub : S_t ⊆ Icc (-(Z + 1)) (Z + 1) := fun t ht => by
    have hstep : N.P / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk
    exact ⟨by linarith [ht.1, hη.1], by linarith [ht.2, hη.2]⟩
  have hS_sub_Ioi : S_t ⊆ Ioi (-(Z + 1)) := fun t ht => by
    show -(Z + 1) < t
    have h1 : -(Z + 1) < η := by linarith [hη.1]
    exact lt_trans h1 ht.1
  have hrow_at : ∀ η' ∈ Icc (-(Z + 1)) (Z + 1),
      ‖conjRep ha (u : 𝓗) (N.xx η')‖ ≤
        12 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P) +
          12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P) *
            ‖conjRep ha (u : 𝓗) xc‖ := by
    intro η' hη'
    have hid := N.strip_green_solution (Z := Z + 1) (R := R) (DR := DR) (Wc := N.W) (s := s)
      (θ' := θ') hR2 hDR2 (fun t ht => strip_wEta_ftc ha u hb ht)
      (fun t ht => (hfl t ht).2) (fun t ht => (hfl t ht).1) hθ' hs2 hzero hη'.1
    have hI0 : ∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * ((N.W t - N.W t) * R t) = 0 := by
      simp only [sub_self, zero_mul, mul_zero, integral_zero]
    rw [hI0, zero_add] at hid
    have hRη' : R η' = (∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t) +
        (N.θc - θ') * R (-(Z + 1)) * N.green (Z + 1) η' (-(Z + 1)) := by rw [← hid]; ring
    have hconj := strip_conjRep_eq (N := N) ha hNa hNν (u : 𝓗) η'
    let eη' := Real.exp (N.b₀ * N.xx η' ^ 2)
    have heη'0 : 0 < eη' := Real.exp_pos _
    have hInt_eq : ∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t =
        ∫ t in S_t, N.green (Z + 1) η' t * s t := by
      have hsrc_eq : (fun t => N.green (Z + 1) η' t * s t) =
          S_t.indicator (fun t => N.green (Z + 1) η' t * s t) := funext fun t => by
        by_cases ht : t ∈ S_t
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]
          have hnot : N.xx t ∉ Ioc y (y + 1 / ((k : ℝ) + 1)) := mt (hmem_iff t).mp ht
          simp only [s, stripFEta, G₀, BurnLowREnergy.deltaFn, Set.indicator_of_notMem hnot,
            mul_zero, zero_div]
      conv_lhs => rw [hsrc_eq]
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hS_sub_Ioi]
    have hcore_pt : ∀ t ∈ Icc (-(Z + 1)) (Z + 1), ‖N.green (Z + 1) η' t‖ ≤ 12 * N.Ctr * (Z + 1) := by
      intro t htI
      have hG' := N.strip_native_core hc hη'.1 (hη'.2.trans hc.ZH) htI.1 (htI.2.trans hc.ZH)
      have hl1 := hc.ell_le hη'.1; have hl2 := hc.ell_le htI.1
      have hl0' : 0 ≤ ell0 N.h t := by unfold ell0; linarith [le_max_right (N.h - t) 0]
      calc ‖N.green (Z + 1) η' t‖ ≤ 6 * N.Ctr * √(ell0 N.h η' * ell0 N.h t) := hG'
        _ ≤ 6 * N.Ctr * √((2 * (Z + 1)) * (2 * (Z + 1))) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul hl1 hl2 hl0' (by linarith)))
              (by positivity)
        _ = 12 * N.Ctr * (Z + 1) := by rw [Real.sqrt_mul_self (by linarith)]; ring
    have hpt_S : ∀ t ∈ S_t, eη' * ‖N.green (Z + 1) η' t * s t‖ ≤
        Real.exp 1 * (12 * N.Ctr * (Z + 1)) * (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by
      intro t ht
      have htI := hS_sub ht
      have htx : N.xx t ∈ Ioc y (y + 1 / ((k : ℝ) + 1)) := (hmem_iff t).mpr ht
      have hs_norm : ‖s t‖ = Real.exp (-(N.b₀ * N.xx t ^ 2)) * (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by
        rw [strip_norm_fEta hν0 G₀ t]
        simp only [G₀, BurnLowREnergy.deltaFn, Set.indicator_of_mem htx, Complex.norm_real,
          Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * Real.exp (a * N.xx t ^ 2 / 4))]
        have hexp : Real.exp (-(gβ a ν * N.xx t ^ 2)) * Real.exp (a * N.xx t ^ 2 / 4) =
            Real.exp (-(N.b₀ * N.xx t ^ 2)) := by
          rw [← Real.exp_add]; congr 1; unfold gβ StripNative.b₀; rw [hNa, hNν]; field_simp; ring
        calc Real.exp (-(gβ a ν * N.xx t ^ 2)) * (((k : ℝ) + 1) * Real.exp (a * N.xx t ^ 2 / 4)) /
              (ν * N.P ^ 2)
            = (Real.exp (-(gβ a ν * N.xx t ^ 2)) * Real.exp (a * N.xx t ^ 2 / 4)) *
                (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by ring
          _ = Real.exp (-(N.b₀ * N.xx t ^ 2)) * (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by rw [hexp]
      have hg := strip_gauge_exp_le hc haZ hη' htI.1
      have hG' := hcore_pt t htI
      rw [norm_mul, hs_norm]
      have heprod : eη' * Real.exp (-(N.b₀ * N.xx t ^ 2)) =
          Real.exp (N.b₀ * (N.xx η' ^ 2 - N.xx t ^ 2)) := by
        dsimp only [eη']; rw [← Real.exp_add]; congr 1; ring
      calc eη' * (‖N.green (Z + 1) η' t‖ *
              (Real.exp (-(N.b₀ * N.xx t ^ 2)) * (((k : ℝ) + 1) / (ν * N.P ^ 2))))
          = (eη' * Real.exp (-(N.b₀ * N.xx t ^ 2))) * ‖N.green (Z + 1) η' t‖ *
              (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by ring
        _ = Real.exp (N.b₀ * (N.xx η' ^ 2 - N.xx t ^ 2)) * ‖N.green (Z + 1) η' t‖ *
              (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by rw [heprod]
        _ ≤ Real.exp 1 * (12 * N.Ctr * (Z + 1)) * (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by gcongr
    have hgs_int : IntegrableOn (fun t => N.green (Z + 1) η' t * s t) S_t :=
      IntegrableOn.mono_set ((memLp_kernel_row (N.prob (Z + 1)) hη'.1).integrable_mul hs2) hS_sub_Ioi
    have hI : eη' * ‖∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t‖ ≤
        12 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P) := by
      rw [hInt_eq]
      have h1 : eη' * ‖∫ t in S_t, N.green (Z + 1) η' t * s t‖ ≤
          ∫ t in S_t, eη' * ‖N.green (Z + 1) η' t * s t‖ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) heη'0.le
      have h2 := setIntegral_mono_on (hgs_int.norm.const_mul eη')
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt_S
      have hle_end : η ≤ η + N.P / ((k : ℝ) + 1) :=
        le_add_of_nonneg_right (div_nonneg hP.le (by positivity))
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle_end] at h2
      have hlen : η + N.P / ((k : ℝ) + 1) - η = N.P / ((k : ℝ) + 1) := by ring
      rw [hlen] at h2
      have h3 : N.P / ((k : ℝ) + 1) *
            (Real.exp 1 * (12 * N.Ctr * (Z + 1)) * (((k : ℝ) + 1) / (ν * N.P ^ 2))) =
          12 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P) := by
        have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hP.ne', hν0.ne', hk0]
      linarith
    have hbd : eη' * ‖(N.θc - θ') * R (-(Z + 1)) * N.green (Z + 1) η' (-(Z + 1))‖ ≤
        12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P) *
          ‖conjRep ha (u : 𝓗) xc‖ := by
      have hnormc : ‖conjRep ha (u : 𝓗) xc‖ = Real.exp (N.b₀ * xc ^ 2) * ‖R (-(Z + 1))‖ := by
        rw [hconjc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hg := strip_gauge_exp_le hc haZ hη' le_rfl
      have hGc := hcore_pt (-(Z + 1)) ⟨le_rfl, by linarith⟩
      have he : eη' = Real.exp (N.b₀ * (N.xx η' ^ 2 - xc ^ 2)) * Real.exp (N.b₀ * xc ^ 2) := by
        dsimp only [eη', xc]; rw [← Real.exp_add]; congr 1; ring
      rw [norm_mul, norm_mul, he]
      calc Real.exp (N.b₀ * (N.xx η' ^ 2 - xc ^ 2)) * Real.exp (N.b₀ * xc ^ 2) *
            (‖N.θc - θ'‖ * ‖R (-(Z + 1))‖ * ‖N.green (Z + 1) η' (-(Z + 1))‖)
          = Real.exp (N.b₀ * (N.xx η' ^ 2 - xc ^ 2)) * ‖N.green (Z + 1) η' (-(Z + 1))‖ *
              ‖N.θc - θ'‖ * (Real.exp (N.b₀ * xc ^ 2) * ‖R (-(Z + 1))‖) := by ring
        _ = Real.exp (N.b₀ * (N.xx η' ^ 2 - xc ^ 2)) * ‖N.green (Z + 1) η' (-(Z + 1))‖ *
              ‖N.θc - θ'‖ * ‖conjRep ha (u : 𝓗) xc‖ := by rw [← hnormc]
        _ ≤ Real.exp 1 * (12 * N.Ctr * (Z + 1)) * (‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P) *
              ‖conjRep ha (u : 𝓗) xc‖ := by gcongr
        _ = _ := by ring
    rw [hconj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos heη'0]
    change eη' * ‖R η'‖ ≤ _
    rw [hRη']
    calc eη' * ‖(∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t) +
            (N.θc - θ') * R (-(Z + 1)) * N.green (Z + 1) η' (-(Z + 1))‖
        ≤ eη' * (‖∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t‖ +
            ‖(N.θc - θ') * R (-(Z + 1)) * N.green (Z + 1) η' (-(Z + 1))‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) heη'0.le
      _ = eη' * ‖∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t‖ +
            eη' * ‖(N.θc - θ') * R (-(Z + 1)) * N.green (Z + 1) η' (-(Z + 1))‖ := by ring
      _ ≤ _ := add_le_add hI hbd
  have hXc := le_two_of_le_add_mul (norm_nonneg _) hB (hrow_at (-(Z + 1)) ⟨le_rfl, by linarith⟩)
  have hηin : η ∈ Icc (-(Z + 1)) (Z + 1) := ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hrow_η := hrow_at η hηin
  have hB0 : 0 ≤ 12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P) := by
    positivity
  have h2 : 12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P) *
      ‖conjRep ha (u : 𝓗) xc‖ ≤ 12 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P) := by
    calc _ ≤ (1 / 2) * (2 * (12 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P))) :=
          mul_le_mul hB hXc (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hsum : ‖conjRep ha (u : 𝓗) (N.xx η)‖ ≤ 2 * (12 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P)) := by
    linarith only [hrow_η, h2]
  exact hsum.trans (le_of_eq (by ring))

/-- Build a `StripNative` from a `CoupledProfile` on `Re z ≥ -(a/4)`, `‖z‖ ≤ Kz · a²`. -/
noncomputable def stripBurnNative (Pr : CoupledProfile) {ν Ps Z Kz : ℝ} (z : ℂ) (ha400 : 400 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hKz : 1 ≤ Kz) (hre : -(a / 4) ≤ z.re) (hzhi : ‖z‖ ≤ Kz * a ^ 2)
    (hPs : 0 < Ps) (hZP : Z + 3 + |innerC0| ≤ Ps / 2)
    (hhot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2)) : StripNative where
  P := Ps
  c₀ := innerC0
  a := a
  ν := ν
  μ := Pr.μ
  z := z
  Kz := Kz
  θc := ((a / (4 * Ps) : ℝ) : ℂ)
  cθ := 1
  q := fun η => Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) + a ^ 2 / Ps ^ 2 * lowRamp (Z + 2) η
  h := 20
  ch := 1 / 9
  Zc := Z + 3
  ha := ha400
  hν1 := hν1
  hν2 := hν2
  hμ0 := hμ0
  hμ1 := hμ1
  hKz := hKz
  hre := hre
  hzhi := hzhi
  hP := hPs
  hq := by
    refine ((Pr.hE.comp ?_).div_const _).add ((continuous_lowRamp _).measurable.const_mul _)
    unfold xof; fun_prop
  hq0 := fun η => by
    have hE := Pr.hE0 (xof Ps innerC0 η)
    have hR := lowRamp_nonneg (Z + 2) η
    have hν0 : 0 < ν := by linarith
    positivity
  hch := by norm_num
  hqh := fun t ht => by
    have h1 := hhot t ⟨by linarith [ht.1], by linarith [ht.2, abs_nonneg innerC0]⟩
    have := lowRamp_nonneg (Z + 2) t
    have : 0 ≤ a ^ 2 / Ps ^ 2 * lowRamp (Z + 2) t := by positivity
    linarith
  hcut := by
    have h1 := le_abs_self innerC0
    have : -(1 / 2 : ℝ) ≤ (-(Z + 3) - innerC0) / Ps := by rw [le_div_iff₀ hPs]; linarith
    linarith
  hqoff := fun t ht => by
    rw [lowRamp_one (by linarith)]
    have := Pr.hE0 (xof Ps innerC0 t); have : 0 < ν := by linarith
    have : 0 ≤ Pr.E (xof Ps innerC0 t) / (ν * Ps ^ 2) := by positivity
    linarith
  hcθ := one_pos
  hθ := by simp only [Complex.ofReal_re, one_mul]; exact le_rfl

end StripNativeSec

/-! ### Section 2: Exact Transition Cold Robin & Cold Gaussian Decay -/

section TransitionCold

variable {a : ℝ}
local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Elementary derivative of `‖g t‖²` for `HasDerivAt g (g1 t) t`. -/
private lemma hasDerivAt_norm_sq_complex {g g1 : ℝ → ℂ} {t : ℝ} (hg : HasDerivAt g (g1 t) t) :
    HasDerivAt (fun x => ‖g x‖ ^ 2) (2 * (g1 t * conj (g t)).re) t := by
  have hconj : HasDerivAt (fun x => conj (g x)) (conj (g1 t)) t := by
    simpa [Complex.star_def] using hg.star
  have hmul := hg.mul hconj
  have hre : HasDerivAt (fun x => (g x * conj (g x)).re)
      (g1 t * conj (g t) + g t * conj (g1 t)).re t := by
    simpa [Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmul
  have heq : (fun x => (g x * conj (g x)).re) = fun x => ‖g x‖ ^ 2 := funext fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [heq] at hre
  refine hre.congr_deriv ?_
  have hsym : (g t * conj (g1 t)).re = (g1 t * conj (g t)).re := by
    have h1 := Complex.conj_re (g1 t * conj (g t))
    rw [map_mul, Complex.conj_conj, mul_comm] at h1
    exact h1
  rw [Complex.add_re, hsym]; ring

set_option maxHeartbeats 800000 in
/-- **Exact transition cold Robin condition and cold Gaussian decay**:
for `a ≥ 9216`, `1/2 ≤ ν ≤ 1`, `0 ≤ μ ≤ 1`, `Re z ≥ -(a/4)`, `576 * a ≤ ‖z‖`, and any fuel
resolvent solution `z u - T u = G` with `G =ᵐ g`, `g = 0` on `[0, X₁)` (`1/2 ≤ X < X₁`, `X ≤ 1`),
and `0 ≤ E ≤ 1` on `[0, X]`, there exists a `u`-independent Robin constant `Hc` with
`‖Hc‖ ≤ 14 a + 36 √‖z‖` such that:
1. `ouRepD ha u X = Hc * ouRep ha u X` (exact Robin, `δ = 0`);
2. `‖conjRep ha u y‖ ≤ ‖conjRep ha u X‖` for ALL `y ∈ [0, X]`. -/
theorem transition_cold_robin_and_decay (ha : 0 < a) (ha9 : 9216 ≤ a) {ν μ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {z : ℂ} (hre : -(a / 4) ≤ z.re) (hR : 576 * a ≤ ‖z‖)
    {Vm : Mult} {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = μ - E x) (hVc : Continuous Vm.f)
    (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    {X X₁ : ℝ} (hXhalf : 1 / 2 ≤ X) (hX1 : X ≤ 1) (hXX₁ : X < X₁)
    (hE1 : ∀ x ∈ Icc 0 X, E x ≤ 1) :
    ∃ Hc : ℂ, ‖Hc‖ ≤ 14 * a + 36 * √‖z‖ ∧
      ∀ (u : ouDomain ha) (G : 𝓗) (g : ℝ → ℂ),
        z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = G →
        (G : ℝ → ℂ) =ᵐ[ouMeasure a] g →
        (∀ x ∈ Ico 0 X₁, g x = 0) →
        ouRepD ha u X = Hc * ouRep ha (u : 𝓗) X ∧
          ∀ y ∈ Icc 0 X, ‖conjRep ha (u : 𝓗) y‖ ≤ ‖conjRep ha (u : 𝓗) X‖ := by
  have hν0 : 0 < ν := by linarith
  have hX0 : 0 < X := by linarith
  -- Build clipped `Ec = min E 1` and its even solution `gE` (depends only on `z, a, μ, ν, E`)
  let Ec : ℝ → ℝ := fun x => min (E x) 1
  have hEcc : Continuous Ec := hEc.min continuous_const
  have hEc0 : ∀ x, 0 ≤ Ec x := fun x => le_min (hE0 x) zero_le_one
  have hEc1 : ∀ x, Ec x ≤ 1 := fun x => min_le_right _ _
  have hEceq : ∀ x ∈ Icc 0 X, Ec x = E x := fun x hx => min_eq_left (hE1 x hx)
  obtain ⟨gE, gE1, gE2, hSE⟩ := EvenSol.exists (z := z) (a := a) (μ := μ) (d := ν) hν0 hEcc hEc0
  have hre' : -((1 / 4 : ℝ) * a) ≤ z.re := by linarith
  have hBE := transition_logDeriv_bounds (c := 1 / 4) (ε := 1) (by linarith) (by norm_num)
    hμ0 hμ1 hν1 hν2 le_rfl hre' hR hSE hEc1
  have hsub : ∀ y ∈ Icc 0 X, y ∈ Icc (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans hX1⟩
  let HE : ℝ → ℂ := fun x => (Real.exp (a * x ^ 2 / (2 * ν)) : ℂ) * gE x
  let HE1 : ℝ → ℂ := fun x =>
    (Real.exp (a * x ^ 2 / (2 * ν)) : ℂ) * (gE1 x + ((a * x / ν : ℝ) : ℂ) * gE x)
  have hHE : ∀ x, HasDerivAt HE (HE1 x) x := fun x => by
    refine ((hasDerivAt_gaussExp ν a x hν0).mul (hSE.hg x)).congr_deriv ?_
    dsimp only [HE1]; push_cast; ring
  have hHE1 : ∀ x ∈ Ioo 0 X, HasDerivAt HE1
      ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * HE1 x + ((z - μ) + E x) * HE x)) x := by
    intro x hx
    have hlin : HasDerivAt (fun t => ((a * t / ν : ℝ) : ℂ)) ((a / ν : ℝ) : ℂ) x := by
      have : HasDerivAt (fun t : ℝ => a * t / ν) (a / ν) x := by
        simpa using ((hasDerivAt_id x).const_mul a).div_const ν
      exact this.ofReal_comp
    have h := (hasDerivAt_gaussExp ν a x hν0).mul ((hSE.hg1 x).add (hlin.mul (hSE.hg x)))
    refine h.congr_deriv ?_
    have ho := hSE.hode x (hsub x ⟨hx.1.le, hx.2.le⟩)
    rw [hEceq x ⟨hx.1.le, hx.2.le⟩] at ho
    have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
    have hg2 : gE2 x = ((z - ((a + μ : ℝ) : ℂ) + (E x : ℂ)) * gE x -
        ((a * x : ℝ) : ℂ) * gE1 x) / ν := by field_simp; linear_combination ho
    simp only [HE, HE1, Pi.mul_apply, Pi.add_apply]; rw [hg2]; push_cast; field_simp; ring
  have hHEc : ContinuousOn HE (Icc 0 X) :=
    (continuous_iff_continuousAt.mpr fun x => (hHE x).continuousAt).continuousOn
  have hHE1c : ContinuousOn HE1 (Icc 0 X) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).mul
      (hSE.hg1c.add ((Complex.continuous_ofReal.comp (by fun_prop)).mul hSE.hgc))).continuousOn
  have hHEneu : HE1 0 = 0 := by simp [HE1, hSE.hneu]
  have hHEnz : ∀ t ∈ Icc 0 X, HE t ≠ 0 := fun t ht =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (hBE t (hsub t ht)).1
  -- Bound `Hc = HE1 X / HE X`
  let Hc : ℂ := HE1 X / HE X
  have hHc_eq : Hc = gE1 X / gE X + ((a * X / ν : ℝ) : ℂ) := by
    have hexp : (Real.exp (a * X ^ 2 / (2 * ν)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hgnz := (hBE X (hsub X ⟨hX0.le, le_rfl⟩)).1
    dsimp only [Hc, HE, HE1]; field_simp
  have hHc_norm : ‖Hc‖ ≤ 14 * a + 36 * √‖z‖ := by
    rw [hHc_eq]
    have hV := (hBE X (hsub X ⟨hX0.le, le_rfl⟩)).2.1
    have h1 : ‖((a * X / ν : ℝ) : ℂ)‖ ≤ 2 * a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hν0]
      nlinarith
    have h2 : a * X ≤ a := by nlinarith
    calc ‖gE1 X / gE X + ((a * X / ν : ℝ) : ℂ)‖
        ≤ ‖gE1 X / gE X‖ + ‖((a * X / ν : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (12 * (a * X) + 36 * √‖z‖) + 2 * a := add_le_add hV h1
      _ ≤ 14 * a + 36 * √‖z‖ := by linarith
  -- Monotonicity of `Φ(t) = ‖gE t‖² * exp((72 a² / ‖z‖) t² + (432 a / √‖z‖) t)` on `[0, X]`
  have hzpos : 0 < ‖z‖ := by linarith
  have hρpos : 0 < √‖z‖ := Real.sqrt_pos.mpr hzpos
  have hρ2 : √‖z‖ ^ 2 = ‖z‖ := Real.sq_sqrt (norm_nonneg _)
  have hρbig : 2304 ≤ √‖z‖ := by
    have : (2304 : ℝ) ^ 2 ≤ √‖z‖ ^ 2 := by rw [hρ2]; nlinarith
    exact (sq_le_sq₀ (by norm_num) hρpos.le).mp this
  let Φg : ℝ → ℝ := fun t =>
    ‖gE t‖ ^ 2 * Real.exp (72 * a ^ 2 / ‖z‖ * t ^ 2 + 432 * a / √‖z‖ * t)
  have hΦg_mono : MonotoneOn Φg (Icc 0 X) := by
    have hder : ∀ t ∈ Icc 0 X, HasDerivAt Φg
        ((2 * (gE1 t / gE t).re + 144 * a ^ 2 / ‖z‖ * t + 432 * a / √‖z‖) * Φg t) t := by
      intro t ht
      have hgnz := (hBE t (hsub t ht)).1
      have h1 := hasDerivAt_norm_sq_complex (hSE.hg t)
      have hpoly : HasDerivAt (fun x : ℝ => 72 * a ^ 2 / ‖z‖ * x ^ 2 + 432 * a / √‖z‖ * x)
          (144 * a ^ 2 / ‖z‖ * t + 432 * a / √‖z‖) t := by
        have ha1 := ((hasDerivAt_pow 2 t).const_mul (72 * a ^ 2 / ‖z‖)).add
          ((hasDerivAt_id t).const_mul (432 * a / √‖z‖))
        refine ha1.congr_deriv ?_; push_cast; ring
      refine (h1.mul hpoly.exp).congr_deriv ?_
      have hre_id : (gE1 t * conj (gE t)).re = (gE1 t / gE t).re * ‖gE t‖ ^ 2 := by
        have hmul : gE1 t * conj (gE t) = (gE1 t / gE t) * ((‖gE t‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; field_simp
        rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hre_id]; dsimp only [Φg]; ring
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 X)
    · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hder t (Ioo_subset_Icc_self (by rwa [interior_Icc] at ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htI := Ioo_subset_Icc_self ht
      rw [(hder t htI).deriv]
      have hVre := (hBE t (hsub t htI)).2.2
      have heq1 : 6 * a / ‖z‖ * (12 * (a * t) + 36 * √‖z‖) =
          72 * a ^ 2 / ‖z‖ * t + 216 * a / √‖z‖ := by
        field_simp [hzpos.ne', hρpos.ne']; nlinarith [hρ2]
      rw [heq1] at hVre
      have hΦ0 : 0 ≤ Φg t := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      have h2t : 144 * a ^ 2 / ‖z‖ * t = 2 * (72 * a ^ 2 / ‖z‖ * t) := by ring
      have h2c : 432 * a / √‖z‖ = 2 * (216 * a / √‖z‖) := by ring
      exact mul_nonneg (by linarith only [hVre, h2t, h2c]) hΦ0
  -- Cold decay ratio for `HE`: `e^{-a y²/4} ‖HE y‖ ≤ e^{-a X²/4} ‖HE X‖` for `y ∈ [0, X]`
  have hHE_decay : ∀ y ∈ Icc 0 X,
      Real.exp (-(a * y ^ 2 / 4)) * ‖HE y‖ ≤ Real.exp (-(a * X ^ 2 / 4)) * ‖HE X‖ := by
    intro y hy
    have hΦle : Φg y ≤ Φg X := hΦg_mono hy ⟨hX0.le, le_rfl⟩ hy.2
    have hgnzX := (hBE X (hsub X ⟨hX0.le, le_rfl⟩)).1
    have hnorm_HE : ∀ t, Real.exp (-(a * t ^ 2 / 4)) * ‖HE t‖ =
        Real.exp ((1 / (2 * ν) - 1 / 4) * a * t ^ 2) * ‖gE t‖ := fun t => by
      dsimp only [HE]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc,
        ← Real.exp_add]
      congr 2; ring
    rw [hnorm_HE y, hnorm_HE X]
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hEX : Real.exp (72 * a ^ 2 / ‖z‖ * y ^ 2 + 432 * a / √‖z‖ * y) > 0 := Real.exp_pos _
    have hg_ratio : ‖gE y‖ ^ 2 ≤
        ‖gE X‖ ^ 2 * Real.exp (72 * a ^ 2 / ‖z‖ * (X ^ 2 - y ^ 2) + 432 * a / √‖z‖ * (X - y)) := by
      have h1 : ‖gE y‖ ^ 2 * Real.exp (72 * a ^ 2 / ‖z‖ * y ^ 2 + 432 * a / √‖z‖ * y) ≤
          ‖gE X‖ ^ 2 * Real.exp (72 * a ^ 2 / ‖z‖ * X ^ 2 + 432 * a / √‖z‖ * X) := hΦle
      rw [← le_div_iff₀ hEX, mul_div_assoc, ← Real.exp_sub] at h1
      refine h1.trans (le_of_eq ?_); congr 2; ring
    have hexp_le : (2 : ℕ) * ((1 / (2 * ν) - 1 / 4) * a * y ^ 2) +
        (72 * a ^ 2 / ‖z‖ * (X ^ 2 - y ^ 2) + 432 * a / √‖z‖ * (X - y)) ≤
        (2 : ℕ) * ((1 / (2 * ν) - 1 / 4) * a * X ^ 2) := by
      push_cast
      have hdiff : (2 : ℝ) * ((1 / (2 * ν) - 1 / 4) * a * X ^ 2) -
          2 * ((1 / (2 * ν) - 1 / 4) * a * y ^ 2) = (1 / ν - 1 / 2) * a * (X ^ 2 - y ^ 2) := by
        field_simp [hν0.ne']; ring
      have hν_ge : (1 / 2 : ℝ) ≤ 1 / ν - 1 / 2 := by
        have : 1 ≤ 1 / ν := (one_le_div hν0).mpr hν2; linarith
      have hX2y2 : 0 ≤ X ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have hX2_lin : 1 / 2 * (X - y) ≤ X ^ 2 - y ^ 2 := by
        have : X ^ 2 - y ^ 2 = (X + y) * (X - y) := by ring
        rw [this]; nlinarith [hy.1, hy.2, hXhalf]
      have h72 : 72 * a ^ 2 / ‖z‖ ≤ a / 8 := by
        rw [div_le_div_iff₀ hzpos (by norm_num)]; nlinarith
      have h432 : 432 * a / √‖z‖ ≤ 3 * a / 16 := by
        rw [div_le_div_iff₀ hρpos (by norm_num)]; nlinarith
      have ht1 : 72 * a ^ 2 / ‖z‖ * (X ^ 2 - y ^ 2) ≤ a / 8 * (X ^ 2 - y ^ 2) :=
        mul_le_mul_of_nonneg_right h72 hX2y2
      have ht2 : 432 * a / √‖z‖ * (X - y) ≤ 3 * a / 16 * (X - y) :=
        mul_le_mul_of_nonneg_right h432 (by linarith only [hy.2])
      have ht3 : 3 * a / 16 * (X - y) ≤ 3 * a / 8 * (X ^ 2 - y ^ 2) := by
        nlinarith only [hX2_lin, ha]
      have ht4 : a / 2 * (X ^ 2 - y ^ 2) ≤ (1 / ν - 1 / 2) * a * (X ^ 2 - y ^ 2) := by
        have h1 : a / 2 ≤ (1 / ν - 1 / 2) * a := by nlinarith only [hν_ge, ha]
        exact mul_le_mul_of_nonneg_right h1 hX2y2
      have hsum : a / 8 * (X ^ 2 - y ^ 2) + 3 * a / 8 * (X ^ 2 - y ^ 2) = a / 2 * (X ^ 2 - y ^ 2) := by ring
      linarith only [hdiff, ht1, ht2, ht3, ht4, hsum]
    calc Real.exp (↑2 * ((1 / (2 * ν) - 1 / 4) * a * y ^ 2)) * ‖gE y‖ ^ 2
        ≤ Real.exp (↑2 * ((1 / (2 * ν) - 1 / 4) * a * y ^ 2)) *
            (‖gE X‖ ^ 2 * Real.exp (72 * a ^ 2 / ‖z‖ * (X ^ 2 - y ^ 2) + 432 * a / √‖z‖ * (X - y))) :=
          mul_le_mul_of_nonneg_left hg_ratio (Real.exp_pos _).le
      _ = Real.exp (↑2 * ((1 / (2 * ν) - 1 / 4) * a * y ^ 2) +
            (72 * a ^ 2 / ‖z‖ * (X ^ 2 - y ^ 2) + 432 * a / √‖z‖ * (X - y))) * ‖gE X‖ ^ 2 := by
          rw [mul_left_comm, ← Real.exp_add]
          ring
      _ ≤ Real.exp (↑2 * ((1 / (2 * ν) - 1 / 4) * a * X ^ 2)) * ‖gE X‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (sq_nonneg _)
  -- Now prove both conclusions for ANY `u` whose source vanishes on `[0, X₁)`
  refine ⟨Hc, hHc_norm, fun u G g hu hGg hg0 => ?_⟩
  have hrep := ouRep_spec ha (mem_formDomain_of_ouDomain ha u)
  have hdom := ouRep_domain ha u
  have hgc : ContinuousOn g (Ico 0 X₁) :=
    (continuousOn_const (c := (0 : ℂ))).congr fun t ht => hg0 t ht
  have hy_ode : ∀ x ∈ Ioo 0 X, HasDerivAt (ouRepD ha u)
      ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha u x +
        ((z - μ) + E x) * ouRep ha (u : 𝓗) x)) x := fun x hx => by
    have h := fuel_sol_classical_loc ha hν1 hν2 hVm hVc u hu hgc hGg hx.1 (lt_trans hx.2 hXX₁)
    rw [hg0 x ⟨hx.1.le, lt_trans hx.2 hXX₁⟩, sub_zero] at h
    exact h.congr_deriv (by ring)
  -- Exact Robin at EVERY `t ∈ [0, X]` via `cold_exact_robin_ode`
  have hrob_all : ∀ t ∈ Icc 0 X, ouRepD ha u t = (HE1 t / HE t) * ouRep ha (u : 𝓗) t := by
    intro t ht
    exact TransRed.cold_exact_robin_ode (a := a) hν0 ht.1
      (fun x hx => hdom.2.2.1 x hx.1)
      (fun x hx => hy_ode x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
      (hrep.1.mono fun x hx => hx.1) (hdom.1.mono fun x hx => hx.1) hdom.2.1
      (fun x _ => hHE x) (fun x hx => hHE1 x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
      (hHEc.mono (Icc_subset_Icc_right ht.2)) (hHE1c.mono (Icc_subset_Icc_right ht.2))
      hHEneu (hHEnz t ht)
  refine ⟨hrob_all X ⟨hX0.le, le_rfl⟩, fun y hy => ?_⟩
  -- `ouRep u / HE` has zero derivative on `(0, X)` hence is constant on `[0, X]`
  have hq_const : ouRep ha (u : 𝓗) y / HE y = ouRep ha (u : 𝓗) X / HE X := by
    have hder0 : ∀ t ∈ Ioo y X, HasDerivAt (fun s => ouRep ha (u : 𝓗) s / HE s) 0 t := by
      intro t ht
      have htI : t ∈ Icc 0 X := ⟨le_trans hy.1 ht.1.le, ht.2.le⟩
      have h1 := (hdom.2.2.1 t (lt_of_le_of_lt hy.1 ht.1)).div (hHE t) (hHEnz t htI)
      refine h1.congr_deriv ?_
      rw [hrob_all t htI]
      have hnz := hHEnz t htI
      field_simp; ring
    have hcont : ContinuousOn (fun s => ouRep ha (u : 𝓗) s / HE s) (Icc y X) :=
      (hrep.1.mono fun (s : ℝ) (hs : s ∈ Icc y X) => le_trans hy.1 hs.1).div
        (hHEc.mono (Icc_subset_Icc_left hy.1))
        fun (s : ℝ) (hs : s ∈ Icc y X) => hHEnz s ⟨le_trans hy.1 hs.1, hs.2⟩
    have h0 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hy.2 hcont
      (fun t ht => (hder0 t ht).hasDerivWithinAt) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h0
    exact (sub_eq_zero.mp h0.symm).symm
  have hu_prop : ouRep ha (u : 𝓗) y = (ouRep ha (u : 𝓗) X / HE X) * HE y := by
    have hnz := hHEnz y hy
    rw [← hq_const, div_mul_cancel₀ _ hnz]
  have hconj_eq : ∀ t, ‖conjRep ha (u : 𝓗) t‖ = Real.exp (-(a * t ^ 2 / 4)) * ‖ouRep ha (u : 𝓗) t‖ :=
    fun t => by
      unfold conjRep; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      congr 2; ring
  rw [hconj_eq y, hconj_eq X, hu_prop, norm_mul, norm_div]
  have hnzX : 0 < ‖HE X‖ := norm_pos_iff.mpr (hHEnz X ⟨hX0.le, le_rfl⟩)
  calc Real.exp (-(a * y ^ 2 / 4)) * (‖ouRep ha (u : 𝓗) X‖ / ‖HE X‖ * ‖HE y‖)
      = ‖ouRep ha (u : 𝓗) X‖ / ‖HE X‖ * (Real.exp (-(a * y ^ 2 / 4)) * ‖HE y‖) := by ring
    _ ≤ ‖ouRep ha (u : 𝓗) X‖ / ‖HE X‖ * (Real.exp (-(a * X ^ 2 / 4)) * ‖HE X‖) :=
        mul_le_mul_of_nonneg_left (hHE_decay y hy) (by positivity)
    _ = Real.exp (-(a * X ^ 2 / 4)) * ‖ouRep ha (u : 𝓗) X‖ := by field_simp [hnzX.ne']

end TransitionCold

/-! ### Section 3: Transition Frame Kernel Master Estimate & Local Frame Bound -/

section TransitionFrame

variable {a : ℝ}
local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Pointwise `frameQ` bound for `a ≤ ‖z‖ ≤ Kz * a²` (`1 ≤ Kz`). -/
lemma trans_frameQ_bound (ha : 0 < a) (ha1 : 1 ≤ a) {ν μ Kz : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (_hKz : 1 ≤ Kz) {z : ℂ} (haR : a ≤ ‖z‖) (hzhi : ‖z‖ ≤ Kz * a ^ 2)
    {x y : ℝ} (hy : 0 ≤ y) :
    ‖frameQ ha ν μ z x y‖ ^ 2 ≤
      2 * (Kz + 2) ^ 2 * a ^ 4 * (1 + y) ^ 4 * ‖ouRep ha ((thermalData ha).row z x) y‖ ^ 2 +
        2 * a ^ 2 * (1 + y) ^ 4 * ‖(wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y‖ ^ 2 := by
  let r := ouRep ha ((thermalData ha).row z x) y
  let d := (wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y
  have hR1 : 1 ≤ ‖z‖ := ha1.trans haR
  have hνa : 0 ≤ (1 - ν) * a := by nlinarith
  have hνa' : (1 - ν) * a ≤ a := by nlinarith
  have hc1 : ‖(1 - ν) * z - μ‖ ≤ (Kz + 1) * a ^ 2 := by
    have h1 : ‖(1 - (ν : ℂ)) * z‖ = (1 - ν) * ‖z‖ := by
      rw [norm_mul, show (1 - (ν : ℂ)) = ((1 - ν : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h2 : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    have h1a : (1 - ν) * ‖z‖ ≤ Kz * a ^ 2 := by nlinarith [norm_nonneg z]
    have h2a : μ ≤ a ^ 2 := by nlinarith
    calc ‖(1 - ν) * z - μ‖ ≤ ‖(1 - (ν : ℂ)) * z‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
      _ = (1 - ν) * ‖z‖ + μ := by rw [h1, h2]
      _ ≤ (Kz + 1) * a ^ 2 := by linarith
  have hB : ‖(y : ℂ) * d + r - (a : ℂ) * ((y : ℂ) * ((y : ℂ) * r))‖ ≤
      y * ‖d‖ + (1 + a * y ^ 2) * ‖r‖ := by
    have e1 : ‖(y : ℂ) * d‖ = y * ‖d‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
    have e2 : ‖(a : ℂ) * ((y : ℂ) * ((y : ℂ) * r))‖ = a * y ^ 2 * ‖r‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos ha, abs_of_nonneg hy]; ring
    calc _ ≤ ‖(y : ℂ) * d + r‖ + ‖(a : ℂ) * ((y : ℂ) * ((y : ℂ) * r))‖ := norm_sub_le _ _
      _ ≤ ‖(y : ℂ) * d‖ + ‖r‖ + ‖(a : ℂ) * ((y : ℂ) * ((y : ℂ) * r))‖ := by gcongr; exact norm_add_le _ _
      _ = y * ‖d‖ + (1 + a * y ^ 2) * ‖r‖ := by rw [e1, e2]; ring
  have hQ : ‖frameQ ha ν μ z x y‖ ≤ (Kz + 1) * a ^ 2 * ‖r‖ + a * (y * ‖d‖ + (1 + a * y ^ 2) * ‖r‖) := by
    unfold frameQ
    calc _ ≤ ‖((1 - ν) * z - μ) * conj r‖ + ‖(((1 - ν) * a : ℝ) : ℂ) *
          conj ((y : ℂ) * d + r - (a : ℂ) * ((y : ℂ) * ((y : ℂ) * r)))‖ := norm_sub_le _ _
      _ ≤ (Kz + 1) * a ^ 2 * ‖r‖ + a * (y * ‖d‖ + (1 + a * y ^ 2) * ‖r‖) := by
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hνa]
          gcongr
  have k1 : (Kz + 1) * a ^ 2 + a * (1 + a * y ^ 2) ≤ (Kz + 2) * a ^ 2 * (1 + y) ^ 2 := by
    have ha2 : a ≤ a ^ 2 := by nlinarith
    have h1y : 1 ≤ (1 + y) ^ 2 := by nlinarith
    have hy2 : y ^ 2 ≤ (1 + y) ^ 2 := by nlinarith
    have ha20 : 0 ≤ a ^ 2 := sq_nonneg a
    nlinarith
  have hr0 := norm_nonneg r
  have hd0 := norm_nonneg d
  have hQ' : ‖frameQ ha ν μ z x y‖ ≤ (Kz + 2) * a ^ 2 * (1 + y) ^ 2 * ‖r‖ + a * (1 + y) * ‖d‖ := by
    calc ‖frameQ ha ν μ z x y‖ ≤ ((Kz + 1) * a ^ 2 + a * (1 + a * y ^ 2)) * ‖r‖ + a * y * ‖d‖ := by
          linarith
      _ ≤ (Kz + 2) * a ^ 2 * (1 + y) ^ 2 * ‖r‖ + a * (1 + y) * ‖d‖ := by gcongr; linarith
  have hsq : ‖frameQ ha ν μ z x y‖ ^ 2 ≤
      2 * ((Kz + 2) * a ^ 2 * (1 + y) ^ 2 * ‖r‖) ^ 2 + 2 * (a * (1 + y) * ‖d‖) ^ 2 := by
    have h0 := norm_nonneg (frameQ ha ν μ z x y)
    nlinarith [sq_nonneg ((Kz + 2) * a ^ 2 * (1 + y) ^ 2 * ‖r‖ - a * (1 + y) * ‖d‖)]
  have hy2 : (1 + y) ^ 2 ≤ (1 + y) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc ‖frameQ ha ν μ z x y‖ ^ 2
      ≤ 2 * ((Kz + 2) * a ^ 2 * (1 + y) ^ 2 * ‖r‖) ^ 2 + 2 * (a * (1 + y) * ‖d‖) ^ 2 := hsq
    _ = 2 * (Kz + 2) ^ 2 * a ^ 4 * (1 + y) ^ 4 * ‖r‖ ^ 2 + 2 * a ^ 2 * (1 + y) ^ 2 * ‖d‖ ^ 2 := by ring
    _ ≤ 2 * (Kz + 2) ^ 2 * a ^ 4 * (1 + y) ^ 4 * ‖r‖ ^ 2 + 2 * a ^ 2 * (1 + y) ^ 4 * ‖d‖ ^ 2 := by gcongr

/-- **Transition `frameQ` master estimate**: on `(thermalData ha).Good z` with
`4225 ≤ ‖z‖ ≤ Kz * a²` (`1 ≤ a`, `1 ≤ Kz`), for every `x ≥ 0` and `k : ℕ`:
`∫_0^∞ (1 + y)^k m(y) |Q(y)|² dy ≤ 3 (k + 4)! (1 + x)^{k+4} (2¹³ (Kz + 2)² + 2¹⁵) a² √a`. -/
theorem trans_frameQ_master (ha : 0 < a) (ha1 : 1 ≤ a) {ν μ Kz : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hKz : 1 ≤ Kz) {z : ℂ}
    (h : (thermalData ha).Good z) (hR : 4225 ≤ ‖z‖) (hzhi : ‖z‖ ≤ Kz * a ^ 2)
    {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    IntegrableOn (fun y => (1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) (Ioi 0) ∧
      ∫ y in Ioi 0, (1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) ≤
        3 * (k + 4)! * (1 + x) ^ (k + 4) * (2 ^ 13 * (Kz + 2) ^ 2 + 2 ^ 15) * (a ^ 2 * √a) := by
  have hr := thermal_row_form ha h hx
  have hRpos : 0 < ‖z‖ := by linarith
  have haR : a ≤ ‖z‖ := by linarith [h.2, ha]
  let c : ℝ := √‖z‖ / 65
  have hsR : 65 ≤ √‖z‖ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 65)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hc1 : 1 ≤ c := by dsimp only [c]; rw [le_div_iff₀ (by norm_num)]; linarith
  let r := ouRep ha ((thermalData ha).row z x)
  let d : ℝ → ℂ := (wDer ha ((thermalData ha).row z x) : ℝ → ℂ)
  obtain ⟨i0, b0⟩ := thermal_row_M0 ha h hx
  obtain ⟨i1, b1⟩ := thermal_row_M1 ha h hx
  have hae : ∀ᵐ t ∂(ouMeasure a), Real.exp (2 * c * |t - x|) *
      ‖((thermalData ha).row z x : ℝ → ℂ) t‖ ^ 2 = Real.exp (2 * c * |t - x|) * ‖r t‖ ^ 2 := by
    filter_upwards [(ouRep_spec ha hr).2.1] with t ht; rw [ht]
  have i0' : Integrable (fun t => Real.exp (2 * c * |t - x|) * ‖r t‖ ^ 2) (ouMeasure a) := i0.congr hae
  have b0' : ∫ t, Real.exp (2 * c * |t - x|) * ‖r t‖ ^ 2 ∂(ouMeasure a) ≤ 2 ^ 12 / (‖z‖ * √‖z‖) := by
    rw [← integral_congr_ae hae]; exact b0
  let A : ℝ → ℝ := fun y => Real.exp (2 * c * |y - x|) * ‖r y‖ ^ 2
  let Bd : ℝ → ℝ := fun y => Real.exp (2 * c * |y - x|) * ‖d y‖ ^ 2
  have iA := integrableOn_ouW_mul ha i0'
  have iB := integrableOn_ouW_mul ha i1
  let K : ℝ := 3 * (k + 4)! * (1 + x) ^ (k + 4)
  have hK0 : 0 ≤ K := by positivity
  let c₁ : ℝ := 2 * (Kz + 2) ^ 2 * a ^ 4
  let c₂ : ℝ := 2 * a ^ 2
  have iDom : IntegrableOn (fun y => K * (c₁ * (ouW a y * A y) + c₂ * (ouW a y * Bd y))) (Ioi 0) :=
    ((iA.const_mul c₁).add (iB.const_mul c₂)).const_mul K
  have hpt : ∀ y ∈ Ioi (0 : ℝ), (1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) ≤
      K * (c₁ * (ouW a y * A y) + c₂ * (ouW a y * Bd y)) := by
    intro y hy
    have hy0 : 0 ≤ y := le_of_lt hy
    have hq := trans_frameQ_bound ha ha1 hν1 hν2 hμ0 hμ1 hKz haR hzhi (x := x) hy0
    have hab := poly_absorb hx hy0 hc1 (k + 4)
    have h1e : 1 ≤ Real.exp (c * |y - x|) := Real.one_le_exp (by positivity)
    have e : (1 + y) ^ k * (1 + y) ^ 4 = (1 + y) ^ (k + 4) := by rw [pow_add]
    have hw := (ouW_pos a y).le
    calc (1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)
        ≤ (1 + y) ^ k * Real.exp (c * |y - x|) * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) := by
          have : 0 ≤ (1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) := by positivity
          calc _ = 1 * ((1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) := (one_mul _).symm
            _ ≤ Real.exp (c * |y - x|) * ((1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) :=
                mul_le_mul_of_nonneg_right h1e this
            _ = _ := by ring
      _ ≤ (1 + y) ^ k * Real.exp (c * |y - x|) *
            (ouW a y * (c₁ * (1 + y) ^ 4 * ‖r y‖ ^ 2 + c₂ * (1 + y) ^ 4 * ‖d y‖ ^ 2)) := by
          gcongr
      _ = ((1 + y) ^ (k + 4) * Real.exp (c * |y - x|)) *
            (ouW a y * (c₁ * ‖r y‖ ^ 2 + c₂ * ‖d y‖ ^ 2)) := by rw [← e]; ring
      _ ≤ (K * Real.exp (2 * c * |y - x|)) * (ouW a y * (c₁ * ‖r y‖ ^ 2 + c₂ * ‖d y‖ ^ 2)) := by
          gcongr
      _ = K * (c₁ * (ouW a y * A y) + c₂ * (ouW a y * Bd y)) := by dsimp only [A, Bd]; ring
  have hmeasL : AEStronglyMeasurable (fun y => (1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2))
      (volume.restrict (Ioi 0)) :=
    (((continuous_const.add continuous_id).pow k).aestronglyMeasurable).mul
      ((continuous_ouW a).aestronglyMeasurable.mul ((aesm_frameQ ha hr).norm.pow 2))
  have iL : IntegrableOn (fun y => (1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) (Ioi 0) :=
    Integrable.mono' iDom hmeasL ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith [hy.out]) _)
          (mul_nonneg (ouW_pos a y).le (sq_nonneg _)))]
        exact hpt y hy))
  refine ⟨iL, ?_⟩
  have hmono := setIntegral_mono_on iL iDom measurableSet_Ioi hpt
  rw [integral_const_mul, integral_add (iA.const_mul c₁) (iB.const_mul c₂),
    integral_const_mul, integral_const_mul, ← integral_ouMeasure_real,
    ← integral_ouMeasure_real] at hmono
  have hstep1 : c₁ * (2 ^ 12 / (‖z‖ * √‖z‖)) ≤ 2 ^ 13 * (Kz + 2) ^ 2 * (a ^ 2 * √a) := by
    dsimp only [c₁]
    have hsa : √a ≤ √‖z‖ := Real.sqrt_le_sqrt haR
    have hdiv : a ^ 4 / (‖z‖ * √‖z‖) ≤ a ^ 2 * √a := by
      rw [div_le_iff₀ (mul_pos hRpos (Real.sqrt_pos.mpr hRpos))]
      calc a ^ 4 = a ^ 2 * (a * a) := by ring
        _ = a ^ 2 * (a * (√a * √a)) := by rw [Real.mul_self_sqrt ha.le]
        _ = a ^ 2 * √a * (a * √a) := by ring
        _ ≤ a ^ 2 * √a * (‖z‖ * √‖z‖) := by gcongr
    calc 2 * (Kz + 2) ^ 2 * a ^ 4 * (2 ^ 12 / (‖z‖ * √‖z‖))
        = 2 ^ 13 * (Kz + 2) ^ 2 * (a ^ 4 / (‖z‖ * √‖z‖)) := by ring
      _ ≤ 2 ^ 13 * (Kz + 2) ^ 2 * (a ^ 2 * √a) := by gcongr
  have hstep2 : c₂ * (2 ^ 14 / √‖z‖) ≤ 2 ^ 15 * (a ^ 2 * √a) := by
    dsimp only [c₂]
    have hsa : √a ≤ √‖z‖ := Real.sqrt_le_sqrt haR
    have hdiv : a ^ 2 / √‖z‖ ≤ a ^ 2 * √a := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hRpos)]
      have h1 : 1 ≤ √a * √‖z‖ := by
        have h1a : 1 ≤ √a := Real.one_le_sqrt.mpr ha1
        have h1z : 1 ≤ √‖z‖ := h1a.trans hsa
        nlinarith
      nlinarith [sq_nonneg a]
    calc 2 * a ^ 2 * (2 ^ 14 / √‖z‖) = 2 ^ 15 * (a ^ 2 / √‖z‖) := by ring
      _ ≤ 2 ^ 15 * (a ^ 2 * √a) := by gcongr
  have hcomb : c₁ * ∫ y, A y ∂(ouMeasure a) + c₂ * ∫ y, Bd y ∂(ouMeasure a) ≤
      (2 ^ 13 * (Kz + 2) ^ 2 + 2 ^ 15) * (a ^ 2 * √a) := by
    have h1 : c₁ * ∫ y, A y ∂(ouMeasure a) ≤ c₁ * (2 ^ 12 / (‖z‖ * √‖z‖)) :=
      mul_le_mul_of_nonneg_left b0' (by dsimp only [c₁]; positivity)
    have h2 : c₂ * ∫ y, Bd y ∂(ouMeasure a) ≤ c₂ * (2 ^ 14 / √‖z‖) :=
      mul_le_mul_of_nonneg_left b1 (by dsimp only [c₂]; positivity)
    linarith
  exact hmono.trans ((mul_le_mul_of_nonneg_left hcomb hK0).trans (le_of_eq (by dsimp only [K]; ring)))

set_option maxHeartbeats 800000 in
/-- **Transition local frame bound (`conjRep ha (B_z u) x`)**:
given `u ∈ ouDomain ha` with cold decay `‖conjRep u y‖ ≤ ‖conjRep u b‖` on `[0, b]`,
strip bound `‖conjRep u y‖ ≤ M_loc` on `[b, xZ]`, hot potential lower bound
`P² / (800 (1 + y)²) ≤ E y` for `y ≥ xZ`, and `‖SE u‖ ≤ M_E`, we obtain for EVERY `x ∈ [0, 3/2]`:
`‖conjRep ha (B_z u) x‖ ≤ ν ‖conjRep ha u x‖ + (5/4) √B₀ * M_loc + √800 * √B₂ * M_E / P`,
where `B_k = 3 (k + 4)! (5/2)^{k+4} (2¹³ (Kz + 2)² + 2¹⁵) a² √a`. -/
theorem trans_conjRep_frame_bound (ha : 0 < a) (ha1 : 1 ≤ a) {ν μ Kz P Mloc ME b xZ x : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hKz : 1 ≤ Kz)
    (hP : 0 < P) (hMloc : 0 ≤ Mloc) (hME : 0 ≤ ME) (hb0 : 0 < b) (hbxZ : b ≤ xZ)
    (hxZ32 : xZ ≤ 3 / 2) (hx0 : 0 ≤ x) (hx32 : x ≤ 3 / 2)
    {z : ℂ} (h : (thermalData ha).Good z) (hR : 4225 ≤ ‖z‖) (hzhi : ‖z‖ ≤ Kz * a ^ 2)
    (Pr : CoupledProfile) (hhot : ∀ y, xZ ≤ y → P ^ 2 / (800 * (1 + y) ^ 2) ≤ Pr.E y)
    (u : ouDomain ha)
    (hcold : ∀ y ∈ Icc 0 b, ‖conjRep ha (u : 𝓗) y‖ ≤ ‖conjRep ha (u : 𝓗) b‖)
    (hstrip : ∀ y ∈ Icc b xZ, ‖conjRep ha (u : 𝓗) y‖ ≤ Mloc)
    (hSE : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ≤ ME) :
    let Cq := 2 ^ 13 * (Kz + 2) ^ 2 + 2 ^ 15
    let B₀ := 3 * (4 : ℕ)! * (5 / 2 : ℝ) ^ 4 * Cq * (a ^ 2 * √a)
    let B₂ := 3 * (6 : ℕ)! * (5 / 2 : ℝ) ^ 6 * Cq * (a ^ 2 * √a)
    ‖conjRep ha (frameOp ha z h.ne_zero ν μ (u : 𝓗)) x‖ ≤
      ν * ‖conjRep ha (u : 𝓗) x‖ + 5 / 4 * √B₀ * Mloc + √800 * √B₂ * ME / P := by
  intro Cq B₀ B₂
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀, Cq]; positivity
  have hB₂_pos : 0 < B₂ := by dsimp only [B₂, Cq]; positivity
  -- Exact identity: `conjRep (B_z u) x = ν conjRep u x + ∫_{Ioi 0} (√m(y) Q(y)) conjRep u y dy`
  have hfid := frame_identity ha h hx0 u ν μ
  have hmul_id : conjRep ha (frameOp ha z h.ne_zero ν μ (u : 𝓗)) x =
      (ν : ℂ) * conjRep ha (u : 𝓗) x +
        ∫ y in Ioi 0, (Real.exp (-(a * y ^ 2 / 4)) : ℂ) * frameQ ha ν μ z x y *
          conjRep ha (u : 𝓗) y := by
    unfold conjRep
    rw [hfid, mul_add, ← integral_const_mul]
    congr 1
    · ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      rw [frameKernel_eq ha ν μ z x y]
      have hexp_x : Real.exp (-(a * x ^ 2) / 4) * Real.exp (a * x ^ 2 / 4) = 1 := by
        rw [← Real.exp_add, show -(a * x ^ 2) / 4 + a * x ^ 2 / 4 = 0 by ring, Real.exp_zero]
      have hexp_y : ouW a y = Real.exp (-(a * y ^ 2 / 4)) * Real.exp (-(a * y ^ 2) / 4) := by
        unfold ouW; rw [← Real.exp_add]; congr 1; ring
      have hCx : ((Real.exp (-(a * x ^ 2) / 4) : ℝ) : ℂ) * ((Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hexp_x, Complex.ofReal_one]
      have hCy : (ouW a y : ℂ) =
          ((Real.exp (-(a * y ^ 2 / 4)) : ℝ) : ℂ) * ((Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← hexp_y]
      rw [hCy]
      calc ((Real.exp (-(a * x ^ 2) / 4) : ℝ) : ℂ) *
            (((Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) *
              (((Real.exp (-(a * y ^ 2 / 4)) : ℝ) : ℂ) * ((Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ)) *
              frameQ ha ν μ z x y * ouRep ha (u : 𝓗) y)
          = (((Real.exp (-(a * x ^ 2) / 4) : ℝ) : ℂ) * ((Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ)) *
              (((Real.exp (-(a * y ^ 2 / 4)) : ℝ) : ℂ) * frameQ ha ν μ z x y *
                (((Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ) * ouRep ha (u : 𝓗) y)) := by ring
        _ = _ := by rw [hCx, one_mul]
  -- Master `Q` integrals for `k = 0` and `k = 2`
  obtain ⟨hiQ0, hbQ0⟩ := trans_frameQ_master ha ha1 hν1 hν2 hμ0 hμ1 hKz h hR hzhi hx0 0
  obtain ⟨hiQ2, hbQ2⟩ := trans_frameQ_master ha ha1 hν1 hν2 hμ0 hμ1 hKz h hR hzhi hx0 2
  have h1x4 : (1 + x) ^ 4 ≤ (5 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h1x6 : (1 + x) ^ 6 ≤ (5 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
  have hiQ0' : IntegrableOn (fun y => ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using hiQ0
  have hbQ0' : ∫ y in Ioi 0, ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2 ≤ B₀ := by
    have h1 : ∫ y in Ioi 0, ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2 ≤
        3 * (4 : ℕ)! * (1 + x) ^ 4 * Cq * (a ^ 2 * √a) := by
      simpa only [pow_zero, one_mul, zero_add] using hbQ0
    exact h1.trans (by dsimp only [B₀, Cq]; gcongr)
  have hbQ2' : ∫ y in Ioi 0, (1 + y) ^ 2 * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) ≤ B₂ := by
    refine hbQ2.trans (by dsimp only [B₂, Cq]; gcongr)
  -- Integrand & norm formula
  let F : ℝ → ℂ := fun y =>
    (Real.exp (-(a * y ^ 2 / 4)) : ℂ) * frameQ ha ν μ z x y * conjRep ha (u : 𝓗) y
  have hFnorm : ∀ y, ‖F y‖ = √(ouW a y) * ‖frameQ ha ν μ z x y‖ * ‖conjRep ha (u : 𝓗) y‖ := fun y => by
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    congr 2
    rw [ouW, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := by
    have hr := thermal_row_form ha h hx0
    have huf := mem_formDomain_of_ouDomain ha u
    have h1 : AEStronglyMeasurable (fun y => conjRep ha (u : 𝓗) y) (volume.restrict (Ioi 0)) :=
      (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn.mul
        (ouRep_spec ha huf).1).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable).mul
      (aesm_frameQ ha hr)).mul h1
  -- Piece 1: `Ioc 0 xZ`
  have hloc_all : ∀ y ∈ Ioc 0 xZ, ‖conjRep ha (u : 𝓗) y‖ ≤ Mloc := fun y hy => by
    rcases le_or_gt y b with hyb | hyb
    · exact (hcold y ⟨hy.1.le, hyb⟩).trans (hstrip b ⟨le_rfl, hbxZ⟩)
    · exact hstrip y ⟨hyb.le, hy.2⟩
  let t₀ : ℝ := √B₀
  have ht₀ : 0 < t₀ := Real.sqrt_pos.mpr hB₀_pos
  have hpt1 : ∀ y ∈ Ioc 0 xZ, ‖F y‖ ≤
      Mloc * (1 / (2 * t₀) * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) + t₀ / 2) := fun y hy => by
    rw [hFnorm y]
    have hQ0 : 0 ≤ √(ouW a y) * ‖frameQ ha ν μ z x y‖ := by positivity
    have ham : √(ouW a y) * ‖frameQ ha ν μ z x y‖ ≤
        1 / (2 * t₀) * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) + t₀ / 2 := by
      have hsq := sq_nonneg (√(ouW a y) * ‖frameQ ha ν μ z x y‖ - t₀)
      have he : (√(ouW a y) * ‖frameQ ha ν μ z x y‖) ^ 2 = ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (ouW_pos a y).le]
      have ediff : 1 / (2 * t₀) * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) + t₀ / 2 -
          √(ouW a y) * ‖frameQ ha ν μ z x y‖ =
          (√(ouW a y) * ‖frameQ ha ν μ z x y‖ - t₀) ^ 2 / (2 * t₀) := by
        rw [sub_sq, he]; field_simp [ht₀.ne']; ring
      have hnn : 0 ≤ (√(ouW a y) * ‖frameQ ha ν μ z x y‖ - t₀) ^ 2 / (2 * t₀) :=
        div_nonneg hsq (by positivity)
      linarith only [ediff, hnn]
    have hnn_lhs : 0 ≤ 1 / (2 * t₀) * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) + t₀ / 2 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg (ouW_pos a y).le (sq_nonneg _))) (by positivity)
    calc √(ouW a y) * ‖frameQ ha ν μ z x y‖ * ‖conjRep ha (u : 𝓗) y‖
        ≤ (1 / (2 * t₀) * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) + t₀ / 2) * Mloc :=
          mul_le_mul ham (hloc_all y hy) (norm_nonneg _) hnn_lhs
      _ = _ := by ring
  have hdom1 : IntegrableOn (fun y => Mloc * (1 / (2 * t₀) * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) +
      t₀ / 2)) (Ioc 0 xZ) :=
    (((hiQ0'.mono_set Ioc_subset_Ioi_self).const_mul _).add
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).const_mul Mloc
  have hF1_int : IntegrableOn F (Ioc 0 xZ) :=
    Integrable.mono' hdom1 (hF_meas.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hpt1))
  have hI1 : ‖∫ y in Ioc 0 xZ, F y‖ ≤ 5 / 4 * √B₀ * Mloc := by
    have h1 := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hF1_int.norm hdom1 measurableSet_Ioc hpt1)
    rw [integral_const_mul, integral_add ((hiQ0'.mono_set Ioc_subset_Ioi_self).const_mul _)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      integral_const_mul, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by linarith), sub_zero] at h1
    have hQsub : ∫ y in Ioc 0 xZ, ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2 ≤ B₀ :=
      (setIntegral_mono_set hiQ0' (ae_of_all _ fun y => mul_nonneg (ouW_pos a y).le (sq_nonneg _))
        (Eventually.of_forall Ioc_subset_Ioi_self)).trans hbQ0'
    have h2 : 1 / (2 * t₀) * (∫ y in Ioc 0 xZ, ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) + xZ * (t₀ / 2) ≤
        1 / (2 * t₀) * B₀ + (3 / 2) * (t₀ / 2) := by gcongr
    have h3 : 1 / (2 * t₀) * B₀ + (3 / 2) * (t₀ / 2) = 5 / 4 * √B₀ := by
      have ht2 : t₀ ^ 2 = B₀ := Real.sq_sqrt hB₀_pos.le
      dsimp only [t₀] at ht2 ⊢; field_simp [ht₀.ne']; linarith
    refine h1.trans ?_
    calc Mloc * (1 / (2 * t₀) * (∫ y in Ioc 0 xZ, ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) + xZ * (t₀ / 2))
        ≤ Mloc * (5 / 4 * √B₀) := mul_le_mul_of_nonneg_left (h2.trans (le_of_eq h3)) hMloc
      _ = 5 / 4 * √B₀ * Mloc := by ring
  -- Piece 2: `Ioi xZ`
  have huf := mem_formDomain_of_ouDomain ha u
  have hSE_eq : ∫ y in Ioi 0, ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) =
      ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 := by
    rw [show (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗) = mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound (u : 𝓗)
        from rfl,
      norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound huf, integral_ouMeasure_real]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    show ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) =
      ouW a y * (Real.sqrt (Pr.E y) ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2)
    rw [Real.sq_sqrt (Pr.hE0 y)]
  have hSE_int : IntegrableOn (fun y => ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) (Ioi 0) := by
    have h1 : Integrable (fun y => Pr.SE.f y ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2) (ouMeasure a) := by
      have h2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
        ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)))).mp (Lp.memLp _)
      refine h2.congr ?_
      filter_upwards [Pr.SE.op_ae (u : 𝓗), (ouRep_spec ha huf).2.1] with y hy1 hy2
      rw [hy1, hy2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    refine (integrableOn_ouW_mul ha h1).congr_fun (fun y _ => ?_) measurableSet_Ioi
    show ouW a y * (Real.sqrt (Pr.E y) ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2) = _
    rw [Real.sq_sqrt (Pr.hE0 y)]
  have hsub2 : Ioi xZ ⊆ Ioi 0 := Ioi_subset_Ioi (by linarith)
  have hhot_pt : ∀ y ∈ Ioi xZ, ‖conjRep ha (u : 𝓗) y‖ ^ 2 / (1 + y) ^ 2 ≤
      800 / P ^ 2 * (ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) := fun y hy => by
    have hconj2 : ‖conjRep ha (u : 𝓗) y‖ ^ 2 = ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 := by
      unfold conjRep ouW
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
        ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hEy := hhot y hy.out.le
    have h1y : 0 < (1 + y) ^ 2 := by have : 0 < y := lt_trans (by linarith) hy; positivity
    have hdiv : 1 / (1 + y) ^ 2 ≤ 800 / P ^ 2 * Pr.E y := by
      rw [div_le_iff₀ h1y]
      have h800 : P ^ 2 ≤ 800 * (1 + y) ^ 2 * Pr.E y := by
        rw [div_le_iff₀ (by positivity)] at hEy; linarith
      calc (1 : ℝ) = P ^ 2 / P ^ 2 := (div_self (by positivity)).symm
        _ ≤ (800 * (1 + y) ^ 2 * Pr.E y) / P ^ 2 := div_le_div_of_nonneg_right h800 (by positivity)
        _ = 800 / P ^ 2 * Pr.E y * (1 + y) ^ 2 := by ring
    rw [hconj2, div_eq_mul_inv, show ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 * ((1 + y) ^ 2)⁻¹ =
        (1 / (1 + y) ^ 2) * (ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) by ring]
    calc (1 / (1 + y) ^ 2) * (ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)
        ≤ (800 / P ^ 2 * Pr.E y) * (ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hdiv (mul_nonneg (ouW_pos a y).le (sq_nonneg _))
      _ = _ := by ring
  have hF2_bound : IntegrableOn F (Ioi xZ) ∧ ‖∫ y in Ioi xZ, F y‖ ≤ √800 * √B₂ * ME / P := by
    by_cases hME0 : ME = 0
    · have huSE0 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ = 0 := le_antisymm (hSE.trans hME0.le) (norm_nonneg _)
      have hI0 : ∫ y in Ioi xZ, ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) = 0 := by
        refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioi fun y _ => by
          have := Pr.hE0 y; have := (ouW_pos a y).le; positivity)
        have hle := setIntegral_mono_set hSE_int (ae_of_all _ fun y => by
          have := Pr.hE0 y; have := (ouW_pos a y).le; positivity) (Eventually.of_forall hsub2)
        rw [hSE_eq, huSE0, zero_pow two_ne_zero] at hle; exact hle
      have hae0 : ∀ᵐ y ∂(volume.restrict (Ioi xZ)),
          ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y => by
          have := Pr.hE0 y; have := (ouW_pos a y).le; positivity) (hSE_int.mono_set hsub2)).mp hI0
      have hFae0 : ∀ᵐ y ∂(volume.restrict (Ioi xZ)), F y = 0 := by
        filter_upwards [hae0, ae_restrict_mem measurableSet_Ioi] with y hy0 hyI
        have hc0 : ‖conjRep ha (u : 𝓗) y‖ ^ 2 / (1 + y) ^ 2 ≤ 0 := by
          have := hhot_pt y hyI; rwa [hy0, mul_zero] at this
        have h1y : 0 < (1 + y) ^ 2 := by have : 0 < y := lt_trans (by linarith) hyI; positivity
        have hcn0 : ‖conjRep ha (u : 𝓗) y‖ = 0 := by
          by_contra hne
          have hpos : 0 < ‖conjRep ha (u : 𝓗) y‖ ^ 2 / (1 + y) ^ 2 :=
            div_pos (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))) h1y
          linarith only [hc0, hpos]
        rw [norm_eq_zero] at hcn0
        simp only [F, hcn0, mul_zero]
      have hint0 : IntegrableOn F (Ioi xZ) := (integrableOn_zero (μ := volume) (s := Ioi xZ)).congr_fun_ae
        (hFae0.mono fun y hy => hy.symm)
      refine ⟨hint0, ?_⟩
      rw [integral_congr_ae hFae0, integral_zero, norm_zero, hME0, mul_zero, zero_div]
    · have hMEpos : 0 < ME := lt_of_le_of_ne hME (Ne.symm hME0)
      let t₂ : ℝ := P * √B₂ / (√800 * ME)
      have ht₂ : 0 < t₂ := by positivity
      have hpt2 : ∀ y ∈ Ioi xZ, ‖F y‖ ≤
          1 / (2 * t₂) * ((1 + y) ^ 2 * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) +
            t₂ / 2 * (800 / P ^ 2 * (ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2))) := by
        intro y hy
        rw [hFnorm y]
        have h1y : 0 < 1 + y := by have : 0 < y := lt_trans (by linarith) hy; linarith
        let Xy : ℝ := (1 + y) * √(ouW a y) * ‖frameQ ha ν μ z x y‖
        let Yy : ℝ := ‖conjRep ha (u : 𝓗) y‖ / (1 + y)
        have hXY : √(ouW a y) * ‖frameQ ha ν μ z x y‖ * ‖conjRep ha (u : 𝓗) y‖ = Xy * Yy := by
          dsimp only [Xy, Yy]; field_simp [h1y.ne']
        have hX2 : Xy ^ 2 = (1 + y) ^ 2 * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) := by
          dsimp only [Xy]; rw [mul_pow, mul_pow, Real.sq_sqrt (ouW_pos a y).le]; ring
        have hY2 : Yy ^ 2 ≤ 800 / P ^ 2 * (ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) := by
          dsimp only [Yy]; rw [div_pow]; exact hhot_pt y hy
        have ham : Xy * Yy ≤ 1 / (2 * t₂) * Xy ^ 2 + t₂ / 2 * Yy ^ 2 := by
          have hsq := sq_nonneg (Xy - t₂ * Yy)
          have e : 1 / (2 * t₂) * Xy ^ 2 + t₂ / 2 * Yy ^ 2 - Xy * Yy =
              (Xy - t₂ * Yy) ^ 2 / (2 * t₂) := by field_simp [ht₂.ne']; ring
          have : 0 ≤ (Xy - t₂ * Yy) ^ 2 / (2 * t₂) := div_nonneg hsq (by positivity)
          linarith
        rw [hXY]; refine ham.trans ?_; rw [hX2]; gcongr
      have hdom2 : IntegrableOn (fun y =>
          1 / (2 * t₂) * ((1 + y) ^ 2 * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) +
            t₂ / 2 * (800 / P ^ 2 * (ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)))) (Ioi xZ) :=
        ((hiQ2.mono_set hsub2).const_mul _).add (((hSE_int.mono_set hsub2).const_mul _).const_mul _)
      have hF2_int : IntegrableOn F (Ioi xZ) :=
        Integrable.mono' hdom2 (hF_meas.mono_set hsub2)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpt2))
      refine ⟨hF2_int, ?_⟩
      have h1 := (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hF2_int.norm hdom2 measurableSet_Ioi hpt2)
      rw [integral_add ((hiQ2.mono_set hsub2).const_mul _)
            (((hSE_int.mono_set hsub2).const_mul _).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul] at h1
      have hQ2sub : ∫ y in Ioi xZ, (1 + y) ^ 2 * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) ≤ B₂ :=
        (setIntegral_mono_set hiQ2 (ae_of_all _ fun y => mul_nonneg (sq_nonneg _)
          (mul_nonneg (ouW_pos a y).le (sq_nonneg _))) (Eventually.of_forall hsub2)).trans hbQ2'
      have hSEsub : ∫ y in Ioi xZ, ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) ≤ ME ^ 2 := by
        have hle := setIntegral_mono_set hSE_int (ae_of_all _ fun y => by
          have := Pr.hE0 y; have := (ouW_pos a y).le; positivity) (Eventually.of_forall hsub2)
        rw [hSE_eq] at hle
        exact hle.trans (pow_le_pow_left₀ (norm_nonneg _) hSE 2)
      have h2 : 1 / (2 * t₂) * (∫ y in Ioi xZ, (1 + y) ^ 2 * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) +
          t₂ / 2 * (800 / P ^ 2 * ∫ y in Ioi xZ, ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) ≤
          1 / (2 * t₂) * B₂ + t₂ / 2 * (800 / P ^ 2 * ME ^ 2) := by gcongr
      have h3 : 1 / (2 * t₂) * B₂ + t₂ / 2 * (800 / P ^ 2 * ME ^ 2) = √800 * √B₂ * ME / P := by
        have h800 : √(800 : ℝ) ^ 2 = 800 := Real.sq_sqrt (by norm_num)
        have hB2sq : √B₂ ^ 2 = B₂ := Real.sq_sqrt hB₂_pos.le
        dsimp only [t₂]
        have hs8 : √(800 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsB : √B₂ ≠ 0 := (Real.sqrt_pos.mpr hB₂_pos).ne'
        field_simp [hP.ne', hMEpos.ne', hs8, hsB]
        nlinarith [h800, hB2sq]
      exact h1.trans (h2.trans (le_of_eq h3))
  -- Combine `Ioi 0 = Ioc 0 xZ ∪ Ioi xZ`
  have hunion : Ioi (0 : ℝ) = Ioc 0 xZ ∪ Ioi xZ := (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  have hdisj : Disjoint (Ioc 0 xZ) (Ioi xZ) := Ioc_disjoint_Ioi_same
  have hsplit : ∫ y in Ioi 0, F y = (∫ y in Ioc 0 xZ, F y) + ∫ y in Ioi xZ, F y := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hF1_int hF2_bound.1]
  rw [hmul_id]
  change ‖(ν : ℂ) * conjRep ha (u : 𝓗) x + ∫ y in Ioi 0, F y‖ ≤ _
  rw [hsplit]
  have hν_norm : ‖(ν : ℂ) * conjRep ha (u : 𝓗) x‖ = ν * ‖conjRep ha (u : 𝓗) x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  calc ‖(ν : ℂ) * conjRep ha (u : 𝓗) x + ((∫ y in Ioc 0 xZ, F y) + ∫ y in Ioi xZ, F y)‖
      ≤ ‖(ν : ℂ) * conjRep ha (u : 𝓗) x‖ + (‖∫ y in Ioc 0 xZ, F y‖ + ‖∫ y in Ioi xZ, F y‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ = ν * ‖conjRep ha (u : 𝓗) x‖ + ‖∫ y in Ioc 0 xZ, F y‖ + ‖∫ y in Ioi xZ, F y‖ := by
        rw [hν_norm]; ring
    _ ≤ ν * ‖conjRep ha (u : 𝓗) x‖ + 5 / 4 * √B₀ * Mloc + √800 * √B₂ * ME / P := by
        linarith [hI1, hF2_bound.2]

end TransitionFrame

/-! ### Section 4: Lemma `burntransitionv4:scalar` for the Constructed Family -/

section BurnTransitionScalarFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- Opaque bundle of `β`-independent constants for `burntransitionv4_scalar_family`. -/
private structure BurnTransScalarConsts where
  Kz : ℝ
  KW : ℝ
  L₀ : ℝ
  Cq : ℝ
  CB0 : ℝ
  CB2 : ℝ
  C_hs : ℝ
  C_loc1 : ℝ
  C_fr0 : ℝ
  C_fr1 : ℝ
  C_locE : ℝ
  C_locr : ℝ
  C_fb : ℝ
  C_N : ℝ

private noncomputable def mkBurnTransScalarConsts (ν Astar M KN C₀ : ℝ) : BurnTransScalarConsts :=
  let Kz := max 1 (2 * Astar)
  let KW := KN + M + 1800
  let Crob := 17 + 36 * Real.sqrt Kz
  let L_rob := 1 + Real.sqrt (24 * 12 * Real.exp 1 * 42 * (KW + 1) * Crob * 9)
  let L₀ := max (max (max 1 (240 * (KW + 1))) (max (5040 * 729 * C₀) 26)) L_rob
  let Cq := 2 ^ 13 * (Kz + 2) ^ 2 + 2 ^ 15
  let CB0 := Real.sqrt (3 * (4 : ℕ)! * (5 / 2 : ℝ) ^ 4 * Cq)
  let CB2 := Real.sqrt (3 * (6 : ℕ)! * (5 / 2 : ℝ) ^ 6 * Cq)
  let C_hs := Real.sqrt (384 * Real.exp 1 * 42 * 3 * (KW + 1) / ν + 2048)
  let C_loc1 := 2 * Real.exp 1 * Real.sqrt (72 * 42 * (KW + 1) / ν)
  let C_fr0 := C_loc1 + 5 / 4 * CB0 * C_loc1 + Real.sqrt 800 * CB2 * 16
  let C_fr1 := C_fr0 + 192
  let C_locE := Real.exp 1 * Real.sqrt 2 * (C_loc1 + C_fr1) + 64 * Real.exp 1 * Real.sqrt 2
  let C_locr := 2 * Real.sqrt (KW + 1) * (Real.exp 1 * Real.sqrt 2 * (C_loc1 + C_fr0)) +
    192 * Real.exp 1 * Real.sqrt 2
  let C_fb := Real.sqrt (3 * C_fr1 ^ 2 + 49 * 64)
  let C_N := max (max C_hs (max C_locE C_locr)) C_fb + 1
  { Kz := Kz, KW := KW, L₀ := L₀, Cq := Cq, CB0 := CB0, CB2 := CB2, C_hs := C_hs,
    C_loc1 := C_loc1, C_fr0 := C_fr0, C_fr1 := C_fr1, C_locE := C_locE, C_locr := C_locr,
    C_fb := C_fb, C_N := C_N }

private lemma strip_window_arith {a Ps KW L : ℝ} (ha : 800 ≤ a) (hPs0 : 0 < Ps)
    (hL : L = Real.log Ps) (hLa : L ≤ a) (ha3 : a ≤ 3 * L) (hKW1 : 1 ≤ KW)
    (hLbig : 240 * (KW + 1) ≤ L) :
    let Z := KW * L
    1 ≤ L ∧ 2 ≤ Ps ∧ 23 ≤ Z ∧ Z + 3 ≤ Ps / 4 ∧ 3 * a * (Z + 2) ≤ Ps ∧
      2 * a * (Z + 1) ≤ Ps ∧ 160 * a ≤ Ps ∧ Z + 1 ≤ (KW + 1) * a := by
  intro Z
  have hL480 : 480 ≤ L := by nlinarith
  have hL1 : 1 ≤ L := by linarith
  have hPsL : Ps = Real.exp L := by rw [hL, Real.exp_log hPs0]
  have hPs_ge4 : L ^ 4 / 24 ≤ Ps := by
    have h4 := Real.pow_div_factorial_le_exp L (by linarith) 4
    norm_num [Nat.factorial] at h4; linarith [hPsL]
  have hL2 : L ^ 2 ≤ Ps := by
    have hsq : L ^ 2 ≤ L ^ 4 / 24 := by
      have e4 : L ^ 4 = L ^ 2 * L ^ 2 := by ring
      have h24 : (24 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith [sq_nonneg L]
    linarith
  have hPs2 : 2 ≤ Ps := by nlinarith
  have hZ23 : 23 ≤ Z := by nlinarith
  have hZ3_le : Z + 3 ≤ (KW + 1) * L := by dsimp only [Z]; nlinarith
  have hZ4 : Z + 3 ≤ Ps / 4 := by
    have h1 : 4 * (Z + 3) ≤ 4 * ((KW + 1) * L) := by linarith
    have h2 : 4 * ((KW + 1) * L) ≤ L ^ 2 := by nlinarith
    linarith
  have h3aZ : 3 * a * (Z + 2) ≤ Ps := by
    have h1 : 3 * a * (Z + 2) ≤ 9 * L * ((KW + 1) * L) := by
      have ha0 : 0 ≤ a := by linarith
      have hZ0 : 0 ≤ Z + 2 := by nlinarith
      have hZ2_le : Z + 2 ≤ (KW + 1) * L := by linarith only [hZ3_le]
      calc 3 * a * (Z + 2) ≤ 3 * (3 * L) * ((KW + 1) * L) := by gcongr
        _ = 9 * L * ((KW + 1) * L) := by ring
    have h2 : 9 * L * ((KW + 1) * L) ≤ L ^ 4 / 24 := by
      have h2a : 216 * (KW + 1) ≤ L ^ 2 := by nlinarith
      have h2b := mul_le_mul_of_nonneg_right h2a (sq_nonneg L)
      nlinarith
    linarith
  have h2aZ1 : 2 * a * (Z + 1) ≤ Ps := by nlinarith
  have h160a : 160 * a ≤ Ps := by nlinarith
  have hZ1a : Z + 1 ≤ (KW + 1) * a := by
    dsimp only [Z]
    have h1 : KW * L ≤ KW * a := mul_le_mul_of_nonneg_left hLa (by linarith)
    nlinarith
  exact ⟨hL1, hPs2, hZ23, hZ4, h3aZ, h2aZ1, h160a, hZ1a⟩

/-- Helper: `12 e * 42 * (Z + 1) * (a/(4 P) + (14 a + 36 √Kz a + a/ν)/P) ≤ 1/2` once `L ≥ L_rob`. -/
private lemma robin_mismatch_small {a ν Ps Z KW Kz L : ℝ} (ha0 : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hPs0 : 0 < Ps) (hL : L = Real.log Ps) (ha3 : a ≤ 3 * L) (hKW1 : 1 ≤ KW) (hKz : 1 ≤ Kz)
    (hL1 : 1 ≤ L) (hZ : Z = KW * L)
    (hLrob : 1 + Real.sqrt (24 * 12 * Real.exp 1 * 42 * (KW + 1) * (17 + 36 * Real.sqrt Kz) * 9) ≤ L) :
    12 * Real.exp 1 * 42 * (Z + 1) *
      (a / (4 * Ps) + (14 * a + 36 * (Real.sqrt Kz * a) + 0 + a / ν) / Ps) ≤ 1 / 2 := by
  have hν0 : 0 < ν := by linarith
  have hPsL : Ps = Real.exp L := by rw [hL, Real.exp_log hPs0]
  have hPs_ge4 : L ^ 4 / 24 ≤ Ps := by
    have h4 := Real.pow_div_factorial_le_exp L (by linarith) 4
    norm_num [Nat.factorial] at h4; linarith [hPsL]
  have hZ1 : Z + 1 ≤ (KW + 1) * L := by rw [hZ]; nlinarith
  have hν_le : a / ν ≤ 2 * a := by rw [div_le_iff₀ hν0]; nlinarith
  have hsum : a / (4 * Ps) + (14 * a + 36 * (Real.sqrt Kz * a) + 0 + a / ν) / Ps ≤
      (17 + 36 * Real.sqrt Kz) * a / Ps := by
    rw [show a / (4 * Ps) = (a / 4) / Ps by ring, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hPs0.le
  have hnum : 12 * Real.exp 1 * 42 * (Z + 1) * ((17 + 36 * Real.sqrt Kz) * a) ≤
      (12 * Real.exp 1 * 42 * (KW + 1) * (17 + 36 * Real.sqrt Kz) * 3) * L ^ 2 := by
    have h1 : 12 * Real.exp 1 * 42 * (Z + 1) * ((17 + 36 * Real.sqrt Kz) * a) ≤
        12 * Real.exp 1 * 42 * ((KW + 1) * L) * ((17 + 36 * Real.sqrt Kz) * (3 * L)) := by gcongr
    linarith [h1, show 12 * Real.exp 1 * 42 * ((KW + 1) * L) * ((17 + 36 * Real.sqrt Kz) * (3 * L)) =
      (12 * Real.exp 1 * 42 * (KW + 1) * (17 + 36 * Real.sqrt Kz) * 3) * L ^ 2 by ring]
  have hL2_big : 24 * 12 * Real.exp 1 * 42 * (KW + 1) * (17 + 36 * Real.sqrt Kz) * 9 ≤ L ^ 2 := by
    have h0 : 0 ≤ 24 * 12 * Real.exp 1 * 42 * (KW + 1) * (17 + 36 * Real.sqrt Kz) * 9 := by positivity
    have hsq : Real.sqrt (24 * 12 * Real.exp 1 * 42 * (KW + 1) * (17 + 36 * Real.sqrt Kz) * 9) ≤ L := by
      linarith
    calc 24 * 12 * Real.exp 1 * 42 * (KW + 1) * (17 + 36 * Real.sqrt Kz) * 9
        = Real.sqrt (24 * 12 * Real.exp 1 * 42 * (KW + 1) * (17 + 36 * Real.sqrt Kz) * 9) ^ 2 :=
          (Real.sq_sqrt h0).symm
      _ ≤ L ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  have hP2 : 2 * (12 * Real.exp 1 * 42 * (KW + 1) * (17 + 36 * Real.sqrt Kz) * 3 * L ^ 2) ≤ Ps := by
    have h1 : 2 * (12 * Real.exp 1 * 42 * (KW + 1) * (17 + 36 * Real.sqrt Kz) * 3 * L ^ 2) ≤
        L ^ 4 / 24 := by
      have h2 := mul_le_mul_of_nonneg_right hL2_big (sq_nonneg L)
      have hL4 : L ^ 2 * L ^ 2 = L ^ 4 := by ring
      have hC0 : 0 ≤ 12 * Real.exp 1 * 42 * (KW + 1) * (17 + 36 * Real.sqrt Kz) * L ^ 2 := by positivity
      linarith
    linarith
  have hstep1 : 12 * Real.exp 1 * 42 * (Z + 1) *
      (a / (4 * Ps) + (14 * a + 36 * (Real.sqrt Kz * a) + 0 + a / ν) / Ps) ≤
      12 * Real.exp 1 * 42 * (Z + 1) * ((17 + 36 * Real.sqrt Kz) * a / Ps) := by
    have hZ0 : 0 ≤ Z + 1 := by rw [hZ]; nlinarith
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  refine hstep1.trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hPs0]
  linarith

set_option maxHeartbeats 4000000 in
/-- **Lemma `burntransitionv4:scalar`** (paper lines 13250–13262) for the constructed family
(`hF : ColdFamily K K'`):
for fixed `ν ∈ [1/2, 1)`, `0 < c_strip ≤ 1/32`, `0 < Astar`, `0 ≤ M`, there exist
`M_tr = 576`, `β₀`, and `C_N > 0` such that for all `β ≥ β₀` and every `z` on the wide transition
strip `Re z ≥ -c_strip * a`, `M_tr * a ≤ ‖z‖ ≤ 2 * Astar * a ^ 2`:
1. `(thermalData ha).Good z`, `z ∈ nonEig (ouGenLin ha)`, `z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm)`;
2. `‖frameOp ha z hΓ.ne_zero ν P.μ‖ ≤ 7 / 2` and `Γ z (g - P.ME.op (Φ z g)) = frameOp ... (Φ z g)`;
3. **Energy-E**: `‖Φ z ∘ √E‖ ≤ 16 / √‖z‖`, `‖√E ∘ Φ z ∘ √E‖ ≤ 16`;
4. **Energy-r** (exact `BasisTrace.IsHS`):
   `‖Φ z ∘ √r‖_HS ≤ (C_N a³) / √‖z‖`, `‖√E ∘ Φ z ∘ √r‖_HS ≤ C_N a³`;
5. **Local-E** on `I_M = obsStrip Ps M`:
   `‖ouRep (Φ z (√E h)) x‖ + ‖ouRep (B_z (Φ z (√E h))) x‖ ≤ C_N a³ ‖h‖`;
6. **Local-r** on `I_M = obsStrip Ps M`:
   `‖ouRep (Φ z (√r h)) x‖ + ‖ouRep (B_z (Φ z (√r h))) x‖ ≤ C_N a³ ‖h‖`;
7. **Feedback**: `‖√r ∘ B_z ∘ Φ z ∘ √E‖ ≤ C_N a³`. -/
theorem burntransitionv4_scalar_family (hF : ColdFamily K K') {ν c_strip Astar M : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hc_pos : 0 < c_strip) (hc_le : c_strip ≤ 1 / 32)
    (_hAstar : 0 < Astar) (hM0 : 0 ≤ M) :
    let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
    ∃ M_tr β₀ C_N : ℝ, 576 ≤ M_tr ∧ 0 < C_N ∧ ∀ β ≥ β₀,
      let a := (mZero K K' β ν).2.2.2.1
      ∃ (ha : 0 < a) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Ps : ℝ),
        0 < Ps ∧
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = famMu K K' ν β ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
          (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧
          Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ z : ℂ, -(c_strip * a) ≤ z.re → M_tr * a ≤ ‖z‖ → ‖z‖ ≤ 2 * Astar * a ^ 2 →
          ∃ (hΓ : (thermalData ha).Good z),
            z ∈ nonEig (ouGenLin ha) ∧
            z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
            ‖frameOp ha z hΓ.ne_zero ν P.μ‖ ≤ 7 / 2 ∧
            (∀ g : Lp ℂ 2 (ouMeasure a),
              Γ z (g - (P.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z g)) =
                frameOp ha z hΓ.ne_zero ν P.μ (Φ z g)) ∧
            ‖(Φ z).comp (P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
              16 / √‖z‖ ∧
            ‖(P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
              ((Φ z).comp (P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))‖ ≤ 16 ∧
            (BasisTrace.IsHS (hermiteBasis ha)
                ((Φ z).comp ((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ∧
              BasisTrace.hsNorm (hermiteBasis ha)
                ((Φ z).comp ((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤
                C_N * a ^ 3 / √‖z‖) ∧
            (BasisTrace.IsHS (hermiteBasis ha)
                (((P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
                  ((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ∧
              BasisTrace.hsNorm (hermiteBasis ha)
                (((P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
                  ((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤
                C_N * a ^ 3) ∧
            (∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps M,
              ‖ouRep ha (Φ z ((P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ +
              ‖ouRep ha (frameOp ha z hΓ.ne_zero ν P.μ
                (Φ z ((P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h))) x‖ ≤
                C_N * a ^ 3 * ‖h‖) ∧
            (∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps M,
              ‖ouRep ha (Φ z (((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ +
              ‖ouRep ha (frameOp ha z hΓ.ne_zero ν P.μ
                (Φ z (((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h))) x‖ ≤
                C_N * a ^ 3 * ‖h‖) ∧
            ‖((P.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
              ((frameOp ha z hΓ.ne_zero ν P.μ).comp
                ((Φ z).comp (P.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))))‖ ≤
              C_N * a ^ 3 := by
  intro hν0
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 30 (by norm_num)
  obtain ⟨C₀, hC₀, β₁, hdat⟩ := hdata (KN + M + 1800) (by linarith)
  obtain ⟨β₂, hcp⟩ := coupledProfile_family hF
  obtain ⟨β₃, hmu⟩ := family_a_mu_large hF 9216 one_pos
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨Cq, _, β₅, hdir⟩ := directHyp_at_max hF
  obtain ⟨_, _, βH1, hH1⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  obtain ⟨βHF, hHF⟩ := hot_fuel_profile_family hF (Astar := 40) (by norm_num)
  let cs := mkBurnTransScalarConsts ν Astar M KN C₀
  have hKz1 : 1 ≤ cs.Kz := le_max_left _ _
  have hKz2A : 2 * Astar ≤ cs.Kz := le_max_right _ _
  have hKW1 : 1 ≤ cs.KW := by change 1 ≤ KN + M + 1800; linarith
  have hCN0 : 0 < cs.C_N := by
    change 0 < max (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb + 1
    have : 0 ≤ max (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb :=
      le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
    linarith
  refine ⟨576, max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ βH1) (max βHF (Real.exp cs.L₀))),
    cs.C_N, le_rfl, hCN0, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, ⟨hβ₃, hβ₄⟩⟩, ⟨⟨hβ₅, hβH1⟩, ⟨hβHF, hβe⟩⟩⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : cs.L₀ ≤ Real.log β := by rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, h5e4, hla, ha3, hPstar, hrel, hhot_mom, hc0,
    htail, hcold⟩ := hdat β hβ₁ ν hνI
  obtain ⟨Pr, hPE, -, hPμ, hPF, hPEc, hPFc, _⟩ := hcp β hβ₂ ν hνI
  obtain ⟨ha9, hμpos, hμ1⟩ := hmu β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have hDir0 := hdir β hβ₅ ν hν1 hν2 ξm hξm hmax
  obtain ⟨ξ1, hξ1, hmax1, hf0, hβν, hcoldf⟩ := hH1 β hβH1 ν hνI _ hbox hGt
  obtain ⟨hμa0, hμa1, hhotR⟩ := hHF β hβHF ν hνI
  let a := (mZero K K' β ν).2.2.2.1
  have ha : 0 < a := by linarith only [ha9]
  have ha800 : 800 ≤ a := by linarith only [ha9]
  have ha400 : 400 ≤ a := by linarith only [ha9]
  have ha1 : 1 ≤ a := by linarith only [ha9]
  have hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1 := by rw [hPμ]; exact ⟨hμpos.le, hμ1⟩
  have hDir : DirectHyp a ν Pr.μ
      (asmP K K' β ν (mZero K K' β ν) ξm) innerC0 Cq Pr.E Pr.F
      (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) := by
    have hμeq : famMu K K' ν β = Pr.μ := by rw [hPμ]; rfl
    have hFeq : (fun x => profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0)) = Pr.F := funext fun x => (hPF x).symm
    rw [← hμeq, hPE, ← hFeq]; exact hDir0
  obtain ⟨Γ, HΓ, -, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ, HΦ, -, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le Pr.Vm
  obtain ⟨Ps, hPsdef⟩ : ∃ x : ℝ, x = asmP K K' β ν (mZero K K' β ν) ξm := ⟨_, rfl⟩
  rw [← hPsdef] at hPs0 hβP ha3 hPstar hrel hhot_mom hc0 htail hcold hDir
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = Ps := by
    rw [hPsdef]; unfold asmP; rw [le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)]
  have hξ1P : asmP K K' β ν (mZero K K' β ν) ξ1 = Ps := by
    rw [hPsdef]; unfold asmP; rw [le_antisymm (hmax ξ1 hξ1) (hmax1 ξm hξm)]
  rw [hξ1P] at hβν hcoldf
  have hcz : 1 ≤ cutZ β := by unfold cutZ; linarith [Fa.hlog]
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hcz) (by have := Fa.hε0; positivity)
    linarith [Fa.hsmall, h1]
  have hPup : Ps ≤ 2 * Pstar a := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have h1 := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at h1; linarith
  have hLa : Real.log Ps ≤ a := log_le_a_of_Pstar ha400 hPs0 hPup
  have hlogPs : cs.L₀ ≤ Real.log Ps := hlogβ.trans (Real.log_le_log hβ0 hβP)
  have hLbig : 240 * (cs.KW + 1) ≤ Real.log Ps :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hlogPs
  have hLC : 5040 * 729 * C₀ ≤ Real.log Ps :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hlogPs
  have hL26 : 26 ≤ Real.log Ps :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hlogPs
  have hLrob : 1 + Real.sqrt (24 * 12 * Real.exp 1 * 42 * (cs.KW + 1) *
      (17 + 36 * Real.sqrt cs.Kz) * 9) ≤ Real.log Ps :=
    (le_max_right _ _).trans hlogPs
  obtain ⟨L, hLdef⟩ : ∃ x : ℝ, x = Real.log Ps := ⟨_, rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ x : ℝ, x = cs.KW * L := ⟨_, rfl⟩
  obtain ⟨hL1, hPs2, hZ23, hZ3_4, h3aZ, h2aZ1, h160a, hZ1a⟩ :=
    strip_window_arith ha800 hPs0 hLdef (by rwa [hLdef]) (by rwa [hLdef]) hKW1 (by rwa [hLdef])
  rw [← hZdef] at hZ23 hZ3_4 h3aZ h2aZ1 hZ1a
  have hPs1 : 1 ≤ Ps := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hc₀ := innerC0_bounds
  have hc₀2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [hc₀.1], by linarith [hc₀.2]⟩
  have hZP3 : Z + 3 + |innerC0| ≤ Ps / 2 := by linarith
  have hZP4 : Z + |innerC0| ≤ Ps / 4 := by linarith
  have hc₀Z : |innerC0| + 1 ≤ Z := by linarith
  -- Hot lower bound for `stripBurnNative` (`1/9 ≤ E/(ν Ps²)` on `[0, Ps]`)
  have hhot_nat : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) := fun η hη => by
    have hx0 : 0 ≤ xof Ps innerC0 η := by
      unfold xof
      have h1 : -(1 : ℝ) ≤ (η - innerC0) / Ps := by
        rw [le_div_iff₀ hPs0]; linarith only [hη.1, hc₀.2, hPs2]
      linarith only [h1]
    have hq_eq : Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) =
        momQ K K' β ν (mZero K K' β ν) Ps η := by
      rw [hPE]; unfold profE momQ; rw [max_eq_left hx0]; rfl
    rw [hq_eq]; exact hhot_mom η hη
  -- Cold suppression `E ≤ Ps^{-30}` on `[0, x(-Z)]`
  have hKNZ : KN * L ≤ Z := by rw [hZdef]; change KN * L ≤ (KN + M + 1800) * L; nlinarith
  have hcold30 : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(30 : ℝ)) := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx.1]
    refine hcold x ⟨hx.1, hx.2.trans ?_⟩
    unfold xof; rw [← hLdef]
    have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(KN * L) - innerC0 by linarith) hPs0.le
    linarith
  have hPs30_le1 : Ps ^ (-(30 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
  -- Reaction mass, tail mass, and `r = ν⁻¹ F` split on `[x₁, x₂]`
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν (mZero K K' β ν) x := fun x hx0 => by
    rw [hPF]; unfold profE asmR; rw [max_eq_left hx0.le]
  have htail13 : (∫ η in (innerC0 - Ps)..(-(KN * Real.log Ps)),
        momQ K K' β ν (mZero K K' β ν) Ps η * momF K K' β ν (mZero K K' β ν) Ps η) +
      (∫ η in Ioi (KN * Real.log Ps),
        momQ K K' β ν (mZero K K' β ν) Ps η * momF K K' β ν (mZero K K' β ν) Ps η) ≤
      Ps ^ (-(13 : ℝ)) :=
    htail.trans (Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num))
  obtain ⟨hTi, hT⟩ := family_tail_mass (Z₁ := Z) Fa hPs0 (by rw [← hLdef]; exact hKNZ)
    (mul_pos hKN0 (by rw [← hLdef]; linarith)) hc0 htail13 hFR
  have hT1 : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z, ν⁻¹ * Pr.F x ≤ 1 :=
    hT.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ hPs1)
  have ha6 : C₀ * a ^ 6 ≤ Ps := burnlow_a6_arith hC₀.le ha.le hPs0 ha3 (by rwa [← hLdef]) hLC
  have hC₀1 : C₀ * a ^ 6 / Ps ≤ 1 := by rw [div_le_one hPs0]; exact ha6
  have hxc_pos : 0 < xof Ps innerC0 (-Z) := by
    unfold xof
    have h1 : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith only [hZP4, le_abs_self innerC0, hPs0]
    linarith only [h1]
  have hrelZ : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν (mZero K K' β ν) Ps η / innerQ η - 1| ≤ C₀ * a ^ 6 / Ps ∧
      |momF K K' β ν (mZero K K' β ν) Ps η / innerTheta η - 1| ≤ C₀ * a ^ 6 / Ps := fun η hη =>
    hrel η (by change |η| ≤ cs.KW * Real.log Ps; rw [← hLdef, ← hZdef]; exact abs_le.mpr hη)
  have hC₀12 : 3 * (C₀ * a ^ 6 / Ps) ≤ 1 / 4 := by
    have ha3L : a ≤ 3 * L := by rw [hLdef]; exact ha3
    have h6 : a ^ 6 ≤ (3 * L) ^ 6 := pow_le_pow_left₀ ha.le ha3L 6
    have hPsL : Ps = Real.exp L := by rw [hLdef, Real.exp_log hPs0]
    have h8 : L ^ 8 / 40320 ≤ Ps := by
      have h8' := Real.pow_div_factorial_le_exp L (by linarith only [hL1]) 8
      norm_num [Nat.factorial] at h8'; linarith only [h8', hPsL]
    have hL480 : 480 ≤ L := by have : 240 * (cs.KW + 1) ≤ L := by rw [hLdef]; exact hLbig
                               nlinarith only [this, hKW1]
    have h5040 : 5040 * 729 * C₀ ≤ L := by rw [hLdef]; exact hLC
    have h12 : 12 * (C₀ * a ^ 6) ≤ Ps := by
      have hstep : 12 * (C₀ * (3 * L) ^ 6) ≤ L ^ 8 / 40320 := by
        have e1 : 12 * (C₀ * (3 * L) ^ 6) = (12 * 729 * C₀) * L ^ 6 := by ring
        rw [e1]
        have hcoeff : 12 * 729 * C₀ ≤ L ^ 2 / 40320 := by
          have : 12 * 40320 * 729 * C₀ = 96 * (5040 * 729 * C₀) := by ring
          nlinarith only [this, h5040, hL480]
        have := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ L ^ 6)
        linarith only [this, show L ^ 2 / 40320 * L ^ 6 = L ^ 8 / 40320 by ring]
      have ha6' : 12 * (C₀ * a ^ 6) ≤ 12 * (C₀ * (3 * L) ^ 6) := by
        have := mul_le_mul_of_nonneg_left h6 hC₀.le; linarith only [this]
      linarith only [ha6', hstep, h8]
    rw [show 3 * (C₀ * a ^ 6 / Ps) = 3 * (C₀ * a ^ 6) / Ps by ring, div_le_iff₀ hPs0]
    linarith only [h12]
  have hwZ : ∀ η ∈ Icc (-Z) Z,
      |Real.sqrt (ν⁻¹ * Pr.F (xof Ps innerC0 η)) / Ps - uVec η| ≤ 1 / 4 * uVec η := by
    have hx_nn : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := fun η hη => by
      have h1 : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
        unfold xof
        have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le
        linarith only [this]
      linarith only [hxc_pos, h1]
    exact family_hw Fa hν0 hPs0 hx_nn hrelZ hC₀1 hC₀12 hPF
  obtain ⟨hFi, hFm⟩ := total_reaction_mass_le hν0 hPs1 hZ0 hxc_pos hPFc Pr.hF0 hwZ hTi hT1
  -- Cut points: `b = x(-(Z+1))`, `x₁ = x(-Z)`, `x₂ = x(Z)`
  let b := xof Ps innerC0 (-(Z + 1))
  let x₁ := xof Ps innerC0 (-Z)
  let x₂ := xof Ps innerC0 Z
  have hb_half : 1 / 2 ≤ b := by
    dsimp only [b]; unfold xof
    have : -(1 / 2 : ℝ) ≤ (-(Z + 1) - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith only [hZP3, le_abs_self innerC0]
    linarith only [this]
  have hb_lt_x₁ : b < x₁ := by
    dsimp only [b, x₁]; unfold xof
    have := div_lt_div_of_pos_right (show -(Z + 1) - innerC0 < -Z - innerC0 by linarith) hPs0
    linarith only [this]
  have hb_le1 : b ≤ 1 := by
    dsimp only [b]; unfold xof
    have : (-(Z + 1) - innerC0) / Ps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hc₀.1]) hPs0.le
    linarith only [this]
  have hx₁0 : 0 ≤ x₁ := hxc_pos.le
  have hx₂1 : 1 ≤ x₂ := by
    dsimp only [x₂]; unfold xof
    have : 0 ≤ (Z - innerC0) / Ps := div_nonneg (by linarith only [hc₀Z, le_abs_self innerC0]) hPs0.le
    linarith only [this]
  have hx₂32 : x₂ ≤ 3 / 2 := by
    dsimp only [x₂]; unfold xof
    have : (Z - innerC0) / Ps ≤ 1 / 2 := by
      rw [div_le_iff₀ hPs0]; linarith only [hZP4, neg_abs_le innerC0, hPs0]
    linarith only [this]
  have hbx₂ : b ≤ x₂ := by linarith only [hb_le1, hx₂1]
  -- Hot potential lower bound for `y ≥ x₂`: `Ps² / (800 (1 + y)²) ≤ Pr.E y`
  have hhot_E : ∀ y, x₂ ≤ y → Ps ^ 2 / (800 * (1 + y) ^ 2) ≤ Pr.E y := by
    intro y hy
    have hy1 : 1 ≤ y := hx₂1.trans hy
    rcases le_or_gt y 2 with hy2 | hy2
    · have hη20 : 20 ≤ innerC0 + Ps * (y - 1) := by
        have h1 : (Z - innerC0) / Ps ≤ y - 1 := by
          have : 1 + (Z - innerC0) / Ps ≤ y := hy; linarith only [this]
        rw [div_le_iff₀ hPs0] at h1; linarith only [h1, hZ23]
      have h3i := hDir.hH3i y hη20 hy2
      have hfpos := (hDir.henv y (by linarith only [hy1])).1
      have hE0 := Pr.hE0 y
      have h1f : 1 - asmF K K' β ν (mZero K K' β ν) y ≤ 1 := by linarith only [hfpos]
      have hdiv0 : 0 ≤ Pr.E y / (ν * Ps ^ 2) := by positivity
      have h400 : 1 / 400 ≤ Pr.E y / (ν * Ps ^ 2) :=
        h3i.trans (by nlinarith only [h1f, hdiv0])
      rw [div_le_div_iff₀ (by norm_num) (by positivity)] at h400
      have h800 : Ps ^ 2 ≤ 800 * Pr.E y := by nlinarith only [h400, hν1, sq_nonneg Ps]
      have h1y : (1 : ℝ) ≤ (1 + y) ^ 2 := by nlinarith only [hy1]
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [h800, h1y, hE0]
    · have h3ii := (hDir.hH3ii y hy2.le).1
      refine le_trans ?_ h3ii
      exact div_le_div_of_nonneg_left (sq_nonneg Ps) (by positivity) (by nlinarith [sq_nonneg (1 + y)])
  -- Pointwise bounds on `r = ν⁻¹ F`
  have hFx : ∀ x, 0 ≤ x → Pr.F x = Pr.E x * asmF K K' β ν (mZero K K' β ν) x := fun x hx => by
    rw [hPF x, hPE, max_eq_left hx]
  let Λr : ℝ := 2 * (1 + Z) / ν
  have hΛr0 : 0 ≤ Λr := by positivity
  have hΛr4 : Λr ≤ 4 * (Z + 1) := by dsimp only [Λr]; rw [div_le_iff₀ hν0]; nlinarith only [hν1, hZ0]
  have hFJ : ∀ x, x₁ ≤ x → x < x₂ → ν⁻¹ * Pr.F x ≤ Λr * Pr.E x := by
    intro x hx1 hx2
    have hx0 : 0 ≤ x := hx₁0.trans hx1
    let ηx := innerC0 + Ps * (x - 1)
    have hxη : xof Ps innerC0 ηx = x := by dsimp only [ηx]; unfold xof; field_simp; ring
    have hηx : ηx ∈ Icc (-Z) Z := by
      constructor
      · have h1 : 1 + (-Z - innerC0) / Ps ≤ 1 + (ηx - innerC0) / Ps := by
          show xof Ps innerC0 (-Z) ≤ xof Ps innerC0 ηx; rw [hxη]; exact hx1
        have h2 := (div_le_div_iff_of_pos_right hPs0).mp (by linarith only [h1] : (-Z - innerC0) / Ps ≤ (ηx - innerC0) / Ps)
        linarith only [h2]
      · have h1 : 1 + (ηx - innerC0) / Ps ≤ 1 + (Z - innerC0) / Ps := by
          show xof Ps innerC0 ηx ≤ xof Ps innerC0 Z; rw [hxη]; exact hx2.le
        have h2 := (div_le_div_iff_of_pos_right hPs0).mp (by linarith only [h1] : (ηx - innerC0) / Ps ≤ (Z - innerC0) / Ps)
        linarith only [h2]
    have hrelx := (hrelZ ηx hηx).2
    have hθ := innerTheta_pos ηx
    have hmom : momF K K' β ν (mZero K K' β ν) Ps ηx = asmF K K' β ν (mZero K K' β ν) x := by
      rw [← hxη]; rfl
    have hfle : asmF K K' β ν (mZero K K' β ν) x ≤ 2 * (1 + Z) := by
      have h2 := (abs_le.mp (hrelx.trans hC₀1)).2
      rw [div_sub_one hθ.ne', div_le_one hθ] at h2; rw [← hmom]
      have h3 := innerTheta_le_one_add_abs ηx
      linarith only [h2, h3, abs_le.mpr hηx]
    rw [hFx x hx0]
    have hE0 := Pr.hE0 x
    have hf0' : 0 ≤ asmF K K' β ν (mZero K K' β ν) x := (Fa.fpos x hx0).le
    dsimp only [Λr]
    calc ν⁻¹ * (Pr.E x * asmF K K' β ν (mZero K K' β ν) x)
        ≤ ν⁻¹ * (Pr.E x * (2 * (1 + Z))) := by gcongr
      _ = 2 * (1 + Z) / ν * Pr.E x := by field_simp
  have hcoldF : ∀ x, 0 ≤ x → x < x₁ → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := by
    intro x hx0 hx1
    have hxr : x ∈ Icc 0 (1 + (-(10 * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨hx0, hx1.le.trans ?_⟩
      show 1 + (-Z - innerC0) / Ps ≤ _
      have h10 : 10 * L ≤ Z := by rw [hZdef]; change 10 * L ≤ (KN + M + 1800) * L; nlinarith only [hKN0, hM0, hL1]
      have hdiv := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(10 * Real.log Ps) - innerC0 by
        rw [← hLdef]; linarith only [h10]) hPs0.le
      linarith only [hdiv]
    obtain ⟨-, -, -, hfx⟩ := hcoldf x hxr
    have hEx := hcold30 x ⟨hx0, hx1.le⟩
    rw [hFx x hx0]
    have hE0 := Pr.hE0 x
    have hfx' : asmF K K' β ν (mZero K K' β ν) x ≤ β * ν := by rw [← hf0]; exact hfx
    have hP30 : Ps ^ (-(30 : ℝ)) = Ps ^ (-(28 : ℝ)) / Ps ^ (2 : ℝ) := by
      rw [← Real.rpow_sub hPs0]; norm_num
    have hP2 : Ps ^ (2 : ℝ) = Ps ^ 2 := by norm_cast
    have hf0'' : 0 ≤ asmF K K' β ν (mZero K K' β ν) x := (Fa.fpos x hx0).le
    have h28 : 0 ≤ Ps ^ (-(28 : ℝ)) := Real.rpow_nonneg hPs0.le _
    calc ν⁻¹ * (Pr.E x * asmF K K' β ν (mZero K K' β ν) x)
        ≤ ν⁻¹ * (Ps ^ (-(30 : ℝ)) * (β * ν)) := by gcongr
      _ = Ps ^ (-(28 : ℝ)) * (β / Ps ^ 2) := by rw [hP30, hP2]; field_simp
      _ ≤ Ps ^ (-(28 : ℝ)) * 1 := by
          gcongr; rw [div_le_one (by positivity)]; nlinarith only [hβP, hPs1]
      _ = Ps ^ (-(28 : ℝ)) := mul_one _
  have hPstar1 : 1 ≤ Pstar a := by
    obtain ⟨h1, -⟩ := Pstar_bounds ha1
    have hsa1 : 1 ≤ √a := Real.one_le_sqrt.mpr ha1
    have hexp1 : 1 ≤ Real.exp (a / 2) := Real.one_le_exp (by linarith only [ha])
    nlinarith only [h1, hsa1, hexp1]
  have hPstar_pos : 0 < Pstar a := by linarith only [hPstar1]
  have hlogPstar : Real.log (Pstar a) ≤ L + 1 := by
    rw [hLdef, ← Real.log_exp 1, ← Real.log_mul hPs0.ne' (Real.exp_pos 1).ne']
    refine Real.log_le_log hPstar_pos ?_
    have he1 := Real.exp_one_gt_d9; nlinarith only [he1, hPstar, hPs0]
  have hthr : aR β (mZero K K' β ν) + 20 * (40 + 3) * Real.log (Pstar (famA K K' ν β)) /
      Pstar (famA K K' ν β) ≤ x₂ := by
    show 1 + (cutZ β - innerC0) / Pstar a + 20 * (40 + 3) * Real.log (Pstar a) / Pstar a ≤
      1 + (Z - innerC0) / Ps
    have hlP0 : 0 ≤ Real.log (Pstar a) := Real.log_nonneg hPstar1
    have hcz6 : cutZ β ≤ 6 * L := by
      unfold cutZ; rw [hLdef]; linarith only [Real.log_le_log hβ0 hβP]
    have hN0 : 0 ≤ cutZ β - innerC0 + 860 * Real.log (Pstar a) := by linarith only [hcz, hc₀.2, hlP0]
    have e : (cutZ β - innerC0) / Pstar a + 20 * (40 + 3) * Real.log (Pstar a) / Pstar a =
        (cutZ β - innerC0 + 860 * Real.log (Pstar a)) / Pstar a := by ring
    rw [add_assoc, e]
    have h1 : (cutZ β - innerC0 + 860 * Real.log (Pstar a)) / Pstar a ≤
        2 * (cutZ β - innerC0 + 860 * Real.log (Pstar a)) / Ps := by
      rw [div_le_div_iff₀ hPstar_pos hPs0]; nlinarith only [hPup, hN0]
    have hL26' : 26 ≤ L := by rw [hLdef]; exact hL26
    have h2 : 2 * (cutZ β - innerC0 + 860 * Real.log (Pstar a)) ≤ Z - innerC0 := by
      rw [hZdef]; change _ ≤ (KN + M + 1800) * L - innerC0
      nlinarith only [hcz6, hlogPstar, hc₀.1, hc₀.2, hKN0, hM0, hL26']
    linarith only [h1, div_le_div_of_nonneg_right h2 hPs0.le]
  have hhotF : ∀ x, x₂ ≤ x → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := by
    intro x hx
    have hx1 : 1 ≤ x := hx₂1.trans hx
    obtain ⟨-, -, -, -, -, hR, -⟩ := hhotR x (hthr.trans hx)
    have hr : ν⁻¹ * Pr.F x = profR K K' ν β x := by
      rw [hFx x (by linarith only [hx1]), hPE]; unfold profR profE
      rw [max_eq_left (by linarith only [hx1])]; ring
    rw [hr]; refine hR.trans ?_
    have hxp : x ^ (-2 + famMu K K' ν β / famA K K' ν β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hμa1])
    have hP40 : Pstar (famA K K' ν β) ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ)) := by
      show Pstar a ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ))
      rw [Real.rpow_def_of_pos hPstar_pos, Real.rpow_def_of_pos hPs0]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log Ps ≤ Real.log (Pstar a) + Real.log 2 := by
        rw [← Real.log_mul hPstar_pos.ne' (by norm_num)]
        exact Real.log_le_log hPs0 (by linarith only [hPup])
      have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
      rw [← hLdef] at h1 ⊢; nlinarith only [h1, h2, hL26, hLdef]
    calc Pstar (famA K K' ν β) ^ (-(40 : ℝ)) * x ^ (-2 + famMu K K' ν β / famA K K' ν β)
        ≤ Pstar (famA K K' ν β) ^ (-(40 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hxp (Real.rpow_nonneg hPstar_pos.le _)
      _ ≤ Ps ^ (-(28 : ℝ)) := by rw [mul_one]; exact hP40
  -- Split `√E = e₁ + e₂` and `√r = r₁ + r₂` with cut at `x₁ = x(-Z)`
  let e₁ : Mult := ⟨Set.indicator (Ici x₁) Pr.SE.f, Pr.SE.meas.indicator measurableSet_Ici,
    Pr.SE.K, Pr.SE.K0, fun x => by
      by_cases hx : x ∈ Ici x₁
      · rw [Set.indicator_of_mem hx]; exact Pr.SE.bound x
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact Pr.SE.K0⟩
  let e₂ : Mult := ⟨Set.indicator (Ico 0 x₁) Pr.SE.f, Pr.SE.meas.indicator measurableSet_Ico,
    √(Ps ^ (-(30 : ℝ))), Real.sqrt_nonneg _, fun x => by
      by_cases hx : x ∈ Ico 0 x₁
      · rw [Set.indicator_of_mem hx]
        show |Real.sqrt (Pr.E x)| ≤ _
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hcold30 x ⟨hx.1, hx.2.le⟩)
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact Real.sqrt_nonneg _⟩
  let Sr := Pr.Sr hν0
  let r₁ : Mult := ⟨Set.indicator (Ico x₁ x₂) Sr.f, Sr.meas.indicator measurableSet_Ico,
    Sr.K, Sr.K0, fun x => by
      by_cases hx : x ∈ Ico x₁ x₂
      · rw [Set.indicator_of_mem hx]; exact Sr.bound x
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact Sr.K0⟩
  let r₂ : Mult := ⟨Set.indicator (Ico 0 x₁ ∪ Ici x₂) Sr.f,
    Sr.meas.indicator (measurableSet_Ico.union measurableSet_Ici),
    √(Ps ^ (-(28 : ℝ))), Real.sqrt_nonneg _, fun x => by
      by_cases hx : x ∈ Ico 0 x₁ ∪ Ici x₂
      · rw [Set.indicator_of_mem hx]
        show |Real.sqrt (ν⁻¹ * Pr.F x)| ≤ _
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        rcases hx with hx | hx
        · exact hcoldF x hx.1 hx.2
        · exact hhotF x hx
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact Real.sqrt_nonneg _⟩
  have hae_pos : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
    unfold ouMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hSE_split : ∀ h : Lp ℂ 2 (ouMeasure a),
      (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h =
        (e₁.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h +
        (e₂.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h := fun h => by
    apply Lp.ext
    filter_upwards [Pr.SE.op_ae h, e₁.op_ae h, e₂.op_ae h,
      Lp.coeFn_add (e₁.op h) (e₂.op h), hae_pos] with x h0 h1 h2 hadd hx0
    rw [h0, hadd, Pi.add_apply, h1, h2, ← add_mul]; congr 1
    change ((Pr.SE.f x : ℝ) : ℂ) = ((e₁.f x : ℝ) : ℂ) + ((e₂.f x : ℝ) : ℂ)
    rw [← Complex.ofReal_add]; congr 1
    show Pr.SE.f x = Set.indicator (Ici x₁) Pr.SE.f x + Set.indicator (Ico 0 x₁) Pr.SE.f x
    by_cases h1x : x₁ ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Ici x₁ from h1x),
        Set.indicator_of_notMem (fun h' : x ∈ Ico 0 x₁ => not_lt.mpr h1x h'.2), add_zero]
    · rw [Set.indicator_of_notMem (fun h' : x ∈ Ici x₁ => h1x h'),
        Set.indicator_of_mem (show x ∈ Ico 0 x₁ from ⟨hx0.le, not_le.mp h1x⟩), zero_add]
  have hSr_split : ∀ h : Lp ℂ 2 (ouMeasure a),
      (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h =
        (r₁.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h +
        (r₂.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h := fun h => by
    apply Lp.ext
    filter_upwards [Sr.op_ae h, r₁.op_ae h, r₂.op_ae h,
      Lp.coeFn_add (r₁.op h) (r₂.op h), hae_pos] with x h0 h1 h2 hadd hx0
    rw [h0, hadd, Pi.add_apply, h1, h2, ← add_mul]; congr 1
    change ((Sr.f x : ℝ) : ℂ) = ((r₁.f x : ℝ) : ℂ) + ((r₂.f x : ℝ) : ℂ)
    rw [← Complex.ofReal_add]; congr 1
    show Sr.f x = Set.indicator (Ico x₁ x₂) Sr.f x + Set.indicator (Ico 0 x₁ ∪ Ici x₂) Sr.f x
    by_cases h1x : x₁ ≤ x
    · by_cases h2x : x < x₂
      · rw [Set.indicator_of_mem (show x ∈ Ico x₁ x₂ from ⟨h1x, h2x⟩),
          Set.indicator_of_notMem (fun h' : x ∈ Ico 0 x₁ ∪ Ici x₂ => by
            rcases h' with h' | h'
            · exact not_lt.mpr h1x h'.2
            · exact not_le.mpr h2x h'), add_zero]
      · rw [Set.indicator_of_notMem (fun h' : x ∈ Ico x₁ x₂ => h2x h'.2),
          Set.indicator_of_mem (show x ∈ Ico 0 x₁ ∪ Ici x₂ from Or.inr (not_lt.mp h2x)), zero_add]
    · rw [Set.indicator_of_notMem (fun h' : x ∈ Ico x₁ x₂ => h1x h'.1),
        Set.indicator_of_mem (show x ∈ Ico 0 x₁ ∪ Ici x₂ from Or.inl ⟨hx0.le, not_le.mp h1x⟩), zero_add]
  -- Strip inclusion `obsStrip Ps M ⊆ Icc x₁ x₂`
  have hstrip_Icc : ∀ x ∈ R10.obsStrip Ps M, x ∈ Icc x₁ x₂ := fun x hx => by
    obtain ⟨_, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp hx
    have hML : M * L ≤ Z := by rw [hZdef]; change M * L ≤ (KN + M + 1800) * L; nlinarith only [hKN0, hM0, hL1]
    have habs := abs_le.mp (by rw [← hLdef] at hη; linarith only [hη, hML] : |η| ≤ Z)
    exact ⟨by show 1 + (-Z - innerC0) / Ps ≤ 1 + (η - innerC0) / Ps
              linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith only [habs.1]) hPs0.le],
           by show 1 + (η - innerC0) / Ps ≤ 1 + (Z - innerC0) / Ps
              linarith only [div_le_div_of_nonneg_right (show η - innerC0 ≤ Z - innerC0 by linarith only [habs.2]) hPs0.le]⟩
  -- Gaussian window upper bound on `[0, x₂]`
  have hGx_le : ∀ x ∈ Icc 0 x₂, Real.exp (a * x ^ 2 / 4) ≤ Real.exp 1 * √2 * √Ps := fun x hx => by
    have hGB : Real.exp (a * x₂ ^ 2 / 4) ≤ Real.exp 1 * √2 * √Ps := by
      have h1 := gauss_window_le ha400 hPs0 hPstar hc₀2 (abs_of_nonneg hZ0).le h3aZ
      have h2 : √(2 * Ps) = √2 * √Ps := Real.sqrt_mul (by norm_num) _
      rw [h2, ← mul_assoc] at h1
      exact h1.trans (div_le_self (by positivity) (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr ha1)))
    have hx_le : Real.exp (a * x ^ 2 / 4) ≤ Real.exp (a * x₂ ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by nlinarith only [ha, pow_le_pow_left₀ hx.1 hx.2 2])
    exact hx_le.trans hGB
  have hPs_cancel28 : √Ps * √(Ps ^ (-(28 : ℝ))) ≤ 1 := by
    rw [← Real.sqrt_mul hPs0.le]
    have h1 : Ps * Ps ^ (-(28 : ℝ)) ≤ 1 := by
      have e : Ps * Ps ^ (-(28 : ℝ)) = Ps ^ (-(27 : ℝ)) := by
        calc Ps * Ps ^ (-(28 : ℝ)) = Ps ^ (1 : ℝ) * Ps ^ (-(28 : ℝ)) := by rw [Real.rpow_one]
          _ = Ps ^ ((1 : ℝ) + -(28 : ℝ)) := (Real.rpow_add hPs0 _ _).symm
          _ = Ps ^ (-(27 : ℝ)) := by norm_num
      rw [e]; exact Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
    exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_one])
  have hPs_cancel30 : √Ps * √(Ps ^ (-(30 : ℝ))) ≤ 1 := by
    have h1 : √(Ps ^ (-(30 : ℝ))) ≤ √(Ps ^ (-(28 : ℝ))) :=
      Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num))
    exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans hPs_cancel28
  -- Build the common `ScalarData a` for `Pr` once for this `β`
  let D : ScalarData a :=
    { ha := ha, ν := ν, hν1 := hν1, hν2 := hν2.le,
      V := Pr.Vm.f, hV := Pr.Vm.meas, K := Pr.Vm.K, hK0 := Pr.Vm.K0, hK := Pr.Vm.bound,
      μ := Pr.μ, hVμ := fun x => by
        show Pr.μ - Pr.E x ≤ Pr.μ; linarith only [Pr.hE0 x],
      hμa := by linarith only [hPμ0.2, ha400] }
  have hVc : Continuous Pr.Vm.f := continuous_const.sub hPEc
  -- Assemble the family theorem!
  refine ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, ⟨ξm, hξm, hmax, hPsdef⟩,
    fun z hre hzlo hzhi => ?_⟩
  have hre4 : -(a / 4) ≤ z.re := by nlinarith only [hre, hc_le, ha]
  have hzhi_Kz : ‖z‖ ≤ cs.Kz * a ^ 2 := by
    have h1 : 2 * Astar * a ^ 2 ≤ cs.Kz * a ^ 2 := mul_le_mul_of_nonneg_right hKz2A (sq_nonneg a)
    linarith only [hzhi, h1]
  have hRpos : 0 < ‖z‖ := by nlinarith only [hzlo, ha]
  have hR4225 : 4225 ≤ ‖z‖ := by nlinarith only [hzlo, ha9]
  have hμz : 3 * Pr.μ ≤ ‖z‖ := by nlinarith only [hPμ0.2, hR4225]
  have hΓ : (thermalData ha).Good z := ⟨by nlinarith only [hre4, hzlo, ha], by nlinarith only [hzlo, ha]⟩
  have hDgood : D.Good z := hΓ
  have hzΓ : z ∈ nonEig (ouGenLin ha) := thermalData_nonEig ha hΓ
  obtain ⟨hzΦ, hΦeq⟩ := scalarData_nonEig_and_eq D Pr hν1 hν2.le rfl (fun _ => rfl) HΦ hDgood
  have hframe_norm : ‖frameOp ha z hΓ.ne_zero ν Pr.μ‖ ≤ 7 / 2 :=
    norm_frameOp_le ha hΓ hν1 hν2.le hPμ0.1 hμz
  have hframe_eq : ∀ g : Lp ℂ 2 (ouMeasure a),
      Γ z (g - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z g)) =
        frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g) := fun g =>
    frameOp_eq_kOp Pr ha hν1 hν2.le HΓ HΦ hΓ hzΓ hzΦ hPμ0.1 hμz g
  -- (1) Energy-E via `burning_energy_mass`
  have hSE_nonneg : ∀ y, 0 ≤ Pr.SE.f y := fun y => Real.sqrt_nonneg _
  have hpot_eq_fun : ∀ v : Lp ℂ 2 (ouMeasure a), v ∈ formDomain ha →
      potE D.V D.hV D.hK0 D.hK D.μ v =
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) v‖ ^ 2 := fun v hv => by
    rw [potE_eq_integral,
      show (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) v =
        mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound v from rfl,
      norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound hv]
    refine integral_congr_ae ?_
    filter_upwards [(ouRep_spec ha hv).2.1] with x hx
    rw [hx]; show (Pr.μ - (Pr.μ - Pr.E x)) * _ = Real.sqrt (Pr.E x) ^ 2 * _
    rw [Real.sq_sqrt (Pr.hE0 x)]; ring
  have hE_mass_gen : ∀ (s : Mult) (Λ : ℝ), 0 ≤ Λ → (∀ y, 0 ≤ s.f y) →
      (∀ y, s.f y ^ 2 ≤ Λ * Pr.E y) → ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z (s.op h))‖ ≤ 16 * √Λ * ‖h‖ ∧
      ‖Φ z (s.op h)‖ ≤ 16 * √Λ / √‖z‖ * ‖h‖ := by
    intro s Λ hΛ hs0 hsE h
    have hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
        ‖((s.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h : ℝ → ℂ) y‖ ≤
          s.f y * ‖(h : ℝ → ℂ) y‖ := by
      filter_upwards [(ouMeasure_ac a).ae_le (s.op_ae h)] with y hy
      rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs0 y)]
    have hsE' : ∀ y, s.f y ^ 2 ≤ Λ * (D.μ - D.V y) := fun y => by
      have : D.μ - D.V y = Pr.E y := by show Pr.μ - (Pr.μ - Pr.E y) = _; ring
      rw [this]; exact hsE y
    obtain ⟨h1, h2⟩ := burning_energy_mass D hDgood s.meas hs0 hΛ hsE' hgs
    rw [← hΦeq, hpot_eq_fun _ (mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩)] at h1
    rw [← hΦeq] at h2
    constructor
    · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      calc ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z (s.op h))‖ ^ 2
          ≤ 256 * Λ * ‖h‖ ^ 2 := h1
        _ = (16 * √Λ * ‖h‖) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hΛ]; ring
    · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hΛ, Real.sq_sqrt hRpos.le, ← mul_div_right_comm,
        le_div_iff₀ hRpos]
      linarith only [h2]
  have hΦE_op : ‖(Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ 16 / √‖z‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => by
      have := (hE_mass_gen Pr.SE 1 zero_le_one hSE_nonneg (fun y => by
        show Real.sqrt (Pr.E y) ^ 2 ≤ 1 * Pr.E y; rw [Real.sq_sqrt (Pr.hE0 y), one_mul]) h).2
      rwa [Real.sqrt_one, mul_one] at this
  have hEΦE_op : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
      ((Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))‖ ≤ 16 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h => by
      have := (hE_mass_gen Pr.SE 1 zero_le_one hSE_nonneg (fun y => by
        show Real.sqrt (Pr.E y) ^ 2 ≤ 1 * Pr.E y; rw [Real.sq_sqrt (Pr.hE0 y), one_mul]) h).1
      rwa [Real.sqrt_one, mul_one] at this
  -- Build `StripNative` and exact cold Robin/decay at `b = x(-(Z+1)) < x₁ = x(-Z)`
  let N := stripBurnNative (a := a) Pr (Z := Z) (Kz := cs.Kz) z ha400 hν1 hν2.le hPμ0.1 hPμ0.2
    hKz1 hre4 hzhi_Kz hPs0 hZP3 hhot_nat
  have hN_Ctr : N.Ctr = 42 := by show 6 + 4 / (1 / 9 : ℝ) = 42; norm_num
  have hN_cut : N.Cut (Z + 1) := by
    refine ⟨?_, ?_⟩
    · show |(20 : ℝ)| + 2 < Z + 1; rw [abs_of_pos (by norm_num)]; linarith only [hZ23]
    · show Z + 1 + |innerC0| ≤ Ps / 2; linarith only [hZP3]
  have hN_q : ∀ η, -(Z + 1) ≤ η → N.q η = Pr.E (N.xx η) / (ν * N.P ^ 2) := fun η hη => by
    show Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) + a ^ 2 / Ps ^ 2 * lowRamp (Z + 2) η = _
    rw [lowRamp_zero (by linarith), mul_zero, add_zero]; rfl
  have hE_cold_b : ∀ x ∈ Icc 0 b, Pr.E x ≤ 1 := fun x hx =>
    (hcold30 x ⟨hx.1, hx.2.trans hb_lt_x₁.le⟩).trans hPs30_le1
  obtain ⟨Hc, hHc_norm, hcold_all⟩ := transition_cold_robin_and_decay ha ha9 hν1 hν2.le hPμ0.1
    hPμ0.2 hre4 hzlo (Vm := Pr.Vm) (E := Pr.E) (fun _ => rfl) hVc hPEc Pr.hE0 hb_half hb_le1
    hb_lt_x₁ hE_cold_b
  have hsz_le : √‖z‖ ≤ √cs.Kz * a := by
    calc √‖z‖ ≤ √(cs.Kz * a ^ 2) := Real.sqrt_le_sqrt hzhi_Kz
      _ = √cs.Kz * a := by rw [Real.sqrt_mul (by linarith only [hKz1]), Real.sqrt_sq ha.le]
  have hN_B : 12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hc‖ + 0 + a / ν) / N.P) ≤ 1 / 2 := by
    have hθnorm : ‖N.θc‖ = a / (4 * Ps) := by
      show ‖((a / (4 * Ps) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hstep := robin_mismatch_small ha hν1 hPs0 hLdef (by rw [hLdef]; exact ha3) hKW1 hKz1
      hL1 hZdef (by rw [hLdef]; exact hLrob)
    rw [hN_Ctr, hθnorm]
    have h1 : ‖Hc‖ ≤ 14 * a + 36 * (√cs.Kz * a) := by linarith only [hHc_norm, hsz_le]
    have h2 : a / (4 * Ps) + (‖Hc‖ + 0 + a / ν) / Ps ≤
        a / (4 * Ps) + (14 * a + 36 * (√cs.Kz * a) + 0 + a / ν) / Ps :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [h1]) hPs0.le)
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hstep
  -- (2) Energy-r (exact `BasisTrace.IsHS`) using `strip_delta_local_bound` + `sector_point_source_energy`
  have hSr_sq : ∀ x, Sr.f x ^ 2 = ν⁻¹ * Pr.F x := fun x =>
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
  have hRi_Sr : IntegrableOn (fun x => Sr.f x ^ 2) (Ioi 0) :=
    hFi.congr_fun (fun x _ => (hSr_sq x).symm) measurableSet_Ioi
  have hRtot_Sr : ∫ x in Ioi 0, Sr.f x ^ 2 ≤ 3 * Ps := by simpa only [hSr_sq] using hFm
  have hRtail_Sr : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z, Sr.f x ^ 2 ≤ 1 := by
    simpa only [hSr_sq] using hT1
  let Dwin : ℝ := 24 * Real.exp 1 * 42 * (Z + 1) / ν
  let Dglob : ℝ := 128 / √‖z‖
  let Etot : ℝ := 16 * Dwin * 3 + 16 * Dglob * 1
  have hEtot0 : 0 ≤ Etot := by dsimp only [Etot, Dwin, Dglob]; positivity
  let Dbd : ℝ → ℝ := fun y => if y ∈ Ioo x₁ x₂ then Dwin / Ps else Dglob
  have hdiag_le : ∀ y ∈ Ioi (0 : ℝ), ‖D.kernel z y y‖ ≤ Dbd y := by
    intro y hy
    dsimp only [Dbd]
    split_ifs with hyin
    · let η := ηOf Ps innerC0 y
      have hxη : N.xx η = y := xOf_ηOf hPs0.ne' innerC0 y
      have hη : η ∈ Icc (-Z) Z := by
        constructor
        · exact le_of_not_gt fun hlt => by
            have h1 : N.xx η < N.xx (-Z) := by
              show 1 + (η - innerC0) / Ps < 1 + (-Z - innerC0) / Ps
              linarith [div_lt_div_of_pos_right (show η - innerC0 < -Z - innerC0 by linarith) hPs0]
            rw [hxη] at h1; exact absurd hyin.1 (not_lt.mpr h1.le)
        · exact le_of_not_gt fun hlt => by
            have h1 : N.xx Z < N.xx η := by
              show 1 + (Z - innerC0) / Ps < 1 + (η - innerC0) / Ps
              linarith [div_lt_div_of_pos_right (show Z - innerC0 < η - innerC0 by linarith) hPs0]
            rw [hxη] at h1; exact absurd hyin.2 (not_lt.mpr h1.le)
      obtain ⟨-, hjg, -, -, hjf, -⟩ := ScalarData.col_spec hDgood hy.le
      have hjg' : ∀ g : Lp ℂ 2 (ouMeasure a),
          conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y = inner ℂ (D.col z y) g := by
        rw [hΦeq]; exact hjg
      obtain ⟨-, hdiag_tend, -⟩ :=
        BurnLowREnergy.column_delta_tendsto ha hν1 hν2.le Pr HΦ hzΦ hy.le hjf hjg'
      have hy_xx : 0 ≤ N.xx η := by rw [hxη]; exact hy.le
      have hdiag_ev : ∀ᶠ k : ℕ in atTop,
          ‖conjRep ha (Φ z (BurnLowREnergy.deltaLp ha hy.le k)) y‖ ≤ Dwin / Ps := by
        filter_upwards [eventually_ge_atTop (Nat.ceil Ps)] with k hk
        have hkP : N.P ≤ (k : ℝ) + 1 := by
          have : Ps ≤ (k : ℝ) := (Nat.le_ceil Ps).trans (Nat.cast_le.mpr hk)
          change Ps ≤ _; linarith only [this]
        let dk := BurnLowREnergy.deltaLp ha hy.le k
        let uk : ouDomain ha := ⟨Φ z dk, HΦ.mem z hzΦ dk⟩
        have hrob_k := (hcold_all uk dk (BurnLowREnergy.deltaFn a y k) (HΦ.right z hzΦ dk)
          (BurnLowREnergy.deltaLp_ae ha hy.le k) fun x hx => by
            unfold BurnLowREnergy.deltaFn
            exact Set.indicator_of_notMem (fun h' => by linarith only [h'.1, hx.2, hyin.1]) _).1
        have heq_y : BurnLowREnergy.deltaLp ha hy_xx k = dk := by congr 1
        have hrob_norm : ‖ouRepD ha (Φ z (BurnLowREnergy.deltaLp ha hy_xx k))
              (N.xx (-(Z + 1))) - Hc * ouRep ha (Φ z (BurnLowREnergy.deltaLp ha hy_xx k))
              (N.xx (-(Z + 1)))‖ ≤ 0 * ‖ouRep ha (Φ z (BurnLowREnergy.deltaLp ha hy_xx k))
              (N.xx (-(Z + 1)))‖ := by
          have h1 : ouRepD ha (Φ z (BurnLowREnergy.deltaLp ha hy_xx k)) (N.xx (-(Z + 1))) -
                Hc * ouRep ha (Φ z (BurnLowREnergy.deltaLp ha hy_xx k)) (N.xx (-(Z + 1))) = 0 := by
            rw [heq_y]; change ouRepD ha uk b - Hc * ouRep ha (uk : Lp ℂ 2 (ouMeasure a)) b = 0
            rw [hrob_k, sub_self]
          rw [h1, norm_zero, zero_mul]
        have hbd := strip_delta_local_bound N ha hν1 hν2.le rfl rfl (E := Pr.E) (fun _ => rfl)
          HΦ hzΦ hN_cut h2aZ1 hN_q le_rfl hN_B hη hy_xx hkP hrob_norm
        rw [hN_Ctr] at hbd
        change ‖conjRep ha (Φ z (BurnLowREnergy.deltaLp ha hy_xx k)) (N.xx η)‖ ≤
          24 * Real.exp 1 * 42 * (Z + 1) / (ν * Ps) at hbd
        have hbd' : ‖conjRep ha (Φ z (BurnLowREnergy.deltaLp ha hy.le k)) y‖ ≤
            24 * Real.exp 1 * 42 * (Z + 1) / (ν * Ps) := by
          have heq_k : conjRep ha (Φ z (BurnLowREnergy.deltaLp ha hy_xx k)) (N.xx η) =
              conjRep ha (Φ z (BurnLowREnergy.deltaLp ha hy.le k)) y := by
            rw [heq_y, hxη]
          rwa [heq_k] at hbd
        exact hbd'.trans (le_of_eq (by dsimp only [Dwin]; ring))
      exact le_of_tendsto (hdiag_tend.norm) hdiag_ev
    · have h1 := ScalarData.kernel_bound' hDgood hy.le hy.le
      simpa only [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using h1
  have hHS_pair :
      (BasisTrace.IsHS (hermiteBasis ha)
          ((Φ z).comp (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ∧
        BasisTrace.hsNorm (hermiteBasis ha)
          ((Φ z).comp (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤ √Etot / √‖z‖) ∧
      (BasisTrace.IsHS (hermiteBasis ha)
          (((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
            (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ∧
        BasisTrace.hsNorm (hermiteBasis ha)
          (((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
            (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤ √Etot) := by
    let bH := hermiteBasis ha
    let Aop := (Φ z).comp (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
    let Bop := ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
      (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
    have hΦadj : ∀ g : Lp ℂ 2 (ouMeasure a), ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha :=
      fun g => by rw [hΦeq]; exact ScalarData.adj_mem_form hDgood g
    let jcol : ℝ → Lp ℂ 2 (ouMeasure a) := fun y => D.col z y
    have hjg : ∀ y, 0 ≤ y → ∀ g : Lp ℂ 2 (ouMeasure a),
        conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y = inner ℂ (jcol y) g := fun y hy g => by
      rw [hΦeq]; exact (ScalarData.col_spec hDgood hy).2.1 g
    have hbase_id := BurnLowREnergy.hs_base_eq_lintegral_columns ha (Φ z) Sr hΦadj jcol hjg
    obtain ⟨hSE_meas, hSE_id⟩ :=
      BurnLowREnergy.hs_mult_eq_lintegral_columns ha (Φ z) Pr.SE Sr hΦadj jcol hjg
    have hsplit_set : Ioi (0 : ℝ) = (Ioi 0 ∩ tailSet Ps innerC0 Z) ∪ Ioo x₁ x₂ := by
      ext y
      simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Ioo, mem_Iic, mem_Ici, tailSet, x₁, x₂, xof]
      constructor
      · intro hy0
        by_cases h1 : 1 + (-Z - innerC0) / Ps < y ∧ y < 1 + (Z - innerC0) / Ps
        · exact Or.inr h1
        · refine Or.inl ⟨hy0, ?_⟩; by_contra hnot; push Not at hnot; exact h1 ⟨hnot.1, hnot.2⟩
      · rintro (⟨hy0, _⟩ | ⟨hy1, _⟩)
        · exact hy0
        · exact lt_trans hxc_pos hy1
    have hD_int_le : ∫⁻ y in Ioi 0, ENNReal.ofReal (16 * (Sr.f y ^ 2 * Dbd y)) ≤
        ENNReal.ofReal Etot := by
      rw [hsplit_set]
      refine (lintegral_union_le _ _ _).trans ?_
      have hT1_int : ∫⁻ y in Ioi 0 ∩ tailSet Ps innerC0 Z,
          ENNReal.ofReal (16 * (Sr.f y ^ 2 * Dbd y)) ≤ ENNReal.ofReal (16 * Dglob * 1) := by
        have hpt : ∀ y ∈ Ioi 0 ∩ tailSet Ps innerC0 Z,
            ENNReal.ofReal (16 * (Sr.f y ^ 2 * Dbd y)) ≤ ENNReal.ofReal (16 * Dglob * Sr.f y ^ 2) := by
          intro y hy
          have hnot : y ∉ Ioo x₁ x₂ := fun hin => by
            rcases hy.2 with hle | hge
            · exact absurd hin.1 (not_lt.mpr hle)
            · exact absurd hin.2 (not_lt.mpr hge)
          simp only [Dbd, hnot, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
        have hmt : MeasurableSet (Ioi (0 : ℝ) ∩ tailSet Ps innerC0 Z) :=
          measurableSet_Ioi.inter (measurableSet_Iic.union measurableSet_Ici)
        refine (setLIntegral_mono' hmt hpt).trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal ((hRi_Sr.mono_set inter_subset_left).const_mul _)
          (ae_of_all _ fun _ => by positivity), integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRtail_Sr (by positivity))
      have hT2_int : ∫⁻ y in Ioo x₁ x₂, ENNReal.ofReal (16 * (Sr.f y ^ 2 * Dbd y)) ≤
          ENNReal.ofReal (16 * Dwin * 3) := by
        have hpt : ∀ y ∈ Ioo x₁ x₂,
            ENNReal.ofReal (16 * (Sr.f y ^ 2 * Dbd y)) ≤ ENNReal.ofReal (16 * Dwin / Ps * Sr.f y ^ 2) := by
          intro y hy; simp only [Dbd, hy, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
        have hsub : Ioo x₁ x₂ ⊆ Ioi 0 := fun y hy => lt_trans hxc_pos hy.1
        refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ((lintegral_mono_set hsub).trans ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hRi_Sr.const_mul _) (ae_of_all _ fun _ => by positivity),
          integral_const_mul]
        apply ENNReal.ofReal_le_ofReal
        calc 16 * Dwin / Ps * ∫ x in Ioi 0, Sr.f x ^ 2
            ≤ 16 * Dwin / Ps * (3 * Ps) := mul_le_mul_of_nonneg_left hRtot_Sr (by positivity)
          _ = 16 * Dwin * 3 := by field_simp
      calc _ ≤ ENNReal.ofReal (16 * Dglob * 1) + ENNReal.ofReal (16 * Dwin * 3) := add_le_add hT1_int hT2_int
        _ = ENNReal.ofReal Etot := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; dsimp only [Etot]; ring
    have hmaster : ENNReal.ofReal ‖z‖ * (∑' n, ENNReal.ofReal (‖Aop (bH n)‖ ^ 2)) +
        ∑' n, ENNReal.ofReal (‖Bop (bH n)‖ ^ 2) ≤ ENNReal.ofReal Etot := by
      rw [hbase_id, hSE_id, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hlhs : (∫⁻ y in Ioi 0, ENNReal.ofReal ‖z‖ * ENNReal.ofReal (Sr.f y ^ 2 * ‖jcol y‖ ^ 2)) +
          ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (jcol y)‖ ^ 2) =
          ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * (‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (jcol y)‖ ^ 2 +
            ‖z‖ * ‖jcol y‖ ^ 2)) := by
        rw [← lintegral_add_right' _ hSE_meas]
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.ofReal_mul hRpos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      rw [hlhs]
      refine (setLIntegral_mono' measurableSet_Ioi fun y hy => ?_).trans hD_int_le
      have hE1 := sector_point_source_energy D Pr hν1 hν2.le rfl rfl (fun _ => rfl) HΦ hDgood hy.le
      have hd := hdiag_le y hy
      apply ENNReal.ofReal_le_ofReal
      have h1 : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (jcol y)‖ ^ 2 +
          ‖z‖ * ‖jcol y‖ ^ 2 ≤ 16 * Dbd y := hE1.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
      calc Sr.f y ^ 2 * (‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (jcol y)‖ ^ 2 + ‖z‖ * ‖jcol y‖ ^ 2)
          ≤ Sr.f y ^ 2 * (16 * Dbd y) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = 16 * (Sr.f y ^ 2 * Dbd y) := by ring
    have hB_hs := isHS_of_sum_le ha Bop hEtot0 (le_self_add.trans (by rw [add_comm]; exact hmaster))
    have hA_sum : ∑' n, ENNReal.ofReal (‖Aop (bH n)‖ ^ 2) ≤ ENNReal.ofReal (Etot / ‖z‖) := by
      have h1 := (le_add_right le_rfl).trans hmaster
      have h2 := mul_le_mul_of_nonneg_left h1 (zero_le (a := ENNReal.ofReal (‖z‖⁻¹)))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le), inv_mul_cancel₀ hRpos.ne',
        ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le),
        inv_mul_eq_div] at h2
      exact h2
    have hA_hs := isHS_of_sum_le ha Aop (div_nonneg hEtot0 hRpos.le) hA_sum
    rw [Real.sqrt_div hEtot0] at hA_hs
    exact ⟨hA_hs, hB_hs⟩
  have hEtot_le : √Etot ≤ cs.C_N * a ^ 3 := by
    have hR1 : 1 ≤ √‖z‖ := Real.one_le_sqrt.mpr (by linarith only [hR4225])
    have hE_le : Etot ≤ (384 * Real.exp 1 * 42 * 3 * (cs.KW + 1) / ν + 2048) * a := by
      dsimp only [Etot, Dwin, Dglob]
      have h1 : 16 * (24 * Real.exp 1 * 42 * (Z + 1) / ν) * 3 ≤
          (384 * Real.exp 1 * 42 * 3 * (cs.KW + 1) / ν) * a := by
        have : 16 * (24 * Real.exp 1 * 42 * (Z + 1) / ν) * 3 =
            384 * Real.exp 1 * 42 * 3 * (Z + 1) / ν := by ring
        rw [this]
        have ha1' : 384 * Real.exp 1 * 42 * 3 * (Z + 1) ≤
            384 * Real.exp 1 * 42 * 3 * ((cs.KW + 1) * a) := by gcongr
        have hdiv := div_le_div_of_nonneg_right ha1' hν0.le
        linarith only [hdiv, show 384 * Real.exp 1 * 42 * 3 * ((cs.KW + 1) * a) / ν =
          (384 * Real.exp 1 * 42 * 3 * (cs.KW + 1) / ν) * a by ring]
      have h2 : 16 * (128 / √‖z‖) * 1 ≤ 2048 * a := by
        have h2a : 16 * (128 / √‖z‖) * 1 = 2048 / √‖z‖ := by ring
        rw [h2a]
        have h2b : 2048 / √‖z‖ ≤ 2048 := div_le_self (by norm_num) hR1
        nlinarith only [h2b, ha1]
      linarith only [h1, h2]
    have hChs_le : cs.C_hs ≤ cs.C_N := by
      change cs.C_hs ≤ max (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb + 1
      have := (le_max_left cs.C_hs (max cs.C_locE cs.C_locr)).trans
        (le_max_left (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb)
      linarith
    have hsa_a3 : √a ≤ a ^ 3 := by
      have hsa_a : √a ≤ a := by
        calc √a ≤ √(a ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [ha1])
          _ = a := Real.sqrt_sq ha.le
      have ha2 : a ≤ a ^ 2 := by nlinarith only [ha1]
      nlinarith only [hsa_a, ha1, ha2]
    calc √Etot ≤ √((384 * Real.exp 1 * 42 * 3 * (cs.KW + 1) / ν + 2048) * a) := Real.sqrt_le_sqrt hE_le
      _ = cs.C_hs * √a := Real.sqrt_mul (by positivity) a
      _ ≤ cs.C_N * a ^ 3 := mul_le_mul hChs_le hsa_a3 (Real.sqrt_nonneg _) hCN0.le
  have hHS_A_bd : BasisTrace.hsNorm (hermiteBasis ha)
      ((Φ z).comp (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤ cs.C_N * a ^ 3 / √‖z‖ :=
    hHS_pair.1.2.trans (div_le_div_of_nonneg_right hEtot_le (Real.sqrt_nonneg _))
  have hHS_B_bd : BasisTrace.hsNorm (hermiteBasis ha)
      (((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
        (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤ cs.C_N * a ^ 3 :=
    hHS_pair.2.2.trans hEtot_le
  -- (3) Reusable local + frame bound for any cut multiplier `s₁` vanishing below `x₁` with `s₁² ≤ Λ E`
  have hcut_conj_pair : ∀ (s₁ : Mult) (Λ : ℝ), 0 ≤ Λ → (∀ y, 0 ≤ s₁.f y) →
      (∀ y, y < x₁ → s₁.f y = 0) → (∀ y, s₁.f y ^ 2 ≤ Λ * Pr.E y) →
      ∀ (h : Lp ℂ 2 (ouMeasure a)),
        (∀ x ∈ Icc b x₂, ‖conjRep ha (Φ z (s₁.op h)) x‖ ≤ cs.C_loc1 * √Λ * √a / √Ps * ‖h‖) ∧
        (∀ x ∈ Icc x₁ x₂, ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (s₁.op h))) x‖ ≤
          cs.C_fr0 * √Λ * a ^ 2 / √Ps * ‖h‖) := by
    intro s₁ Λ hΛ hs₁0 hs₁_zero hs₁E h
    let g₁ : Lp ℂ 2 (ouMeasure a) := (s₁.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h
    let u₁ : ouDomain ha := ⟨Φ z g₁, HΦ.mem z hzΦ g₁⟩
    let H₀ : ℝ → ℂ := (Lp.aestronglyMeasurable h).mk _
    have hH₀m : Measurable H₀ := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
    have hH₀ : (h : ℝ → ℂ) =ᵐ[ouMeasure a] H₀ := (Lp.aestronglyMeasurable h).ae_eq_mk
    obtain ⟨hHi, hHn⟩ := integral_ouW_rep ha h hH₀
    let G₀ : ℝ → ℂ := fun x => (s₁.f x : ℂ) * H₀ x
    have hG : (g₁ : ℝ → ℂ) =ᵐ[ouMeasure a] G₀ := by
      filter_upwards [s₁.op_ae h, hH₀] with x h1 h2; rw [h1, h2]
    have hG₀m : Measurable G₀ := (Complex.measurable_ofReal.comp s₁.meas).mul hH₀m
    have hG₀0 : ∀ x ∈ Ico 0 x₁, G₀ x = 0 := fun x hx => by
      dsimp only [G₀]; rw [hs₁_zero x hx.2, Complex.ofReal_zero, zero_mul]
    obtain ⟨hrob1, hcold1⟩ := hcold_all u₁ g₁ G₀ (HΦ.right z hzΦ g₁) hG hG₀0
    have hrob1_norm : ‖ouRepD ha (u₁ : Lp ℂ 2 (ouMeasure a)) (N.xx (-(Z + 1))) -
        Hc * ouRep ha (u₁ : Lp ℂ 2 (ouMeasure a)) (N.xx (-(Z + 1)))‖ ≤
        0 * ‖ouRep ha (u₁ : Lp ℂ 2 (ouMeasure a)) (N.xx (-(Z + 1)))‖ := by
      have : ouRepD ha u₁ b - Hc * ouRep ha (u₁ : Lp ℂ 2 (ouMeasure a)) b = 0 := by rw [hrob1, sub_self]
      change ‖ouRepD ha u₁ b - Hc * ouRep ha (u₁ : Lp ℂ 2 (ouMeasure a)) b‖ ≤ _
      rw [this, norm_zero, zero_mul]
    have hGH : ∀ x, N.xx (-(Z + 1)) ≤ x → ‖G₀ x‖ ^ 2 ≤ Λ * Pr.E x * ‖H₀ x‖ ^ 2 := fun x _ => by
      dsimp only [G₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (hs₁E x) (sq_nonneg _)
    have hrow_η : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
        ‖conjRep ha (u₁ : Lp ℂ 2 (ouMeasure a)) (N.xx η)‖ ≤
          Real.exp 1 * √(72 * 42 * (Z + 1)) * √(Λ * ‖h‖ ^ 2 / (ν * Ps)) +
            12 * Real.exp 1 * 42 * (Z + 1) * (‖N.θc‖ + (‖Hc‖ + 0 + a / ν) / N.P) *
              ‖conjRep ha (u₁ : Lp ℂ 2 (ouMeasure a)) (N.xx (-(Z + 1)))‖ := fun η hη => by
      have h1 := strip_local_row N ha hν1 hν2.le rfl rfl (E := Pr.E) (fun _ => rfl) hN_cut h2aZ1
        hN_q u₁ (HΦ.right z hzΦ g₁) hG hG₀m le_rfl hrob1_norm hΛ hGH hHi hHn.le hη
      rw [hN_Ctr] at h1
      exact h1
    have hN_B42 : 12 * Real.exp 1 * 42 * (Z + 1) * (‖N.θc‖ + (‖Hc‖ + 0 + a / ν) / N.P) ≤ 1 / 2 := by
      rwa [hN_Ctr] at hN_B
    have hXc := le_two_of_le_add_mul (norm_nonneg _) hN_B42
      (hrow_η (-(Z + 1)) ⟨le_rfl, by linarith only [hZ0]⟩)
    have hMloc_le : 2 * (Real.exp 1 * √(72 * 42 * (Z + 1)) * √(Λ * ‖h‖ ^ 2 / (ν * Ps))) ≤
        cs.C_loc1 * √Λ * √a / √Ps * ‖h‖ := by
      have h1 : √(72 * 42 * (Z + 1)) ≤ √(72 * 42 * (cs.KW + 1)) * √a := by
        calc √(72 * 42 * (Z + 1)) ≤ √(72 * 42 * ((cs.KW + 1) * a)) := Real.sqrt_le_sqrt (by gcongr)
          _ = √(72 * 42 * (cs.KW + 1)) * √a := by
              rw [show 72 * 42 * ((cs.KW + 1) * a) = (72 * 42 * (cs.KW + 1)) * a by ring,
                Real.sqrt_mul (by positivity)]
      have h2 : √(Λ * ‖h‖ ^ 2 / (ν * Ps)) = √Λ * ‖h‖ / (√ν * √Ps) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hΛ, Real.sqrt_sq (norm_nonneg h),
          Real.sqrt_mul hν0.le]
      rw [h2]
      have hC1_eq : cs.C_loc1 = 2 * Real.exp 1 * (√(72 * 42 * (cs.KW + 1)) / √ν) := by
        change 2 * Real.exp 1 * √(72 * 42 * (cs.KW + 1) / ν) = _
        rw [Real.sqrt_div (by positivity)]
      rw [hC1_eq]
      calc 2 * (Real.exp 1 * √(72 * 42 * (Z + 1)) * (√Λ * ‖h‖ / (√ν * √Ps)))
          ≤ 2 * (Real.exp 1 * (√(72 * 42 * (cs.KW + 1)) * √a) * (√Λ * ‖h‖ / (√ν * √Ps))) := by gcongr
        _ = 2 * Real.exp 1 * (√(72 * 42 * (cs.KW + 1)) / √ν) * √Λ * √a / √Ps * ‖h‖ := by ring
    have hstrip_u₁ : ∀ x ∈ Icc b x₂, ‖conjRep ha (u₁ : Lp ℂ 2 (ouMeasure a)) x‖ ≤
        cs.C_loc1 * √Λ * √a / √Ps * ‖h‖ := by
      intro x hx
      let η := ηOf Ps innerC0 x
      have hxη : N.xx η = x := xOf_ηOf hPs0.ne' innerC0 x
      have hηI : η ∈ Icc (-(Z + 1)) (Z + 1) := by
        constructor
        · have h1 : 1 + (-(Z + 1) - innerC0) / Ps ≤ 1 + (η - innerC0) / Ps := by
            show b ≤ N.xx η; rw [hxη]; exact hx.1
          have h2 := (div_le_div_iff_of_pos_right hPs0).mp (by linarith only [h1] :
            (-(Z + 1) - innerC0) / Ps ≤ (η - innerC0) / Ps)
          linarith only [h2]
        · have h1 : 1 + (η - innerC0) / Ps ≤ 1 + (Z - innerC0) / Ps := by
            show N.xx η ≤ x₂; rw [hxη]; exact hx.2
          have h2 := (div_le_div_iff_of_pos_right hPs0).mp (by linarith only [h1] :
            (η - innerC0) / Ps ≤ (Z - innerC0) / Ps)
          linarith only [h2]
      have h1 := hrow_η η hηI
      rw [hxη] at h1
      have h2 : ‖conjRep ha (u₁ : Lp ℂ 2 (ouMeasure a)) x‖ ≤
          2 * (Real.exp 1 * √(72 * 42 * (Z + 1)) * √(Λ * ‖h‖ ^ 2 / (ν * Ps))) := by
        have hP0 := N.hP
        have hZ1 : 0 ≤ Z + 1 := by linarith only [hZ0]
        have hB0 : 0 ≤ 12 * Real.exp 1 * 42 * (Z + 1) * (‖N.θc‖ + (‖Hc‖ + 0 + a / ν) / N.P) := by
          positivity
        nlinarith only [h1, hN_B42, hXc, hB0, norm_nonneg (conjRep ha (u₁ : Lp ℂ 2 (ouMeasure a)) (N.xx (-(Z + 1))))]
      exact h2.trans hMloc_le
    refine ⟨hstrip_u₁, fun x hx => ?_⟩
    have hx_strip : x ∈ Icc b x₂ := ⟨hb_lt_x₁.le.trans hx.1, hx.2⟩
    have hSE_u₁ : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (u₁ : Lp ℂ 2 (ouMeasure a))‖ ≤
        16 * √Λ * ‖h‖ := (hE_mass_gen s₁ Λ hΛ hs₁0 hs₁E h).1
    have hMloc0 : 0 ≤ cs.C_loc1 * √Λ * √a / √Ps * ‖h‖ := by
      have : 0 ≤ cs.C_loc1 := by
        change 0 ≤ 2 * Real.exp 1 * Real.sqrt (72 * 42 * (cs.KW + 1) / ν); positivity
      positivity
    have hfr := trans_conjRep_frame_bound ha ha1 hν1 hν2.le hPμ0.1 hPμ0.2 hKz1 hPs0 hMloc0
      (by positivity) (by linarith only [hb_half]) hbx₂ hx₂32 (hx₁0.trans hx.1)
      (hx.2.trans hx₂32) hΓ hR4225 hzhi_Kz Pr hhot_E u₁ hcold1 hstrip_u₁ hSE_u₁
    dsimp only at hfr
    have hB0_eq : √(3 * (4 : ℕ)! * (5 / 2 : ℝ) ^ 4 * (2 ^ 13 * (cs.Kz + 2) ^ 2 + 2 ^ 15) * (a ^ 2 * √a)) =
        cs.CB0 * (a * √(√a)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]; rfl
    have hB2_eq : √(3 * (6 : ℕ)! * (5 / 2 : ℝ) ^ 6 * (2 ^ 13 * (cs.Kz + 2) ^ 2 + 2 ^ 15) * (a ^ 2 * √a)) =
        cs.CB2 * (a * √(√a)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]; rfl
    rw [hB0_eq, hB2_eq] at hfr
    have hCB0_0 : 0 ≤ cs.CB0 := Real.sqrt_nonneg _
    have hCB2_0 : 0 ≤ cs.CB2 := Real.sqrt_nonneg _
    have hC1_0 : 0 ≤ cs.C_loc1 := by
      change 0 ≤ 2 * Real.exp 1 * Real.sqrt (72 * 42 * (cs.KW + 1) / ν); positivity
    have hsa_a : √a ≤ a := by
      calc √a ≤ √(a ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [ha1])
        _ = a := Real.sqrt_sq ha.le
    have hsa_a2 : √a ≤ a ^ 2 := by nlinarith only [hsa_a, ha1]
    have ha54_a2 : a * √(√a) * √a ≤ a ^ 2 := by
      have h1 : √(√a) * √a ≤ a := by
        have hss : √(√a) ≤ √a := Real.sqrt_le_sqrt hsa_a
        calc √(√a) * √a ≤ √a * √a := mul_le_mul_of_nonneg_right hss (Real.sqrt_nonneg _)
          _ = a := Real.mul_self_sqrt ha.le
      nlinarith only [h1, ha]
    have ha54_le : a * √(√a) ≤ a ^ 2 := by
      have hss : √(√a) ≤ a := (Real.sqrt_le_sqrt hsa_a).trans hsa_a
      nlinarith only [hss, ha]
    have hPs_sq : 1 / Ps ≤ 1 / √Ps := by
      refine div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hPs0) ?_
      calc √Ps ≤ √(Ps ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hPs1])
        _ = Ps := Real.sqrt_sq hPs0.le
    have hT1 : ν * ‖conjRep ha (u₁ : Lp ℂ 2 (ouMeasure a)) x‖ ≤
        cs.C_loc1 * √Λ * a ^ 2 / √Ps * ‖h‖ := by
      have hux := hstrip_u₁ x hx_strip
      have h1 : ν * ‖conjRep ha (u₁ : Lp ℂ 2 (ouMeasure a)) x‖ ≤ 1 * (cs.C_loc1 * √Λ * √a / √Ps * ‖h‖) :=
        mul_le_mul hν2.le hux (norm_nonneg _) zero_le_one
      rw [one_mul] at h1
      refine h1.trans ?_
      gcongr
    have hT2 : 5 / 4 * (cs.CB0 * (a * √(√a))) * (cs.C_loc1 * √Λ * √a / √Ps * ‖h‖) ≤
        (5 / 4 * cs.CB0 * cs.C_loc1) * √Λ * a ^ 2 / √Ps * ‖h‖ := by
      have e : 5 / 4 * (cs.CB0 * (a * √(√a))) * (cs.C_loc1 * √Λ * √a / √Ps * ‖h‖) =
          (5 / 4 * cs.CB0 * cs.C_loc1) * √Λ * (a * √(√a) * √a) / √Ps * ‖h‖ := by ring
      rw [e]; gcongr
    have hT3 : √800 * (cs.CB2 * (a * √(√a))) * (16 * √Λ * ‖h‖) / Ps ≤
        (√800 * cs.CB2 * 16) * √Λ * a ^ 2 / √Ps * ‖h‖ := by
      have e1 : √800 * (cs.CB2 * (a * √(√a))) * (16 * √Λ * ‖h‖) / Ps =
          (√800 * cs.CB2 * 16) * √Λ * (a * √(√a)) * (1 / Ps) * ‖h‖ := by ring
      have e2 : (√800 * cs.CB2 * 16) * √Λ * a ^ 2 / √Ps * ‖h‖ =
          (√800 * cs.CB2 * 16) * √Λ * a ^ 2 * (1 / √Ps) * ‖h‖ := by ring
      rw [e1, e2]; gcongr
    have hfr_eq : cs.C_loc1 + 5 / 4 * cs.CB0 * cs.C_loc1 + √800 * cs.CB2 * 16 = cs.C_fr0 := rfl
    refine hfr.trans ?_
    calc ν * ‖conjRep ha (u₁ : Lp ℂ 2 (ouMeasure a)) x‖ +
          5 / 4 * (cs.CB0 * (a * √(√a))) * (cs.C_loc1 * √Λ * √a / √Ps * ‖h‖) +
          √800 * (cs.CB2 * (a * √(√a))) * (16 * √Λ * ‖h‖) / Ps
        ≤ cs.C_loc1 * √Λ * a ^ 2 / √Ps * ‖h‖ +
          (5 / 4 * cs.CB0 * cs.C_loc1) * √Λ * a ^ 2 / √Ps * ‖h‖ +
          (√800 * cs.CB2 * 16) * √Λ * a ^ 2 / √Ps * ‖h‖ := add_le_add (add_le_add hT1 hT2) hT3
      _ = (cs.C_loc1 + 5 / 4 * cs.CB0 * cs.C_loc1 + √800 * cs.CB2 * 16) * √Λ * a ^ 2 / √Ps * ‖h‖ := by ring
      _ = cs.C_fr0 * √Λ * a ^ 2 / √Ps * ‖h‖ := by rw [hfr_eq]
  -- Global point bound helper for small-tail multipliers `s₂` (`‖Φ s₂ h‖_conj ≤ 64 ‖s₂ h‖`, `‖B Φ s₂ h‖_conj ≤ 128 ‖s₂ h‖`)
  obtain ⟨_, _, _, _, hKrow, _⟩ := kOp_point_bound Pr ha ha1 hν1 hν2.le hPμ0.1 hPμ0.2 HΓ HΦ hΓ hzΓ hzΦ
  have hsmall_conj : ∀ (g : Lp ℂ 2 (ouMeasure a)) (x : ℝ), 0 ≤ x →
      ‖conjRep ha (Φ z g) x‖ ≤ 64 * ‖g‖ ∧
      ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g)) x‖ ≤ 128 * ‖g‖ := by
    intro g x hx0
    constructor
    · rw [hΦeq]
      obtain ⟨hk4, hrep, -, -⟩ := ScalarData.row_spec hDgood hx0
      rw [hrep g]
      have hk64 : ‖D.row z x‖ ≤ 64 := by
        have h4 : ‖D.row z x‖ ^ 4 ≤ 64 ^ 4 := hk4.trans (by
          have h1 : 1 ≤ ‖z‖ ^ 3 := one_le_pow₀ (by linarith only [hR4225])
          calc (2 : ℝ) ^ 24 / ‖z‖ ^ 3 ≤ 2 ^ 24 / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos h1
            _ = 64 ^ 4 := by norm_num)
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hk64 (norm_nonneg _))
    · rw [← hframe_eq g]
      have h1 := (hKrow g).2 x hx0
      have hR34 : ‖z‖ ^ (-(3 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hR4225]) (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hR34]) (norm_nonneg _))
  -- Reusable `conjRep` bound for `B_z (Φ_z (SE h))` on ALL of `[x₁, x₂]` (used for BOTH `local-E` and `feedback`!)
  have hSE_window_conj : ∀ (h : Lp ℂ 2 (ouMeasure a)) (x : ℝ), x ∈ Icc x₁ x₂ →
      ‖conjRep ha (Φ z (Pr.SE.op h)) x‖ ≤ (cs.C_loc1 * √a / √Ps + 64 * √(Ps ^ (-(30 : ℝ)))) * ‖h‖ ∧
      ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Pr.SE.op h))) x‖ ≤
        cs.C_fr1 * a ^ 2 / √Ps * ‖h‖ := by
    intro h x hx
    have hx0 : 0 ≤ x := hx₁0.trans hx.1
    have he₁0 : ∀ y, 0 ≤ e₁.f y := fun y => by
      dsimp only [e₁]
      by_cases hy : y ∈ Ici x₁
      · rw [Set.indicator_of_mem hy]; exact hSE_nonneg y
      · rw [Set.indicator_of_notMem hy]
    have he₁_zero : ∀ y, y < x₁ → e₁.f y = 0 := fun y hy => by
      dsimp only [e₁]; exact Set.indicator_of_notMem (not_le.mpr hy) _
    have he₁E : ∀ y, e₁.f y ^ 2 ≤ 1 * Pr.E y := fun y => by
      dsimp only [e₁]
      by_cases hy : y ∈ Ici x₁
      · rw [Set.indicator_of_mem hy, one_mul]; show Real.sqrt (Pr.E y) ^ 2 ≤ Pr.E y
        rw [Real.sq_sqrt (Pr.hE0 y)]
      · rw [Set.indicator_of_notMem hy, zero_pow two_ne_zero, one_mul]; exact Pr.hE0 y
    obtain ⟨h1_loc, h1_fr⟩ := hcut_conj_pair e₁ 1 zero_le_one he₁0 he₁_zero he₁E h
    have h1a := h1_loc x ⟨hb_lt_x₁.le.trans hx.1, hx.2⟩
    have h1b := h1_fr x hx
    rw [Real.sqrt_one, mul_one] at h1a h1b
    obtain ⟨h2a, h2b⟩ := hsmall_conj (e₂.op h) x hx0
    have he₂_norm : ‖e₂.op h‖ ≤ √(Ps ^ (-(30 : ℝ))) * ‖h‖ :=
      ((e₂.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right e₂.norm_op_le (norm_nonneg h))
    have hΦ_add : Φ z (Pr.SE.op h) = Φ z (e₁.op h) + Φ z (e₂.op h) := by rw [hSE_split h, map_add]
    have hm1 : Φ z (e₁.op h) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hm2 : Φ z (e₂.op h) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hm12 := add_mem_formDomain ha hm1 hm2
    have hBm1 : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (e₁.op h)) ∈ formDomain ha :=
      (frameOp_formNormSq_le ha hΓ hν1 hν2.le hPμ0.1 hμz hm1).1
    have hBm2 : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (e₂.op h)) ∈ formDomain ha :=
      (frameOp_formNormSq_le ha hΓ hν1 hν2.le hPμ0.1 hμz hm2).1
    have hBm12 := add_mem_formDomain ha hBm1 hBm2
    constructor
    · rw [hΦ_add, conjRep_add_of_mem ha hm1 hm2 hm12 hx0]
      calc ‖conjRep ha (Φ z (e₁.op h)) x + conjRep ha (Φ z (e₂.op h)) x‖
          ≤ ‖conjRep ha (Φ z (e₁.op h)) x‖ + ‖conjRep ha (Φ z (e₂.op h)) x‖ := norm_add_le _ _
        _ ≤ cs.C_loc1 * √a / √Ps * ‖h‖ + 64 * (√(Ps ^ (-(30 : ℝ))) * ‖h‖) := by linarith only [h1a, h2a, he₂_norm]
        _ = _ := by ring
    · rw [hΦ_add, map_add, conjRep_add_of_mem ha hBm1 hBm2 hBm12 hx0]
      have h128_tail : 128 * √(Ps ^ (-(30 : ℝ))) ≤ 128 * a ^ 2 / √Ps := by
        have h1 : √(Ps ^ (-(30 : ℝ))) ≤ 1 / √Ps := by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr hPs0), mul_comm]; exact hPs_cancel30
        have ha2 : (1 : ℝ) ≤ a ^ 2 := by nlinarith only [ha1]
        calc 128 * √(Ps ^ (-(30 : ℝ))) ≤ 128 * (1 / √Ps) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 128 * 1 / √Ps := by ring
          _ ≤ 128 * a ^ 2 / √Ps := by gcongr
      have hCfr_eq : cs.C_fr0 + 192 = cs.C_fr1 := rfl
      have h128_le : 128 * a ^ 2 / √Ps ≤ 192 * a ^ 2 / √Ps := by gcongr; norm_num
      calc ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (e₁.op h))) x +
              conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (e₂.op h))) x‖
          ≤ ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (e₁.op h))) x‖ +
              ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (e₂.op h))) x‖ := norm_add_le _ _
        _ ≤ cs.C_fr0 * a ^ 2 / √Ps * ‖h‖ + 128 * (√(Ps ^ (-(30 : ℝ))) * ‖h‖) := by
              linarith only [h1b, h2b, he₂_norm]
        _ ≤ cs.C_fr0 * a ^ 2 / √Ps * ‖h‖ + 192 * a ^ 2 / √Ps * ‖h‖ := by
              have hstep : 128 * (√(Ps ^ (-(30 : ℝ))) * ‖h‖) ≤ 192 * a ^ 2 / √Ps * ‖h‖ := by
                calc 128 * (√(Ps ^ (-(30 : ℝ))) * ‖h‖) = (128 * √(Ps ^ (-(30 : ℝ)))) * ‖h‖ := by ring
                  _ ≤ (192 * a ^ 2 / √Ps) * ‖h‖ :=
                      mul_le_mul_of_nonneg_right (h128_tail.trans h128_le) (norm_nonneg h)
              linarith only [hstep]
        _ = (cs.C_fr0 + 192) * a ^ 2 / √Ps * ‖h‖ := by ring
        _ = cs.C_fr1 * a ^ 2 / √Ps * ‖h‖ := by rw [hCfr_eq]
  -- Useful nonnegativity & monotonicity facts for `cs` constants
  have hC1_nn : 0 ≤ cs.C_loc1 := by
    change 0 ≤ 2 * Real.exp 1 * Real.sqrt (72 * 42 * (cs.KW + 1) / ν); positivity
  have hCfr0_nn : 0 ≤ cs.C_fr0 := by
    change 0 ≤ cs.C_loc1 + 5 / 4 * cs.CB0 * cs.C_loc1 + Real.sqrt 800 * cs.CB2 * 16
    have : 0 ≤ cs.CB0 := Real.sqrt_nonneg _
    have : 0 ≤ cs.CB2 := Real.sqrt_nonneg _
    positivity
  have hCfr1_nn : 0 ≤ cs.C_fr1 := by change 0 ≤ cs.C_fr0 + 192; linarith only [hCfr0_nn]
  have hClocE_le : cs.C_locE ≤ cs.C_N := by
    change cs.C_locE ≤ max (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb + 1
    have := ((le_max_left cs.C_locE cs.C_locr).trans (le_max_right cs.C_hs _)).trans (le_max_left _ cs.C_fb)
    linarith
  have hClocr_le : cs.C_locr ≤ cs.C_N := by
    change cs.C_locr ≤ max (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb + 1
    have := ((le_max_right cs.C_locE cs.C_locr).trans (le_max_right cs.C_hs _)).trans (le_max_left _ cs.C_fb)
    linarith
  have hCfb_le : cs.C_fb ≤ cs.C_N := by
    change cs.C_fb ≤ max (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb + 1
    have := le_max_right (max cs.C_hs (max cs.C_locE cs.C_locr)) cs.C_fb
    linarith
  have hsa_a2 : √a ≤ a ^ 2 := by
    have hsa_a : √a ≤ a := by
      calc √a ≤ √(a ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [ha1])
        _ = a := Real.sqrt_sq ha.le
    nlinarith only [hsa_a, ha1]
  have ha2_a3 : a ^ 2 ≤ a ^ 3 := by nlinarith only [ha1]
  -- (4) Local-E on `obsStrip Ps M`
  have hlocE : ∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps M,
      ‖ouRep ha (Φ z ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ +
      ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
        (Φ z ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h))) x‖ ≤
        cs.C_N * a ^ 3 * ‖h‖ := by
    intro h x hx
    have hxI := hstrip_Icc x hx
    obtain ⟨h1, h2⟩ := hSE_window_conj h x hxI
    have hGx := hGx_le x ⟨hx.1, hxI.2⟩
    rw [norm_ouRep_eq_conj ha, norm_ouRep_eq_conj ha, ← mul_add]
    have hsum : ‖conjRep ha (Φ z (Pr.SE.op h)) x‖ +
        ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Pr.SE.op h))) x‖ ≤
        ((cs.C_loc1 + cs.C_fr1) * a ^ 2 / √Ps + 64 * √(Ps ^ (-(30 : ℝ)))) * ‖h‖ := by
      have h1' : cs.C_loc1 * √a / √Ps ≤ cs.C_loc1 * a ^ 2 / √Ps := by gcongr
      have h1'' : (cs.C_loc1 * √a / √Ps + 64 * √(Ps ^ (-(30 : ℝ)))) * ‖h‖ ≤
          (cs.C_loc1 * a ^ 2 / √Ps + 64 * √(Ps ^ (-(30 : ℝ)))) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [h1']) (norm_nonneg h)
      linarith only [h1, h1'', h2, show (cs.C_loc1 * a ^ 2 / √Ps + 64 * √(Ps ^ (-(30 : ℝ)))) * ‖h‖ +
        cs.C_fr1 * a ^ 2 / √Ps * ‖h‖ =
        ((cs.C_loc1 + cs.C_fr1) * a ^ 2 / √Ps + 64 * √(Ps ^ (-(30 : ℝ)))) * ‖h‖ by ring]
    have hmul : Real.exp (a * x ^ 2 / 4) *
          (((cs.C_loc1 + cs.C_fr1) * a ^ 2 / √Ps + 64 * √(Ps ^ (-(30 : ℝ)))) * ‖h‖) ≤
        cs.C_locE * a ^ 2 * ‖h‖ := by
      have hstep1 := mul_le_mul_of_nonneg_right hGx
        (by positivity : 0 ≤ ((cs.C_loc1 + cs.C_fr1) * a ^ 2 / √Ps + 64 * √(Ps ^ (-(30 : ℝ)))) * ‖h‖)
      refine hstep1.trans ?_
      have heq : Real.exp 1 * √2 * √Ps *
            (((cs.C_loc1 + cs.C_fr1) * a ^ 2 / √Ps + 64 * √(Ps ^ (-(30 : ℝ)))) * ‖h‖) =
          (Real.exp 1 * √2 * (cs.C_loc1 + cs.C_fr1) * a ^ 2 +
            64 * Real.exp 1 * √2 * (√Ps * √(Ps ^ (-(30 : ℝ))))) * ‖h‖ := by
        have hsP : √Ps ≠ 0 := (Real.sqrt_pos.mpr hPs0).ne'
        field_simp [hsP]
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
      have ha2 : (1 : ℝ) ≤ a ^ 2 := by nlinarith only [ha1]
      have htail : 64 * Real.exp 1 * √2 * (√Ps * √(Ps ^ (-(30 : ℝ)))) ≤
          64 * Real.exp 1 * √2 * a ^ 2 := by
        calc 64 * Real.exp 1 * √2 * (√Ps * √(Ps ^ (-(30 : ℝ))))
            ≤ 64 * Real.exp 1 * √2 * 1 := mul_le_mul_of_nonneg_left hPs_cancel30 (by positivity)
          _ ≤ 64 * Real.exp 1 * √2 * a ^ 2 := mul_le_mul_of_nonneg_left ha2 (by positivity)
      change Real.exp 1 * √2 * (cs.C_loc1 + cs.C_fr1) * a ^ 2 +
        64 * Real.exp 1 * √2 * (√Ps * √(Ps ^ (-(30 : ℝ)))) ≤
        (Real.exp 1 * √2 * (cs.C_loc1 + cs.C_fr1) + 64 * Real.exp 1 * √2) * a ^ 2
      linarith only [htail]
    have hClocE_nn : 0 ≤ cs.C_locE := by
      change 0 ≤ Real.exp 1 * Real.sqrt 2 * (cs.C_loc1 + cs.C_fr1) + 64 * Real.exp 1 * Real.sqrt 2
      positivity
    calc Real.exp (a * x ^ 2 / 4) *
          (‖conjRep ha (Φ z (Pr.SE.op h)) x‖ +
            ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Pr.SE.op h))) x‖)
        ≤ Real.exp (a * x ^ 2 / 4) *
            (((cs.C_loc1 + cs.C_fr1) * a ^ 2 / √Ps + 64 * √(Ps ^ (-(30 : ℝ)))) * ‖h‖) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ ≤ cs.C_locE * a ^ 2 * ‖h‖ := hmul
      _ ≤ cs.C_N * a ^ 3 * ‖h‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hClocE_le ha2_a3 (sq_nonneg a) hCN0.le) (norm_nonneg h)
  -- (5) Local-r on `obsStrip Ps M`
  have hlocr : ∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps M,
      ‖ouRep ha (Φ z ((Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ +
      ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
        (Φ z ((Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h))) x‖ ≤
        cs.C_N * a ^ 3 * ‖h‖ := by
    intro h x hx
    have hxI := hstrip_Icc x hx
    have hx0 : 0 ≤ x := hx.1
    have hr₁0 : ∀ y, 0 ≤ r₁.f y := fun y => by
      dsimp only [r₁]
      by_cases hy : y ∈ Ico x₁ x₂
      · rw [Set.indicator_of_mem hy]; exact Real.sqrt_nonneg _
      · rw [Set.indicator_of_notMem hy]
    have hr₁_zero : ∀ y, y < x₁ → r₁.f y = 0 := fun y hy => by
      dsimp only [r₁]; exact Set.indicator_of_notMem (fun h' : y ∈ Ico x₁ x₂ => not_lt.mpr h'.1 hy) _
    have hr₁E : ∀ y, r₁.f y ^ 2 ≤ Λr * Pr.E y := fun y => by
      dsimp only [r₁]
      by_cases hy : y ∈ Ico x₁ x₂
      · rw [Set.indicator_of_mem hy, hSr_sq y]; exact hFJ y hy.1 hy.2
      · rw [Set.indicator_of_notMem hy, zero_pow two_ne_zero]; exact mul_nonneg hΛr0 (Pr.hE0 y)
    obtain ⟨h1_loc, h1_fr⟩ := hcut_conj_pair r₁ Λr hΛr0 hr₁0 hr₁_zero hr₁E h
    have h1a := h1_loc x ⟨hb_lt_x₁.le.trans hxI.1, hxI.2⟩
    have h1b := h1_fr x hxI
    obtain ⟨h2a, h2b⟩ := hsmall_conj (r₂.op h) x hx0
    have hr₂_norm : ‖r₂.op h‖ ≤ √(Ps ^ (-(28 : ℝ))) * ‖h‖ :=
      ((r₂.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right r₂.norm_op_le (norm_nonneg h))
    have hGx := hGx_le x ⟨hx0, hxI.2⟩
    have hΦ_add : Φ z (Sr.op h) = Φ z (r₁.op h) + Φ z (r₂.op h) := by rw [hSr_split h, map_add]
    have hm1 : Φ z (r₁.op h) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hm2 : Φ z (r₂.op h) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hm12 := add_mem_formDomain ha hm1 hm2
    have hBm1 : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (r₁.op h)) ∈ formDomain ha :=
      (frameOp_formNormSq_le ha hΓ hν1 hν2.le hPμ0.1 hμz hm1).1
    have hBm2 : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (r₂.op h)) ∈ formDomain ha :=
      (frameOp_formNormSq_le ha hΓ hν1 hν2.le hPμ0.1 hμz hm2).1
    have hBm12 := add_mem_formDomain ha hBm1 hBm2
    have hsqΛ : √Λr ≤ 2 * √(cs.KW + 1) * √a := by
      have h1 : Λr ≤ 4 * (cs.KW + 1) * a := by linarith only [hΛr4, hZ1a]
      calc √Λr ≤ √(4 * (cs.KW + 1) * a) := Real.sqrt_le_sqrt h1
        _ = √4 * √(cs.KW + 1) * √a := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
        _ = 2 * √(cs.KW + 1) * √a := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpart1 : ‖ouRep ha (Φ z (r₁.op h)) x‖ +
        ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (r₁.op h))) x‖ ≤
        2 * √(cs.KW + 1) * (Real.exp 1 * √2 * (cs.C_loc1 + cs.C_fr0)) * a ^ 3 * ‖h‖ := by
      rw [norm_ouRep_eq_conj ha, norm_ouRep_eq_conj ha, ← mul_add]
      have h1a' : ‖conjRep ha (Φ z (r₁.op h)) x‖ ≤ cs.C_loc1 * √Λr * a ^ 2 / √Ps * ‖h‖ :=
        h1a.trans (by gcongr)
      have hsum1 : ‖conjRep ha (Φ z (r₁.op h)) x‖ +
          ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (r₁.op h))) x‖ ≤
          (cs.C_loc1 + cs.C_fr0) * √Λr * a ^ 2 / √Ps * ‖h‖ := by
        linarith only [h1a', h1b, show cs.C_loc1 * √Λr * a ^ 2 / √Ps * ‖h‖ +
          cs.C_fr0 * √Λr * a ^ 2 / √Ps * ‖h‖ = (cs.C_loc1 + cs.C_fr0) * √Λr * a ^ 2 / √Ps * ‖h‖ by ring]
      have hstep := mul_le_mul hGx hsum1 (by positivity) (by positivity)
      have hcancel : Real.exp 1 * √2 * √Ps * ((cs.C_loc1 + cs.C_fr0) * √Λr * a ^ 2 / √Ps * ‖h‖) =
          Real.exp 1 * √2 * (cs.C_loc1 + cs.C_fr0) * (√Λr * a ^ 2) * ‖h‖ := by
        have hsP : √Ps ≠ 0 := (Real.sqrt_pos.mpr hPs0).ne'
        field_simp [hsP]
      rw [hcancel] at hstep
      have hΛa : √Λr * a ^ 2 ≤ 2 * √(cs.KW + 1) * a ^ 3 := by
        have hsa_a : √a ≤ a := by
          calc √a ≤ √(a ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [ha1])
            _ = a := Real.sqrt_sq ha.le
        calc √Λr * a ^ 2 ≤ (2 * √(cs.KW + 1) * √a) * a ^ 2 := mul_le_mul_of_nonneg_right hsqΛ (sq_nonneg a)
          _ ≤ (2 * √(cs.KW + 1) * a) * a ^ 2 := by gcongr
          _ = 2 * √(cs.KW + 1) * a ^ 3 := by ring
      refine hstep.trans ?_
      calc Real.exp 1 * √2 * (cs.C_loc1 + cs.C_fr0) * (√Λr * a ^ 2) * ‖h‖
          ≤ Real.exp 1 * √2 * (cs.C_loc1 + cs.C_fr0) * (2 * √(cs.KW + 1) * a ^ 3) * ‖h‖ := by gcongr
        _ = 2 * √(cs.KW + 1) * (Real.exp 1 * √2 * (cs.C_loc1 + cs.C_fr0)) * a ^ 3 * ‖h‖ := by ring
    have hpart2 : ‖ouRep ha (Φ z (r₂.op h)) x‖ +
        ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (r₂.op h))) x‖ ≤
        192 * Real.exp 1 * √2 * a ^ 3 * ‖h‖ := by
      rw [norm_ouRep_eq_conj ha, norm_ouRep_eq_conj ha, ← mul_add]
      have hsum2 : ‖conjRep ha (Φ z (r₂.op h)) x‖ +
          ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (r₂.op h))) x‖ ≤
          192 * (√(Ps ^ (-(28 : ℝ))) * ‖h‖) := by linarith only [h2a, h2b, hr₂_norm]
      have ha3 : (1 : ℝ) ≤ a ^ 3 := one_le_pow₀ ha1
      calc Real.exp (a * x ^ 2 / 4) *
            (‖conjRep ha (Φ z (r₂.op h)) x‖ +
              ‖conjRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (r₂.op h))) x‖)
          ≤ (Real.exp 1 * √2 * √Ps) * (192 * (√(Ps ^ (-(28 : ℝ))) * ‖h‖)) :=
            mul_le_mul hGx hsum2 (by positivity) (by positivity)
        _ = 192 * Real.exp 1 * √2 * (√Ps * √(Ps ^ (-(28 : ℝ)))) * ‖h‖ := by ring
        _ ≤ 192 * Real.exp 1 * √2 * 1 * ‖h‖ := by gcongr
        _ ≤ 192 * Real.exp 1 * √2 * a ^ 3 * ‖h‖ := by gcongr
    rw [hΦ_add, map_add, ouRep_add_of_mem ha hm1 hm2 hm12 hx0,
      ouRep_add_of_mem ha hBm1 hBm2 hBm12 hx0]
    have htri1 := norm_add_le (ouRep ha (Φ z (r₁.op h)) x) (ouRep ha (Φ z (r₂.op h)) x)
    have htri2 := norm_add_le (ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (r₁.op h))) x)
      (ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (r₂.op h))) x)
    have hClocr_eq : 2 * √(cs.KW + 1) * (Real.exp 1 * √2 * (cs.C_loc1 + cs.C_fr0)) +
        192 * Real.exp 1 * √2 = cs.C_locr := rfl
    calc ‖ouRep ha (Φ z (r₁.op h)) x + ouRep ha (Φ z (r₂.op h)) x‖ +
          ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (r₁.op h))) x +
            ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (r₂.op h))) x‖
        ≤ cs.C_locr * a ^ 3 * ‖h‖ := by
          rw [← hClocr_eq]
          linarith only [htri1, htri2, hpart1, hpart2,
            show (2 * √(cs.KW + 1) * (Real.exp 1 * √2 * (cs.C_loc1 + cs.C_fr0)) +
              192 * Real.exp 1 * √2) * a ^ 3 * ‖h‖ =
              2 * √(cs.KW + 1) * (Real.exp 1 * √2 * (cs.C_loc1 + cs.C_fr0)) * a ^ 3 * ‖h‖ +
              192 * Real.exp 1 * √2 * a ^ 3 * ‖h‖ by ring]
      _ ≤ cs.C_N * a ^ 3 * ‖h‖ := by gcongr
  -- (6) Feedback: `‖√r ∘ B_z ∘ Φ_z ∘ √E‖ ≤ C_N * a³` by splitting `Ioi 0 = Icc x₁ x₂ ∪ (Ioi 0 \ Icc x₁ x₂)`
  have hfb_op : ‖(Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
      ((frameOp ha z hΓ.ne_zero ν Pr.μ).comp
        ((Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))))‖ ≤
      cs.C_N * a ^ 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    change ‖(Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
      (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Pr.SE.op h)))‖ ≤ _
    let w := frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (Pr.SE.op h))
    have hw_dom : w ∈ formDomain ha :=
      (frameOp_formNormSq_le ha hΓ hν1 hν2.le hPμ0.1 hμz
        (mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩)).1
    have hnorm_eq : ‖(Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) w‖ ^ 2 =
        ∫ x in Ioi 0, (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2 := by
      rw [show (Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) w =
          mulOp Sr.f Sr.meas Sr.K0 Sr.bound w from rfl,
        norm_sq_mulOp_ouRep ha Sr.meas Sr.K0 Sr.bound hw_dom, integral_ouMeasure_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      have hconj2 : ‖conjRep ha w x‖ ^ 2 = ouW a x * ‖ouRep ha w x‖ ^ 2 := by
        unfold conjRep ouW
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
          ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [hSr_sq x, hconj2]; ring
    have hw_int : IntegrableOn (fun x => (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2) (Ioi 0) := by
      have h1 : Integrable (fun x => Sr.f x ^ 2 * ‖ouRep ha w x‖ ^ 2) (ouMeasure a) := by
        have h2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
          ((Sr.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) w))).mp (Lp.memLp _)
        refine h2.congr ?_
        filter_upwards [Sr.op_ae w, (ouRep_spec ha hw_dom).2.1] with x hx1 hx2
        rw [hx1, hx2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      refine (integrableOn_ouW_mul ha h1).congr_fun (fun x _ => ?_) measurableSet_Ioi
      have hconj2 : ‖conjRep ha w x‖ ^ 2 = ouW a x * ‖ouRep ha w x‖ ^ 2 := by
        unfold conjRep ouW
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
          ← Real.exp_nat_mul]; congr 2; push_cast; ring
      dsimp only
      rw [hSr_sq x, hconj2]; ring
    have hconj_int : IntegrableOn (fun x => ‖conjRep ha w x‖ ^ 2) (Ioi 0) := by
      have h1 := integrableOn_ouW_mul ha ((memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable w)).mp (Lp.memLp w))
      refine h1.congr ?_
      filter_upwards [(ouMeasure_ac a).ae_le (ouRep_spec ha hw_dom).2.1] with x hx
      have hconj2 : ‖conjRep ha w x‖ ^ 2 = ouW a x * ‖ouRep ha w x‖ ^ 2 := by
        unfold conjRep ouW
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
          ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [hx, hconj2]
    have hconj_norm_eq : ∫ x in Ioi 0, ‖conjRep ha w x‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_sq_eq_integral_ouW w]
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
        ((ouMeasure_ac a).ae_le (ouRep_spec ha hw_dom).2.1)] with x hx hx0
      have hconj2 : ‖conjRep ha w x‖ ^ 2 = ouW a x * ‖ouRep ha w x‖ ^ 2 := by
        unfold conjRep ouW
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
          ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [hx hx0, hconj2, mul_comm]
    -- Split `Ioi 0 = Ico x₁ x₂ ∪ (Ioo 0 x₁ ∪ Ici x₂)`
    have hdisj : Disjoint (Ico x₁ x₂) (Ioo 0 x₁ ∪ Ici x₂) :=
      disjoint_union_right.mpr ⟨Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.1 h2.2,
        Set.disjoint_left.mpr fun x h1 h2 => not_le.mpr h1.2 h2⟩
    have hunion : Ioi (0 : ℝ) = Ico x₁ x₂ ∪ (Ioo 0 x₁ ∪ Ici x₂) := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ico, mem_Ioo, mem_Ici]
      constructor
      · intro hx0
        by_cases h1 : x₁ ≤ x
        · by_cases h2 : x < x₂
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inr (not_lt.mp h2))
        · exact Or.inr (Or.inl ⟨hx0, not_le.mp h1⟩)
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | h1)
        · exact lt_of_lt_of_le hxc_pos h1
        · exact h1
        · linarith only [hx₂1, h1]
    have hsubA : Ico x₁ x₂ ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hxc_pos hx.1
    have hsubB : Ioo 0 x₁ ∪ Ici x₂ ⊆ Ioi 0 :=
      union_subset (fun x hx => hx.1) (fun x hx => by show 0 < x; linarith only [hx₂1, mem_Ici.mp hx])
    have hsplit : ∫ x in Ioi 0, (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2 =
        (∫ x in Ico x₁ x₂, (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2) +
        ∫ x in (Ioo 0 x₁ ∪ Ici x₂), (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2 := by
      rw [hunion, setIntegral_union hdisj (measurableSet_Ioo.union measurableSet_Ici)
        (hw_int.mono_set hsubA) (hw_int.mono_set hsubB)]
    -- Inside `Ico x₁ x₂`: `‖conjRep ha w x‖² ≤ (C_fr1 * a² / √Ps * ‖h‖)²` and `∫ r ≤ 3 Ps`
    have hI_in : ∫ x in Ico x₁ x₂, (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2 ≤
        3 * cs.C_fr1 ^ 2 * a ^ 4 * ‖h‖ ^ 2 := by
      let Msq := (cs.C_fr1 * a ^ 2 / √Ps * ‖h‖) ^ 2
      have hpt : ∀ x ∈ Ico x₁ x₂, (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2 ≤ (ν⁻¹ * Pr.F x) * Msq := by
        intro x hx
        have h1 := (hSE_window_conj h x ⟨hx.1, hx.2.le⟩).2
        have h2 : ‖conjRep ha w x‖ ^ 2 ≤ Msq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
      have hmono := setIntegral_mono_on (hw_int.mono_set hsubA) ((hFi.mono_set hsubA).mul_const Msq)
        measurableSet_Ico hpt
      rw [integral_mul_const] at hmono
      have hFsub : ∫ x in Ico x₁ x₂, ν⁻¹ * Pr.F x ≤ 3 * Ps :=
        (setIntegral_mono_set hFi (ae_of_all _ fun x => mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
          (Eventually.of_forall hsubA)).trans hFm
      refine hmono.trans ((mul_le_mul_of_nonneg_right hFsub (sq_nonneg _)).trans (le_of_eq ?_))
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hPs0.le]
      field_simp [hPs0.ne']
    -- Outside `Ico x₁ x₂`: `r ≤ Ps^{-28} ≤ 1` and `‖w‖ ≤ (7/2) * (16 / √‖z‖) * ‖h‖ ≤ 56 * ‖h‖`
    have hI_out : ∫ x in (Ioo 0 x₁ ∪ Ici x₂), (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2 ≤
        49 * 64 * ‖h‖ ^ 2 := by
      have hP28 : Ps ^ (-(28 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      have hpt : ∀ x ∈ Ioo 0 x₁ ∪ Ici x₂, (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2 ≤ ‖conjRep ha w x‖ ^ 2 := by
        intro x hx
        have hr1 : ν⁻¹ * Pr.F x ≤ 1 := by
          rcases hx with hx | hx
          · exact (hcoldF x hx.1.le hx.2).trans hP28
          · exact (hhotF x hx).trans hP28
        calc (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2 ≤ 1 * ‖conjRep ha w x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hr1 (sq_nonneg _)
          _ = ‖conjRep ha w x‖ ^ 2 := one_mul _
      have hmono := setIntegral_mono_on (hw_int.mono_set hsubB) (hconj_int.mono_set hsubB)
        (measurableSet_Ioo.union measurableSet_Ici) hpt
      have hsub := setIntegral_mono_set hconj_int (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hsubB)
      rw [hconj_norm_eq] at hsub
      have hw_norm : ‖w‖ ≤ 56 * ‖h‖ := by
        have h1 : ‖w‖ ≤ ‖frameOp ha z hΓ.ne_zero ν Pr.μ‖ * ‖Φ z (Pr.SE.op h)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have h2 : ‖Φ z (Pr.SE.op h)‖ ≤ 16 / √‖z‖ * ‖h‖ :=
          ((Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))).le_opNorm h |>.trans
            (mul_le_mul_of_nonneg_right hΦE_op (norm_nonneg h))
        have hR1 : 1 ≤ √‖z‖ := Real.one_le_sqrt.mpr (by linarith only [hR4225])
        have h3 : 16 / √‖z‖ ≤ 16 := div_le_self (by norm_num) hR1
        have h2' : ‖Φ z (Pr.SE.op h)‖ ≤ 16 * ‖h‖ := h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg h))
        have h4 := mul_le_mul hframe_norm h2' (norm_nonneg _) (by norm_num)
        linarith only [h1, h4]
      refine hmono.trans (hsub.trans ?_)
      have hsq := pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
      linarith only [hsq, show (56 * ‖h‖) ^ 2 = 49 * 64 * ‖h‖ ^ 2 by ring]
    -- Combine inside + outside
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [hnorm_eq, hsplit]
    have ha4_a6 : a ^ 4 ≤ (a ^ 3) ^ 2 := by
      have : (a ^ 3) ^ 2 = a ^ 4 * a ^ 2 := by ring
      have : (1 : ℝ) ≤ a ^ 2 := by nlinarith only [ha1]
      nlinarith only [this, ‹(a ^ 3) ^ 2 = a ^ 4 * a ^ 2›, pow_nonneg ha.le 4]
    have h1_a4 : (1 : ℝ) ≤ a ^ 4 := one_le_pow₀ ha1
    have hCfb2 : 3 * cs.C_fr1 ^ 2 + 49 * 64 = cs.C_fb ^ 2 := by
      change _ = Real.sqrt (3 * cs.C_fr1 ^ 2 + 49 * 64) ^ 2
      rw [Real.sq_sqrt (by positivity)]
    have hC2 : cs.C_fb ^ 2 ≤ cs.C_N ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCfb_le 2
    calc (∫ x in Ico x₁ x₂, (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2) +
          ∫ x in (Ioo 0 x₁ ∪ Ici x₂), (ν⁻¹ * Pr.F x) * ‖conjRep ha w x‖ ^ 2
        ≤ 3 * cs.C_fr1 ^ 2 * a ^ 4 * ‖h‖ ^ 2 + 49 * 64 * ‖h‖ ^ 2 := add_le_add hI_in hI_out
      _ ≤ 3 * cs.C_fr1 ^ 2 * a ^ 4 * ‖h‖ ^ 2 + 49 * 64 * a ^ 4 * ‖h‖ ^ 2 := by
          have hstep : 49 * 64 * ‖h‖ ^ 2 ≤ 49 * 64 * a ^ 4 * ‖h‖ ^ 2 := by
            calc 49 * 64 * ‖h‖ ^ 2 = (49 * 64 * 1) * ‖h‖ ^ 2 := by ring
              _ ≤ (49 * 64 * a ^ 4) * ‖h‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_a4 (by norm_num)) (sq_nonneg _)
              _ = 49 * 64 * a ^ 4 * ‖h‖ ^ 2 := by ring
          linarith only [hstep]
      _ = (3 * cs.C_fr1 ^ 2 + 49 * 64) * a ^ 4 * ‖h‖ ^ 2 := by ring
      _ = cs.C_fb ^ 2 * a ^ 4 * ‖h‖ ^ 2 := by rw [hCfb2]
      _ ≤ cs.C_N ^ 2 * (a ^ 3) ^ 2 * ‖h‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul hC2 ha4_a6 (pow_nonneg ha.le 4) (sq_nonneg _)) (sq_nonneg _)
      _ = (cs.C_N * a ^ 3 * ‖h‖) ^ 2 := by ring
  exact ⟨hΓ, hzΓ, hzΦ, hframe_norm, hframe_eq, hΦE_op, hEΦE_op,
    ⟨hHS_pair.1.1, hHS_A_bd⟩, ⟨hHS_pair.2.1, hHS_B_bd⟩, hlocE, hlocr, hfb_op⟩

end BurnTransitionScalarFamily

end ThermoBlowup.BurnRows
