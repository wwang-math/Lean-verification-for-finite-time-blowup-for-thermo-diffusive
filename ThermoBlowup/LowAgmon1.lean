/-
Copyright (c) 2026. All rights reserved.

# Task Q1 (round 9), part 1: Agmon weight, two-by-two condition, weighted energy, and
hot/far pointwise bounds for the low native Green function (`LowNative`)

Port of `SectorGreen7.lean` and `SectorGreen8.lean` to `SectorGreen.LowNative` (`LowGreen6.lean`).
Here the operator on `[-Z, ∞)` has no rotation (`ω = 1`), `κ = a/(4P)`, `x(η) = 1 + (η - c₀)/P`,
and `H = P - |c₀|` (so `x(H) ≤ 2`, with `η_X(2) = c₀ + P ≥ H`).

* **Q1.1**: `ty`, `γ`, `γν`, `ηX`, `phi`, `pd`, `paperWeight` (a `SectorGreen.Weight`), and
  `paper_condition` (`16 p(t)² ≤ 15 (Re W(t) - W₀(t)/144)` everywhere, with no extra hypotheses
  beyond `LowNative`).
* **Q1.2**: `low_weighted_energy` (`‖dw v‖² + ‖fn v‖² ≤ 864 C_tr ℓ(y)` for every truncation
  `X ≥ 2`, sharper than the sector constant `1008` because `Re ω = 1`), `low_hot`, `low_far`, and
  `low_far_common`.
-/
import ThermoBlowup.LowGreen6

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.LowAgmon

open SectorGreen SectorGreen.LowNative SectorGreen.Robin

/-! ### Q1.1: The truncated paper weight for `LowNative` -/

/-- `t_y = max(h, y)`. -/
noncomputable def ty (N : LowNative) (y : ℝ) : ℝ := max N.h y

/-- `γ = √c_h / 2`. -/
noncomputable def γ (N : LowNative) : ℝ := √N.ch / 2

/-- `γ_ν = (3 - ν) / (16 ν)`. -/
noncomputable def γν (N : LowNative) : ℝ := (3 - N.ν) / (16 * N.ν)

/-- `η_X = c₀ + P (X - 1)`, where `x(η_X) = X`. -/
noncomputable def ηX (N : LowNative) (X : ℝ) : ℝ := N.c₀ + N.P * (X - 1)

lemma γ_pos (N : LowNative) : 0 < γ N := by
  unfold γ; have := Real.sqrt_pos.mpr N.hch; positivity

lemma γ_sq (N : LowNative) : γ N ^ 2 = N.ch / 4 := by
  unfold γ; rw [div_pow, Real.sq_sqrt N.hch.le]; norm_num

lemma γν_pos (N : LowNative) : 0 < γν N := by
  unfold γν; have := N.ν_pos; have := N.hν2; apply div_pos <;> linarith

lemma xx_ηX (N : LowNative) (X : ℝ) : N.xx (ηX N X) = X := by
  unfold LowNative.xx ηX; field_simp [N.hP.ne']; ring

lemma ηX_xx (N : LowNative) (η : ℝ) : ηX N (N.xx η) = η := by
  unfold ηX LowNative.xx; field_simp [N.hP.ne']; ring

lemma H_le_ηX_two (N : LowNative) : N.H ≤ ηX N 2 := by
  unfold LowNative.H ηX
  have := neg_abs_le N.c₀
  linarith

lemma ηX_mono (N : LowNative) {X₁ X₂ : ℝ} (h : X₁ ≤ X₂) : ηX N X₁ ≤ ηX N X₂ := by
  unfold ηX; nlinarith [N.hP]

lemma H_le_ηX (N : LowNative) {X : ℝ} (hX : 2 ≤ X) : N.H ≤ ηX N X :=
  (H_le_ηX_two N).trans (ηX_mono N hX)

lemma xx_lt_iff (N : LowNative) {η X : ℝ} : N.xx η < X ↔ η < ηX N X := by
  unfold LowNative.xx ηX
  constructor
  · intro h
    have : (η - N.c₀) / N.P < X - 1 := by linarith
    rw [div_lt_iff₀ N.hP] at this; linarith
  · intro h
    have : (η - N.c₀) / N.P < X - 1 := by rw [div_lt_iff₀ N.hP]; linarith
    linarith

lemma le_xx_iff (N : LowNative) {η X : ℝ} : X ≤ N.xx η ↔ ηX N X ≤ η := by
  rw [← not_lt, ← not_lt, xx_lt_iff]

lemma xx_le_iff (N : LowNative) {η X : ℝ} : N.xx η ≤ X ↔ η ≤ ηX N X := by
  unfold LowNative.xx ηX
  constructor
  · intro h
    have : (η - N.c₀) / N.P ≤ X - 1 := by linarith
    rw [div_le_iff₀ N.hP] at this; linarith
  · intro h
    have : (η - N.c₀) / N.P ≤ X - 1 := by rw [div_le_iff₀ N.hP]; linarith
    linarith

lemma xx_pos_of_ge_two (N : LowNative) {η : ℝ} (hη : ηX N 2 ≤ η) : 0 < N.xx η := by
  have h2 : 2 ≤ N.xx η := (le_xx_iff N).mpr hη
  linarith

lemma continuous_xx (N : LowNative) : Continuous N.xx := by
  unfold LowNative.xx; fun_prop

lemma hasDerivAt_xx (N : LowNative) (η : ℝ) : HasDerivAt N.xx (1 / N.P) η := by
  unfold LowNative.xx
  have := ((hasDerivAt_id η).sub_const N.c₀).div_const N.P
  simpa using this.const_add 1

/-- **The truncated paper weight** `φ_y^X` for `LowNative`:
`φ_y^X(η) = γ clamp(η - t_y, 0, H - t_y) + γ_ν a (clamp(x(η), 2, X)² - 4)`. -/
noncomputable def phi (N : LowNative) (y X η : ℝ) : ℝ :=
  γ N * SectorGreen.clampR 0 (N.H - ty N y) (η - ty N y) +
    γν N * N.a * (SectorGreen.clampR 2 X (N.xx η) ^ 2 - 4)

/-- Its derivative `p = γ 1_{(t_y, H)} + γ_ν a (2x/P) 1_{(η_X(2), η_X(X))}`.
Note that `H = P - |c₀| ≤ c₀ + P = η_X(2)`, and `φ_y^X` is constant (`= γ(H - t_y)`) on
`[H, η_X(2)]`. -/
noncomputable def pd (N : LowNative) (y X η : ℝ) : ℝ :=
  γ N * (Ioo (ty N y) N.H).indicator (fun _ => 1) η +
    γν N * N.a * (Ioo (ηX N 2) (ηX N X)).indicator (fun η => 2 * N.xx η / N.P) η

lemma phi_low {N : LowNative} {y X η : ℝ} (hX : 2 ≤ X) (hty : ty N y ≤ N.H) (hη : η ≤ ty N y) :
    phi N y X η = 0 := by
  unfold phi
  rw [clampR_lo (by linarith) (by linarith), clampR_lo hX (N.xx_le_two (hη.trans hty))]
  ring

/-- `φ_y^X(η) = γ (η - t_y)` on `[t_y, H]`. -/
lemma paperWeight_eq_hot {N : LowNative} {y X η : ℝ} (hX : 2 ≤ X) (hη1 : ty N y ≤ η)
    (hη2 : η ≤ N.H) : phi N y X η = γ N * (η - ty N y) := by
  unfold phi
  rw [clampR_mid (by linarith) (by linarith), clampR_lo hX (N.xx_le_two hη2)]
  ring

/-- `φ_y^X(η) = γ (H - t_y)` on `[H, η_X(2)]`. -/
lemma paperWeight_eq_flat {N : LowNative} {y X η : ℝ} (hX : 2 ≤ X) (hty : ty N y ≤ N.H)
    (hη1 : N.H ≤ η) (hη2 : η ≤ ηX N 2) : phi N y X η = γ N * (N.H - ty N y) := by
  unfold phi
  have h2 : N.xx η ≤ 2 := (xx_le_iff N).mpr hη2
  rw [clampR_hi (by linarith) (by linarith), clampR_lo hX h2]
  ring

/-- `φ_y^X(η) = γ (H - t_y) + γ_ν a (x(η)² - 4)` on `[η_X(2), η_X(X)]`. -/
lemma paperWeight_eq_far {N : LowNative} {y X η : ℝ} (hty : ty N y ≤ N.H) (hη1 : ηX N 2 ≤ η)
    (hη2 : η ≤ ηX N X) :
    phi N y X η = γ N * (N.H - ty N y) + γν N * N.a * (N.xx η ^ 2 - 4) := by
  unfold phi
  have hH : N.H ≤ η := (H_le_ηX_two N).trans hη1
  have h2 : 2 ≤ N.xx η := (le_xx_iff N).mpr hη1
  have hX : N.xx η ≤ X := (xx_le_iff N).mpr hη2
  rw [clampR_hi (by linarith) (by linarith), clampR_mid h2 hX]

/-- On `[H, η_X(X)]`, `φ_y^X(η) = γ (H - t_y) + γ_ν a (max 2 (x(η))² - 4)`. -/
lemma paperWeight_eq_far_clamp {N : LowNative} {y X η : ℝ} (hX : 2 ≤ X) (hty : ty N y ≤ N.H)
    (hη1 : N.H ≤ η) (hη2 : η ≤ ηX N X) :
    phi N y X η = γ N * (N.H - ty N y) + γν N * N.a * (max 2 (N.xx η) ^ 2 - 4) := by
  rcases le_total η (ηX N 2) with h2 | h2
  · rw [paperWeight_eq_flat hX hty hη1 h2, max_eq_left ((xx_le_iff N).mpr h2)]
    ring
  · rw [paperWeight_eq_far hty h2 hη2, max_eq_right ((le_xx_iff N).mpr h2)]

lemma phi_nonneg (N : LowNative) (y X η : ℝ) : 0 ≤ phi N y X η := by
  unfold phi
  have h1 := clampR_ge 0 (N.H - ty N y) (η - ty N y)
  have h2 := clampR_ge 2 X (N.xx η)
  have := γ_pos N; have := γν_pos N; have := N.a_pos
  have h3 : 0 ≤ SectorGreen.clampR 2 X (N.xx η) ^ 2 - 4 := by nlinarith
  positivity

lemma phi_le {N : LowNative} {y X : ℝ} (hX : 2 ≤ X) (hty : ty N y ≤ N.H) (η : ℝ) :
    phi N y X η ≤ γ N * (N.H - ty N y) + γν N * N.a * (X ^ 2 - 4) := by
  unfold phi
  have h1 := clampR_le (u := η - ty N y) (show (0 : ℝ) ≤ N.H - ty N y by linarith)
  have h2 := clampR_le (u := N.xx η) hX
  have h3 := clampR_ge 2 X (N.xx η)
  have := γ_pos N; have := γν_pos N; have := N.a_pos
  have h4 : SectorGreen.clampR 2 X (N.xx η) ^ 2 ≤ X ^ 2 := by nlinarith
  have h5 : γν N * N.a * (SectorGreen.clampR 2 X (N.xx η) ^ 2 - 4) ≤ γν N * N.a * (X ^ 2 - 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

lemma measurable_pd (N : LowNative) (y X : ℝ) : Measurable (pd N y X) := by
  unfold pd
  refine (measurable_const.mul (measurable_const.indicator measurableSet_Ioo)).add
    (measurable_const.mul (Measurable.indicator ?_ measurableSet_Ioo))
  unfold LowNative.xx; fun_prop

lemma abs_pd_le {N : LowNative} {y X : ℝ} (hX : 2 ≤ X) (η : ℝ) :
    |pd N y X η| ≤ γ N + γν N * N.a * (2 * X / N.P) := by
  unfold pd
  have := γ_pos N; have := γν_pos N; have := N.a_pos; have := N.hP
  have h1 : 0 ≤ (Ioo (ty N y) N.H).indicator (fun _ => (1 : ℝ)) η ∧
      (Ioo (ty N y) N.H).indicator (fun _ => (1 : ℝ)) η ≤ 1 := by
    by_cases h : η ∈ Ioo (ty N y) N.H
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  have h2 : 0 ≤ (Ioo (ηX N 2) (ηX N X)).indicator (fun η => 2 * N.xx η / N.P) η ∧
      (Ioo (ηX N 2) (ηX N X)).indicator (fun η => 2 * N.xx η / N.P) η ≤ 2 * X / N.P := by
    by_cases h : η ∈ Ioo (ηX N 2) (ηX N X)
    · rw [indicator_of_mem h]
      have hx1 : 0 < N.xx η := xx_pos_of_ge_two N h.1.le
      have hx2 : N.xx η < X := (xx_lt_iff N).mpr h.2
      constructor
      · positivity
      · exact div_le_div_of_nonneg_right (by linarith) N.hP.le
    · rw [indicator_of_notMem h]
      exact ⟨le_refl 0, by positivity⟩
  have hga : 0 ≤ γν N * N.a := by positivity
  have e1 := mul_le_mul_of_nonneg_left h1.2 (le_of_lt (γ_pos N))
  have e2 := mul_le_mul_of_nonneg_left h2.2 hga
  have e3 := mul_nonneg (le_of_lt (γ_pos N)) h1.1
  have e4 := mul_nonneg hga h2.1
  have e5 : 0 ≤ γν N * N.a * (2 * X / N.P) := by positivity
  rw [abs_le]; constructor <;> linarith

/-- The derivative of the truncated weight off `{t_y, H, η_X(2), η_X(X)}`. -/
lemma hasDerivAt_phi {N : LowNative} {y X η : ℝ} (hX : 2 ≤ X) (hty : ty N y ≤ N.H)
    (hη : η ∉ ({ty N y, N.H, ηX N 2, ηX N X} : Set ℝ)) :
    HasDerivAt (phi N y X) (pd N y X η) η := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hη
  obtain ⟨h1, h2, h2', h3⟩ := hη
  have hH2 := H_le_ηX_two N
  have h2X := ηX_mono N hX
  rcases lt_or_gt_of_ne h1 with hA | hA
  · -- `η < t_y`: locally zero
    have hev : phi N y X =ᶠ[𝓝 η] fun _ => 0 :=
      (eventually_lt_nhds hA).mono fun s hs => phi_low hX hty hs.le
    have hp : pd N y X η = 0 := by
      unfold pd
      rw [indicator_of_notMem (fun h => by linarith [h.1]),
        indicator_of_notMem (fun h => by linarith [h.1])]
      ring
    rw [hp]
    exact (hasDerivAt_const η 0).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne h2 with hB | hB
    · -- `t_y < η < H`: `φ = γ(s - t_y)`
      have hev : phi N y X =ᶠ[𝓝 η] fun s => γ N * (s - ty N y) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hA hB) fun s hs =>
          paperWeight_eq_hot hX hs.1.le hs.2.le
      have hp : pd N y X η = γ N := by
        unfold pd
        rw [indicator_of_mem (show η ∈ Ioo (ty N y) N.H from ⟨hA, hB⟩),
          indicator_of_notMem (fun h => by linarith [h.1])]
        ring
      rw [hp]
      have := ((hasDerivAt_id η).sub_const (ty N y)).const_mul (γ N)
      simp only [mul_one] at this
      exact this.congr_of_eventuallyEq hev
    · rcases lt_or_gt_of_ne h2' with hB' | hB'
      · -- `H < η < η_X(2)`: locally constant `γ(H - t_y)`
        have hev : phi N y X =ᶠ[𝓝 η] fun _ => γ N * (N.H - ty N y) :=
          Filter.eventually_of_mem (Ioo_mem_nhds hB hB') fun s hs =>
            paperWeight_eq_flat hX hty hs.1.le hs.2.le
        have hp : pd N y X η = 0 := by
          unfold pd
          rw [indicator_of_notMem (fun h => by linarith [h.2]),
            indicator_of_notMem (fun h => by linarith [h.1])]
          ring
        rw [hp]
        exact (hasDerivAt_const η _).congr_of_eventuallyEq hev
      · rcases lt_or_gt_of_ne h3 with hC | hC
        · -- `η_X(2) < η < η_X(X)`: `φ = γ(H - t_y) + γ_ν a(x² - 4)`
          have hev : phi N y X =ᶠ[𝓝 η]
              fun s => γ N * (N.H - ty N y) + γν N * N.a * (N.xx s ^ 2 - 4) :=
            Filter.eventually_of_mem (Ioo_mem_nhds hB' hC) fun s hs =>
              paperWeight_eq_far hty hs.1.le hs.2.le
          have hp : pd N y X η = γν N * N.a * (2 * N.xx η / N.P) := by
            unfold pd
            rw [indicator_of_notMem (fun h => by linarith [h.2]),
              indicator_of_mem (show η ∈ Ioo (ηX N 2) (ηX N X) from ⟨hB', hC⟩)]
            ring
          rw [hp]
          have hx := hasDerivAt_xx N η
          have := ((hx.mul hx).sub_const 4).const_mul (γν N * N.a) |>.const_add
            (γ N * (N.H - ty N y))
          refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
          · ring
          · filter_upwards [hev] with s hs
            simp only [hs, Pi.mul_apply]; ring
        · -- `η > η_X(X)`: locally constant
          have hev : phi N y X =ᶠ[𝓝 η]
              fun _ => γ N * (N.H - ty N y) + γν N * N.a * (X ^ 2 - 4) := by
            filter_upwards [eventually_gt_nhds hC] with s hs
            unfold phi
            rw [clampR_hi (by linarith) (by linarith),
              clampR_hi hX ((le_xx_iff N).mpr hs.le)]
          have hp : pd N y X η = 0 := by
            unfold pd
            rw [indicator_of_notMem (fun h => by linarith [h.2]),
              indicator_of_notMem (fun h => by linarith [h.2])]
            ring
          rw [hp]
          exact (hasDerivAt_const η _).congr_of_eventuallyEq hev

/-- **The truncated paper weight as a `SectorGreen.Weight`.** -/
noncomputable def paperWeight (N : LowNative) (y X : ℝ) (hX : 2 ≤ X) (hty : ty N y ≤ N.H) :
    Weight where
  φ := phi N y X
  p := pd N y X
  cont := by
    unfold phi
    exact (continuous_const.mul ((SectorGreen.continuous_clampR _ _).comp (continuous_id.sub
      continuous_const))).add (continuous_const.mul (((SectorGreen.continuous_clampR _ _).comp
      (continuous_xx N)).pow 2 |>.sub continuous_const))
  meas := measurable_pd N y X
  B := γ N * (N.H - ty N y) + γν N * N.a * (X ^ 2 - 4)
  bound η := by
    rw [abs_of_nonneg (phi_nonneg N y X η)]; exact phi_le hX hty η
  K := γ N + γν N * N.a * (2 * X / N.P)
  boundp η := abs_pd_le hX η
  sing := {ty N y, N.H, ηX N 2, ηX N X}
  countable := (Set.toFinite _).countable
  deriv η hη := hasDerivAt_phi hX hty hη

/-! ### The two-by-two condition (`paper_condition`) -/

/-- The negative constant terms `(μ + a/2 + |z|)/(νP²) + κ²/144` are at most `a²/(200 P²)`
for `a ≥ 400`. -/
lemma low_neg_const_le (N : LowNative) :
    (N.μ + N.a / 2) / (N.ν * N.P ^ 2) + ‖N.z‖ / (N.ν * N.P ^ 2) + 1 / 144 * N.κ ^ 2 ≤
      N.a ^ 2 / (200 * N.P ^ 2) := by
  have hP2 : 0 < N.P ^ 2 := pow_pos N.hP 2
  have hc := N.const_le
  have ha := N.ha
  rw [N.κ_sq]
  have e1 : (N.μ + N.a / 2) / (N.ν * N.P ^ 2) + ‖N.z‖ / (N.ν * N.P ^ 2) +
      1 / 144 * (N.a ^ 2 / (16 * N.P ^ 2)) =
      ((N.μ + N.a / 2) / N.ν + ‖N.z‖ / N.ν + N.a ^ 2 / 2304) / N.P ^ 2 := by
    field_simp; ring
  have e2 : N.a ^ 2 / (200 * N.P ^ 2) = (N.a ^ 2 / 200) / N.P ^ 2 := by ring
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ hP2.le
  nlinarith

/-- Lower bound for `Re W(t) - W₀(t)/144` in terms of `q(t)` and `M = a²x(t)²/P²`. -/
lemma re_W_sub_W₀_ge (N : LowNative) (t : ℝ) :
    (143 / 144) * N.q t + (1 / (4 * N.ν ^ 2) - 1 / 144) * (N.a ^ 2 * N.xx t ^ 2 / N.P ^ 2) -
        N.a ^ 2 / (200 * N.P ^ 2) ≤
      (N.W t).re - 1 / 144 * N.W₀ t := by
  rw [N.re_W]
  have hν := N.ν_pos
  have hP2 : 0 < N.P ^ 2 := pow_pos N.hP 2
  have hzre : -(‖N.z‖ / (N.ν * N.P ^ 2)) ≤ N.z.re / (N.ν * N.P ^ 2) := by
    rw [neg_div', div_le_div_iff_of_pos_right (by positivity)]
    linarith [(abs_le.mp (Complex.abs_re_le_norm N.z)).1]
  have hneg := low_neg_const_le N
  have hM : N.a ^ 2 * N.xx t ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) =
      1 / (4 * N.ν ^ 2) * (N.a ^ 2 * N.xx t ^ 2 / N.P ^ 2) := by
    field_simp
  unfold LowNative.Wr LowNative.W₀
  linarith

/-- Arithmetic for the Gaussian region: `(3 - ν)² ≤ 15 (1 - 4 ν² (1/144 + 1/800))`. -/
lemma low_arith_gauss {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    (3 - ν) ^ 2 ≤ 15 * (1 - 4 * ν ^ 2 * (1 / 144 + 1 / 800)) := by
  have h1 : ν ^ 2 ≤ 1 := by nlinarith
  have h2 : (3 - ν) ^ 2 ≤ 25 / 4 := by nlinarith
  nlinarith

/-- **The two-by-two condition for `LowNative`** with `δ = 1/144` (and `ω = 1`):
`16 p(t)² ≤ 15 (Re W(t) - W₀(t)/144)` everywhere, with no extra hypotheses beyond `LowNative`. -/
theorem paper_condition {N : LowNative} {y X : ℝ} (hhy : N.h ≤ ty N y) (t : ℝ) :
    16 * pd N y X t ^ 2 ≤ 15 * ((N.W t).re - 1 / 144 * N.W₀ t) := by
  have hν := N.ν_pos
  have hν1 := N.hν1
  have hν2 := N.hν2
  have hP2 : 0 < N.P ^ 2 := pow_pos N.hP 2
  have hq := N.hq0 t
  have hcoer : 1 / 6 * N.W₀ t ≤ (N.W t).re := by
    simpa [one_mul] using N.low_coerW t
  have hW0_nonneg : 0 ≤ N.W₀ t := (sq_nonneg N.κ).trans (N.κsq_le_W₀ t)
  have hbase := re_W_sub_W₀_ge N t
  set M := N.a ^ 2 * N.xx t ^ 2 / N.P ^ 2 with hM
  have hM0 : 0 ≤ M := N.xsq_nonneg t
  have hν4 : 0 < 4 * N.ν ^ 2 := by positivity
  have hcoefM : 35 / 144 ≤ 1 / (4 * N.ν ^ 2) - 1 / 144 := by
    have : (1 : ℝ) / 4 ≤ 1 / (4 * N.ν ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) hν4]; nlinarith
    linarith
  by_cases h1 : t ∈ Ioo (ty N y) N.H
  · -- Hot barrier: `p = γ`, `16 p² = 4 c_h`
    have h2 : t ∉ Ioo (ηX N 2) (ηX N X) := fun h => by
      have := H_le_ηX_two N; linarith [h.1, h1.2]
    have hp : pd N y X t = γ N := by
      unfold pd; rw [indicator_of_mem h1, indicator_of_notMem h2]; ring
    rw [hp, γ_sq]
    have hqc : N.ch ≤ N.q t := N.hqh t ⟨by linarith [h1.1, hhy], by
      have := h1.2; unfold LowNative.H at this; linarith⟩
    rcases le_or_gt (-N.Zc) t with hcut | hoff
    · -- On the cut: `x(t) ≥ 1/2`, so `M ≥ a²/(4 P²)` absorbs `a²/(200 P²)`
      have hx := N.xx_ge_half hcut
      have hx2 : 1 / 4 ≤ N.xx t ^ 2 := by nlinarith
      have hMge : N.a ^ 2 / (4 * N.P ^ 2) ≤ M := by
        rw [hM, show N.a ^ 2 / (4 * N.P ^ 2) = N.a ^ 2 * (1 / 4) / N.P ^ 2 by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 (sq_nonneg N.a)) hP2.le
      have hMarg : N.a ^ 2 / (200 * N.P ^ 2) ≤ (1 / (4 * N.ν ^ 2) - 1 / 144) * M := by
        have h35 : (35 / 144 : ℝ) * (N.a ^ 2 / (4 * N.P ^ 2)) ≤
            (1 / (4 * N.ν ^ 2) - 1 / 144) * M :=
          mul_le_mul hcoefM hMge (by positivity) (by linarith)
        have hnum : N.a ^ 2 / (200 * N.P ^ 2) ≤ (35 / 144) * (N.a ^ 2 / (4 * N.P ^ 2)) := by
          have e1 : N.a ^ 2 / (200 * N.P ^ 2) = (1 / 200) * (N.a ^ 2 / N.P ^ 2) := by ring
          have e2 : (35 / 144) * (N.a ^ 2 / (4 * N.P ^ 2)) =
              (35 / 576) * (N.a ^ 2 / N.P ^ 2) := by ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        linarith
      nlinarith
    · -- Off the cut: `q(t) ≥ a²/P²`, split `(143/144) q = (1/2) q + (71/144) q`
      have hqo := N.hqoff t hoff
      have hMterm : 0 ≤ (1 / (4 * N.ν ^ 2) - 1 / 144) * M := mul_nonneg (by linarith) hM0
      have hqabs : N.a ^ 2 / (200 * N.P ^ 2) ≤ (71 / 144) * N.q t := by
        have e1 : N.a ^ 2 / (200 * N.P ^ 2) = (1 / 200) * (N.a ^ 2 / N.P ^ 2) := by ring
        rw [e1]
        have : (1 / 200 : ℝ) * (N.a ^ 2 / N.P ^ 2) ≤ (71 / 144) * (N.a ^ 2 / N.P ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        linarith
      nlinarith
  · by_cases h2 : t ∈ Ioo (ηX N 2) (ηX N X)
    · -- Gaussian barrier: `x(t) > 2`, so `M ≥ 4 a² / P²`, `a²/(200 P²) ≤ M/800`
      have hp : pd N y X t = γν N * N.a * (2 * N.xx t / N.P) := by
        unfold pd; rw [indicator_of_notMem h1, indicator_of_mem h2]; ring
      rw [hp]
      have hx2 : 2 ≤ N.xx t := (le_xx_iff N).mpr h2.1.le
      have hxsq : 4 ≤ N.xx t ^ 2 := by nlinarith
      have hMge : 4 * (N.a ^ 2 / N.P ^ 2) ≤ M := by
        rw [hM, show 4 * (N.a ^ 2 / N.P ^ 2) = N.a ^ 2 * 4 / N.P ^ 2 by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxsq (sq_nonneg N.a)) hP2.le
      have hnegM : N.a ^ 2 / (200 * N.P ^ 2) ≤ 1 / 800 * M := by
        have e1 : N.a ^ 2 / (200 * N.P ^ 2) = 1 / 800 * (4 * (N.a ^ 2 / N.P ^ 2)) := by ring
        rw [e1]; linarith
      have e0 : 16 * (γν N * N.a * (2 * N.xx t / N.P)) ^ 2 =
          (3 - N.ν) ^ 2 / (4 * N.ν ^ 2) * M := by
        rw [hM]; unfold γν; field_simp [N.hP.ne', hν.ne']; ring
      have e1 : 15 * (1 / (4 * N.ν ^ 2) - 1 / 144 - 1 / 800) =
          15 * (1 - 4 * N.ν ^ 2 * (1 / 144 + 1 / 800)) / (4 * N.ν ^ 2) := by
        field_simp [hν.ne']; ring
      have e3 : (3 - N.ν) ^ 2 / (4 * N.ν ^ 2) ≤ 15 * (1 / (4 * N.ν ^ 2) - 1 / 144 - 1 / 800) := by
        rw [e1]
        exact div_le_div_of_nonneg_right (low_arith_gauss hν1 hν2) hν4.le
      have e4 : (3 - N.ν) ^ 2 / (4 * N.ν ^ 2) * M ≤
          15 * (1 / (4 * N.ν ^ 2) - 1 / 144 - 1 / 800) * M :=
        mul_le_mul_of_nonneg_right e3 hM0
      rw [e0]
      nlinarith
    · -- No barrier: `p = 0`
      have hp : pd N y X t = 0 := by
        unfold pd; rw [indicator_of_notMem h1, indicator_of_notMem h2]; ring
      rw [hp]
      nlinarith

/-- The two-by-two condition in the exact form expected by `Problem.weighted_energy`. -/
lemma paper_condition_prob {N : LowNative} (Z : ℝ) {y X : ℝ} (hX : 2 ≤ X) (hty : ty N y ≤ N.H)
    (hhy : N.h ≤ ty N y) (t : ℝ) :
    16 * (paperWeight N y X hX hty).p t ^ 2 ≤
      15 * (N.prob Z).ω.re * (((N.prob Z).ω * (N.prob Z).W t).re - 1 / 144 * (N.prob Z).S.W₀ t) := by
  simpa [LowNative.prob, LowNative.robin, paperWeight] using paper_condition (X := X) hhy t

/-! ### Q1.2: Weighted energy and hot/far pointwise bounds -/

lemma ty_le_of_cut {N : LowNative} {Z : ℝ} (hc : N.Cut Z) {y : ℝ} (hy : y ≤ Z) : ty N y ≤ N.H := by
  have := hc.ZH; have := hc.hZh; have := le_abs_self N.h
  unfold ty; exact max_le (by linarith) (by linarith)

lemma h_le_ty (N : LowNative) (y : ℝ) : N.h ≤ ty N y := le_max_left _ _

lemma y_le_ty (N : LowNative) (y : ℝ) : y ≤ ty N y := le_max_right _ _

/-- The weighted Green element `e^{φ_y^X} g_y` for `LowNative`. -/
noncomputable def wgreen (N : LowNative) (Z y X : ℝ) (hX : 2 ≤ X) (hty : ty N y ≤ N.H) :
    (N.prob Z).S.H :=
  mulH ((paperWeight N y X hX hty).expMult (N.prob Z).S.L 1 zero_le_one)
    (((N.prob Z).green y : (N.prob Z).S.V) : (N.prob Z).S.H)

lemma wgreen_mem {N : LowNative} {Z y X : ℝ} (hX : 2 ≤ X) (hty : ty N y ≤ N.H) :
    wgreen N Z y X hX hty ∈ (N.prob Z).S.V :=
  mulH_mem _ ((N.prob Z).green y).2

lemma rep_wgreen {N : LowNative} {Z y X : ℝ} (hX : 2 ≤ X) (hty : ty N y ≤ N.H) {η : ℝ}
    (hη : -Z ≤ η) :
    rep (wgreen N Z y X hX hty) η =
      (Real.exp (phi N y X η) : ℂ) * conj (N.green Z η y) := by
  rw [wgreen, rep_mulH _ ((N.prob Z).green y).2 hη]
  simp only [Weight.expMult, paperWeight, one_mul, LowNative.green, Problem.kernel,
    Complex.conj_conj]

/-- **The weighted energy** for `LowNative` (every truncation `X ≥ 2`):
`‖v'‖² + ∫ W₀ |v|² ≤ 864 C_tr ℓ(y)` for `v = e^{φ_y^X} G(·, y)`.
(Because `ω = 1`, `(1/16)‖dw‖² + (1/144)‖fn‖² ≤ 6 C_tr ℓ(y)` yields the sharper constant `864`
in place of the sector constant `1008`.) -/
theorem low_weighted_energy {N : LowNative} {Z : ℝ} (hc : N.Cut Z) {y X : ℝ} (hX : 2 ≤ X)
    (hy : -Z ≤ y) (hyZ : y ≤ Z) :
    ‖dw (wgreen N Z y X hX (ty_le_of_cut hc hyZ))‖ ^ 2 +
        ‖fn (wgreen N Z y X hX (ty_le_of_cut hc hyZ))‖ ^ 2 ≤
      864 * N.Ctr * ell0 N.h y := by
  have hty := ty_le_of_cut hc hyZ
  have hyH : y ≤ N.H := hyZ.trans hc.ZH
  have hφL : phi N y X (N.prob Z).S.L = 0 :=
    phi_low hX hty (hc.Lh.trans (h_le_ty N y))
  have hφy : phi N y X y = 0 := phi_low hX hty (y_le_ty N y)
  have hw := (N.prob Z).weighted_energy (y := y) hy (paperWeight N y X hX hty) hφL hφy
    (δ := 1 / 144) (fun t => paper_condition_prob Z hX hty (h_le_ty N y) t)
  have hg := low_green_at hc hy hyH
  change (1 : ℝ) / 16 * ‖dw (wgreen N Z y X hX hty)‖ ^ 2 +
    1 / 144 * ‖fn (wgreen N Z y X hX hty)‖ ^ 2 +
    N.cθ * N.κ * ‖bv (wgreen N Z y X hX hty)‖ ^ 2 ≤ _ at hw
  have h2 : 0 ≤ N.cθ * N.κ * ‖bv (wgreen N Z y X hX hty)‖ ^ 2 := by
    have := N.hcθ; have := N.κ_pos; positivity
  have h4 : 0 ≤ ‖dw (wgreen N Z y X hX hty)‖ ^ 2 := sq_nonneg _
  linarith

/-- **The hot-barrier decay** for `LowNative`:
`|G(η, y)| ≤ C_tr √(864 ℓ(y)) e^{-γ(η - t_y)}` on `[t_y, H]`. -/
theorem low_hot {N : LowNative} {Z : ℝ} (hc : N.Cut Z) {y η : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z)
    (hη1 : ty N y ≤ η) (hη2 : η ≤ N.H) :
    ‖N.green Z η y‖ ≤ N.Ctr * √(864 * ell0 N.h y) * Real.exp (-(γ N * (η - ty N y))) := by
  have hty := ty_le_of_cut hc hyZ
  have hX : (2 : ℝ) ≤ 2 := le_rfl
  have hηL : -Z ≤ η := (hc.Lh.trans (h_le_ty N y)).trans hη1
  have hE := low_weighted_energy hc hX hy hyZ
  have htr := low_anchored_trace hc (wgreen_mem (Z := Z) hX hty) hηL hη2
  rw [rep_wgreen hX hty hηL, paperWeight_eq_hot hX hη1 hη2, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at htr
  have hl : ell0 N.h η = 1 := by
    unfold ell0; rw [max_eq_right (by linarith [h_le_ty N y])]; ring
  rw [hl, mul_one] at htr
  have hC := N.Ctr_pos
  have hly := one_le_ell0 N.h y
  have e : (N.Ctr * √(864 * ell0 N.h y)) ^ 2 = N.Ctr ^ 2 * (864 * ell0 N.h y) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have h1 : (Real.exp (γ N * (η - ty N y)) * ‖N.green Z η y‖) ^ 2 ≤
      (N.Ctr * √(864 * ell0 N.h y)) ^ 2 := by
    rw [e]
    calc _ ≤ N.Ctr * (‖dw (wgreen N Z y 2 hX hty)‖ ^ 2 + ‖fn (wgreen N Z y 2 hX hty)‖ ^ 2) := htr
      _ ≤ N.Ctr * (864 * N.Ctr * ell0 N.h y) := mul_le_mul_of_nonneg_left hE hC.le
      _ = N.Ctr ^ 2 * (864 * ell0 N.h y) := by ring
  have h2 := (sq_le_sq₀ (by positivity) (mul_nonneg hC.le (Real.sqrt_nonneg _))).mp h1
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- Clamped far bound for `LowNative`: for `η ≥ H`,
`|G(η, y)| ≤ √(1728 C_tr ℓ(y)/κ) e^{-γ(H - t_y)} e^{-γ_ν a (max 2 x(η)² - 4)}`.
This is sharper than `low_far` on `[H, η_X(2)]` (where `x(η) ≤ 2` and the last factor is `1`). -/
theorem low_far_clamp {N : LowNative} {Z : ℝ} (hc : N.Cut Z) {y η : ℝ} (hy : -Z ≤ y)
    (hyZ : y ≤ Z) (hη : N.H ≤ η) :
    ‖N.green Z η y‖ ≤ √(1728 * N.Ctr * ell0 N.h y / N.κ) *
      Real.exp (-(γ N * (N.H - ty N y))) *
      Real.exp (-(γν N * N.a * (max 2 (N.xx η) ^ 2 - 4))) := by
  have hty := ty_le_of_cut hc hyZ
  set X := max 2 (N.xx η) with hXd
  have hX : 2 ≤ X := le_max_left _ _
  have hηX : η ≤ ηX N X := (xx_le_iff N).mp (le_max_right _ _)
  have hηL : -Z ≤ η := by have := hc.ZH; have := hc.Z_pos; linarith
  have hE := low_weighted_energy hc hX hy hyZ
  have htr := trace_far (wgreen_mem (Z := Z) hX hty) hηL
  have hφ : phi N y X η = γ N * (N.H - ty N y) + γν N * N.a * (max 2 (N.xx η) ^ 2 - 4) :=
    paperWeight_eq_far_clamp hX hty hη hηX
  rw [rep_wgreen hX hty hηL, hφ, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at htr
  have hκ : √(N.prob Z).S.κ₀ = N.κ := by
    show √(N.κ ^ 2) = N.κ
    rw [Real.sqrt_sq N.κ_pos.le]
  rw [hκ] at htr
  have hk := N.κ_pos
  have hC := N.Ctr_pos
  have hly := one_le_ell0 N.h y
  set A := γ N * (N.H - ty N y) + γν N * N.a * (max 2 (N.xx η) ^ 2 - 4) with hA
  have hpos : 0 ≤ 1728 * N.Ctr * ell0 N.h y / N.κ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (by linarith)) hk.le
  have h1 : (Real.exp A * ‖N.green Z η y‖) ^ 2 ≤ (√(1728 * N.Ctr * ell0 N.h y / N.κ)) ^ 2 := by
    rw [Real.sq_sqrt hpos]
    calc _ ≤ 2 / N.κ * (‖fn (wgreen N Z y X hX hty)‖ ^ 2 +
          ‖dw (wgreen N Z y X hX hty)‖ ^ 2) := htr
      _ ≤ 2 / N.κ * (864 * N.Ctr * ell0 N.h y) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) hk.le)
      _ = 1728 * N.Ctr * ell0 N.h y / N.κ := by ring
  have h2 := (sq_le_sq₀ (by positivity) (by positivity)).mp h1
  have e : Real.exp (-(γ N * (N.H - ty N y))) *
      Real.exp (-(γν N * N.a * (max 2 (N.xx η) ^ 2 - 4))) = (Real.exp A)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg, hA]; ring_nf
  rw [mul_assoc, e, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- Under `Cut`, `0 ≤ x(η)` for every `η ≥ -Z`. -/
lemma xx_nonneg_of_cut {N : LowNative} {Z : ℝ} (hc : N.Cut Z) {η : ℝ} (hη : -Z ≤ η) :
    0 ≤ N.xx η := by
  have h1 : -(Z + |N.c₀|) / N.P ≤ (η - N.c₀) / N.P := by
    apply div_le_div_of_nonneg_right _ N.hP.le
    have := le_abs_self N.c₀; linarith
  have h2 : -(1 / 2 : ℝ) ≤ -(Z + |N.c₀|) / N.P := by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ N.hP]; have := hc.hZP; linarith
  unfold LowNative.xx; linarith

/-- **The far bound** for `LowNative`: for `η ≥ H`,
`|G(η, y)| ≤ √(1728 C_tr ℓ(y)/κ) e^{-γ(H - t_y)} e^{-γ_ν a (x(η)² - 4)}`. -/
theorem low_far {N : LowNative} {Z : ℝ} (hc : N.Cut Z) {y η : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z)
    (hη : N.H ≤ η) :
    ‖N.green Z η y‖ ≤ √(1728 * N.Ctr * ell0 N.h y / N.κ) *
      Real.exp (-(γ N * (N.H - ty N y))) * Real.exp (-(γν N * N.a * (N.xx η ^ 2 - 4))) := by
  have hcl := low_far_clamp hc hy hyZ hη
  have hηL : -Z ≤ η := by have := hc.ZH; have := hc.Z_pos; linarith
  have hx0 : 0 ≤ N.xx η := xx_nonneg_of_cut hc hηL
  have hsq : N.xx η ^ 2 ≤ max 2 (N.xx η) ^ 2 := by
    have := le_max_right (2 : ℝ) (N.xx η)
    nlinarith
  have hexp : Real.exp (-(γν N * N.a * (max 2 (N.xx η) ^ 2 - 4))) ≤
      Real.exp (-(γν N * N.a * (N.xx η ^ 2 - 4))) := by
    apply Real.exp_le_exp.mpr
    have hpos : 0 ≤ γν N * N.a := mul_nonneg (γν_pos N).le N.a_pos.le
    nlinarith
  exact hcl.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- The Gaussian exponent comparison: for `x ≥ 0`,
`b₀ (x² - x_y²) - γ_ν a (max 2 x² - 4) ≤ a - a (max 2 x² - 4) / 16`. -/
lemma gauss_exponent_clamp (N : LowNative) {xη xy : ℝ} (hx0 : 0 ≤ xη) :
    N.b₀ * (xη ^ 2 - xy ^ 2) - γν N * N.a * (max 2 xη ^ 2 - 4) ≤
      N.a - N.a * (max 2 xη ^ 2 - 4) / 16 := by
  have hν := N.ν_pos; have hν1 := N.hν1; have hν2 := N.hν2; have ha := N.a_pos
  have e3 : 4 * N.b₀ ≤ N.a := by
    unfold LowNative.b₀; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have e4 : 0 ≤ N.b₀ := by unfold LowNative.b₀; apply div_nonneg <;> nlinarith
  have e7 : 0 ≤ N.b₀ * xy ^ 2 := mul_nonneg e4 (sq_nonneg _)
  rcases le_total xη 2 with hx | hx
  · rw [max_eq_left hx]
    have hxsq : xη ^ 2 ≤ 4 := by nlinarith
    have : N.b₀ * xη ^ 2 ≤ 4 * N.b₀ := by nlinarith
    nlinarith
  · rw [max_eq_right hx]
    have hd : 0 ≤ xη ^ 2 - 4 := by nlinarith
    have e1 : N.b₀ - γν N * N.a = N.a * (1 - 3 * N.ν) / (16 * N.ν) := by
      unfold LowNative.b₀ γν; field_simp; ring
    have e2 : N.a * (1 - 3 * N.ν) / (16 * N.ν) ≤ -(N.a / 16) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have e5 : N.b₀ * (xη ^ 2 - xy ^ 2) - γν N * N.a * (xη ^ 2 - 4) =
        (N.b₀ - γν N * N.a) * (xη ^ 2 - 4) + 4 * N.b₀ - N.b₀ * xy ^ 2 := by ring
    have e6 : (N.b₀ - γν N * N.a) * (xη ^ 2 - 4) ≤ -(N.a / 16) * (xη ^ 2 - 4) := by
      rw [e1]; exact mul_le_mul_of_nonneg_right e2 hd
    rw [e5]; nlinarith

lemma κ_ge (N : LowNative) : 2 / N.P ≤ N.κ := by
  unfold LowNative.κ
  rw [div_le_div_iff₀ N.hP (by have := N.hP; positivity)]
  nlinarith [N.ha, N.hP]

/-- Clamped common-weight far bound for `LowNative`: for `η ≥ H` and `4a ≤ γP`,
`|𝔑(η, y)| ≤ √(1728 C_tr Z P) e^{-γP/4} e^{-a (max 2 x(η)² - 4) / 16}`. -/
theorem low_far_common_clamp {N : LowNative} {Z : ℝ} (hc : N.Cut Z) (haP : 4 * N.a ≤ γ N * N.P)
    {y η : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z) (hη : N.H ≤ η) :
    ‖N.frak Z η y‖ ≤ √(1728 * N.Ctr * Z * N.P) * Real.exp (-(γ N * N.P / 4)) *
      Real.exp (-(N.a * (max 2 (N.xx η) ^ 2 - 4) / 16)) := by
  have hfar := low_far_clamp hc hy hyZ hη
  rw [LowNative.norm_frak]
  have hC := N.Ctr_pos
  have hk := N.κ_pos
  have hP := N.hP
  have hly := one_le_ell0 N.h y
  have hs : √(1728 * N.Ctr * ell0 N.h y / N.κ) ≤ √(1728 * N.Ctr * Z * N.P) := by
    apply Real.sqrt_le_sqrt
    have h1 : ell0 N.h y ≤ 2 * Z := hc.ell_le hy
    have h2 : 1 / N.κ ≤ N.P / 2 := by
      rw [div_le_iff₀ hk]
      have := κ_ge N
      have : 2 ≤ N.κ * N.P := by rwa [div_le_iff₀ hP] at this
      linarith
    calc 1728 * N.Ctr * ell0 N.h y / N.κ = 1728 * N.Ctr * ell0 N.h y * (1 / N.κ) := by ring
      _ ≤ 1728 * N.Ctr * (2 * Z) * (N.P / 2) := by
          have hZ := hc.Z_pos
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by nlinarith)) h2
            (div_nonneg zero_le_one hk.le) (by nlinarith)
      _ = 1728 * N.Ctr * Z * N.P := by ring
  have hHt : N.P / 2 ≤ N.H - ty N y := by
    have := hc.hZP; have := hc.hZh; have := le_abs_self N.h
    unfold LowNative.H ty
    have : max N.h y ≤ Z := max_le (by linarith) hyZ
    linarith
  have hηL : -Z ≤ η := by have := hc.ZH; have := hc.Z_pos; linarith
  have hx0 : 0 ≤ N.xx η := xx_nonneg_of_cut hc hηL
  have hg := gauss_exponent_clamp N (xy := N.xx y) hx0
  have hγ := γ_pos N
  have hexp : N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2) + (-(γ N * (N.H - ty N y))) +
      (-(γν N * N.a * (max 2 (N.xx η) ^ 2 - 4))) ≤
      (-(γ N * N.P / 4)) + (-(N.a * (max 2 (N.xx η) ^ 2 - 4) / 16)) := by
    have : γ N * (N.P / 2) ≤ γ N * (N.H - ty N y) := mul_le_mul_of_nonneg_left hHt hγ.le
    nlinarith
  calc Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) * ‖N.green Z η y‖
      ≤ Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) *
        (√(1728 * N.Ctr * ell0 N.h y / N.κ) * Real.exp (-(γ N * (N.H - ty N y))) *
          Real.exp (-(γν N * N.a * (max 2 (N.xx η) ^ 2 - 4)))) :=
        mul_le_mul_of_nonneg_left hfar (Real.exp_pos _).le
    _ = √(1728 * N.Ctr * ell0 N.h y / N.κ) * Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2) +
          (-(γ N * (N.H - ty N y))) + (-(γν N * N.a * (max 2 (N.xx η) ^ 2 - 4)))) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ √(1728 * N.Ctr * Z * N.P) * Real.exp ((-(γ N * N.P / 4)) +
          (-(N.a * (max 2 (N.xx η) ^ 2 - 4) / 16))) :=
        mul_le_mul hs (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.exp_add]; ring

/-- **The far bound for the common-weight kernel** of `LowNative`: for `η ≥ H` and `4a ≤ γP`,
`|𝔑(η, y)| ≤ √(1728 C_tr Z P) e^{-γP/4} e^{-a(x(η)² - 4)/16}`. -/
theorem low_far_common {N : LowNative} {Z : ℝ} (hc : N.Cut Z) (haP : 4 * N.a ≤ γ N * N.P)
    {y η : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z) (hη : N.H ≤ η) :
    ‖N.frak Z η y‖ ≤ √(1728 * N.Ctr * Z * N.P) * Real.exp (-(γ N * N.P / 4)) *
      Real.exp (-(N.a * (N.xx η ^ 2 - 4) / 16)) := by
  have hcl := low_far_common_clamp hc haP hy hyZ hη
  have hηL : -Z ≤ η := by have := hc.ZH; have := hc.Z_pos; linarith
  have hx0 : 0 ≤ N.xx η := xx_nonneg_of_cut hc hηL
  have hsq : N.xx η ^ 2 ≤ max 2 (N.xx η) ^ 2 := by
    have := le_max_right (2 : ℝ) (N.xx η)
    nlinarith
  have hexp : Real.exp (-(N.a * (max 2 (N.xx η) ^ 2 - 4) / 16)) ≤
      Real.exp (-(N.a * (N.xx η ^ 2 - 4) / 16)) := by
    apply Real.exp_le_exp.mpr
    have := N.a_pos
    nlinarith
  exact hcl.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

end ThermoBlowup.LowAgmon
