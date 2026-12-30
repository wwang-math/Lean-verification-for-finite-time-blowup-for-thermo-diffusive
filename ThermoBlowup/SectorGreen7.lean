/-
# Task F, part 13: the paper's weight `φ_y` and the weighted energy (Theorem
`nativesectorv4:green`, equation `nativesectorv4:weighted-energy`)

With `t_y = max(h, y)`, `γ = √c_h/2`, `γ_ν = (3 - ν)/(16ν)` and a truncation level `X ≥ 2`,

  `φ_y^X(η) = γ clamp(η - t_y, 0, H - t_y) + γ_ν a (clamp(x(η), 2, X)² - 4)`,

which is the paper's `φ_y(η) = γ min{(η - t_y)₊, H - t_y} + γ_ν a (x(η)² - 4)₊` with the
Gaussian part truncated at `x = X` (`paperWeight_eq_hot`, `paperWeight_eq_far`). It is a
`Weight` (`paperWeight`): continuous, bounded, with derivative `p = γ 1_{(t_y, H)} +
γ_ν a (2x/P) 1_{(H, η_X)}` off three points. It satisfies the two-by-two condition with
`δ = 1/144` (`paper_condition`): `16p² ≤ 15 cos α (Re(e^{-iα}W) - W₀/144)` — on `(t_y, H)` from
`q ≥ c_h`, on `(H, η_X)` from `(4νγ_ν)² = ((3 - ν)/4)² ≤ 25/64 < cos²α - margin`.
-/
import ThermoBlowup.SectorGreen6

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.SectorGreen

/-! ### Clamping -/

/-- `clamp(u, lo, hi) = max lo (min u hi)`. -/
noncomputable def clampR (lo hi u : ℝ) : ℝ := max lo (min u hi)

lemma clampR_lo {lo hi u : ℝ} (hlh : lo ≤ hi) (hu : u ≤ lo) : clampR lo hi u = lo := by
  unfold clampR; rw [min_eq_left (hu.trans hlh), max_eq_left hu]

lemma clampR_mid {lo hi u : ℝ} (h1 : lo ≤ u) (h2 : u ≤ hi) : clampR lo hi u = u := by
  unfold clampR; rw [min_eq_left h2, max_eq_right h1]

lemma clampR_hi {lo hi u : ℝ} (hlh : lo ≤ hi) (hu : hi ≤ u) : clampR lo hi u = hi := by
  unfold clampR; rw [min_eq_right hu, max_eq_right hlh]

lemma clampR_ge (lo hi u : ℝ) : lo ≤ clampR lo hi u := le_max_left _ _

lemma clampR_le {lo hi u : ℝ} (hlh : lo ≤ hi) : clampR lo hi u ≤ hi :=
  max_le hlh (min_le_right _ _)

lemma continuous_clampR (lo hi : ℝ) : Continuous (clampR lo hi) := by
  unfold clampR; fun_prop

namespace Native

variable (N : Native)

/-! ### The weight -/

/-- `t_y = max(h, y)`. -/
noncomputable def ty (y : ℝ) : ℝ := max N.h y

/-- `γ = √c_h/2`. -/
noncomputable def γ : ℝ := √N.ch / 2

/-- `γ_ν = (3 - ν)/(16ν)`. -/
noncomputable def γν : ℝ := (3 - N.ν) / (16 * N.ν)

/-- `η_X = c₀ + P(X - 1)`, where `x(η_X) = X`. -/
noncomputable def ηX (X : ℝ) : ℝ := N.c₀ + N.P * (X - 1)

lemma γ_pos : 0 < N.γ := by unfold γ; have := Real.sqrt_pos.mpr N.hch; positivity

lemma γ_sq : N.γ ^ 2 = N.ch / 4 := by
  unfold γ; rw [div_pow, Real.sq_sqrt N.hch.le]; norm_num

lemma γν_pos : 0 < N.γν := by
  unfold γν; have := N.ν_pos; have := N.hν2; apply div_pos <;> linarith

lemma xx_ηX (X : ℝ) : N.xx (N.ηX X) = X := by
  unfold xx ηX; field_simp [N.hP.ne']; ring

lemma H_le_ηX {X : ℝ} (hX : 2 ≤ X) : N.H ≤ N.ηX X := by
  unfold H ηX; nlinarith [N.hP]

lemma xx_lt_iff {η X : ℝ} : N.xx η < X ↔ η < N.ηX X := by
  unfold xx ηX
  constructor
  · intro h
    have : (η - N.c₀) / N.P < X - 1 := by linarith
    rw [div_lt_iff₀ N.hP] at this; linarith
  · intro h
    have : (η - N.c₀) / N.P < X - 1 := by rw [div_lt_iff₀ N.hP]; linarith
    linarith

lemma le_xx_iff {η X : ℝ} : X ≤ N.xx η ↔ N.ηX X ≤ η := by
  rw [← not_lt, ← not_lt, N.xx_lt_iff]

lemma xx_mono {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) : N.xx η₁ ≤ N.xx η₂ := by
  unfold xx
  have := div_le_div_of_nonneg_right (show η₁ - N.c₀ ≤ η₂ - N.c₀ by linarith) N.hP.le
  linarith

lemma xx_pos_of_ge {η : ℝ} (hη : N.H ≤ η) : 0 < N.xx η := by
  have := N.xx_le_two (le_refl N.H)
  have h2 : 2 ≤ N.xx η := by
    have := (N.le_xx_iff (η := η) (X := 2)).mpr (by unfold ηX H at *; linarith)
    exact this
  linarith

lemma continuous_xx : Continuous N.xx := by unfold xx; fun_prop

lemma hasDerivAt_xx (η : ℝ) : HasDerivAt N.xx (1 / N.P) η := by
  unfold xx
  have := ((hasDerivAt_id η).sub_const N.c₀).div_const N.P
  simpa using this.const_add 1

/-- **The truncated paper weight** `φ_y^X`. -/
noncomputable def phi (y X η : ℝ) : ℝ :=
  N.γ * clampR 0 (N.H - N.ty y) (η - N.ty y) + N.γν * N.a * (clampR 2 X (N.xx η) ^ 2 - 4)

/-- Its derivative `p = γ 1_{(t_y, H)} + γ_ν a (2x/P) 1_{(H, η_X)}`. -/
noncomputable def pd (y X η : ℝ) : ℝ :=
  N.γ * (Ioo (N.ty y) N.H).indicator (fun _ => 1) η +
    N.γν * N.a * (Ioo N.H (N.ηX X)).indicator (fun η => 2 * N.xx η / N.P) η

lemma phi_low {y X η : ℝ} (hX : 2 ≤ X) (hty : N.ty y ≤ N.H) (hη : η ≤ N.ty y) :
    N.phi y X η = 0 := by
  unfold phi
  rw [clampR_lo (by linarith) (by linarith), clampR_lo hX (N.xx_le_two (hη.trans hty))]
  ring

/-- `φ_y^X(η) = γ(η - t_y)` on `[t_y, H]`. -/
lemma paperWeight_eq_hot {y X η : ℝ} (hX : 2 ≤ X) (hη1 : N.ty y ≤ η) (hη2 : η ≤ N.H) :
    N.phi y X η = N.γ * (η - N.ty y) := by
  unfold phi
  rw [clampR_mid (by linarith) (by linarith), clampR_lo hX (N.xx_le_two hη2)]
  ring

/-- `φ_y^X(η) = γ(H - t_y) + γ_ν a(x(η)² - 4)` on `[H, η_X]`. -/
lemma paperWeight_eq_far {y X η : ℝ} (hty : N.ty y ≤ N.H) (hη1 : N.H ≤ η) (hη2 : η ≤ N.ηX X) :
    N.phi y X η = N.γ * (N.H - N.ty y) + N.γν * N.a * (N.xx η ^ 2 - 4) := by
  unfold phi
  have h2 : 2 ≤ N.xx η := (N.le_xx_iff).mpr (by unfold ηX H at *; linarith)
  have hX : N.xx η ≤ X := by
    have := N.xx_mono hη2
    rwa [xx_ηX] at this
  rw [clampR_hi (by linarith) (by linarith), clampR_mid h2 hX]

lemma phi_nonneg (y X η : ℝ) : 0 ≤ N.phi y X η := by
  unfold phi
  have h1 := clampR_ge 0 (N.H - N.ty y) (η - N.ty y)
  have h2 := clampR_ge 2 X (N.xx η)
  have := N.γ_pos; have := N.γν_pos; have := N.ha
  have h3 : 0 ≤ clampR 2 X (N.xx η) ^ 2 - 4 := by nlinarith
  positivity

lemma phi_le {y X : ℝ} (hX : 2 ≤ X) (hty : N.ty y ≤ N.H) (η : ℝ) :
    N.phi y X η ≤ N.γ * (N.H - N.ty y) + N.γν * N.a * (X ^ 2 - 4) := by
  unfold phi
  have h1 := clampR_le (u := η - N.ty y) (show (0 : ℝ) ≤ N.H - N.ty y by linarith)
  have h2 := clampR_le (u := N.xx η) hX
  have h3 := clampR_ge 2 X (N.xx η)
  have := N.γ_pos; have := N.γν_pos; have := N.ha
  have h4 : clampR 2 X (N.xx η) ^ 2 ≤ X ^ 2 := by nlinarith
  have h5 : N.γν * N.a * (clampR 2 X (N.xx η) ^ 2 - 4) ≤ N.γν * N.a * (X ^ 2 - 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

lemma measurable_pd (y X : ℝ) : Measurable (N.pd y X) := by
  unfold pd
  refine (measurable_const.mul (measurable_const.indicator measurableSet_Ioo)).add
    (measurable_const.mul (Measurable.indicator ?_ measurableSet_Ioo))
  unfold xx; fun_prop

lemma abs_pd_le {y X : ℝ} (hX : 2 ≤ X) (η : ℝ) :
    |N.pd y X η| ≤ N.γ + N.γν * N.a * (2 * X / N.P) := by
  unfold pd
  have := N.γ_pos; have := N.γν_pos; have := N.ha; have := N.hP
  have h1 : 0 ≤ (Ioo (N.ty y) N.H).indicator (fun _ => (1 : ℝ)) η ∧
      (Ioo (N.ty y) N.H).indicator (fun _ => (1 : ℝ)) η ≤ 1 := by
    by_cases h : η ∈ Ioo (N.ty y) N.H
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  have h2 : 0 ≤ (Ioo N.H (N.ηX X)).indicator (fun η => 2 * N.xx η / N.P) η ∧
      (Ioo N.H (N.ηX X)).indicator (fun η => 2 * N.xx η / N.P) η ≤ 2 * X / N.P := by
    by_cases h : η ∈ Ioo N.H (N.ηX X)
    · rw [indicator_of_mem h]
      have hx1 : 0 < N.xx η := N.xx_pos_of_ge h.1.le
      have hx2 : N.xx η < X := (N.xx_lt_iff).mpr h.2
      constructor
      · positivity
      · exact div_le_div_of_nonneg_right (by linarith) N.hP.le
    · rw [indicator_of_notMem h]; constructor
      · exact le_refl 0
      · positivity
  have hga : 0 ≤ N.γν * N.a := by positivity
  have e1 := mul_le_mul_of_nonneg_left h1.2 (le_of_lt N.γ_pos)
  have e2 := mul_le_mul_of_nonneg_left h2.2 hga
  have e3 := mul_nonneg (le_of_lt N.γ_pos) h1.1
  have e4 := mul_nonneg hga h2.1
  have e5 : 0 ≤ N.γν * N.a * (2 * X / N.P) := by positivity
  rw [abs_le]; constructor <;> linarith

/-- The derivative of the truncated weight off `{t_y, H, η_X}`. -/
lemma hasDerivAt_phi {y X η : ℝ} (hX : 2 ≤ X) (hty : N.ty y ≤ N.H)
    (hη : η ∉ ({N.ty y, N.H, N.ηX X} : Set ℝ)) : HasDerivAt (N.phi y X) (N.pd y X η) η := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hη
  obtain ⟨h1, h2, h3⟩ := hη
  have hHX := N.H_le_ηX hX
  rcases lt_or_gt_of_ne h1 with hA | hA
  · -- `η < t_y`: locally zero
    have hev : N.phi y X =ᶠ[𝓝 η] fun _ => 0 :=
      (eventually_lt_nhds hA).mono fun s hs => N.phi_low hX hty hs.le
    have hp : N.pd y X η = 0 := by
      unfold pd
      rw [indicator_of_notMem (fun h => by linarith [h.1]),
        indicator_of_notMem (fun h => by linarith [h.1])]
      ring
    rw [hp]
    exact (hasDerivAt_const η 0).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne h2 with hB | hB
    · -- `t_y < η < H`: `φ = γ(s - t_y)`
      have hev : N.phi y X =ᶠ[𝓝 η] fun s => N.γ * (s - N.ty y) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hA hB) fun s hs =>
          N.paperWeight_eq_hot hX hs.1.le hs.2.le
      have hp : N.pd y X η = N.γ := by
        unfold pd
        rw [indicator_of_mem (show η ∈ Ioo (N.ty y) N.H from ⟨hA, hB⟩),
          indicator_of_notMem (fun h => by linarith [h.1])]
        ring
      rw [hp]
      have := ((hasDerivAt_id η).sub_const (N.ty y)).const_mul N.γ
      simp only [mul_one] at this
      exact this.congr_of_eventuallyEq hev
    · rcases lt_or_gt_of_ne h3 with hC | hC
      · -- `H < η < η_X`: `φ = γ(H - t_y) + γ_ν a(x² - 4)`
        have hev : N.phi y X =ᶠ[𝓝 η]
            fun s => N.γ * (N.H - N.ty y) + N.γν * N.a * (N.xx s ^ 2 - 4) :=
          Filter.eventually_of_mem (Ioo_mem_nhds hB hC) fun s hs =>
            N.paperWeight_eq_far hty hs.1.le hs.2.le
        have hp : N.pd y X η = N.γν * N.a * (2 * N.xx η / N.P) := by
          unfold pd
          rw [indicator_of_notMem (fun h => by linarith [h.2]),
            indicator_of_mem (show η ∈ Ioo N.H (N.ηX X) from ⟨hB, hC⟩)]
          ring
        rw [hp]
        have hx := N.hasDerivAt_xx η
        have := ((hx.mul hx).sub_const 4).const_mul (N.γν * N.a) |>.const_add
          (N.γ * (N.H - N.ty y))
        refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
        · ring
        · filter_upwards [hev] with s hs
          simp only [hs, Pi.mul_apply]; ring
      · -- `η > η_X`: locally constant
        have hev : N.phi y X =ᶠ[𝓝 η]
            fun _ => N.γ * (N.H - N.ty y) + N.γν * N.a * (X ^ 2 - 4) := by
          filter_upwards [eventually_gt_nhds hC] with s hs
          unfold phi
          rw [clampR_hi (by linarith) (by linarith),
            clampR_hi hX ((N.le_xx_iff).mpr hs.le)]
        have hp : N.pd y X η = 0 := by
          unfold pd
          rw [indicator_of_notMem (fun h => by linarith [h.2]),
            indicator_of_notMem (fun h => by linarith [h.2])]
          ring
        rw [hp]
        exact (hasDerivAt_const η _).congr_of_eventuallyEq hev

/-- **The truncated paper weight as a `Weight`.** -/
noncomputable def paperWeight (y X : ℝ) (hX : 2 ≤ X) (hty : N.ty y ≤ N.H) : Weight where
  φ := N.phi y X
  p := N.pd y X
  cont := by
    unfold phi
    exact (continuous_const.mul ((continuous_clampR _ _).comp (continuous_id.sub
      continuous_const))).add (continuous_const.mul (((continuous_clampR _ _).comp
      N.continuous_xx).pow 2 |>.sub continuous_const))
  meas := N.measurable_pd y X
  B := N.γ * (N.H - N.ty y) + N.γν * N.a * (X ^ 2 - 4)
  bound η := by
    rw [abs_of_nonneg (N.phi_nonneg y X η)]; exact N.phi_le hX hty η
  K := N.γ + N.γν * N.a * (2 * X / N.P)
  boundp η := N.abs_pd_le hX η
  sing := {N.ty y, N.H, N.ηX X}
  countable := (Set.toFinite _).countable
  deriv η hη := N.hasDerivAt_phi hX hty hη

/-! ### The two-by-two condition -/

lemma arith_hot {c ch q B Y : ℝ} (hc1 : 2 / 3 ≤ c) (hch : 0 < ch) (hqc : ch ≤ q) (hB : 0 ≤ B)
    (hY : (c - 1 / 144) * q + B ≤ Y) : 4 * ch ≤ 15 * c * Y := by
  have h1 : (c - 1 / 144) * ch ≤ (c - 1 / 144) * q := mul_le_mul_of_nonneg_left hqc (by linarith)
  have h2 : 4 ≤ 15 * c * (c - 1 / 144) := by nlinarith
  have h3 : 4 * ch ≤ 15 * c * (c - 1 / 144) * ch := mul_le_mul_of_nonneg_right h2 hch.le
  have h4 : 15 * c * ((c - 1 / 144) * q) ≤ 15 * c * Y :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : 15 * c * ((c - 1 / 144) * ch) ≤ 15 * c * ((c - 1 / 144) * q) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

lemma arith_gauss {c ν : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c ≤ 1) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    (3 - ν) ^ 2 ≤ 15 * c ^ 2 - 5 / 12 * c * ν ^ 2 := by
  have h1 : ν ^ 2 ≤ 1 := by nlinarith
  have h2 : c * ν ^ 2 ≤ 1 := by nlinarith
  have h3 : (3 - ν) ^ 2 ≤ 25 / 4 := by nlinarith
  have h4 : 20 / 3 ≤ 15 * c ^ 2 := by nlinarith
  linarith

lemma arith_gauss2 {A c D q M Y : ℝ} (hc : 0 ≤ c) (hcq : 0 ≤ (c - 1 / 144) * q) (hM : 0 ≤ M)
    (hA : A ≤ 15 * c * D) (hY : (c - 1 / 144) * q + D * M ≤ Y) : A * M ≤ 15 * c * Y := by
  have h1 : A * M ≤ 15 * c * D * M := mul_le_mul_of_nonneg_right hA hM
  have h2 : 15 * c * (D * M) ≤ 15 * c * Y := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- **The two-by-two condition for the paper weight** with `δ = 1/144`:
`16p² ≤ 15 cos α (Re(e^{-iα}W) - W₀/144)` everywhere. -/
theorem paper_condition {y X : ℝ} (hhy : N.h ≤ N.ty y) (t : ℝ) :
    16 * N.pd y X t ^ 2 ≤ 15 * N.ω.re * ((N.ω * N.W t).re - 1 / 144 * N.W₀ t) := by
  rw [re_omega_W]
  set c := N.ω.re with hc
  have hc1 := N.omega_re
  have hc2 := N.omega_re_le_one
  set Λ := N.Wr t + N.R / (N.ν * N.P ^ 2) with hΛ
  have hL := N.Lam_ge t
  set M := N.a ^ 2 * N.xx t ^ 2 / N.P ^ 2 with hM
  have hM0 : 0 ≤ M := N.xsq_nonneg t
  have hν := N.ν_pos
  have hν1 := N.hν1
  have hν2 := N.hν2
  have hP0 : N.P ≠ 0 := N.hP.ne'
  have hMν : N.a ^ 2 * N.xx t ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) = M / (4 * N.ν ^ 2) := by
    rw [hM]; field_simp
  have hq := N.hq0 t
  have hk := sq_nonneg N.κ
  have hW0 : N.W₀ t = N.q t + N.κ ^ 2 + M := rfl
  have hν4 : 0 < 4 * N.ν ^ 2 := by positivity
  have hcν : 1 / 144 ≤ c / (4 * N.ν ^ 2) := by
    rw [le_div_iff₀ hν4]; nlinarith
  have hbase : (c - 1 / 144) * N.q t + (c / (4 * N.ν ^ 2) - 1 / 144) * M ≤
      c * Λ - 1 / 144 * N.W₀ t := by
    rw [hW0]
    have h1 : c * (N.q t + N.κ ^ 2 / 2 + M / (4 * N.ν ^ 2)) ≤ c * Λ :=
      mul_le_mul_of_nonneg_left (by rw [← hMν]; exact hL) (by linarith)
    have h2 : c * (M / (4 * N.ν ^ 2)) = c / (4 * N.ν ^ 2) * M := by ring
    nlinarith
  have hbase0 : 0 ≤ c * Λ - 1 / 144 * N.W₀ t := by
    have e1 : 0 ≤ (c - 1 / 144) * N.q t := mul_nonneg (by linarith) hq
    have e2 : 0 ≤ (c / (4 * N.ν ^ 2) - 1 / 144) * M := mul_nonneg (by linarith) hM0
    linarith
  have h15 : 0 ≤ 15 * c := by linarith
  by_cases h1 : t ∈ Ioo (N.ty y) N.H
  · -- the hot barrier: `p = γ`
    have h2 : t ∉ Ioo N.H (N.ηX X) := fun h => by linarith [h.1, h1.2]
    have hp : N.pd y X t = N.γ := by
      unfold pd; rw [indicator_of_mem h1, indicator_of_notMem h2]; ring
    rw [hp, N.γ_sq]
    have hqc : N.ch ≤ N.q t := N.hqh t ⟨by linarith [h1.1, hhy], by
      have := h1.2; unfold H at this; linarith⟩
    have e1 : 0 ≤ (c / (4 * N.ν ^ 2) - 1 / 144) * M := mul_nonneg (by linarith) hM0
    have := arith_hot hc1 N.hch hqc e1 hbase
    linarith
  · by_cases h2 : t ∈ Ioo N.H (N.ηX X)
    · -- the Gaussian barrier: `p = 2γ_ν a x/P`
      have hp : N.pd y X t = N.γν * N.a * (2 * N.xx t / N.P) := by
        unfold pd; rw [indicator_of_notMem h1, indicator_of_mem h2]; ring
      rw [hp]
      have e0 : 16 * (N.γν * N.a * (2 * N.xx t / N.P)) ^ 2 =
          (3 - N.ν) ^ 2 / (4 * N.ν ^ 2) * M := by
        rw [hM]; unfold γν; field_simp; ring
      have e1 : 15 * c * (c / (4 * N.ν ^ 2) - 1 / 144) =
          (15 * c ^ 2 - 5 / 12 * c * N.ν ^ 2) / (4 * N.ν ^ 2) := by
        field_simp; ring
      have e3 : (3 - N.ν) ^ 2 / (4 * N.ν ^ 2) ≤ 15 * c * (c / (4 * N.ν ^ 2) - 1 / 144) := by
        rw [e1]; exact div_le_div_of_nonneg_right (arith_gauss hc1 hc2 hν1 hν2) hν4.le
      have e5 : 0 ≤ (c - 1 / 144) * N.q t := mul_nonneg (by linarith) hq
      rw [e0]
      exact arith_gauss2 (by linarith) e5 hM0 e3 hbase
    · -- no barrier: `p = 0`
      have hp : N.pd y X t = 0 := by
        unfold pd; rw [indicator_of_notMem h1, indicator_of_notMem h2]; ring
      rw [hp]
      have := mul_nonneg h15 hbase0
      linarith

end Native

end ThermoBlowup.SectorGreen
