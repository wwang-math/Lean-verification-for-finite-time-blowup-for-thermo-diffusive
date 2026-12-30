/-
# Task F, part 14: the pointwise bounds of Theorem `nativesectorv4:green`

Hypotheses on the cut: `|h| + 2 < Z` and `Z + |c₀| ≤ P/2` (so `-Z < h`, `h + 1 ≤ H`, `Z ≤ H`,
`H - t_y ≥ P/2`). With `C_tr = 6 + 4/c_h`, `ℓ(t) = 1 + (h - t)₊`, `t_y = max(h, y)`,
`γ = √c_h/2`, `γ_ν = (3 - ν)/(16ν)`, `b₀ = a(1 - ν)/(4ν)`, and `y ∈ [-Z, Z]`:

* `native_anchored_trace` (**`nativesectorv4:anchored-trace`**): for `u` in the form domain and
  `-Z ≤ t ≤ H`, `|u(t)|² ≤ C_tr ℓ(t) 𝓔₀[u]`, `𝓔₀[u] = ‖u'‖² + ∫(q + κ² + a²x²/P²)|u|²`;
* `native_core`: `|G(η, y)| ≤ 6 C_tr √(ℓ(η)ℓ(y))` for `η ∈ [-Z, H]`;
* `native_weighted_energy` (**`nativesectorv4:weighted-energy`**, every truncation `X ≥ 2` of
  `φ_y`): `𝓔₀[e^{φ_y^X}G(·, y)] ≤ 1008 C_tr ℓ(y)`;
* `native_hot`: `|G(η, y)| ≤ C_tr √(1008 ℓ(y)) e^{-γ(η - t_y)}` on `[t_y, H]`;
* `native_far` (**`nativesectorv4:far-native`**): for `η ≥ H`,
  `|G(η, y)| ≤ √(2016 C_tr ℓ(y)/κ) e^{-γ(H - t_y)} e^{-γ_ν a(x(η)² - 4)}`;
* `native_far_common` (**`nativesectorv4:far-common`**): for `η ≥ H`, with
  `𝔑(η, y) = e^{b₀(x(η)² - x(y)²)}G(η, y)` and `4a ≤ γP`,
  `|𝔑(η, y)| ≤ √(2016 C_tr Z P) e^{-γP/4} e^{-a(x(η)² - 4)/16}`.
-/
import ThermoBlowup.SectorGreen7

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.SectorGreen

namespace Native

open Robin

variable (N : Native)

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

lemma Cut.ty_le (hc : N.Cut Z) {y : ℝ} (hy : y ≤ Z) : N.ty y ≤ N.H := by
  have := hc.ZH; have := hc.hZh; have := le_abs_self N.h
  unfold ty; exact max_le (by linarith) (by linarith)

lemma h_le_ty (y : ℝ) : N.h ≤ N.ty y := le_max_left _ _

lemma y_le_ty (y : ℝ) : y ≤ N.ty y := le_max_right _ _

lemma mE_prob (Z : ℝ) : (N.prob Z).mE = 1 / 6 := by
  show min (2 / 3 : ℝ) (1 / 6) = 1 / 6
  norm_num

/-- **The anchored trace** (`nativesectorv4:anchored-trace`) for the operator of the theorem. -/
theorem native_anchored_trace (hc : N.Cut Z) {v : (N.prob Z).S.H} (hv : v ∈ (N.prob Z).S.V)
    {t : ℝ} (ht : -Z ≤ t) (htH : t ≤ N.H) :
    ‖rep v t‖ ^ 2 ≤ N.Ctr * ell0 N.h t * (‖dw v‖ ^ 2 + ‖fn v‖ ^ 2) :=
  anchored_trace hv hc.Lh hc.hH N.hch (fun _ hr => W₀_ge_ch hr) ht htH

/-- **The core bound**: `|G(η, y)| ≤ 6 C_tr √(ℓ(η)ℓ(y))` on `[-Z, H]²`. -/
theorem native_core (hc : N.Cut Z) {η y : ℝ} (hη : -Z ≤ η) (hηH : η ≤ N.H) (hy : -Z ≤ y)
    (hyH : y ≤ N.H) : ‖N.green Z η y‖ ≤ 6 * N.Ctr * √(ell0 N.h η * ell0 N.h y) := by
  have := (N.prob Z).kernel_core hc.Lh hc.hH N.hch (fun _ hr => W₀_ge_ch hr) hη hηH hy hyH
  rw [mE_prob] at this
  unfold green Ctr
  calc ‖(N.prob Z).kernel η y‖ ≤ (6 + 4 / N.ch) * √(ell0 N.h η * ell0 N.h y) / (1 / 6) := this
    _ = _ := by ring

/-- `|g_y(y)| ≤ 6 C_tr ℓ(y)`. -/
lemma green_at (hc : N.Cut Z) {y : ℝ} (hy : -Z ≤ y) (hyH : y ≤ N.H) :
    ‖rep (((N.prob Z).green y : (N.prob Z).S.V) : (N.prob Z).S.H) y‖ ≤ 6 * N.Ctr * ell0 N.h y := by
  have := ((N.prob Z).green_energy hc.Lh hc.hH N.hch (fun _ hr => W₀_ge_ch hr) hy hyH).1
  rw [mE_prob] at this
  unfold Ctr
  calc _ ≤ (6 + 4 / N.ch) * ell0 N.h y / (1 / 6) := this
    _ = _ := by ring

/-- The weighted Green element `e^{φ_y^X} g_y`. -/
noncomputable def wgreen (Z y X : ℝ) (hX : 2 ≤ X) (hty : N.ty y ≤ N.H) : (N.prob Z).S.H :=
  mulH ((N.paperWeight y X hX hty).expMult (N.prob Z).S.L 1 zero_le_one)
    (((N.prob Z).green y : (N.prob Z).S.V) : (N.prob Z).S.H)

lemma wgreen_mem {y X : ℝ} (hX : 2 ≤ X) (hty : N.ty y ≤ N.H) :
    N.wgreen Z y X hX hty ∈ (N.prob Z).S.V :=
  mulH_mem _ ((N.prob Z).green y).2

lemma rep_wgreen {y X : ℝ} (hX : 2 ≤ X) (hty : N.ty y ≤ N.H) {η : ℝ} (hη : -Z ≤ η) :
    rep (N.wgreen Z y X hX hty) η =
      (Real.exp (N.phi y X η) : ℂ) * conj (N.green Z η y) := by
  rw [wgreen, rep_mulH _ ((N.prob Z).green y).2 hη]
  simp only [Weight.expMult, paperWeight, one_mul, green, Problem.kernel, Complex.conj_conj]

/-- **The weighted energy** (`nativesectorv4:weighted-energy`) for every truncation `X ≥ 2`
of the paper weight: `‖v'‖² + ∫W₀|v|² ≤ 1008 C_tr ℓ(y)` for `v = e^{φ_y^X}G(·, y)`. -/
theorem native_weighted_energy (hc : N.Cut Z) {y X : ℝ} (hX : 2 ≤ X) (hy : -Z ≤ y)
    (hyZ : y ≤ Z) :
    ‖dw (N.wgreen Z y X hX (hc.ty_le hyZ))‖ ^ 2 + ‖fn (N.wgreen Z y X hX (hc.ty_le hyZ))‖ ^ 2 ≤
      1008 * N.Ctr * ell0 N.h y := by
  have hty := hc.ty_le hyZ
  have hyH : y ≤ N.H := hyZ.trans hc.ZH
  have hφL : N.phi y X (N.prob Z).S.L = 0 :=
    N.phi_low hX hty ((hc.Lh).trans (h_le_ty y))
  have hφy : N.phi y X y = 0 := N.phi_low hX hty (y_le_ty y)
  have hw := (N.prob Z).weighted_energy (y := y) hy (N.paperWeight y X hX hty) hφL hφy
    (δ := 1 / 144) (fun t => N.paper_condition (h_le_ty y) t)
  have hg := green_at hc hy hyH
  change N.ω.re / 16 * ‖dw (N.wgreen Z y X hX hty)‖ ^ 2 +
    1 / 144 * ‖fn (N.wgreen Z y X hX hty)‖ ^ 2 +
    N.cθ * N.κ * ‖bv (N.wgreen Z y X hX hty)‖ ^ 2 ≤ _ at hw
  have h1 := N.omega_re
  have h2 : 0 ≤ N.cθ * N.κ * ‖bv (N.wgreen Z y X hX hty)‖ ^ 2 := by
    have := N.hcθ; have := N.κ_pos; positivity
  have h3 : 1 / 24 * ‖dw (N.wgreen Z y X hX hty)‖ ^ 2 ≤
      N.ω.re / 16 * ‖dw (N.wgreen Z y X hX hty)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h4 : 0 ≤ ‖dw (N.wgreen Z y X hX hty)‖ ^ 2 := sq_nonneg _
  have h5 : 0 ≤ ‖fn (N.wgreen Z y X hX hty)‖ ^ 2 := sq_nonneg _
  linarith

/-- **The hot-barrier decay**: `|G(η, y)| ≤ C_tr √(1008 ℓ(y)) e^{-γ(η - t_y)}` on `[t_y, H]`. -/
theorem native_hot (hc : N.Cut Z) {y η : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z) (hη1 : N.ty y ≤ η)
    (hη2 : η ≤ N.H) :
    ‖N.green Z η y‖ ≤ N.Ctr * √(1008 * ell0 N.h y) * Real.exp (-(N.γ * (η - N.ty y))) := by
  have hty := hc.ty_le hyZ
  have hX : (2 : ℝ) ≤ 2 := le_rfl
  have hηL : -Z ≤ η := (hc.Lh.trans (h_le_ty y)).trans hη1
  have hE := native_weighted_energy hc hX hy hyZ
  have htr := native_anchored_trace hc (wgreen_mem (Z := Z) hX hty) hηL hη2
  rw [rep_wgreen hX hty hηL, N.paperWeight_eq_hot hX hη1 hη2, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at htr
  have hl : ell0 N.h η = 1 := by
    unfold ell0; rw [max_eq_right (by linarith [h_le_ty (N := N) y])]; ring
  rw [hl, mul_one] at htr
  have hC := N.Ctr_pos
  have hly := one_le_ell0 N.h y
  -- `e^{2γ(η-t_y)}|G|² ≤ C_tr² 1008 ℓ(y)`
  have e : (N.Ctr * √(1008 * ell0 N.h y)) ^ 2 = N.Ctr ^ 2 * (1008 * ell0 N.h y) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have h1 : (Real.exp (N.γ * (η - N.ty y)) * ‖N.green Z η y‖) ^ 2 ≤
      (N.Ctr * √(1008 * ell0 N.h y)) ^ 2 := by
    rw [e]
    calc _ ≤ N.Ctr * (‖dw (N.wgreen Z y 2 hX hty)‖ ^ 2 + ‖fn (N.wgreen Z y 2 hX hty)‖ ^ 2) := htr
      _ ≤ N.Ctr * (1008 * N.Ctr * ell0 N.h y) := mul_le_mul_of_nonneg_left hE hC.le
      _ = N.Ctr ^ 2 * (1008 * ell0 N.h y) := by ring
  have h2 := (sq_le_sq₀ (by positivity) (mul_nonneg hC.le (Real.sqrt_nonneg _))).mp h1
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

lemma ηX_xx (η : ℝ) : N.ηX (N.xx η) = η := by
  unfold ηX xx; field_simp [N.hP.ne']; ring

lemma two_le_xx {η : ℝ} (hη : N.H ≤ η) : 2 ≤ N.xx η := by
  have := N.xx_mono hη
  have h2 : N.xx N.H = 2 := by unfold xx H; field_simp [N.hP.ne']; ring
  linarith

/-- **The far bound** (`nativesectorv4:far-native`): for `η ≥ H`,
`|G(η, y)| ≤ √(2016 C_tr ℓ(y)/κ) e^{-γ(H - t_y)} e^{-γ_ν a(x(η)² - 4)}`. -/
theorem native_far (hc : N.Cut Z) {y η : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z) (hη : N.H ≤ η) :
    ‖N.green Z η y‖ ≤ √(2016 * N.Ctr * ell0 N.h y / N.κ) *
      Real.exp (-(N.γ * (N.H - N.ty y))) * Real.exp (-(N.γν * N.a * (N.xx η ^ 2 - 4))) := by
  have hty := hc.ty_le hyZ
  have hX : 2 ≤ N.xx η := N.two_le_xx hη
  have hηL : -Z ≤ η := by have := hc.ZH; have := hc.Z_pos; linarith
  have hE := native_weighted_energy hc hX hy hyZ
  have htr := trace_far (wgreen_mem (Z := Z) hX hty) hηL
  have hφ : N.phi y (N.xx η) η = N.γ * (N.H - N.ty y) + N.γν * N.a * (N.xx η ^ 2 - 4) :=
    N.paperWeight_eq_far hty hη (by rw [ηX_xx])
  rw [rep_wgreen hX hty hηL, hφ, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at htr
  have hκ : √(N.prob Z).S.κ₀ = N.κ := by
    show √(N.κ ^ 2) = N.κ
    rw [Real.sqrt_sq N.κ_pos.le]
  rw [hκ] at htr
  have hk := N.κ_pos
  have hC := N.Ctr_pos
  have hly := one_le_ell0 N.h y
  set A := N.γ * (N.H - N.ty y) + N.γν * N.a * (N.xx η ^ 2 - 4) with hA
  have hpos : 0 ≤ 2016 * N.Ctr * ell0 N.h y / N.κ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (by linarith)) hk.le
  have h1 : (Real.exp A * ‖N.green Z η y‖) ^ 2 ≤ (√(2016 * N.Ctr * ell0 N.h y / N.κ)) ^ 2 := by
    rw [Real.sq_sqrt hpos]
    calc _ ≤ 2 / N.κ * (‖fn (N.wgreen Z y (N.xx η) hX hty)‖ ^ 2 +
          ‖dw (N.wgreen Z y (N.xx η) hX hty)‖ ^ 2) := htr
      _ ≤ 2 / N.κ * (1008 * N.Ctr * ell0 N.h y) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) hk.le)
      _ = 2016 * N.Ctr * ell0 N.h y / N.κ := by ring
  have h2 := (sq_le_sq₀ (by positivity) (by positivity)).mp h1
  have e : Real.exp (-(N.γ * (N.H - N.ty y))) * Real.exp (-(N.γν * N.a * (N.xx η ^ 2 - 4))) =
      (Real.exp A)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg, hA]; ring_nf
  rw [mul_assoc, e, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- The Gaussian exponents: `b₀(x² - x_y²) - γ_ν a(x² - 4) ≤ a - a(x² - 4)/16` for `x ≥ 2`. -/
lemma gauss_exponent {xη xy : ℝ} (hx : 2 ≤ xη) :
    N.b₀ * (xη ^ 2 - xy ^ 2) - N.γν * N.a * (xη ^ 2 - 4) ≤ N.a - N.a * (xη ^ 2 - 4) / 16 := by
  have hν := N.ν_pos; have hν1 := N.hν1; have hν2 := N.hν2; have ha := N.ha
  have hd : 0 ≤ xη ^ 2 - 4 := by nlinarith
  have e1 : N.b₀ - N.γν * N.a = N.a * (1 - 3 * N.ν) / (16 * N.ν) := by
    unfold b₀ γν; field_simp; ring
  have e2 : N.a * (1 - 3 * N.ν) / (16 * N.ν) ≤ -(N.a / 16) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have e3 : 4 * N.b₀ ≤ N.a := by
    unfold b₀; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have e4 : 0 ≤ N.b₀ := by unfold b₀; apply div_nonneg <;> nlinarith
  have e5 : N.b₀ * (xη ^ 2 - xy ^ 2) - N.γν * N.a * (xη ^ 2 - 4) =
      (N.b₀ - N.γν * N.a) * (xη ^ 2 - 4) + 4 * N.b₀ - N.b₀ * xy ^ 2 := by ring
  have e6 : (N.b₀ - N.γν * N.a) * (xη ^ 2 - 4) ≤ -(N.a / 16) * (xη ^ 2 - 4) := by
    rw [e1]; exact mul_le_mul_of_nonneg_right e2 hd
  have e7 : 0 ≤ N.b₀ * xy ^ 2 := mul_nonneg e4 (sq_nonneg _)
  rw [e5]; nlinarith

lemma κ_ge : 2 / N.P ≤ N.κ := by
  unfold κ
  apply div_le_div_of_nonneg_right _ N.hP.le
  have := N.R_ge
  calc (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ √N.R := Real.sqrt_le_sqrt this

/-- **The far bound for the common-weight kernel** (`nativesectorv4:far-common`): for `η ≥ H`
and `4a ≤ γP`, `|𝔑(η, y)| ≤ √(2016 C_tr Z P) e^{-γP/4} e^{-a(x(η)² - 4)/16}`. -/
theorem native_far_common (hc : N.Cut Z) (haP : 4 * N.a ≤ N.γ * N.P) {y η : ℝ} (hy : -Z ≤ y)
    (hyZ : y ≤ Z) (hη : N.H ≤ η) :
    ‖N.frak Z η y‖ ≤ √(2016 * N.Ctr * Z * N.P) * Real.exp (-(N.γ * N.P / 4)) *
      Real.exp (-(N.a * (N.xx η ^ 2 - 4) / 16)) := by
  have hfar := native_far hc hy hyZ hη
  rw [norm_frak]
  have hC := N.Ctr_pos
  have hk := N.κ_pos
  have hP := N.hP
  have hly := one_le_ell0 N.h y
  -- the square-root factor
  have hs : √(2016 * N.Ctr * ell0 N.h y / N.κ) ≤ √(2016 * N.Ctr * Z * N.P) := by
    apply Real.sqrt_le_sqrt
    have h1 : ell0 N.h y ≤ 2 * Z := hc.ell_le hy
    have h2 : 1 / N.κ ≤ N.P / 2 := by
      rw [div_le_iff₀ hk]
      have := N.κ_ge
      have : 2 ≤ N.κ * N.P := by rwa [div_le_iff₀ hP] at this
      linarith
    calc 2016 * N.Ctr * ell0 N.h y / N.κ = 2016 * N.Ctr * ell0 N.h y * (1 / N.κ) := by ring
      _ ≤ 2016 * N.Ctr * (2 * Z) * (N.P / 2) := by
          have hZ := hc.Z_pos
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by nlinarith)) h2
            (div_nonneg zero_le_one hk.le) (by nlinarith)
      _ = 2016 * N.Ctr * Z * N.P := by ring
  -- the exponents
  have hHt : N.P / 2 ≤ N.H - N.ty y := by
    have := hc.hZP; have := neg_abs_le N.c₀; have := hc.hZh; have := le_abs_self N.h
    unfold H ty; have : max N.h y ≤ Z := max_le (by linarith) hyZ
    linarith
  have hx := N.two_le_xx hη
  have hg := gauss_exponent (N := N) (xy := N.xx y) hx
  have hγ := N.γ_pos
  have hexp : N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2) + (-(N.γ * (N.H - N.ty y))) +
      (-(N.γν * N.a * (N.xx η ^ 2 - 4))) ≤
      (-(N.γ * N.P / 4)) + (-(N.a * (N.xx η ^ 2 - 4) / 16)) := by
    have : N.γ * (N.P / 2) ≤ N.γ * (N.H - N.ty y) := mul_le_mul_of_nonneg_left hHt hγ.le
    nlinarith
  calc Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) * ‖N.green Z η y‖
      ≤ Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) *
        (√(2016 * N.Ctr * ell0 N.h y / N.κ) * Real.exp (-(N.γ * (N.H - N.ty y))) *
          Real.exp (-(N.γν * N.a * (N.xx η ^ 2 - 4)))) :=
        mul_le_mul_of_nonneg_left hfar (Real.exp_pos _).le
    _ = √(2016 * N.Ctr * ell0 N.h y / N.κ) * Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2) +
          (-(N.γ * (N.H - N.ty y))) + (-(N.γν * N.a * (N.xx η ^ 2 - 4)))) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ √(2016 * N.Ctr * Z * N.P) * Real.exp ((-(N.γ * N.P / 4)) +
          (-(N.a * (N.xx η ^ 2 - 4) / 16))) :=
        mul_le_mul hs (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.exp_add]; ring

end Native

end ThermoBlowup.SectorGreen
