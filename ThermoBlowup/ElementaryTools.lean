/-
# The four elementary tools (Section `uc8:tools`) and related comparison lemmas

Notation of the paper: `A_d = d ∂² - a x ∂`, `m_d = e^{-a x²/(2d)}`, so that
`(λ' + c - A_d) y = -d y'' + a x y' + (λ' + c) y = odeOp d (a·x) (λ' + c) y`.

Formalized here:
* **Lemma `uc8:coldcomp`** (cold comparison), parts (a) (both bounds) and (b);
* **Lemma `uc8:hotmax`** (polynomial maximum principle on a half-line);
* **Lemma `rc9:hotmaxeps`** (maximum principle with an exponential tolerance);
* **Lemma `uc8:strip` (b)** (decay on the strip);
* **Lemma `rc9:fuelid`** (an exact identity);
* the convexity step of **Lemma `hotstripv5:absorption`**.
-/
import ThermoBlowup.ODEComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Real Set Filter Topology

namespace ThermoBlowup

/-- The Gaussian weight `m_d(x) = exp(-a x²/(2d))`. -/
noncomputable def gaussW (a d x : ℝ) : ℝ := exp (-(a * x ^ 2) / (2 * d))

lemma gaussW_pos (a d x : ℝ) : 0 < gaussW a d x := exp_pos _

lemma gaussW_rpow (a d x θ : ℝ) : gaussW a d x ^ θ = exp (-(θ * a * x ^ 2) / (2 * d)) := by
  unfold gaussW
  rw [← exp_mul]
  ring_nf

/-! ### The barrier `exp(c x²)` -/

/-- `expSq c x = exp(c x²)`. -/
noncomputable def expSq (c x : ℝ) : ℝ := exp (c * x ^ 2)

lemma expSq_pos (c x : ℝ) : 0 < expSq c x := exp_pos _

lemma hasDerivAt_expSq (c x : ℝ) : HasDerivAt (expSq c) (2 * c * x * expSq c x) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul c).exp
  unfold expSq
  convert h using 1
  norm_num
  ring

lemma deriv_expSq (c : ℝ) : deriv (expSq c) = fun x => 2 * c * x * expSq c x :=
  funext fun x => (hasDerivAt_expSq c x).deriv

lemma differentiable_expSq (c : ℝ) : Differentiable ℝ (expSq c) := fun x =>
  (hasDerivAt_expSq c x).differentiableAt

lemma hasDerivAt_deriv_expSq (c x : ℝ) :
    HasDerivAt (deriv (expSq c)) ((2 * c + 4 * c ^ 2 * x ^ 2) * expSq c x) x := by
  rw [deriv_expSq]
  have h := ((hasDerivAt_id' x).const_mul (2 * c)).fun_mul (hasDerivAt_expSq c x)
  convert h using 1
  ring

lemma odeOp_expSq (d : ℝ) (b κ : ℝ → ℝ) (c x : ℝ) :
    odeOp d b κ (expSq c) x =
      expSq c x * (κ x - 2 * c * d - 4 * c ^ 2 * d * x ^ 2 + 2 * c * x * b x) := by
  unfold odeOp
  rw [(hasDerivAt_deriv_expSq c x).deriv, deriv_expSq]
  ring

/-! ### Lemma `uc8:coldcomp` -/

/-- **Lemma `uc8:coldcomp` (a), first bound.** Let `d > 0`, `x_c > 0`, `0 < θ ≤ 1`,
`κ₀ = λ' - θa > 0`, and let `y` (with `y'(0) = 0`) solve `(λ' - A_d) y = g` on `[0, x_c]` with
`|g| ≤ G`. Then for `0 ≤ x ≤ x_c`
`|y(x)| ≤ (m_d(x_c)/m_d(x))^θ |y(x_c)| + G/(κ₀ m_d(x)^θ)`. -/
theorem coldcomp_a {d a xc lam θ G : ℝ} {y g : ℝ → ℝ} {U : Set ℝ} (hd : 0 < d) (ha : 0 < a)
    (hxc : 0 < xc) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hκ₀ : 0 < lam - θ * a)
    (hU : IsOpen U) (hIU : Icc 0 xc ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : ∀ x ∈ Icc 0 xc, DifferentiableAt ℝ (deriv y) x)
    (hneu : deriv y 0 = 0)
    (hode : ∀ x ∈ Icc 0 xc, odeOp d (fun x => a * x) (fun _ => lam) y x = g x)
    (hG : ∀ x ∈ Icc 0 xc, |g x| ≤ G) :
    ∀ x ∈ Icc 0 xc, |y x| ≤
      (gaussW a d xc / gaussW a d x) ^ θ * |y xc| + G / ((lam - θ * a) * gaussW a d x ^ θ) := by
  set κ₀ := lam - θ * a with hκ₀def
  set c := θ * a / (2 * d) with hc
  have hc0 : 0 ≤ c := by positivity
  have hG0 : 0 ≤ G := le_trans (abs_nonneg _) (hG 0 ⟨le_rfl, hxc.le⟩)
  have hlam : 0 < lam := by nlinarith
  set C := |y xc| / expSq c xc + G / κ₀ with hC
  have hC0 : 0 ≤ C :=
    add_nonneg (div_nonneg (abs_nonneg _) (expSq_pos c xc).le) (div_nonneg hG0 hκ₀.le)
  have hcmp := interval_comparison_neumann (α := 0) (β := xc) (d := d) (b := fun x => a * x)
    (κ := fun _ => lam) (y := y) (Ω := fun x => C * expSq c x) hxc hd.le hU hIU hy1
    (fun x hx => hy2 x (Ico_subset_Icc_self hx))
    (fun x _ => ((differentiable_expSq c) x).const_mul C)
    (fun x _ => by
      have hev : deriv (fun x => C * expSq c x) = fun x => C * (2 * c * x * expSq c x) := by
        funext z; exact ((hasDerivAt_expSq c z).const_mul C).deriv
      rw [hev]
      exact ((((hasDerivAt_id' x).const_mul (2 * c)).fun_mul
        (hasDerivAt_expSq c x)).const_mul C).differentiableAt)
    (fun _ _ => hlam) ?_ hneu ?_ ?_
  · intro x hx
    have h := hcmp x hx
    -- rewrite `C exp(c x²)` in terms of `m_d`
    have e0 : ∀ z, gaussW a d z ^ θ = (expSq c z)⁻¹ := by
      intro z
      rw [gaussW_rpow]
      unfold expSq
      rw [← exp_neg]
      congr 1
      rw [hc]; field_simp
    have e1 : (gaussW a d xc / gaussW a d x) ^ θ = expSq c x / expSq c xc := by
      rw [div_rpow (gaussW_pos _ _ _).le (gaussW_pos _ _ _).le, e0, e0]
      have := expSq_pos c x
      have := expSq_pos c xc
      field_simp
    have e2 : G / (κ₀ * gaussW a d x ^ θ) = G / κ₀ * expSq c x := by
      rw [e0]
      have := expSq_pos c x
      field_simp
    rw [e1, e2]
    calc |y x| ≤ C * expSq c x := h
      _ = expSq c x / expSq c xc * |y xc| + G / κ₀ * expSq c x := by
        rw [hC]
        have := expSq_pos c xc
        field_simp
  · intro x hx
    have hU' : x ∈ U := hIU (Ico_subset_Icc_self hx)
    rw [odeOp_const_mul hU hU' (fun z _ => (differentiable_expSq c) z)
      (hasDerivAt_deriv_expSq c x).differentiableAt, odeOp_expSq, hode x (Ico_subset_Icc_self hx)]
    have hgx := hG x (Ico_subset_Icc_self hx)
    -- `exp(c x²) (λ' - θa + θ(1-θ)a²x²/d) ≥ κ₀ exp(c x²) ≥ κ₀`
    have hE1 : 1 ≤ expSq c x := by
      unfold expSq; exact one_le_exp (by positivity)
    have hbr : κ₀ ≤ lam - 2 * c * d - 4 * c ^ 2 * d * x ^ 2 + 2 * c * x * (a * x) := by
      have e : lam - 2 * c * d - 4 * c ^ 2 * d * x ^ 2 + 2 * c * x * (a * x) =
          κ₀ + θ * (1 - θ) * a ^ 2 * x ^ 2 / d := by
        rw [hc, hκ₀def]; field_simp; ring
      rw [e]
      have : 0 ≤ θ * (1 - θ) * a ^ 2 * x ^ 2 / d := by
        apply div_nonneg _ hd.le
        have : 0 ≤ 1 - θ := by linarith
        positivity
      linarith
    have h1 : C * κ₀ ≤ C * (lam - 2 * c * d - 4 * c ^ 2 * d * x ^ 2 + 2 * c * x * (a * x)) :=
      mul_le_mul_of_nonneg_left hbr hC0
    have h2 : G ≤ C * κ₀ := by
      rw [hC, add_mul, div_mul_cancel₀ _ hκ₀.ne']
      have : 0 ≤ |y xc| / expSq c xc * κ₀ :=
        mul_nonneg (div_nonneg (abs_nonneg _) (expSq_pos c xc).le) hκ₀.le
      linarith
    have h3 : C * (lam - 2 * c * d - 4 * c ^ 2 * d * x ^ 2 + 2 * c * x * (a * x)) ≤
        C * (expSq c x * (lam - 2 * c * d - 4 * c ^ 2 * d * x ^ 2 + 2 * c * x * (a * x))) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      have hpos : 0 ≤ lam - 2 * c * d - 4 * c ^ 2 * d * x ^ 2 + 2 * c * x * (a * x) := by
        linarith
      nlinarith
    linarith
  · show deriv (fun x => C * expSq c x) 0 = 0
    rw [((hasDerivAt_expSq c 0).const_mul C).deriv]
    ring
  · show |y xc| ≤ C * expSq c xc
    rw [hC, add_mul, div_mul_cancel₀ _ (expSq_pos c xc).ne']
    have : 0 ≤ G / κ₀ * expSq c xc := mul_nonneg (div_nonneg hG0 hκ₀.le) (expSq_pos c xc).le
    linarith

lemma hasDerivAt_gaussW (a d x : ℝ) :
    HasDerivAt (gaussW a d) (-(a * x / d) * gaussW a d x) x := by
  have h := (((hasDerivAt_pow 2 x).const_mul a).fun_neg.div_const (2 * d)).exp
  unfold gaussW
  convert h using 1
  by_cases hd : d = 0
  · simp [hd]
  · field_simp
    ring

lemma gaussW_le_one {a d x : ℝ} (ha : 0 ≤ a) (hd : 0 < d) : gaussW a d x ≤ 1 := by
  unfold gaussW
  apply exp_le_one_iff.mpr
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have : 0 ≤ a * x ^ 2 := by positivity
  linarith

/-- **Lemma `uc8:coldcomp` (a), derivative bound.** Under the hypotheses of `coldcomp_a` and
`x_c ≤ 1`:
`|y'(x_c)| ≤ (λ'/d) m_d(x_c)^{θ-1} |y(x_c)| + (1 + λ'/κ₀) G/(d m_d(x_c))`. -/
theorem coldcomp_a_deriv {d a xc lam θ G : ℝ} {y g : ℝ → ℝ} {U : Set ℝ} (hd : 0 < d)
    (ha : 0 < a) (hxc : 0 < xc) (hxc1 : xc ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hκ₀ : 0 < lam - θ * a) (hU : IsOpen U) (hIU : Icc 0 xc ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : ∀ x ∈ Icc 0 xc, DifferentiableAt ℝ (deriv y) x)
    (hneu : deriv y 0 = 0)
    (hode : ∀ x ∈ Icc 0 xc, odeOp d (fun x => a * x) (fun _ => lam) y x = g x)
    (hG : ∀ x ∈ Icc 0 xc, |g x| ≤ G) :
    |deriv y xc| ≤ lam / d * gaussW a d xc ^ (θ - 1) * |y xc| +
      (1 + lam / (lam - θ * a)) * G / (d * gaussW a d xc) := by
  have hfirst := coldcomp_a hd ha hxc hθ0 hθ1 hκ₀ hU hIU hy1 hy2 hneu hode hG
  set κ₀ := lam - θ * a with hκ₀def
  set m := gaussW a d with hm
  have hG0 : 0 ≤ G := le_trans (abs_nonneg _) (hG 0 ⟨le_rfl, hxc.le⟩)
  have hlam : 0 < lam := by nlinarith
  -- the flux `Φ = d m y'` and its derivative `m (λ' y - g)`
  set Φ : ℝ → ℝ := fun x => d * m x * deriv y x with hΦ
  have hΦd : ∀ x ∈ Icc 0 xc, HasDerivAt Φ (m x * (lam * y x - g x)) x := by
    intro x hx
    have h1 := ((hasDerivAt_gaussW a d x).const_mul d).fun_mul (hy2 x hx).hasDerivAt
    have hox := hode x hx
    unfold odeOp at hox
    beta_reduce at hox
    have e0 : d * (-(a * x / d) * gaussW a d x) = -(a * x) * gaussW a d x := by
      field_simp
    have e : d * (-(a * x / d) * gaussW a d x) * deriv y x + d * gaussW a d x * deriv (deriv y) x =
        gaussW a d x * (lam * y x - g x) := by
      rw [e0]
      linear_combination (-(gaussW a d x)) * hox
    rw [← e]
    exact h1
  -- the bound `|Φ'| ≤ K`
  set K := lam * (m xc ^ θ * |y xc| + G / κ₀) + G with hK
  have hbound : ∀ x ∈ Ico 0 xc, ‖m x * (lam * y x - g x)‖ ≤ K := by
    intro x hx
    have hxI : x ∈ Icc 0 xc := Ico_subset_Icc_self hx
    have hmx : 0 < m x := gaussW_pos _ _ _
    have hm1 : m x ≤ 1 := gaussW_le_one ha.le hd
    have hmxc : 0 < m xc := gaussW_pos _ _ _
    -- `m |y| ≤ m(x_c)^θ |y(x_c)| + G/κ₀`
    have hy := hfirst x hxI
    have hpow : m x ^ (1 - θ) ≤ 1 := rpow_le_one hmx.le hm1 (by linarith)
    have hmy : m x * |y x| ≤ m xc ^ θ * |y xc| + G / κ₀ := by
      have e1 : m x * ((m xc / m x) ^ θ * |y xc|) = m xc ^ θ * |y xc| * m x ^ (1 - θ) := by
        rw [div_rpow hmxc.le hmx.le, rpow_sub hmx, rpow_one]
        have : 0 < m x ^ θ := rpow_pos_of_pos hmx θ
        field_simp
      have e2 : m x * (G / (κ₀ * m x ^ θ)) = G / κ₀ * m x ^ (1 - θ) := by
        rw [rpow_sub hmx, rpow_one]
        have : 0 < m x ^ θ := rpow_pos_of_pos hmx θ
        field_simp
      have h1 : m x * |y x| ≤ m x * ((m xc / m x) ^ θ * |y xc| + G / (κ₀ * m x ^ θ)) :=
        mul_le_mul_of_nonneg_left hy hmx.le
      rw [mul_add, e1, e2] at h1
      have h2 : 0 ≤ m xc ^ θ * |y xc| := mul_nonneg (rpow_nonneg hmxc.le _) (abs_nonneg _)
      have h3 : 0 ≤ G / κ₀ := div_nonneg hG0 hκ₀.le
      nlinarith [mul_le_mul_of_nonneg_left hpow h2, mul_le_mul_of_nonneg_left hpow h3]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hmx]
    have hgx := hG x hxI
    calc m x * |lam * y x - g x| ≤ m x * (lam * |y x| + G) := by
          apply mul_le_mul_of_nonneg_left _ hmx.le
          calc |lam * y x - g x| ≤ |lam * y x| + |g x| := abs_sub _ _
            _ = lam * |y x| + |g x| := by rw [abs_mul, abs_of_pos hlam]
            _ ≤ lam * |y x| + G := by linarith
      _ = lam * (m x * |y x|) + m x * G := by ring
      _ ≤ lam * (m xc ^ θ * |y xc| + G / κ₀) + 1 * G := by
          apply add_le_add (mul_le_mul_of_nonneg_left hmy hlam.le)
          exact mul_le_mul_of_nonneg_right hm1 hG0
      _ = K := by rw [hK]; ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := Φ)
    (fun x hx => (hΦd x hx).hasDerivWithinAt) hbound xc ⟨hxc.le, le_rfl⟩
  have hΦ0 : Φ 0 = 0 := by simp [hΦ, hneu]
  rw [hΦ0, sub_zero, Real.norm_eq_abs] at hmv
  have hK0 : 0 ≤ K := by
    have : 0 ≤ m xc ^ θ * |y xc| := mul_nonneg (rpow_nonneg (gaussW_pos _ _ _).le _) (abs_nonneg _)
    have : 0 ≤ G / κ₀ := div_nonneg hG0 hκ₀.le
    positivity
  have hle : |Φ xc| ≤ K := le_trans hmv (by nlinarith)
  have hmxc : 0 < m xc := gaussW_pos _ _ _
  have hΦxc : |Φ xc| = d * m xc * |deriv y xc| := by
    simp only [hΦ]
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hmxc]
  rw [hΦxc] at hle
  have hdm : 0 < d * m xc := mul_pos hd hmxc
  have hfinal : |deriv y xc| ≤ K / (d * m xc) := by
    rw [le_div_iff₀ hdm]; linarith
  refine le_trans hfinal (le_of_eq ?_)
  rw [hK, rpow_sub_one hmxc.ne']
  field_simp
  ring

/-- **Lemma `uc8:coldcomp` (b).** If `Θ ≥ max(1, λ'/a)` and `y(x_c) > 0`, then
`y(x) ≥ (m_d(x_c)/m_d(x))^Θ y(x_c) - G/λ'` on `[0, x_c]`. -/
theorem coldcomp_b {d a xc lam Θ G : ℝ} {y g : ℝ → ℝ} {U : Set ℝ} (hd : 0 < d) (ha : 0 < a)
    (hxc : 0 < xc) (hlam : 0 < lam) (hΘ1 : 1 ≤ Θ) (hΘ2 : lam / a ≤ Θ)
    (hU : IsOpen U) (hIU : Icc 0 xc ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : ∀ x ∈ Icc 0 xc, DifferentiableAt ℝ (deriv y) x)
    (hneu : deriv y 0 = 0) (hpos : 0 < y xc)
    (hode : ∀ x ∈ Icc 0 xc, odeOp d (fun x => a * x) (fun _ => lam) y x = g x)
    (hG : ∀ x ∈ Icc 0 xc, |g x| ≤ G) :
    ∀ x ∈ Icc 0 xc, (gaussW a d xc / gaussW a d x) ^ Θ * y xc - G / lam ≤ y x := by
  set c := Θ * a / (2 * d) with hc
  set K := y xc / expSq c xc with hKdef
  have hK0 : 0 < K := div_pos hpos (expSq_pos c xc)
  have hE : ∀ z ∈ U, DifferentiableAt ℝ (expSq c) z := fun z _ => differentiable_expSq c z
  -- `Y = (y - K ω) + G/λ'`
  set Y₀ : ℝ → ℝ := fun z => y z - K * expSq c z with hY₀
  set Y : ℝ → ℝ := fun z => Y₀ z + G / lam with hY
  have hY₀d : ∀ z ∈ U, DifferentiableAt ℝ Y₀ z := fun z hz =>
    (hy1 z hz).sub ((hE z hz).const_mul K)
  have hY0 : 0 ∈ U := hIU ⟨le_rfl, hxc.le⟩
  have hevY : deriv Y =ᶠ[𝓝 0] fun z => deriv y z - K * deriv (expSq c) z := by
    filter_upwards [hU.mem_nhds hY0] with z hz
    exact (((hy1 z hz).hasDerivAt.sub ((hE z hz).hasDerivAt.const_mul K)).add_const _).deriv
  have hmin := ode_min_principle_neumann (α := 0) (β := xc) (d := d) (b := fun x => a * x)
    (κ := fun _ => lam) (Y := Y) hxc hd.le
    (fun z hz => ((hY₀d z (hIU hz)).add_const _).continuousAt.continuousWithinAt)
    (fun z hz => (hY₀d z (hIU (Ico_subset_Icc_self hz))).add_const _) ?_ ?_
    (fun _ _ => hlam) ?_ ?_
  · intro x hx
    have h := hmin x hx
    simp only [hY, hY₀] at h
    have e0 : ∀ z, gaussW a d z ^ Θ = (expSq c z)⁻¹ := by
      intro z
      rw [gaussW_rpow]
      unfold expSq
      rw [← exp_neg]
      congr 1
      rw [hc]; field_simp
    have e1 : (gaussW a d xc / gaussW a d x) ^ Θ = expSq c x / expSq c xc := by
      rw [div_rpow (gaussW_pos _ _ _).le (gaussW_pos _ _ _).le, e0, e0]
      have := expSq_pos c x
      have := expSq_pos c xc
      field_simp
    rw [e1]
    have : expSq c x / expSq c xc * y xc = K * expSq c x := by
      rw [hKdef]; field_simp
    rw [this]
    linarith
  · rw [hevY.differentiableAt_iff]
    exact (hy2 0 ⟨le_rfl, hxc.le⟩).sub ((hasDerivAt_deriv_expSq c 0).differentiableAt.const_mul K)
  · rw [hevY.eq_of_nhds, deriv_expSq, hneu]; ring
  · intro x hx
    have hxI : x ∈ Icc 0 xc := Ico_subset_Icc_self hx
    have hxU : x ∈ U := hIU hxI
    rw [show Y = fun z => Y₀ z + G / lam from rfl, odeOp_add_const hU hxU hY₀d,
      show Y₀ = fun z => y z - K * expSq c z from rfl,
      odeOp_sub_smul hU hxU hy1 hE (hy2 x hxI) (hasDerivAt_deriv_expSq c x).differentiableAt,
      odeOp_expSq, hode x hxI]
    have hgx := hG x hxI
    have hbr : lam - 2 * c * d - 4 * c ^ 2 * d * x ^ 2 + 2 * c * x * (a * x) ≤ 0 := by
      have e : lam - 2 * c * d - 4 * c ^ 2 * d * x ^ 2 + 2 * c * x * (a * x) =
          (lam - Θ * a) + Θ * (1 - Θ) * a ^ 2 * x ^ 2 / d := by
        rw [hc]; field_simp; ring
      rw [e]
      have h1 : lam - Θ * a ≤ 0 := by
        have := (div_le_iff₀ ha).mp hΘ2
        linarith
      have h2 : Θ * (1 - Θ) * a ^ 2 * x ^ 2 / d ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ hd.le
        have : Θ * (1 - Θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have : 0 ≤ a ^ 2 * x ^ 2 := by positivity
        nlinarith
      linarith
    have hEx := expSq_pos c x
    have : K * (expSq c x * (lam - 2 * c * d - 4 * c ^ 2 * d * x ^ 2 + 2 * c * x * (a * x))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hK0.le (mul_nonpos_of_nonneg_of_nonpos hEx.le hbr)
    have hlamG : lam * (G / lam) = G := by field_simp
    show 0 ≤ g x - K * (expSq c x * (lam - 2 * c * d - 4 * c ^ 2 * d * x ^ 2 +
      2 * c * x * (a * x))) + lam * (G / lam)
    rw [hlamG]
    linarith [neg_abs_le (g x)]
  · have h0 : 0 ≤ G / lam := div_nonneg (le_trans (abs_nonneg _) (hG 0 ⟨le_rfl, hxc.le⟩)) hlam.le
    show 0 ≤ y xc - y xc / expSq c xc * expSq c xc + G / lam
    rw [div_mul_cancel₀ _ (expSq_pos c xc).ne', sub_self, zero_add]
    exact h0

/-! ### Lemma `uc8:hotmax` -/

lemma hasDerivAt_onePlusRpow (k x : ℝ) (hx : -1 < x) :
    HasDerivAt (fun x => (1 + x) ^ k) (k * (1 + x) ^ (k - 1)) x := by
  have h := ((hasDerivAt_id' x).const_add 1).rpow_const (p := k)
    (Or.inl (by linarith : (1 + x) ≠ 0))
  convert h using 1
  ring

lemma odeOp_onePlusRpow (d : ℝ) (b κ : ℝ → ℝ) (k x : ℝ) (hx : -1 < x) :
    odeOp d b κ (fun z => (1 + z) ^ k) x =
      -d * (k * ((k - 1) * (1 + x) ^ (k - 1 - 1))) + b x * (k * (1 + x) ^ (k - 1)) +
        κ x * (1 + x) ^ k := by
  have hev : deriv (fun z => (1 + z) ^ k) =ᶠ[𝓝 x] fun z => k * (1 + z) ^ (k - 1) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (hasDerivAt_onePlusRpow k z hz).deriv
  have hd2 : deriv (deriv (fun z => (1 + z) ^ k)) x = k * ((k - 1) * (1 + x) ^ (k - 1 - 1)) := by
    rw [hev.deriv_eq]
    exact ((hasDerivAt_onePlusRpow (k - 1) x hx).const_mul k).deriv
  unfold odeOp
  rw [hd2, hev.eq_of_nhds]

/-- Polynomials are eventually dominated by `ε exp(c x²)`. -/
lemma eventually_poly_lt_expSq {C k₀ c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ x in atTop, C * (1 + x) ^ k₀ < ε * expSq c x := by
  have hlim : Tendsto (fun x : ℝ => x ^ |k₀| * exp (-c * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hc
  have hK : 0 < ε / ((|C| + 1) * 2 ^ |k₀|) := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds hK), eventually_ge_atTop 1] with x hx hx1
  have h0 : 0 < (1 + x) ^ k₀ := rpow_pos_of_pos (by linarith) _
  have h1 : (1 + x) ^ k₀ ≤ (1 + x) ^ |k₀| :=
    rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self k₀)
  have h2 : (1 + x) ^ |k₀| ≤ (2 * x) ^ |k₀| :=
    rpow_le_rpow (by linarith) (by linarith) (abs_nonneg _)
  have h3 : (2 * x) ^ |k₀| = 2 ^ |k₀| * x ^ |k₀| := mul_rpow (by norm_num) (by linarith)
  have h4 : exp (c * x) ≤ expSq c x := by
    unfold expSq; apply exp_le_exp.mpr
    have : x ≤ x ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this hc.le
  have hD : 0 < (|C| + 1) * 2 ^ |k₀| := by positivity
  have h5 : x ^ |k₀| < ε / ((|C| + 1) * 2 ^ |k₀|) * exp (c * x) := by
    have he : exp (-c * x) * exp (c * x) = 1 := by
      rw [← exp_add, show -c * x + c * x = 0 by ring, exp_zero]
    have := mul_lt_mul_of_pos_right hx (exp_pos (c * x))
    calc x ^ |k₀| = x ^ |k₀| * exp (-c * x) * exp (c * x) := by rw [mul_assoc, he, mul_one]
      _ < _ := this
  calc C * (1 + x) ^ k₀ ≤ (|C| + 1) * (1 + x) ^ k₀ :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) h0.le
    _ ≤ (|C| + 1) * (2 ^ |k₀| * x ^ |k₀|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); rw [← h3]; linarith
    _ = ((|C| + 1) * 2 ^ |k₀|) * x ^ |k₀| := by ring
    _ < ((|C| + 1) * 2 ^ |k₀|) * (ε / ((|C| + 1) * 2 ^ |k₀|) * exp (c * x)) :=
        mul_lt_mul_of_pos_left h5 hD
    _ = ε * exp (c * x) := by field_simp
    _ ≤ ε * expSq c x := mul_le_mul_of_nonneg_left h4 hε.le

/-- **Lemma `uc8:hotmax` (polynomial maximum principle on a half-line).** Let `x₁ ≥ 1/2`,
`d ∈ (0,1]`, `k ≥ 0`, `a ≥ 16(1+k²)`, `λ' ≥ a/8`, `c_* ≥ 0`. If `y` is `C²` on `[x₁, ∞)`,
polynomially bounded, and `(λ' + c_* - A_d) y = g` with `|g(x)| ≤ G(1+x)^k`, then
`|y(x)| ≤ (1+x)^k max(|y(x₁)|/(1+x₁)^k, 2G/λ')` for `x ≥ x₁`. -/
theorem hotmax {x₁ d k a lam Cy k₀ G : ℝ} {c y g : ℝ → ℝ} {U : Set ℝ} (hx₁ : 1 / 2 ≤ x₁)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hk : 0 ≤ k) (ha : 16 * (1 + k ^ 2) ≤ a) (hlam : a / 8 ≤ lam)
    (hc : ∀ x ≥ x₁, 0 ≤ c x) (hU : IsOpen U) (hIU : Ici x₁ ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : ∀ x ≥ x₁, DifferentiableAt ℝ (deriv y) x)
    (hgrowth : ∀ x ≥ x₁, |y x| ≤ Cy * (1 + x) ^ k₀)
    (hode : ∀ x ≥ x₁, odeOp d (fun x => a * x) (fun x => lam + c x) y x = g x)
    (hg : ∀ x ≥ x₁, |g x| ≤ G * (1 + x) ^ k) :
    ∀ x ≥ x₁, |y x| ≤ (1 + x) ^ k * max (|y x₁| / (1 + x₁) ^ k) (2 * G / lam) := by
  have ha0 : 0 < a := by nlinarith
  have hlam0 : 0 < lam := by linarith
  have hx₁0 : 0 < x₁ := by linarith
  have hG0 : 0 ≤ G := by
    have h := hg x₁ le_rfl
    have hp : 0 < (1 + x₁) ^ k := rpow_pos_of_pos (by linarith) _
    by_contra hneg
    push Not at hneg
    have : G * (1 + x₁) ^ k < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [abs_nonneg (g x₁)]
  set C₀ := max (|y x₁| / (1 + x₁) ^ k) (2 * G / lam) with hC₀
  have hC₀0 : 0 ≤ C₀ := le_trans (by positivity) (le_max_right _ _)
  set U' := U ∩ Ioi 0 with hU'
  have hU'o : IsOpen U' := hU.inter isOpen_Ioi
  have hIU' : Ici x₁ ⊆ U' := fun z hz => ⟨hIU hz, lt_of_lt_of_le hx₁0 hz⟩
  set c₂ := a / (4 * d) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  have hΩd : ∀ z ∈ U', DifferentiableAt ℝ (fun z => C₀ * (1 + z) ^ k) z := fun z hz =>
    ((hasDerivAt_onePlusRpow k z (by linarith [hz.2.out])).differentiableAt).const_mul C₀
  have hcmp := halfline_comparison (x₁ := x₁) (d := d) (b := fun x => a * x)
    (κ := fun x => lam + c x) (y := y) (Ω := fun z => C₀ * (1 + z) ^ k) (Ω₂ := expSq c₂)
    (U := U') hd0.le hU'o hIU' (fun z hz => hy1 z hz.1) hy2 hΩd ?_
    (fun z _ => differentiable_expSq c₂ z)
    (fun z _ => (hasDerivAt_deriv_expSq c₂ z).differentiableAt)
    (fun z hz => by have := hc z hz; linarith) ?_ ?_ (fun z _ => expSq_pos c₂ z) ?_ ?_
  · intro x hx
    rw [mul_comm]
    exact hcmp x hx
  · -- second derivative of the polynomial barrier
    intro z hz
    have hz0 : -1 < z := by linarith
    have hev : deriv (fun z => C₀ * (1 + z) ^ k) =ᶠ[𝓝 z] fun w => C₀ * (k * (1 + w) ^ (k - 1)) := by
      filter_upwards [Ioi_mem_nhds hz0] with w hw
      exact ((hasDerivAt_onePlusRpow k w hw).const_mul C₀).deriv
    rw [hev.differentiableAt_iff]
    exact (((hasDerivAt_onePlusRpow (k - 1) z hz0).const_mul k).const_mul C₀).differentiableAt
  · -- `|𝔏 y| = |g| ≤ G (1+x)^k ≤ 𝔏 Ω`
    intro x hx
    have hx0 : -1 < x := by linarith
    have hxU : x ∈ U' := hIU' hx
    rw [hode x hx, odeOp_const_mul hU'o hxU
      (fun z hz => (hasDerivAt_onePlusRpow k z (by linarith [hz.2.out])).differentiableAt) ?_,
      odeOp_onePlusRpow d _ _ k x hx0]
    · have hx1 : 1 ≤ 1 + x := by linarith
      have hT : 0 < (1 + x) ^ k := rpow_pos_of_pos (by linarith) _
      have ht : 0 < (1 + x) ^ (k - 1 - 1) := rpow_pos_of_pos (by linarith) _
      have htT : (1 + x) ^ (k - 1 - 1) ≤ (1 + x) ^ k :=
        rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hk2 : k * (k - 1) ≤ k ^ 2 := by nlinarith
      have hA : -(d * (k * ((k - 1) * (1 + x) ^ (k - 1 - 1)))) ≥ -(k ^ 2 * (1 + x) ^ k) := by
        have h1 : k * ((k - 1) * (1 + x) ^ (k - 1 - 1)) ≤ k ^ 2 * (1 + x) ^ k := by
          calc k * ((k - 1) * (1 + x) ^ (k - 1 - 1)) = (k * (k - 1)) * (1 + x) ^ (k - 1 - 1) := by
                ring
            _ ≤ k ^ 2 * (1 + x) ^ (k - 1 - 1) := mul_le_mul_of_nonneg_right hk2 ht.le
            _ ≤ k ^ 2 * (1 + x) ^ k := mul_le_mul_of_nonneg_left htT (by positivity)
        have h2 : d * (k * ((k - 1) * (1 + x) ^ (k - 1 - 1))) ≤ 1 * (k ^ 2 * (1 + x) ^ k) := by
          rcases le_or_gt (k * ((k - 1) * (1 + x) ^ (k - 1 - 1))) 0 with hneg | hpos
          · have : d * (k * ((k - 1) * (1 + x) ^ (k - 1 - 1))) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hd0.le hneg
            have : 0 ≤ k ^ 2 * (1 + x) ^ k := by positivity
            linarith
          · exact mul_le_mul hd1 h1 hpos.le zero_le_one
        linarith
      have hB : 0 ≤ a * x * (k * (1 + x) ^ (k - 1)) := by
        have : 0 ≤ (1 + x) ^ (k - 1) := (rpow_pos_of_pos (by linarith) _).le
        have : 0 ≤ x := by linarith
        positivity
      have hCx := hc x hx
      have hk2' : k ^ 2 ≤ lam / 2 := by nlinarith
      have hbr : lam / 2 * (1 + x) ^ k ≤ -d * (k * ((k - 1) * (1 + x) ^ (k - 1 - 1))) +
          a * x * (k * (1 + x) ^ (k - 1)) + (lam + c x) * (1 + x) ^ k := by
        have : c x * (1 + x) ^ k ≥ 0 := mul_nonneg hCx hT.le
        nlinarith
      have hC₀2 : 2 * G / lam ≤ C₀ := le_max_right _ _
      have hG' : G ≤ C₀ * (lam / 2) := by
        have := (div_le_iff₀ hlam0).mp hC₀2
        linarith
      calc |g x| ≤ G * (1 + x) ^ k := hg x hx
        _ ≤ C₀ * (lam / 2) * (1 + x) ^ k := mul_le_mul_of_nonneg_right hG' hT.le
        _ = C₀ * (lam / 2 * (1 + x) ^ k) := by ring
        _ ≤ C₀ * (-d * (k * ((k - 1) * (1 + x) ^ (k - 1 - 1))) +
            a * x * (k * (1 + x) ^ (k - 1)) + (lam + c x) * (1 + x) ^ k) :=
          mul_le_mul_of_nonneg_left hbr hC₀0
    · have hev : deriv (fun z => (1 + z) ^ k) =ᶠ[𝓝 x] fun w => k * (1 + w) ^ (k - 1) := by
        filter_upwards [Ioi_mem_nhds hx0] with w hw
        exact (hasDerivAt_onePlusRpow k w hw).deriv
      rw [hev.differentiableAt_iff]
      exact ((hasDerivAt_onePlusRpow (k - 1) x hx0).const_mul k).differentiableAt
  · -- the Gaussian barrier is a supersolution
    intro x hx
    rw [odeOp_expSq]
    apply mul_nonneg (expSq_pos c₂ x).le
    have hx2 : 1 / 4 ≤ x ^ 2 := by nlinarith
    have hCx := hc x hx
    have e : lam + c x - 2 * c₂ * d - 4 * c₂ ^ 2 * d * x ^ 2 + 2 * c₂ * x * (a * x) =
        lam + c x - a / 2 + a ^ 2 * x ^ 2 / (4 * d) := by
      rw [hc₂]; field_simp; ring
    rw [e]
    have h1 : a ^ 2 / (16 * 1) ≤ a ^ 2 * x ^ 2 / (4 * d) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_nonneg a]
    have h2 : 3 * a / 8 ≤ a ^ 2 / 16 := by nlinarith
    linarith
  · -- the initial value
    show |y x₁| ≤ C₀ * (1 + x₁) ^ k
    have hp : 0 < (1 + x₁) ^ k := rpow_pos_of_pos (by linarith) _
    have := le_max_left (|y x₁| / (1 + x₁) ^ k) (2 * G / lam)
    rw [← hC₀] at this
    rwa [div_le_iff₀ hp] at this
  · -- domination at infinity
    intro ε hε
    filter_upwards [eventually_poly_lt_expSq (C := Cy) (k₀ := k₀) hc₂0 hε,
      eventually_ge_atTop x₁] with x hx hx₁'
    have hΩ0 : 0 ≤ C₀ * (1 + x) ^ k := mul_nonneg hC₀0 (rpow_pos_of_pos (by linarith) _).le
    have := hgrowth x hx₁'
    linarith

/-! ### Lemma `rc9:hotmaxeps` -/

lemma expSq_mul_expSq (c₁ c₂ x : ℝ) : expSq c₁ x * expSq c₂ x = expSq (c₁ + c₂) x := by
  unfold expSq; rw [← exp_add]; ring_nf

/-- The Gaussian barrier `exp(γ'' a x²/2)` satisfies `(λ' + c - A_d) ω ≥ λ' ω` for
`x ≥ 1/2`, `d ∈ (0,1]`, `0 < γ'' < 1`, `a ≥ 4/(1 - γ'')`, `c ≥ 0`. -/
lemma odeOp_expSq_ge {d a lam γ x c : ℝ} (hd1 : d ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ha : 4 / (1 - γ) ≤ a) (hx : 1 / 2 ≤ x) (hc : 0 ≤ c) :
    lam * expSq (γ * a / 2) x ≤
      odeOp d (fun x => a * x) (fun _ => lam + c) (expSq (γ * a / 2)) x := by
  rw [odeOp_expSq]
  have hE := expSq_pos (γ * a / 2) x
  have h1γ : 0 < 1 - γ := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have ha' : 4 ≤ (1 - γ) * a := by
    have := (div_le_iff₀ h1γ).mp ha
    linarith
  have hx2 : 1 / 4 ≤ x ^ 2 := by nlinarith
  have e : lam + c - 2 * (γ * a / 2) * d - 4 * (γ * a / 2) ^ 2 * d * x ^ 2 +
      2 * (γ * a / 2) * x * (a * x) = lam + c + γ * a * ((1 - γ * d) * a * x ^ 2 - d) := by ring
  rw [e]
  have h2 : 0 ≤ (1 - γ * d) * a * x ^ 2 - d := by
    have h3 : 1 - γ ≤ 1 - γ * d := by nlinarith
    have h4 : (1 - γ) * a * (1 / 4) ≤ (1 - γ * d) * a * x ^ 2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right h3 ha0.le) hx2 (by norm_num)
      have : 0 ≤ 1 - γ * d := by nlinarith
      positivity
    nlinarith
  have h5 : 0 ≤ γ * a * ((1 - γ * d) * a * x ^ 2 - d) := by positivity
  nlinarith

/-- **Lemma `rc9:hotmaxeps` (maximum principle with an exponential tolerance).** Let
`x₁ ≥ 1/2`, `d ∈ (0,1]`, `λ' ≥ a/8`, `c_* ≥ 0`, `γ ∈ (1/2, 1)`, `a ≥ 8/(1-γ)`, and
`W_ε(x) = (1+x) + ε e^{γ a x²/2}`. If `(λ' + c_* - A_d) y = g` on `[x₁, ∞)` with
`|y| ≤ C W_1` and `|g| ≤ G W_ε`, then for every `ε > 0`
`|y| ≤ max(|y(x₁)|/W_ε(x₁), 2G/λ') W_ε` on `[x₁, ∞)`. -/
theorem hotmaxeps {x₁ d a lam γ ε G Cw : ℝ} {c y g : ℝ → ℝ} {U : Set ℝ} (hx₁ : 1 / 2 ≤ x₁)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hlam : a / 8 ≤ lam) (hγ0 : 1 / 2 < γ) (hγ1 : γ < 1)
    (ha : 8 / (1 - γ) ≤ a) (hc : ∀ x ≥ x₁, 0 ≤ c x) (hU : IsOpen U) (hIU : Ici x₁ ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : ∀ x ≥ x₁, DifferentiableAt ℝ (deriv y) x)
    (hgrowth : ∀ x ≥ x₁, |y x| ≤ Cw * ((1 + x) + expSq (γ * a / 2) x))
    (hode : ∀ x ≥ x₁, odeOp d (fun x => a * x) (fun x => lam + c x) y x = g x)
    (hε0 : 0 < ε) (hg : ∀ x ≥ x₁, |g x| ≤ G * ((1 + x) + ε * expSq (γ * a / 2) x)) :
    ∀ x ≥ x₁, |y x| ≤ max (|y x₁| / ((1 + x₁) + ε * expSq (γ * a / 2) x₁)) (2 * G / lam) *
      ((1 + x) + ε * expSq (γ * a / 2) x) := by
  have h1γ : 0 < 1 - γ := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hlam0 : 0 < lam := by linarith
  have hx₁0 : 0 < x₁ := by linarith
  set W : ℝ → ℝ := fun z => (1 + z) + ε * expSq (γ * a / 2) z with hW
  have hWpos : ∀ z ≥ x₁, 0 < W z := fun z hz => by
    have := expSq_pos (γ * a / 2) z
    simp only [hW]; nlinarith
  have hG0 : 0 ≤ G := by
    have h := hg x₁ le_rfl
    have hp := hWpos x₁ le_rfl
    by_contra hneg
    push Not at hneg
    have : G * W x₁ < 0 := mul_neg_of_neg_of_pos hneg hp
    simp only [hW] at this
    linarith [abs_nonneg (g x₁)]
  set C := max (|y x₁| / W x₁) (2 * G / lam) with hC
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  set γ' := (1 + γ) / 2 with hγ'
  have hγ'0 : 0 < γ' := by linarith
  have hγ'1 : γ' < 1 := by linarith
  have ha' : 4 / (1 - γ') ≤ a := by
    have : 1 - γ' = (1 - γ) / 2 := by rw [hγ']; ring
    rw [this, div_div_eq_mul_div]
    have : 4 * 2 / (1 - γ) = 8 / (1 - γ) := by norm_num
    rw [this]; exact ha
  have ha'' : 4 / (1 - γ) ≤ a := le_trans (div_le_div_of_nonneg_right (by norm_num) h1γ.le) ha
  have hE := differentiable_expSq (γ * a / 2)
  have hlin : ∀ z, HasDerivAt (fun z : ℝ => 1 + z) 1 z := fun z => (hasDerivAt_id' z).const_add 1
  have hWd : ∀ z, DifferentiableAt ℝ W z := fun z =>
    ((hlin z).differentiableAt).add ((hE z).const_mul ε)
  have hcmp := halfline_comparison (x₁ := x₁) (d := d) (b := fun x => a * x)
    (κ := fun x => lam + c x) (y := y) (Ω := fun z => C * W z) (Ω₂ := expSq (γ' * a / 2))
    (U := U) hd0.le hU hIU hy1 hy2 (fun z _ => (hWd z).const_mul C) ?_
    (fun z _ => differentiable_expSq _ z)
    (fun z _ => (hasDerivAt_deriv_expSq _ z).differentiableAt)
    (fun z hz => by have := hc z hz; linarith) ?_ ?_ (fun z _ => expSq_pos _ z) ?_ ?_
  · exact hcmp
  · intro z _
    have hev : deriv (fun z => C * W z) = fun w => C * (1 + ε * (2 * (γ * a / 2) * w *
        expSq (γ * a / 2) w)) := by
      funext w
      exact (((hlin w).add ((hasDerivAt_expSq _ w).const_mul ε)).const_mul C).deriv
    rw [hev]
    exact ((((((hasDerivAt_id' z).const_mul (2 * (γ * a / 2))).fun_mul
      (hasDerivAt_expSq _ z)).const_mul ε).const_add 1).const_mul C).differentiableAt
  · intro x hx
    have hxU := hIU hx
    have hκ : ∀ w, (fun x => lam + c x) w = (fun _ => lam + c x) w → True := fun _ _ => trivial
    -- `𝔏 (1 + z) ≥ λ' (1 + x)` and `𝔏 (exp(γ a x²/2)) ≥ λ' exp(γ a x²/2)`
    have hlinOp : odeOp d (fun x => a * x) (fun x => lam + c x) (fun z => 1 + z) x =
        a * x + (lam + c x) * (1 + x) := by
      have hev : deriv (fun z : ℝ => 1 + z) = fun _ => 1 := funext fun w => (hlin w).deriv
      unfold odeOp
      rw [hev]
      simp
    have hexpOp : lam * expSq (γ * a / 2) x ≤
        odeOp d (fun x => a * x) (fun x => lam + c x) (expSq (γ * a / 2)) x := by
      have := odeOp_expSq_ge (lam := lam) (c := c x) hd1 (by linarith) hγ1 ha''
        (le_trans hx₁ hx) (hc x hx)
      rw [odeOp_expSq] at this ⊢
      exact this
    have hWop : odeOp d (fun x => a * x) (fun x => lam + c x) W x =
        (a * x + (lam + c x) * (1 + x)) +
          ε * odeOp d (fun x => a * x) (fun x => lam + c x) (expSq (γ * a / 2)) x := by
      rw [show W = fun z => (fun z : ℝ => 1 + z) z + ε * expSq (γ * a / 2) z from rfl,
        odeOp_add_smul (U := Set.univ) isOpen_univ (mem_univ _)
          (fun z _ => (hlin z).differentiableAt) (fun z _ => hE z)
          (by rw [show deriv (fun z : ℝ => 1 + z) = fun _ => 1 from
                funext fun w => (hlin w).deriv]; exact differentiableAt_const _)
          (hasDerivAt_deriv_expSq _ x).differentiableAt, hlinOp]
    rw [hode x hx, odeOp_const_mul (U := Set.univ) isOpen_univ (mem_univ _)
      (fun z _ => hWd z) ?_, hWop]
    · have hcx := hc x hx
      have hx0 : 0 ≤ x := by linarith
      have hWx : lam * W x ≤ (a * x + (lam + c x) * (1 + x)) +
          ε * odeOp d (fun x => a * x) (fun x => lam + c x) (expSq (γ * a / 2)) x := by
        simp only [hW]
        have : 0 ≤ a * x := by positivity
        have : 0 ≤ c x * (1 + x) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hexpOp hε0.le]
      have hCl : G ≤ C * lam := by
        have h2 : 2 * G / lam ≤ C := le_max_right _ _
        have := (div_le_iff₀ hlam0).mp h2
        linarith
      have hWx0 := hWpos x hx
      calc |g x| ≤ G * W x := hg x hx
        _ ≤ C * lam * W x := mul_le_mul_of_nonneg_right hCl hWx0.le
        _ = C * (lam * W x) := by ring
        _ ≤ C * ((a * x + (lam + c x) * (1 + x)) +
            ε * odeOp d (fun x => a * x) (fun x => lam + c x) (expSq (γ * a / 2)) x) :=
          mul_le_mul_of_nonneg_left hWx hC0
    · have hev : deriv W = fun w => 1 + ε * (2 * (γ * a / 2) * w * expSq (γ * a / 2) w) := by
        funext w
        exact ((hlin w).add ((hasDerivAt_expSq _ w).const_mul ε)).deriv
      rw [hev]
      exact (((((hasDerivAt_id' x).const_mul (2 * (γ * a / 2))).fun_mul
        (hasDerivAt_expSq _ x)).const_mul ε).const_add 1).differentiableAt
  · intro x hx
    have := odeOp_expSq_ge (lam := lam) (c := c x) hd1 hγ'0 hγ'1 ha' (le_trans hx₁ hx)
      (hc x hx)
    rw [odeOp_expSq] at this ⊢
    have := mul_pos hlam0 (expSq_pos (γ' * a / 2) x)
    linarith
  · show |y x₁| ≤ C * W x₁
    have hp := hWpos x₁ le_rfl
    have := le_max_left (|y x₁| / W x₁) (2 * G / lam)
    rw [← hC, div_le_iff₀ hp] at this
    linarith
  · intro δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    have hgap : 0 < γ' * a / 2 - γ * a / 2 := by
      have : γ < γ' := by rw [hγ']; linarith
      nlinarith
    filter_upwards [eventually_poly_lt_expSq (C := Cw) (k₀ := 1) (by positivity : 0 < γ' * a / 2)
        hδ2, eventually_poly_lt_expSq (C := Cw) (k₀ := 0) hgap hδ2,
      eventually_ge_atTop x₁] with x h1 h2 hx₁'
    have hgr := hgrowth x hx₁'
    rw [rpow_one] at h1
    rw [rpow_zero, mul_one] at h2
    have hEx := expSq_pos (γ * a / 2) x
    have h3 : Cw * expSq (γ * a / 2) x < δ / 2 * expSq (γ' * a / 2) x := by
      have := mul_lt_mul_of_pos_right h2 hEx
      rw [mul_assoc, expSq_mul_expSq, show γ' * a / 2 - γ * a / 2 + γ * a / 2 = γ' * a / 2 by ring]
        at this
      exact this
    have hΩ0 : 0 ≤ C * W x := mul_nonneg hC0 (hWpos x hx₁').le
    have : |y x| < δ * expSq (γ' * a / 2) x := by
      have e : Cw * ((1 + x) + expSq (γ * a / 2) x) = Cw * (1 + x) + Cw * expSq (γ * a / 2) x := by
        ring
      linarith
    linarith

/-! ### Lemma `uc8:strip` (b) -/

lemma hasDerivAt_coshAff (κ η₀ η : ℝ) :
    HasDerivAt (fun η => cosh (κ * (η - η₀))) (κ * sinh (κ * (η - η₀))) η := by
  have h := (((hasDerivAt_id' η).sub_const η₀).const_mul κ).cosh
  convert h using 1
  ring

lemma hasDerivAt_sinhAff (κ η₀ η : ℝ) :
    HasDerivAt (fun η => κ * sinh (κ * (η - η₀))) (κ * (κ * cosh (κ * (η - η₀)))) η := by
  have h := ((((hasDerivAt_id' η).sub_const η₀).const_mul κ).sinh).const_mul κ
  convert h using 1
  ring

lemma abs_sinh_le_cosh (t : ℝ) : |sinh t| ≤ cosh t := by
  rw [sinh_eq, cosh_eq, abs_div, abs_two]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h1 := exp_pos t
  have h2 := exp_pos (-t)
  rw [abs_le]
  constructor <;> linarith

lemma inv_cosh_le (t : ℝ) : 1 / cosh t ≤ 2 * exp (-t) := by
  have hc := cosh_pos t
  rw [div_le_iff₀ hc, cosh_eq]
  have h1 : exp (-t) * exp t = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h2 : 0 < exp (-t) * exp (-t) := by positivity
  nlinarith

/-- **Lemma `uc8:strip` (b) (decay on the strip).** If `y'' = b y' + c y + G` on
`[η₀ - ℓ, η₀ + ℓ]` with `c ≥ c₁ > 0` and `|b| ≤ √c₁`, then
`|y(η₀)| ≤ 2 e^{-√c₁ ℓ/2} sup|y| + sup|G|/c₁`. -/
theorem strip_decay {η₀ ℓ c₁ M G : ℝ} {b c y Gf : ℝ → ℝ} {U : Set ℝ} (hℓ : 0 < ℓ)
    (hc₁ : 0 < c₁) (hU : IsOpen U) (hIU : Icc (η₀ - ℓ) (η₀ + ℓ) ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x)
    (hy2 : ∀ x ∈ Icc (η₀ - ℓ) (η₀ + ℓ), DifferentiableAt ℝ (deriv y) x)
    (hode : ∀ x ∈ Icc (η₀ - ℓ) (η₀ + ℓ),
      deriv (deriv y) x = b x * deriv y x + c x * y x + Gf x)
    (hc : ∀ x ∈ Icc (η₀ - ℓ) (η₀ + ℓ), c₁ ≤ c x)
    (hb : ∀ x ∈ Icc (η₀ - ℓ) (η₀ + ℓ), |b x| ≤ √c₁)
    (hM : ∀ x ∈ Icc (η₀ - ℓ) (η₀ + ℓ), |y x| ≤ M)
    (hG : ∀ x ∈ Icc (η₀ - ℓ) (η₀ + ℓ), |Gf x| ≤ G) :
    |y η₀| ≤ 2 * exp (-(√c₁ * ℓ / 2)) * M + G / c₁ := by
  have hη₀ : η₀ ∈ Icc (η₀ - ℓ) (η₀ + ℓ) := ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM η₀ hη₀)
  have hG0 : 0 ≤ G := le_trans (abs_nonneg _) (hG η₀ hη₀)
  set κ := √c₁ / 2 with hκ
  have hsq : √c₁ * √c₁ = c₁ := Real.mul_self_sqrt hc₁.le
  have hsq0 : 0 < √c₁ := Real.sqrt_pos.mpr hc₁
  have hκ0 : 0 < κ := by positivity
  set A := M / cosh (κ * ℓ) with hA
  have hA0 : 0 ≤ A := div_nonneg hM0 (cosh_pos _).le
  set Ω : ℝ → ℝ := fun η => A * cosh (κ * (η - η₀)) + G / c₁ with hΩ
  have hΩd : ∀ z, HasDerivAt Ω (A * (κ * sinh (κ * (z - η₀)))) z := fun z =>
    ((hasDerivAt_coshAff κ η₀ z).const_mul A).add_const _
  have hΩderiv : deriv Ω = fun z => A * (κ * sinh (κ * (z - η₀))) :=
    funext fun z => (hΩd z).deriv
  have hΩd2 : ∀ z, HasDerivAt (deriv Ω) (A * (κ * (κ * cosh (κ * (z - η₀))))) z := by
    intro z
    rw [hΩderiv]
    exact (hasDerivAt_sinhAff κ η₀ z).const_mul A
  have hcmp := interval_comparison (α := η₀ - ℓ) (β := η₀ + ℓ) (d := 1) (b := b) (κ := c)
    (y := y) (Ω := Ω) (U := U) zero_le_one hU hIU hy1
    (fun x hx => hy2 x (Ioo_subset_Icc_self hx)) (fun z _ => (hΩd z).differentiableAt)
    (fun z _ => (hΩd2 z).differentiableAt) (fun x hx => lt_of_lt_of_le hc₁ (hc x
      (Ioo_subset_Icc_self hx))) ?_ ?_ ?_
  · have h := hcmp η₀ hη₀
    simp only [hΩ, sub_self, mul_zero, cosh_zero, mul_one] at h
    have hcosh := inv_cosh_le (κ * ℓ)
    have e : A = M * (1 / cosh (κ * ℓ)) := by rw [hA]; ring
    have h2 : A ≤ M * (2 * exp (-(κ * ℓ))) := by
      rw [e]; exact mul_le_mul_of_nonneg_left hcosh hM0
    have e2 : κ * ℓ = √c₁ * ℓ / 2 := by rw [hκ]; ring
    rw [e2] at h2
    linarith
  · intro x hx
    have hxI := Ioo_subset_Icc_self hx
    have hyop : odeOp 1 b c y x = -Gf x := by
      unfold odeOp; rw [hode x hxI]; ring
    have hΩop : odeOp 1 b c Ω x = A * cosh (κ * (x - η₀)) * (c x - κ ^ 2) +
        b x * (A * (κ * sinh (κ * (x - η₀)))) + c x * (G / c₁) := by
      unfold odeOp
      rw [(hΩd2 x).deriv, hΩderiv]
      simp only [hΩ]
      ring
    rw [hyop, abs_neg, hΩop]
    have hcx := hc x hxI
    have hbx := hb x hxI
    have hch := cosh_pos (κ * (x - η₀))
    have hsh := abs_sinh_le_cosh (κ * (x - η₀))
    -- `b A κ sinh ≥ -|b| A κ cosh`
    have hbs : -(√c₁ * (A * (κ * cosh (κ * (x - η₀))))) ≤ b x * (A * (κ * sinh (κ * (x - η₀)))) := by
      have h1 : |b x * (A * (κ * sinh (κ * (x - η₀))))| ≤ √c₁ * (A * (κ * cosh (κ * (x - η₀)))) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_pos hκ0]
        apply mul_le_mul hbx _ (by positivity) hsq0.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsh hκ0.le) hA0
      linarith [neg_abs_le (b x * (A * (κ * sinh (κ * (x - η₀)))))]
    have hκ2 : κ ^ 2 = c₁ / 4 := by rw [hκ, div_pow, sq, hsq]; norm_num
    have hκs : √c₁ * κ = c₁ / 2 := by rw [hκ, ← mul_div_assoc, hsq]
    have hmain : 0 ≤ A * cosh (κ * (x - η₀)) * (c x - κ ^ 2) - √c₁ * (A * (κ * cosh (κ * (x - η₀)))) := by
      have e : A * cosh (κ * (x - η₀)) * (c x - κ ^ 2) - √c₁ * (A * (κ * cosh (κ * (x - η₀)))) =
          A * cosh (κ * (x - η₀)) * (c x - κ ^ 2 - √c₁ * κ) := by ring
      rw [e, hκ2, hκs]
      apply mul_nonneg (mul_nonneg hA0 hch.le)
      linarith
    have hcG : G ≤ c x * (G / c₁) := by
      calc G = c₁ * (G / c₁) := by field_simp
        _ ≤ c x * (G / c₁) := mul_le_mul_of_nonneg_right hcx (div_nonneg hG0 hc₁.le)
    have := hG x hxI
    linarith
  · simp only [hΩ]
    rw [show η₀ - ℓ - η₀ = -ℓ by ring, mul_neg, cosh_neg]
    have hc0 := cosh_pos (κ * ℓ)
    have e : A * cosh (κ * ℓ) = M := by rw [hA]; field_simp
    rw [e]
    have := hM (η₀ - ℓ) ⟨le_rfl, by linarith⟩
    have : 0 ≤ G / c₁ := div_nonneg hG0 hc₁.le
    linarith
  · simp only [hΩ]
    rw [show η₀ + ℓ - η₀ = ℓ by ring]
    have hc0 := cosh_pos (κ * ℓ)
    have e : A * cosh (κ * ℓ) = M := by rw [hA]; field_simp
    rw [e]
    have := hM (η₀ + ℓ) ⟨by linarith, le_rfl⟩
    have : 0 ≤ G / c₁ := div_nonneg hG0 hc₁.le
    linarith

/-! ### Lemma `rc9:fuelid` and the convexity step of `hotstripv5:absorption` -/

/-- **Lemma `rc9:fuelid` (exact identity).** If `ν f'' - a x f' = (E - μ) f` and `f ≠ 0`, then
for every `C²` function `w` (values `w, w', w''` at `x`) and every `λ`,
`(λ - μ + E - A_ν)(f w) = f [λ w - ν w'' + (a x - 2ν f'/f) w']`. -/
theorem fuelid {ν a x E μ lam f f' f'' w w' w'' : ℝ} (hf : f ≠ 0)
    (hA : ν * f'' - a * x * f' = (E - μ) * f) :
    (lam - μ + E) * (f * w) -
        (ν * (f'' * w + 2 * f' * w' + f * w'') - a * x * (f' * w + f * w')) =
      f * (lam * w - ν * w'' + (a * x - 2 * ν * f' / f) * w') := by
  have key : f * (lam * w - ν * w'' + (a * x - 2 * ν * f' / f) * w') =
      f * lam * w - f * ν * w'' + f * a * x * w' - 2 * ν * f' * w' := by
    field_simp
    ring
  rw [key]
  linear_combination (-w) * hA

/-- The convexity step in **Lemma `hotstripv5:absorption`**: `t^ρ - 1 - ρ(t - 1) ≥ 0` for
`t ≥ 0` and `ρ ≥ 1` (Bernoulli's inequality); no Taylor approximation is needed. -/
theorem absorption_convexity {ρ t : ℝ} (hρ : 1 ≤ ρ) (ht : 0 ≤ t) :
    0 ≤ t ^ ρ - 1 - ρ * (t - 1) := by
  have h := one_add_mul_self_le_rpow_one_add (s := t - 1) (by linarith) hρ
  rw [show 1 + (t - 1) = t by ring] at h
  linarith

/-! ### Lemma `rc9:riccati` (a): Riccati supersolutions above `ḡ` blow up -/

/-- **Lemma `rc9:riccati` (a).** Let `g` be differentiable on `[η₀, ∞)` with
`g' ≥ g² - ḡ²` wherever `g > ḡ`, where `ḡ ≥ 0`. Then `g ≤ ḡ` on all of `[η₀, ∞)`.

The paper applies this to the logarithmic derivative `g = -f'/f` of the positive reference
fuel. The Riccati equation `g' = g² + b₀ g - q_β + μ/(νP²)` gives `g' ≥ g² - ḡ²` where
`g ≥ 0`, since `b₀ ≥ 0`, `μ ≥ 0` and `q_β ≤ ḡ²`. Otherwise `g` would become infinite at a
finite `η`, i.e. `f` would vanish. -/
theorem riccati_le {g g' : ℝ → ℝ} {η₀ gbar : ℝ} (hgbar : 0 ≤ gbar)
    (hd : ∀ η ≥ η₀, HasDerivAt g (g' η) η)
    (hric : ∀ η ≥ η₀, gbar < g η → g η ^ 2 - gbar ^ 2 ≤ g' η) :
    ∀ η ≥ η₀, g η ≤ gbar := by
  intro η₁ hη₁
  by_contra hcon
  push Not at hcon
  set c := g η₁ with hcdef
  have hc0 : 0 < c := lt_of_le_of_lt hgbar hcon
  have hc2 : gbar ^ 2 < c ^ 2 := by nlinarith
  set κ := 1 - gbar ^ 2 / c ^ 2 with hκdef
  have hκ : 0 < κ := by
    have : gbar ^ 2 / c ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact hc2
    linarith
  have hcont : ∀ b, ContinuousOn g (Icc η₁ b) := fun b x hx =>
    (hd x (le_trans hη₁ hx.1)).continuousAt.continuousWithinAt
  -- `g ≥ c` to the right of `η₁`
  have hge : ∀ b, ∀ η ∈ Icc η₁ b, c ≤ g η := by
    intro b η hη
    have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun η => -g η)
      (f' := fun η => -g' η) (a := η₁) (b := b) (B := fun _ => -c) (B' := fun _ => 0)
      (hcont b).neg (fun x hx => (hd x (le_trans hη₁ hx.1)).neg.hasDerivWithinAt) le_rfl
      continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) ?_ hη
    · linarith
    · intro x hx hgx
      have hgx' : g x = c := by linarith
      have := hric x (le_trans hη₁ hx.1) (by rw [hgx']; exact hcon)
      rw [hgx'] at this
      linarith
  -- `1/g` decreases at least at rate `κ`
  set b := η₁ + 2 / (c * κ) with hb
  have hbη : η₁ ≤ b := by have : 0 < 2 / (c * κ) := by positivity
                          linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary (f := fun η => (g η)⁻¹)
    (f' := fun η => -g' η / g η ^ 2) (a := η₁) (b := b)
    (B := fun η => c⁻¹ - κ * (η - η₁)) (B' := fun _ => -κ) ?_ ?_ (by simp [hcdef])
    (by fun_prop) ?_ ?_ (show b ∈ Icc η₁ b from ⟨hbη, le_rfl⟩)
  · have hgb := hge b b ⟨hbη, le_rfl⟩
    have hpos : 0 < (g b)⁻¹ := inv_pos.mpr (lt_of_lt_of_le hc0 hgb)
    have : κ * (b - η₁) = 2 / c := by rw [hb]; field_simp; ring
    rw [this] at hle
    have : c⁻¹ - 2 / c < 0 := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hc0]
    linarith
  · intro x hx
    exact ((hd x (le_trans hη₁ hx.1)).continuousAt.inv₀
      (lt_of_lt_of_le hc0 (hge b x hx)).ne').continuousWithinAt
  · intro x hx
    exact ((hd x (le_trans hη₁ hx.1)).inv
      (lt_of_lt_of_le hc0 (hge b x (Ico_subset_Icc_self hx))).ne').hasDerivWithinAt
  · intro x _
    exact ((hasDerivAt_id' x).sub_const η₁ |>.const_mul κ |>.const_sub c⁻¹).hasDerivWithinAt.congr_deriv
      (by ring)
  · intro x hx
    have hgx := hge b x (Ico_subset_Icc_self hx)
    have hgx0 : 0 < g x := lt_of_lt_of_le hc0 hgx
    have hr := hric x (le_trans hη₁ hx.1) (lt_of_lt_of_le hcon hgx)
    have hratio : 1 ≤ g x ^ 2 / c ^ 2 := by
      rw [one_le_div (by positivity)]; nlinarith
    have e1 : κ * g x ^ 2 = g x ^ 2 - gbar ^ 2 * (g x ^ 2 / c ^ 2) := by
      rw [hκdef]; ring
    have h2 : κ * g x ^ 2 ≤ g' x := by
      nlinarith [mul_le_mul_of_nonneg_left hratio (sq_nonneg gbar)]
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    exact h2

end ThermoBlowup
