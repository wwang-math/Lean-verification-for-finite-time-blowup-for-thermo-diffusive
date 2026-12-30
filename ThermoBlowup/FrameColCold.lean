/-
Copyright (c) 2026. All rights reserved.

# Theorem `uc8:pinned`: the frame columns on the cold side

A real `C²` solution `(u, v)` of `𝓛(u, v) = λ(u, v)` (`ColODE`) with `λ ≍ a`: the parameter `θ` with
`θa + 1 ≤ λ − μ` measures the excess of the eigenvalue over `a` (paper lines 27283–27297, Step 1).
From `|u(x_c)|, |v(x_c)| ≤ B`, on `[0, x_c]`:

* `cold_values`: `|y(x)| ≤ (m_d(x_c)/m_d(x))^θ|y(x_c)| + εP³B`; `cold_two`: `|u|, |v| ≤ 2B`;
* `cold_flux`: `m_ν|u'| ≤ 8a(m_ν(x_c)^θ + εP³)B`, `m|v'| ≤ 8a(m(x_c)^θ + εP³)B`;
* `cold_deriv`: `|u'|, |v'| ≤ 9aPB`;
* `cold_lower`: `v ≥ v(x_c)/30 − εP³B` on `[x_c − 1/a, x_c]` when `v(x_c) > 0`.
-/
import ThermoBlowup.EdgeLayerFamily
import ThermoBlowup.StripGrowth

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.FrameCol

open ThermoBlowup.FastCol

/-- The profile facts and the spectral parameter of a frame column: `θa + 1 ≤ λ − μ`, `λ ≤ 3a`,
`3/4 ≤ θ ≤ 1`; `E, F ≤ ε` on `[0, x_c]` (`F = Ef`), `F ≤ ε` for `x ≥ s`, `E ≥ P²/2000` on `[s, 3]`,
`x_Z − s ≥ 90(H + 10) log P/P`, `ε ≤ P^{−H−12}`. -/
structure FrameHyp (a ν lam μ P θ ε H xc s xZ : ℝ) (E F : ℝ → ℝ) : Prop where
  ha : 50000 ≤ a
  hν1 : 1 / 2 ≤ ν
  hν2 : ν ≤ 1
  hμ0 : 0 ≤ μ
  hμ1 : μ ≤ 1
  hlam2 : lam ≤ 3 * a
  hexpP : exp (a / 2) ≤ P
  haP : 1000 * a ≤ P
  hθ0 : 3 / 4 ≤ θ
  hθ1 : θ ≤ 1
  hθ2 : θ * a + 1 ≤ lam - μ
  hE : ∀ x, 0 ≤ x → 0 ≤ E x ∧ E x ≤ 2 * P ^ 2
  hF : ∀ x, 0 ≤ x → 0 ≤ F x ∧ F x ≤ 100 * P ^ 2
  hH : 0 ≤ H
  hε0 : 0 < ε
  hε1 : ε * P ^ 12 ≤ P ^ (-H)
  hcold : ∀ x ∈ Icc 0 xc, E x ≤ ε ∧ F x ≤ ε
  hhot : ∀ x, s ≤ x → F x ≤ ε
  hEhot : ∀ x ∈ Icc s 3, P ^ 2 / 2000 ≤ E x
  hxc0 : 1 / 2 ≤ xc
  hxc1 : xc ≤ 1
  hs : 1 ≤ s
  hgap : 90 * (H + 10) * log P ≤ P * (xZ - s)
  hxZ : xZ ≤ 3 / 2
  hlen : 4 * a * (xZ - xc) ≤ 1

section

variable {a ν lam μ P θ ε H xc s xZ : ℝ} {E F u u' v v' : ℝ → ℝ}

lemma FrameHyp.basic (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F) :
    0 < a ∧ 0 < ν ∧ 0 < ν⁻¹ ∧ 1 ≤ ν⁻¹ ∧ ν⁻¹ ≤ 2 ∧ 5 * 10 ^ 7 ≤ P ∧ 37500 ≤ lam ∧ exp a ≤ P ^ 2 ∧
      0 < P ^ (-H) ∧ P ^ (-H) ≤ 1 ∧ ε * P ^ 12 ≤ 1 := by
  have ha := h.ha
  have hν1 := h.hν1
  have hν0 : 0 < ν := by linarith
  have hP : 5 * 10 ^ 7 ≤ P := by linarith [h.haP]
  have hP0 : 0 < P := by linarith
  have hq : P ^ (-H) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [h.hH])
  refine ⟨by linarith, hν0, inv_pos.mpr hν0, (one_le_inv₀ hν0).mpr h.hν2, ?_, hP, ?_, ?_,
    rpow_pos_of_pos hP0 _, hq, h.hε1.trans hq⟩
  · rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  · have h1 : 3 / 4 * a ≤ θ * a := mul_le_mul_of_nonneg_right h.hθ0 (by linarith)
    linarith [h.hθ2, h.hμ0]
  · have e : exp a = exp (a / 2) * exp (a / 2) := by rw [← exp_add]; congr 1; ring
    rw [e, pow_two]
    exact mul_le_mul h.hexpP h.hexpP (exp_pos _).le hP0.le

/-- `εP^k ≤ P^{k−12}` in the forms used below. -/
lemma FrameHyp.eps (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F) :
    ε ≤ 1 ∧ 8 * (ε * P ^ 2) ≤ 1 ∧ ε * P ^ 3 ≤ 1 ∧ ε * P ^ 5 ≤ 1 ∧ 8 * (ε * P ^ 2) ≤ ε * P ^ 3 ∧
      8 * ε ≤ ε * P ^ 3 := by
  obtain ⟨-, -, -, -, -, hP, -, -, -, -, h12⟩ := h.basic
  have hε0 := h.hε0.le
  have hP1 : (1 : ℝ) ≤ P := by linarith
  have hmono : ∀ k : ℕ, k ≤ 12 → ε * P ^ k ≤ 1 := fun k hk =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hk) hε0).trans h12
  have h0 := hmono 0 (by norm_num)
  have h3 := hmono 3 (by norm_num)
  have h5 := hmono 5 (by norm_num)
  rw [pow_zero, mul_one] at h0
  have e : ε * P ^ 3 = P * (ε * P ^ 2) := by ring
  have h2 : 0 ≤ ε * P ^ 2 := by positivity
  have h4 : 8 * (ε * P ^ 2) ≤ P * (ε * P ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) h2
  have h6 : ε * 1 ≤ ε * P ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hP1) hε0
  refine ⟨h0, by linarith, h3, h5, by linarith, by linarith⟩

/-- `m_d(x_c) ≤ m_d(x)` for `0 ≤ x ≤ x_c`. -/
lemma gaussW_anti {a d x y : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hx : 0 ≤ x) (hxy : x ≤ y) :
    gaussW a d y ≤ gaussW a d x := by
  unfold gaussW
  refine exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) ha
  linarith

lemma ratio_le_one {a d x y θ : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hθ : 0 ≤ θ) : (gaussW a d y / gaussW a d x) ^ θ ≤ 1 :=
  rpow_le_one (div_nonneg (gaussW_pos _ _ _).le (gaussW_pos _ _ _).le)
    ((div_le_one (gaussW_pos _ _ _)).mpr (gaussW_anti ha hd hx hxy)) hθ

/-- `m_d(x)(m_d(y)/m_d(x))^θ ≤ m_d(y)^θ` for `θ ≤ 1`. -/
lemma weight_ratio {a d x y θ : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hθ : θ ≤ 1) :
    gaussW a d x * (gaussW a d y / gaussW a d x) ^ θ ≤ gaussW a d y ^ θ := by
  have hx := gaussW_pos a d x
  have hy := gaussW_pos a d y
  rw [div_rpow hy.le hx.le, mul_div_assoc', div_le_iff₀ (rpow_pos_of_pos hx _), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hy.le _)
  calc gaussW a d x = gaussW a d x ^ (1 : ℝ) := (rpow_one _).symm
    _ ≤ gaussW a d x ^ θ := rpow_le_rpow_of_exponent_ge hx (gaussW_le_one ha hd) hθ

/-- `m_d(x)^{−θ} ≤ e^a` for `0 ≤ x ≤ 1`, `d ≥ 1/2`, `θ ≤ 1`. -/
lemma weight_inv {a d x θ : ℝ} (ha : 0 ≤ a) (hd : 1 / 2 ≤ d) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hθ1 : θ ≤ 1) : exp (-a) ≤ gaussW a d x ^ θ := by
  rw [gaussW_rpow]
  refine exp_le_exp.mpr ?_
  rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith)]
  have h1 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  have h2 : θ * a * x ^ 2 ≤ 1 * a * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right hθ1 ha) h1 (sq_nonneg _) (by linarith)
  have h3 : a * 1 ≤ a * (2 * d) := mul_le_mul_of_nonneg_left (by linarith) ha
  linarith

/-! ### The cold side -/

/-- **The cold side: values** (Lemma `uc8:coldcomp` (a)). -/
theorem cold_values (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {B : ℝ} (hu : |u xc| ≤ B) (hv : |v xc| ≤ B) :
    ∀ x ∈ Icc 0 xc,
      |u x| ≤ (gaussW a ν xc / gaussW a ν x) ^ θ * |u xc| + ε * P ^ 3 * B ∧
      |v x| ≤ (gaussW a 1 xc / gaussW a 1 x) ^ θ * |v xc| + ε * P ^ 3 * B := by
  obtain ⟨ha0, hν0, hL0, hL1, hL2, hP, hlam, hexp, -, -, -⟩ := h.basic
  obtain ⟨e1, e2, e3, e5, e23, -⟩ := h.eps
  obtain ⟨hud, hud', hvd, hvd'⟩ := R.diff
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hε0 := h.hε0
  have hxc0 : 0 < xc := by linarith [h.hxc0]
  have hθ0 : 0 < θ := by linarith [h.hθ0]
  have hcu : Continuous u := continuous_iff_continuousAt.mpr fun x => (R.du x).continuousAt
  have hcv : Continuous v := continuous_iff_continuousAt.mpr fun x => (R.dv x).continuousAt
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := xc)).exists_isMaxOn
    (nonempty_Icc.mpr hxc0.le) ((hcu.abs.max hcv.abs).continuousOn)
  obtain ⟨M, hMd⟩ : ∃ M, M = max |u x₀| |v x₀| := ⟨_, rfl⟩
  have hM : ∀ x ∈ Icc 0 xc, |u x| ≤ M ∧ |v x| ≤ M := by
    intro x hx
    have h1 : max |u x| |v x| ≤ max |u x₀| |v x₀| := hmax hx
    rw [← hMd] at h1
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ hx₀).1
  have eu : deriv u = u' := funext fun z => (R.du z).deriv
  have ev : deriv v = v' := funext fun z => (R.dv z).deriv
  have hou : ∀ x, odeOp ν (fun x => a * x) (fun _ => lam - μ) u x =
      -(E x * u x + F x * v x) := by
    intro x
    unfold odeOp
    rw [eu, (R.du' x).deriv]
    field_simp
    ring
  have hov : ∀ x, odeOp 1 (fun x => a * x) (fun _ => lam) v x =
      ν⁻¹ * (E x * u x + F x * v x) := by
    intro x
    unfold odeOp
    rw [ev, (R.dv' x).deriv]
    ring
  have hR : ∀ x ∈ Icc 0 xc, |E x * u x + F x * v x| ≤ 2 * ε * M := by
    intro x hx
    obtain ⟨m1, m2⟩ := hM x hx
    obtain ⟨c1, c2⟩ := h.hcold x hx
    have h1 := (h.hE x hx.1).1
    have h2 := (h.hF x hx.1).1
    have h3 := abs_add_le (E x * u x) (F x * v x)
    rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2] at h3
    have h4 := mul_le_mul c1 m1 (abs_nonneg _) hε0.le
    have h5 := mul_le_mul c2 m2 (abs_nonneg _) hε0.le
    linarith
  have hx1 : ∀ x ∈ Icc 0 xc, x ≤ 1 := fun x hx => hx.2.trans h.hxc1
  have htail : ∀ {κ d : ℝ} {G : ℝ}, 1 ≤ κ → 1 / 2 ≤ d → 0 ≤ G → ∀ x ∈ Icc 0 xc,
      G / (κ * gaussW a d x ^ θ) ≤ G * P ^ 2 := by
    intro κ d G hκ hd hG x hx
    have h1 := weight_inv (a := a) (d := d) ha0.le hd hx.1 (hx1 x hx) h.hθ1
    have h2 : exp (-a) ≤ κ * gaussW a d x ^ θ :=
      h1.trans (le_mul_of_one_le_left (rpow_nonneg (gaussW_pos _ _ _).le _) hκ)
    calc G / (κ * gaussW a d x ^ θ) ≤ G / exp (-a) :=
          div_le_div_of_nonneg_left hG (exp_pos _) h2
      _ = G * exp a := by rw [exp_neg, div_inv_eq_mul]
      _ ≤ G * P ^ 2 := mul_le_mul_of_nonneg_left hexp hG
  have hkey : ∀ x ∈ Icc 0 xc,
      |u x| ≤ (gaussW a ν xc / gaussW a ν x) ^ θ * |u xc| + 4 * (ε * P ^ 2) * M ∧
      |v x| ≤ (gaussW a 1 xc / gaussW a 1 x) ^ θ * |v xc| + 4 * (ε * P ^ 2) * M := by
    intro x hx
    constructor
    · have h1 := coldcomp_a (d := ν) (a := a) (xc := xc) (lam := lam - μ) (θ := θ)
        (G := 2 * ε * M) (y := u) (g := fun x => -(E x * u x + F x * v x)) (U := univ)
        hν0 ha0 hxc0 hθ0 h.hθ1 (by linarith [h.hθ2]) isOpen_univ (subset_univ _)
        (fun z _ => hud z) (fun z _ => hud' z) (by rw [eu]; exact R.u'0) (fun z _ => hou z)
        (fun z hz => by rw [abs_neg]; exact hR z hz) x hx
      have h2 := htail (κ := lam - μ - θ * a) (d := ν) (G := 2 * ε * M) (by linarith [h.hθ2])
        h.hν1 (by positivity) x hx
      have h3 : 0 ≤ ε * M * P ^ 2 := by positivity
      have h4 : 2 * ε * M * P ^ 2 = 2 * (ε * M * P ^ 2) := by ring
      have h5 : 4 * (ε * P ^ 2) * M = 4 * (ε * M * P ^ 2) := by ring
      linarith
    · have h1 := coldcomp_a (d := 1) (a := a) (xc := xc) (lam := lam) (θ := θ)
        (G := 4 * ε * M) (y := v) (g := fun x => ν⁻¹ * (E x * u x + F x * v x)) (U := univ)
        one_pos ha0 hxc0 hθ0 h.hθ1 (by linarith [h.hθ2, h.hμ0]) isOpen_univ (subset_univ _)
        (fun z _ => hvd z) (fun z _ => hvd' z) (by rw [ev]; exact R.v'0) (fun z _ => hov z)
        (fun z hz => by
          rw [abs_mul, abs_of_pos hL0]
          have := mul_le_mul hL2 (hR z hz) (abs_nonneg _) (by norm_num)
          linarith) x hx
      have h2 := htail (κ := lam - θ * a) (d := 1) (G := 4 * ε * M) (by linarith [h.hθ2, h.hμ0])
        (by norm_num) (by positivity) x hx
      have h5 : 4 * (ε * P ^ 2) * M = 4 * ε * M * P ^ 2 := by ring
      linarith
  -- absorption
  have hM2 : M ≤ 2 * B := by
    have h1 : 4 * (ε * P ^ 2) * M ≤ 1 / 2 * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM0
    obtain ⟨k1, k2⟩ := hkey x₀ hx₀
    have r1 := ratio_le_one (a := a) (d := ν) ha0.le hν0 hx₀.1 hx₀.2 hθ0.le
    have r2 := ratio_le_one (a := a) (d := 1) ha0.le one_pos hx₀.1 hx₀.2 hθ0.le
    have q1 := mul_le_mul r1 hu (abs_nonneg _) zero_le_one
    have q2 := mul_le_mul r2 hv (abs_nonneg _) zero_le_one
    have h2 : M ≤ B + 1 / 2 * M := by
      rw [hMd]
      refine max_le ?_ ?_ <;> rw [← hMd] <;> linarith
    linarith
  intro x hx
  obtain ⟨k1, k2⟩ := hkey x hx
  have h1 : 4 * (ε * P ^ 2) * M ≤ ε * P ^ 3 * B := by
    have q1 : 4 * (ε * P ^ 2) * M ≤ 4 * (ε * P ^ 2) * (2 * B) :=
      mul_le_mul_of_nonneg_left hM2 (by positivity)
    have q2 := mul_le_mul_of_nonneg_right e23 hB
    linarith
  exact ⟨by linarith, by linarith⟩

/-- `|u|, |v| ≤ 2B` on the cold side. -/
theorem cold_two (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {B : ℝ} (hu : |u xc| ≤ B) (hv : |v xc| ≤ B) :
    ∀ x ∈ Icc 0 xc, |u x| ≤ 2 * B ∧ |v x| ≤ 2 * B := by
  obtain ⟨ha0, hν0, -, -, -, -, -, -, -, -, -⟩ := h.basic
  obtain ⟨-, -, e3, -, -, -⟩ := h.eps
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hθ0 : 0 ≤ θ := by linarith [h.hθ0]
  intro x hx
  obtain ⟨k1, k2⟩ := cold_values h R hu hv x hx
  have r1 := ratio_le_one (a := a) (d := ν) ha0.le hν0 hx.1 hx.2 hθ0
  have r2 := ratio_le_one (a := a) (d := 1) ha0.le one_pos hx.1 hx.2 hθ0
  have q1 := mul_le_mul r1 hu (abs_nonneg _) zero_le_one
  have q2 := mul_le_mul r2 hv (abs_nonneg _) zero_le_one
  have q3 := mul_le_mul_of_nonneg_right e3 hB
  exact ⟨by linarith, by linarith⟩

/-- `(m_dy')' = m_d(y'' − (ax/d)y')`. -/
lemma flux_hasDerivAt {d : ℝ} {y' : ℝ → ℝ} {y2 x : ℝ} (hd : HasDerivAt y' y2 x) :
    HasDerivAt (fun t => gaussW a d t * y' t) (gaussW a d x * (y2 - a * x / d * y' x)) x := by
  refine ((hasDerivAt_gaussW a d x).mul hd).congr_deriv ?_
  ring

/-- **The cold side: the weighted gradients** `m_ν|u'| ≤ 8a(m_ν(x_c)^θ + εP³)B`,
`m|v'| ≤ 8a(m(x_c)^θ + εP³)B`. -/
theorem cold_flux (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {B : ℝ} (hu : |u xc| ≤ B) (hv : |v xc| ≤ B) :
    ∀ x ∈ Icc 0 xc,
      gaussW a ν x * |u' x| ≤ 8 * a * (gaussW a ν xc ^ θ * B + ε * P ^ 3 * B) ∧
      gaussW a 1 x * |v' x| ≤ 8 * a * (gaussW a 1 xc ^ θ * B + ε * P ^ 3 * B) := by
  obtain ⟨ha0, hν0, hL0, hL1, hL2, hP, hlam, hexp, -, -, -⟩ := h.basic
  obtain ⟨e1, -, e3, -, -, e8⟩ := h.eps
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hε0 := h.hε0
  have ha := h.ha
  have hθ0 : 0 ≤ θ := by linarith [h.hθ0]
  have hval := cold_values h R hu hv
  have htwo := cold_two h R hu hv
  -- the weighted values
  have hwt : ∀ {d : ℝ} {y : ℝ → ℝ}, 0 < d → |y xc| ≤ B →
      (∀ x ∈ Icc 0 xc, |y x| ≤ (gaussW a d xc / gaussW a d x) ^ θ * |y xc| + ε * P ^ 3 * B) →
      ∀ t ∈ Icc 0 xc, gaussW a d t * |y t| ≤ gaussW a d xc ^ θ * B + ε * P ^ 3 * B := by
    intro d y hd hyc hy t ht
    have g0 := gaussW_pos a d t
    have g1 := gaussW_le_one (x := t) ha0.le hd
    have h1 := mul_le_mul_of_nonneg_left (hy t ht) g0.le
    have h2 := weight_ratio (a := a) (d := d) (x := t) (y := xc) ha0.le hd h.hθ1
    have h3 := mul_le_mul h2 hyc (abs_nonneg _) (rpow_nonneg (gaussW_pos a d xc).le _)
    have h4 : gaussW a d t * (ε * P ^ 3 * B) ≤ 1 * (ε * P ^ 3 * B) :=
      mul_le_mul_of_nonneg_right g1 (by positivity)
    have h5 : gaussW a d t * ((gaussW a d xc / gaussW a d t) ^ θ * |y xc| + ε * P ^ 3 * B) =
        gaussW a d t * (gaussW a d xc / gaussW a d t) ^ θ * |y xc| +
          gaussW a d t * (ε * P ^ 3 * B) := by ring
    linarith
  have wu := hwt hν0 hu (fun x hx => (hval x hx).1)
  have wv := hwt one_pos hv (fun x hx => (hval x hx).2)
  intro x hx
  have hsub : Icc 0 x ⊆ Icc 0 xc := Icc_subset_Icc_right hx.2
  have hx1 : x ≤ 1 := hx.2.trans h.hxc1
  have h0x : (0 : ℝ) ∈ Icc 0 x := ⟨le_rfl, hx.1⟩
  have hxx : x ∈ Icc 0 x := ⟨hx.1, le_rfl⟩
  have hMV : ∀ {d C : ℝ} {y' y2 : ℝ → ℝ}, (∀ t, HasDerivAt y' (y2 t) t) → y' 0 = 0 → 0 ≤ C →
      (∀ t ∈ Icc 0 x, |gaussW a d t * (y2 t - a * t / d * y' t)| ≤ C) →
      gaussW a d x * |y' x| ≤ C := by
    intro d C y' y2 hd h0 hC hb
    have h1 := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
      (f := fun t => gaussW a d t * y' t)
      (fun t _ => (flux_hasDerivAt (a := a) (d := d) (hd t)).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht) h0x hxx
    beta_reduce at h1
    rw [h0, mul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (gaussW_pos a d x), abs_of_nonneg hx.1] at h1
    exact h1.trans (mul_le_of_le_one_right hC hx1)
  constructor
  · obtain ⟨X, hX⟩ : ∃ X, X = gaussW a ν xc ^ θ * B + ε * P ^ 3 * B := ⟨_, rfl⟩
    have hX1 : ε * P ^ 3 * B ≤ X := by
      rw [hX]
      have : 0 ≤ gaussW a ν xc ^ θ * B := mul_nonneg (rpow_nonneg (gaussW_pos _ _ _).le _) hB
      linarith
    have hX0 : 0 ≤ X := le_trans (by positivity) hX1
    rw [← hX]
    refine hMV R.du' R.u'0 (by positivity) fun t ht => ?_
    have htc := hsub ht
    have e : ν⁻¹ * (a * t * u' t + (lam - μ + E t) * u t + F t * v t) - a * t / ν * u' t =
        ν⁻¹ * ((lam - μ + E t) * u t + F t * v t) := by rw [div_eq_mul_inv]; ring
    rw [e, abs_mul, abs_mul, abs_of_pos (gaussW_pos a ν t), abs_of_pos hL0]
    have g0 := gaussW_pos a ν t
    have g1 := gaussW_le_one (x := t) ha0.le hν0
    obtain ⟨c1, c2⟩ := h.hcold t htc
    have q0 := (h.hE t htc.1).1
    have q1 := (h.hF t htc.1).1
    have q2 := wu t htc
    rw [← hX] at q2
    have q3 := (htwo t htc).2
    have q4 : |(lam - μ + E t) * u t + F t * v t| ≤ (3 * a + 1) * |u t| + ε * (2 * B) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_of_nonneg (by linarith [h.hμ1])]
        linarith [h.hlam2, h.hμ0]
      · rw [abs_mul, abs_of_nonneg q1]
        exact mul_le_mul c2 q3 (abs_nonneg _) hε0.le
    have q5 : gaussW a ν t * |(lam - μ + E t) * u t + F t * v t| ≤ (3 * a + 1) * X + X := by
      have r1 := mul_le_mul_of_nonneg_left q4 g0.le
      have r2 := mul_le_mul_of_nonneg_left q2 (by linarith : 0 ≤ 3 * a + 1)
      have r3 : gaussW a ν t * (ε * (2 * B)) ≤ 1 * (ε * (2 * B)) :=
        mul_le_mul_of_nonneg_right g1 (by positivity)
      have r4 : ε * (2 * B) ≤ ε * P ^ 3 * B := by
        have := mul_le_mul_of_nonneg_right e8 hB
        have h9 : 0 ≤ ε * B := by positivity
        linarith
      have r5 : gaussW a ν t * ((3 * a + 1) * |u t| + ε * (2 * B)) =
          (3 * a + 1) * (gaussW a ν t * |u t|) + gaussW a ν t * (ε * (2 * B)) := by ring
      linarith
    have q6 : gaussW a ν t * (ν⁻¹ * |(lam - μ + E t) * u t + F t * v t|) =
        ν⁻¹ * (gaussW a ν t * |(lam - μ + E t) * u t + F t * v t|) := by ring
    rw [q6]
    have q7 := mul_le_mul hL2 q5 (by positivity) (by norm_num)
    have q8 : 2 * X ≤ a * X := mul_le_mul_of_nonneg_right (by linarith) hX0
    linarith
  · obtain ⟨X, hX⟩ : ∃ X, X = gaussW a 1 xc ^ θ * B + ε * P ^ 3 * B := ⟨_, rfl⟩
    have hX1 : ε * P ^ 3 * B ≤ X := by
      rw [hX]
      have : 0 ≤ gaussW a 1 xc ^ θ * B := mul_nonneg (rpow_nonneg (gaussW_pos _ _ _).le _) hB
      linarith
    have hX0 : 0 ≤ X := le_trans (by positivity) hX1
    rw [← hX]
    refine hMV R.dv' R.v'0 (by positivity) fun t ht => ?_
    have htc := hsub ht
    have e : a * t * v' t + lam * v t - ν⁻¹ * E t * u t - ν⁻¹ * F t * v t - a * t / 1 * v' t =
        lam * v t - ν⁻¹ * (E t * u t + F t * v t) := by ring
    rw [e, abs_mul, abs_of_pos (gaussW_pos a 1 t)]
    have g0 := gaussW_pos a 1 t
    have g1 := gaussW_le_one (x := t) (d := 1) ha0.le one_pos
    obtain ⟨c1, c2⟩ := h.hcold t htc
    have q0 := (h.hE t htc.1).1
    have q1 := (h.hF t htc.1).1
    have q2 := wv t htc
    rw [← hX] at q2
    obtain ⟨q3, q3'⟩ := htwo t htc
    have q4 : |lam * v t - ν⁻¹ * (E t * u t + F t * v t)| ≤ 3 * a * |v t| + 8 * (ε * B) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_right h.hlam2 (abs_nonneg _)
      · rw [abs_mul, abs_of_pos hL0]
        have r1 := abs_add_le (E t * u t) (F t * v t)
        rw [abs_mul, abs_mul, abs_of_nonneg q0, abs_of_nonneg q1] at r1
        have r2 := mul_le_mul c1 q3 (abs_nonneg _) hε0.le
        have r3 := mul_le_mul c2 q3' (abs_nonneg _) hε0.le
        have r4 := mul_le_mul hL2 (r1.trans (add_le_add r2 r3)) (abs_nonneg _) (by norm_num)
        linarith
    have r1 := mul_le_mul_of_nonneg_left q4 g0.le
    have r2 := mul_le_mul_of_nonneg_left q2 (by linarith : 0 ≤ 3 * a)
    have r3 : gaussW a 1 t * (8 * (ε * B)) ≤ 1 * (8 * (ε * B)) :=
      mul_le_mul_of_nonneg_right g1 (by positivity)
    have r4 : 8 * (ε * B) ≤ ε * P ^ 3 * B := by
      have := mul_le_mul_of_nonneg_right e8 hB
      linarith
    have r5 : gaussW a 1 t * (3 * a * |v t| + 8 * (ε * B)) =
        3 * a * (gaussW a 1 t * |v t|) + gaussW a 1 t * (8 * (ε * B)) := by ring
    have r6 : 1 * X ≤ 5 * a * X := mul_le_mul_of_nonneg_right (by linarith) hX0
    linarith

/-- **The cold side: the gradients** `|u'|, |v'| ≤ 9aPB`. -/
theorem cold_deriv (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {B : ℝ} (hu : |u xc| ≤ B) (hv : |v xc| ≤ B) :
    ∀ x ∈ Icc 0 xc, |u' x| ≤ 9 * a * P * B ∧ |v' x| ≤ 9 * a * P * B := by
  obtain ⟨ha0, hν0, hL0, hL1, hL2, hP, hlam, hexp, -, -, -⟩ := h.basic
  obtain ⟨-, -, -, e5, -, -⟩ := h.eps
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hε0 := h.hε0
  have hxc0 := h.hxc0
  have key : ∀ {d Y : ℝ}, 1 / 2 ≤ d → ∀ x ∈ Icc 0 xc, 0 ≤ Y →
      gaussW a d x * Y ≤ 8 * a * (gaussW a d xc ^ θ * B + ε * P ^ 3 * B) → Y ≤ 9 * a * P * B := by
    intro d Y hd x hx hY hle
    have hd0 : 0 < d := by linarith
    have g0 := gaussW_pos a d xc
    have g1 := gaussW_anti (a := a) (d := d) ha0.le hd0 hx.1 hx.2
    have g2 : exp (-a) ≤ gaussW a d xc := by
      have := weight_inv (a := a) (d := d) (x := xc) (θ := 1) ha0.le hd (by linarith) h.hxc1
        le_rfl
      rwa [rpow_one] at this
    have g3 : gaussW a d xc ^ θ ≤ gaussW a d xc * P := by
      have h1 : gaussW a d xc ^ θ = gaussW a d xc * gaussW a d xc ^ (θ - 1) := by
        rw [← rpow_one_add' g0.le (by linarith [h.hθ0])]
        congr 1; ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h.hexpP) g0.le
      rw [gaussW_rpow]
      refine exp_le_exp.mpr ?_
      rw [div_le_iff₀ (by linarith)]
      have h2 : xc ^ 2 ≤ 1 := pow_le_one₀ (by linarith) h.hxc1
      have h3 : (1 - θ) * a * xc ^ 2 ≤ 1 / 4 * a * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [h.hθ0]) ha0.le) h2 (sq_nonneg _)
          (by linarith)
      have h4 : a / 2 * 1 ≤ a / 2 * (2 * d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have g4 : ε * P ^ 3 ≤ gaussW a d xc := by
      have h1 : ε * P ^ 3 * exp a ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ ε * P ^ 3)
        have h2 : ε * P ^ 3 * P ^ 2 = ε * P ^ 5 := by ring
        linarith
      have h2 : ε * P ^ 3 ≤ exp (-a) := by
        rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos a)]; exact h1
      exact h2.trans g2
    have h1 : gaussW a d xc * Y ≤ gaussW a d x * Y := mul_le_mul_of_nonneg_right g1 hY
    have h2 : gaussW a d xc ^ θ * B + ε * P ^ 3 * B ≤ gaussW a d xc * ((P + 1) * B) := by
      have r1 := mul_le_mul_of_nonneg_right g3 hB
      have r2 := mul_le_mul_of_nonneg_right g4 hB
      have r3 : gaussW a d xc * ((P + 1) * B) = gaussW a d xc * P * B + gaussW a d xc * B := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 8 * a)
    have h4 : gaussW a d xc * Y ≤ gaussW a d xc * (8 * a * ((P + 1) * B)) := by
      have r3 : 8 * a * (gaussW a d xc * ((P + 1) * B)) =
          gaussW a d xc * (8 * a * ((P + 1) * B)) := by ring
      linarith
    have h5 := le_of_mul_le_mul_left h4 g0
    have h6 : 8 * (P + 1) ≤ 9 * P := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg ha0.le hB)
    have r1 : 8 * a * ((P + 1) * B) = 8 * (P + 1) * (a * B) := by ring
    have r2 : 9 * a * P * B = 9 * P * (a * B) := by ring
    linarith
  intro x hx
  obtain ⟨f1, f2⟩ := cold_flux h R hu hv x hx
  exact ⟨key h.hν1 x hx (abs_nonneg _) f1, key (by norm_num) x hx (abs_nonneg _) f2⟩

/-- **The cold side: the lower bound** of the temperature near `x_c` (Lemma `uc8:coldcomp` (b)). -/
theorem cold_lower (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {B : ℝ} (hu : |u xc| ≤ B) (hv : |v xc| ≤ B)
    (hpos : 0 < v xc) :
    ∀ x ∈ Icc (xc - 1 / a) xc, v xc / 30 - ε * P ^ 3 * B ≤ v x := by
  obtain ⟨ha0, hν0, hL0, hL1, hL2, hP, hlam, hexp, -, -, -⟩ := h.basic
  obtain ⟨-, -, -, -, -, e8⟩ := h.eps
  obtain ⟨hud, hud', hvd, hvd'⟩ := R.diff
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hε0 := h.hε0
  have hxc0 : 0 < xc := by linarith [h.hxc0]
  have ev : deriv v = v' := funext fun z => (R.dv z).deriv
  have htwo := cold_two h R hu hv
  have hov : ∀ x, odeOp 1 (fun x => a * x) (fun _ => lam) v x =
      ν⁻¹ * (E x * u x + F x * v x) := by
    intro x
    unfold odeOp
    rw [ev, (R.dv' x).deriv]
    ring
  have h1a : 1 / a ≤ 1 / 50000 := one_div_le_one_div_of_le (by norm_num) h.ha
  intro x hx
  have hx0 : 0 ≤ x := by linarith [hx.1, h.hxc0]
  have h1 := coldcomp_b (d := 1) (a := a) (xc := xc) (lam := lam) (Θ := 3) (G := 8 * ε * B)
    (y := v) (g := fun x => ν⁻¹ * (E x * u x + F x * v x)) (U := univ)
    one_pos ha0 hxc0 (by linarith) (by norm_num) (by rw [div_le_iff₀ ha0]; exact h.hlam2)
    isOpen_univ (subset_univ _) (fun z _ => hvd z) (fun z _ => hvd' z)
    (by rw [ev]; exact R.v'0) hpos (fun z _ => hov z)
    (fun z hz => by
      rw [abs_mul, abs_of_pos hL0]
      obtain ⟨q3, q3'⟩ := htwo z hz
      obtain ⟨c1, c2⟩ := h.hcold z hz
      have r1 := abs_add_le (E z * u z) (F z * v z)
      rw [abs_mul, abs_mul, abs_of_nonneg (h.hE z hz.1).1, abs_of_nonneg (h.hF z hz.1).1] at r1
      have r2 := mul_le_mul c1 q3 (abs_nonneg _) hε0.le
      have r3 := mul_le_mul c2 q3' (abs_nonneg _) hε0.le
      have r4 := mul_le_mul hL2 (r1.trans (add_le_add r2 r3)) (abs_nonneg _) (by norm_num)
      linarith) x ⟨hx0, hx.2⟩
  have h2 : 1 / 30 ≤ (gaussW a 1 xc / gaussW a 1 x) ^ (3 : ℝ) := by
    have e : gaussW a 1 xc / gaussW a 1 x = exp (-(a * (xc ^ 2 - x ^ 2) / 2)) := by
      unfold gaussW
      rw [← exp_sub]; congr 1; ring
    rw [e, ← exp_mul]
    have h3 : xc ^ 2 - x ^ 2 ≤ 1 / a * 2 := by
      have h4 : xc ^ 2 - x ^ 2 = (xc - x) * (xc + x) := by ring
      rw [h4]
      exact mul_le_mul (by linarith [hx.1]) (by linarith [hx.2, h.hxc1]) (by linarith) (by positivity)
    have h5 : a * (xc ^ 2 - x ^ 2) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left h3 ha0.le
      have h6 : a * (1 / a * 2) = 2 := by field_simp
      linarith
    have h7 : exp (-3 : ℝ) ≤ exp (-(a * (xc ^ 2 - x ^ 2) / 2) * 3) := exp_le_exp.mpr (by linarith)
    refine le_trans ?_ h7
    rw [exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (exp_pos 3) ?_
    have h8 : exp (3 : ℝ) = exp 1 * exp 1 * exp 1 := by
      rw [← exp_add, ← exp_add]; norm_num
    rw [h8]
    have h9 := exp_one_lt_d9
    have h10 := exp_pos (1 : ℝ)
    have h11 : exp 1 * exp 1 ≤ 2.72 * 2.72 := mul_le_mul (by linarith) (by linarith) h10.le (by norm_num)
    have h12 : exp 1 * exp 1 * exp 1 ≤ 2.72 * 2.72 * 2.72 :=
      mul_le_mul h11 (by linarith) h10.le (by norm_num)
    linarith
  have h3 : 8 * ε * B / lam ≤ ε * P ^ 3 * B := by
    rw [div_le_iff₀ (by linarith)]
    have q1 := mul_le_mul_of_nonneg_right e8 hB
    have q2 : ε * P ^ 3 * B * 1 ≤ ε * P ^ 3 * B * lam :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h4 := mul_le_mul_of_nonneg_right h2 hpos.le
  linarith

end

end ThermoBlowup.FrameCol
