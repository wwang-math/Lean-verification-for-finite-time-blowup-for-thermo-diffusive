/-
Copyright (c) 2026. All rights reserved.

# The endpoint estimates (`pocketv4:endpoints`)

Near `x = 1` (`|x - 1| ≤ a⁻²`, which contains `x = 1 + O(Z/P)` for large `a`), on the annulus
`N₀ ≤ |b|ℰ_a ≤ a²/(1 - ν)`: `|V₁| ≤ C(1 + a/N₀)`, `|V_ν| ≤ C`, `|U + ax| ≤ C|b|/x`,
`|V₁ - U| ≥ ca`, `Re(V_ν + ax/(2ν)) ≥ ca` (`pocket_endpoints`).  The even solutions are Kummer
functions at `s = ax²/(2d)` (`even_logDeriv_kummer_at`); the thermal branch holds at every base
point `x ≥ 1/2` (`pocket_thermal_branch_at`).
-/
import ThermoBlowup.KummerGexp

open Real Set Filter Topology Metric Complex

namespace ThermoBlowup

/-- The Gaussian is the recessive solution for `λ = -a`, at any base point `X₁ ≥ 1/2`:
`recUlow 1 a X₁ (-a) = -aX₁`. -/
theorem recUlow_gaussian_at {a X₁ : ℝ} (ha : 3200 ≤ a) (hX₁ : 1 / 2 ≤ X₁) :
    recUlow 1 a X₁ (-(a : ℂ)) = -((a * X₁ : ℝ) : ℂ) := by
  have ha0 : 0 < a := by linarith
  have hX₁0 : 0 < X₁ := by linarith
  have haX : 200 * 1 ≤ a * X₁ ^ 2 := by nlinarith
  have hlam : 32 * 1 * ‖-(a : ℂ)‖ ≤ (a * X₁) ^ 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; nlinarith
  set gm : ℝ → ℂ := fun x => Complex.exp (((-(a * x ^ 2 / 2)) : ℝ) : ℂ) with hgm
  have hq : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -(a * x ^ 2 / 2)) (-(a * x)) x := by
    intro x
    have := (((hasDerivAt_pow 2 x).const_mul a).div_const 2).neg
    refine this.congr_deriv ?_
    push_cast; ring
  have hm : ∀ x, HasDerivAt gm (-((a * x : ℝ) : ℂ) * gm x) x := by
    intro x
    have := (hq x).ofReal_comp.cexp
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp only [hgm]
    push_cast; ring
  have hm1 : ∀ x, HasDerivAt (fun x => -((a * x : ℝ) : ℂ) * gm x)
      ((((a * x : ℝ) : ℂ) ^ 2 - a) * gm x) x := by
    intro x
    have hl : HasDerivAt (fun x : ℝ => -((a * x : ℝ) : ℂ)) (-(a : ℂ)) x := by
      have := ((hasDerivAt_id' x).const_mul a).ofReal_comp.neg
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      simp
    refine ((hl.mul (hm x)).congr_deriv ?_)
    ring
  have hode : ∀ x, X₁ ≤ x → ((1 : ℝ) : ℂ) * ((((a * x : ℝ) : ℂ) ^ 2 - a) * gm x) +
      (a * x : ℝ) * (-((a * x : ℝ) : ℂ) * gm x) = -(a : ℂ) * gm x := by
    intro x _; push_cast; ring
  have hnz : ∀ x, X₁ ≤ x → gm x ≠ 0 := fun x _ => Complex.exp_ne_zero _
  have hb : ∀ x, X₁ ≤ x → ‖-((a * x : ℝ) : ℂ) * gm x / gm x - rootVmd a 1 (-(a : ℂ)) x‖ ≤ 12 / x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hlam16 : 16 * 1 * ‖-(a : ℂ)‖ ≤ (a * X₁) ^ 2 := by linarith [norm_nonneg (-(a : ℂ))]
    obtain ⟨hsq, -, hre, -⟩ := rootQ_facts_low (x := x) one_pos hlam16 hX₁0.le hx
    set Q := rootQ a 1 (-(a : ℂ)) x with hQdef
    have hQre0 : 0 ≤ Q.re := le_trans (by positivity) hre
    have hQa : a * x ≤ ‖Q + ((a * x : ℝ) : ℂ)‖ := by
      have : (Q + ((a * x : ℝ) : ℂ)).re = Q.re + a * x := by simp
      have h2 := Complex.re_le_norm (Q + ((a * x : ℝ) : ℂ))
      linarith
    have hQa0 : Q + ((a * x : ℝ) : ℂ) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hQa; have : 0 < a * x := by positivity
      linarith
    have hsq' : Q ^ 2 = ((a * x : ℝ) : ℂ) ^ 2 - 4 * a := by
      rw [hsq]; unfold rootW; push_cast; ring
    have hval : -((a * x : ℝ) : ℂ) * gm x / gm x - rootVmd a 1 (-(a : ℂ)) x =
        -(2 * a) / (Q + ((a * x : ℝ) : ℂ)) := by
      rw [mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]
      unfold rootVmd
      rw [← hQdef]
      field_simp
      push_cast at hsq' ⊢
      linear_combination hsq'
    rw [hval, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha0, div_le_div_iff₀ (by positivity) hx0]
    have : (‖(2 : ℂ)‖) = 2 := by norm_num
    rw [this]
    nlinarith
  have := recUlow_eq (d := 1) (a := a) (X₁ := X₁) (lam := -(a : ℂ)) ha0 one_pos hX₁0
    haX hlam hm hm1 hode hnz hb
  rw [this, mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]

/-- **The thermal branch at a base point `x ≥ 1/2`** (`pocketv4:thermalbranch`, "uniform for
`x ≥ x_c`"): `|U(x) + ax + 2b/x| ≤ 1248|b|/(ax³)` for `a ≥ 3200`, `|b| < 1/2`, where
`U(x) = recUlow 1 a x (2ab - a)` is the recessive logarithmic derivative at `x`. -/
theorem pocket_thermal_branch_at {a x : ℝ} (ha : 3200 ≤ a) (hx : 1 / 2 ≤ x) {b : ℂ}
    (hb : ‖b‖ < 1 / 2) :
    ‖recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ) + 2 * b / x‖ ≤
      1248 * ‖b‖ / (a * x ^ 3) := by
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  have haX : 200 * 1 ≤ a * x ^ 2 := by nlinarith
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  set F : ℂ → ℂ := fun b => recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ) + 2 * b / x
    with hF
  have hmap : ∀ b : ℂ, ‖b‖ < 1 / 2 → 2 * (a : ℂ) * b - a ∈ lowDisc 1 a x := by
    intro b hb
    show 32 * 1 * ‖2 * (a : ℂ) * b - a‖ < (a * x) ^ 2
    have : ‖2 * (a : ℂ) * b - a‖ ≤ a * (2 * ‖b‖ + 1) := by
      calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = 2 * a * ‖b‖ + a := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
        _ = a * (2 * ‖b‖ + 1) := by ring
    have hx2 : a ^ 2 / 4 ≤ (a * x) ^ 2 := by
      have hxx : 1 / 4 ≤ x ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hxx (sq_nonneg a)
      rw [mul_pow]; linarith
    nlinarith [norm_nonneg b]
  have hdiff : DifferentiableOn ℂ F (Metric.ball 0 (1 / 2)) := by
    intro b hb
    have hb' : ‖b‖ < 1 / 2 := by simpa using hb
    have h1 : DifferentiableAt ℂ (recUlow 1 a x) (2 * (a : ℂ) * b - a) :=
      (recUlow_differentiableOn ha0 one_pos hx0 haX).differentiableAt
        ((lowDisc_isOpen 1 a x).mem_nhds (hmap b hb'))
    have h2 : DifferentiableAt ℂ (fun b : ℂ => 2 * (a : ℂ) * b - a) b := by fun_prop
    have h3 := h1.comp b h2
    exact ((h3.add_const _).add ((differentiableAt_id.const_mul 2).div_const _)).differentiableWithinAt
  have hF0 : F 0 = 0 := by
    simp only [hF, mul_zero, zero_sub, zero_div, add_zero]
    rw [recUlow_gaussian_at ha hx]
    ring
  -- the bound `|F| ≤ 624/a` on the disc
  have hbound : ∀ b : ℂ, ‖b‖ < 1 / 2 → ‖F b‖ ≤ 624 / (a * x ^ 3) := by
    intro b hb
    have hl := hmap b hb
    have hl' : 32 * 1 * ‖2 * (a : ℂ) * b - a‖ ≤ (a * x) ^ 2 := le_of_lt hl
    obtain ⟨gm, gm1, gm2, hm, hm1, -, -, hodem, hmnz, hlim, hmb⟩ :=
      recessive_exists_low (d := 1) (lam := 2 * (a : ℂ) * b - a) (X₁ := x) ha0 one_pos hx0
        haX hl'
    have hU := recUlow_eq (d := 1) (a := a) (X₁ := x) ha0 one_pos hx0 haX hl' hm
      hm1 hodem (fun x _ => hmnz x) hmb
    have hode1 : ∀ y, x ≤ y → gm2 y + (a * y : ℝ) * gm1 y = (2 * (a : ℂ) * b - a) * gm y := by
      intro x hx
      have := hodem x hx
      push_cast at this ⊢
      linear_combination this
    have hexp := recessive_U_expansion (lam := 2 * (a : ℂ) * b - a) ha0 hx0 (by linarith)
      (by linarith) hm hm1 hode1 (fun x _ => hmnz x) hmb hlim x le_rfl
    have hb2 : (2 * (a : ℂ) * b - a) / a + 1 = 2 * b := by
      have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
      field_simp; ring
    rw [hb2] at hexp
    simp only [hF]
    rw [hU]
    refine hexp.trans ?_
    have hn : ‖2 * (a : ℂ) * b - a‖ ≤ 2 * a := by
      calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = 2 * a * ‖b‖ + a := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
        _ ≤ 2 * a := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ‖2 * (a : ℂ) * b - a‖ / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
    have h2 : ‖2 * (a : ℂ) * b - a‖ ^ 2 / a ^ 2 ≤ 4 := by
      rw [← div_pow]; nlinarith [div_nonneg (norm_nonneg (2 * (a : ℂ) * b - a)) ha0.le]
    have h3 : 4 * ‖2 * (a : ℂ) * b - a‖ ^ 2 / a ^ 2 ≤ 16 := by rw [mul_div_assoc]; linarith
    have h4 : 40 * ‖2 * (a : ℂ) * b - a‖ / a ≤ 80 := by rw [mul_div_assoc]; linarith
    have h5 : 528 + 4 * ‖2 * (a : ℂ) * b - a‖ ^ 2 / a ^ 2 + 40 * ‖2 * (a : ℂ) * b - a‖ / a ≤ 624 := by
      linarith
    have hax : 0 < a * x ^ 3 := by positivity
    nlinarith
  -- the Schwarz lemma
  have hmaps : MapsTo F (Metric.ball 0 (1 / 2)) (Metric.closedBall (F 0) (624 / (a * x ^ 3))) := by
    intro b hb
    rw [hF0, Metric.mem_closedBall, dist_zero_right]
    exact hbound b (by simpa using hb)
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps (by simpa using hb)
  rw [hF0, dist_zero_right, dist_zero_right] at hs
  have : 624 / (a * x ^ 3) / (1 / 2) * ‖b‖ = 1248 * ‖b‖ / (a * x ^ 3) := by field_simp; ring
  rw [this] at hs
  exact hs

/-- **The even solutions at a general point** (Kummer form at `s = ax²/(2d)`):
`V_d(x) + ax/d = (ax/d)M_s/M`. -/
theorem even_logDeriv_kummer_at {d : ℝ} (hd : 0 < d) (a : ℝ) (b : ℂ) (x : ℝ)
    (hM : kumM b (a * x ^ 2 / (2 * d)) ≠ 0) :
    serSol d a 0 (2 * a * b - a) x ≠ 0 ∧
    serSol1 d a 0 (2 * a * b - a) x / serSol d a 0 (2 * a * b - a) x =
      ((a * x / d : ℝ) : ℂ) * kumM1 b (a * x ^ 2 / (2 * d)) / kumM b (a * x ^ 2 / (2 * d)) -
        ((a * x / d : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := serSol_kummer_transform hd a b x
  have e1 := serSol_kummer hd a b x
  have e2 := serSol1_kummer hd a b x
  rw [e1] at h1 h2
  rw [e2] at h2
  have hE : Complex.exp ((-(a * x ^ 2 / (2 * d)) : ℝ)) ≠ 0 := Complex.exp_ne_zero _
  refine ⟨by rw [h1]; exact mul_ne_zero hE hM, ?_⟩
  rw [h1, h2]
  field_simp

/-- **Upper growth of `G`**: `G(s') ≤ G(s)e^{2(s' - s)}` for `S_* ≤ s ≤ s'`. -/
lemma kumG_growth_upper {s s' : ℝ} (hs : kumS ≤ s) (hss' : s ≤ s') :
    kumG s' ≤ kumG s * Real.exp (2 * (s' - s)) := by
  have hDer : ∀ y, HasDerivAt (fun y => kumG y * Real.exp (-(2 * y)))
      (kumF y * Real.exp (-(2 * y)) + kumG y * (Real.exp (-(2 * y)) * (-2))) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => -(2 * y)) (-2) y := by
      have h := ((hasDerivAt_id' y).const_mul (2 : ℝ)).neg
      simp only [mul_one] at h
      exact h
    exact (kumG_hasDerivAt y).mul h1.exp
  have hanti : AntitoneOn (fun y => kumG y * Real.exp (-(2 * y))) (Ici kumS) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici kumS)
    · exact fun y _ => (hDer y).continuousAt.continuousWithinAt
    · intro y _; exact (hDer y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : kumS ≤ y := le_of_lt hy
      rw [(hDer y).deriv]
      have hy0 : 0 < y := lt_of_lt_of_le (by linarith [kumS_ge]) hy'
      obtain ⟨hq1, -, -⟩ := kum_q_bounds hy'
      have hF := kumF_pos hy0.le
      have hG : kumF y ≤ 2 * kumG y := by rw [le_div_iff₀ hF] at hq1; linarith
      have hE := Real.exp_pos (-(2 * y))
      nlinarith
  have h := hanti hs (le_trans hs hss') hss'
  simp only at h
  have e : kumG s' = kumG s' * Real.exp (-(2 * s')) * Real.exp (2 * s') := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have e2 : kumG s * Real.exp (2 * (s' - s)) =
      kumG s * Real.exp (-(2 * s)) * Real.exp (2 * s') := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e, e2]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- `|G'/G - 1| ≤ 1/s` for `s ≥ S_*`. -/
lemma kumF_div_kumG_sub_one {s : ℝ} (hs : kumS ≤ s) : |kumF s / kumG s - 1| ≤ 1 / s := by
  have hS := kumS_ge
  have hs0 : 0 < s := by linarith
  have hG := kumG_pos hs0
  obtain ⟨-, -, hg⟩ := kum_q_bounds hs
  set Cg := 4 + 4 * (672 * Real.exp 6 + 12) with hCg
  have hCgS : Cg = 4 + 2 * kumS := by rw [hCg, kumS]; ring
  set X := 2 * s * kumF s / kumG s with hX
  have e : kumF s / kumG s - 1 = ((X - (2 * s - 1 - 1 / s)) - 1 - 1 / s) / (2 * s) := by
    rw [hX]; field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * s), div_le_div_iff₀ (by positivity) hs0]
  have h1 : |X - (2 * s - 1 - 1 / s) - 1 - 1 / s| ≤ Cg / s ^ 2 + 1 + 1 / s := by
    have k := abs_sub (X - (2 * s - 1 - 1 / s)) (1 + 1 / s)
    have k2 : |1 + 1 / s| = 1 + 1 / s := abs_of_pos (by positivity)
    rw [show X - (2 * s - 1 - 1 / s) - 1 - 1 / s = X - (2 * s - 1 - 1 / s) - (1 + 1 / s) by ring]
    linarith
  have h2 : (Cg / s ^ 2 + 1 + 1 / s) * s ≤ 1 * (2 * s) := by
    have e2 : (Cg / s ^ 2 + 1 + 1 / s) * s = Cg / s + s + 1 := by field_simp
    rw [e2]
    have h3 : Cg / s ≤ 3 := by
      rw [div_le_iff₀ hs0, hCgS]; linarith
    linarith
  calc |X - (2 * s - 1 - 1 / s) - 1 - 1 / s| * s ≤ (Cg / s ^ 2 + 1 + 1 / s) * s :=
        mul_le_mul_of_nonneg_right h1 hs0.le
    _ ≤ 1 * (2 * s) := h2

/-- **The Kummer quotient**: from the small-parameter estimates, `q = M'/M` satisfies
`|q - 1| ≤ |G'/G - 1| + 4/|bG| + 16η` and `|q| ≥ 1/6`. -/
lemma kum_quotient {M M' b : ℂ} {G F η : ℝ} (hG : 0 < G) (hF : 0 < F)
    (hr0 : 1 / 2 ≤ F / G) (hr1 : F / G ≤ 2) (hβ : 2 ≤ ‖b * (G : ℂ)‖) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 8) (hM : ‖M - (1 + b * G)‖ ≤ η * ‖b * (G : ℂ)‖)
    (hM' : ‖M' - b * F‖ ≤ η * ‖b * (F : ℂ)‖) :
    M ≠ 0 ∧ ‖M' / M - 1‖ ≤ |F / G - 1| + 4 / ‖b * (G : ℂ)‖ + 16 * η ∧ 1 / 6 ≤ ‖M' / M‖ := by
  obtain ⟨hM0, h1β, τ, hτ, hq⟩ := kum_logderiv_ratio hβ hη0 hη hM hM'
  set β : ℂ := b * G with hβdef
  set r : ℝ := F / G with hrdef
  have hGc : (G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  have hbF : b * (F : ℂ) = (r : ℂ) * β := by
    rw [hrdef, hβdef]; push_cast; field_simp
  have hβn : 0 < ‖β‖ := by linarith
  have h1βn : ‖β‖ / 2 ≤ ‖1 + β‖ := by
    have := norm_sub_norm_le β (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, add_comm] at this
    linarith
  have h1βp : 0 < ‖1 + β‖ := by linarith
  rw [hbF] at hq
  have hr0' : 0 < r := by linarith
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0']
  refine ⟨hM0, ?_, ?_⟩
  · have e : M' / M - 1 = ((r : ℂ) - 1) - (r : ℂ) / (1 + β) + (r : ℂ) * β / (1 + β) * τ := by
      rw [hq]; field_simp; ring
    rw [e]
    have k1 : ‖(r : ℂ) - 1‖ = |r - 1| := by
      rw [show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs]
    have k2 : ‖(r : ℂ) / (1 + β)‖ ≤ 4 / ‖β‖ := by
      rw [norm_div, hrn, div_le_div_iff₀ h1βp hβn]
      nlinarith
    have k3 : ‖(r : ℂ) * β / (1 + β) * τ‖ ≤ 16 * η := by
      rw [norm_mul, norm_div, norm_mul, hrn]
      have k4 : r * ‖β‖ / ‖1 + β‖ ≤ 4 := by
        rw [div_le_iff₀ h1βp]; nlinarith
      calc r * ‖β‖ / ‖1 + β‖ * ‖τ‖ ≤ 4 * (4 * η) :=
            mul_le_mul k4 hτ (norm_nonneg _) (by norm_num)
        _ = 16 * η := by ring
    calc ‖((r : ℂ) - 1) - (r : ℂ) / (1 + β) + (r : ℂ) * β / (1 + β) * τ‖ ≤
        ‖(r : ℂ) - 1‖ + ‖(r : ℂ) / (1 + β)‖ + ‖(r : ℂ) * β / (1 + β) * τ‖ := by
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ |r - 1| + 4 / ‖β‖ + 16 * η := by rw [k1]; linarith
  · rw [hq, norm_mul, norm_div, norm_mul, hrn]
    have hτ1 : 1 / 2 ≤ ‖1 + τ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-τ)
      rw [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith
    have hfrac : 2 / 3 ≤ ‖β‖ / ‖1 + β‖ := by
      rw [le_div_iff₀ h1βp]
      have := norm_add_le (1 : ℂ) β
      rw [norm_one] at this
      nlinarith
    calc 1 / 6 = 1 / 2 * (2 / 3) * (1 / 2) := by norm_num
      _ ≤ r * (‖β‖ / ‖1 + β‖) * ‖1 + τ‖ := by
          apply mul_le_mul (mul_le_mul hr0 hfrac (by norm_num) hr0'.le) hτ1 (by norm_num)
          positivity
      _ = r * ‖β‖ / ‖1 + β‖ * ‖1 + τ‖ := by ring

/-- **The even endpoint quotient in Kummer form**: at `s = ax²/(2d) ≥ S_*`, with
`η = 4|b|w(b, s) ≤ 1/8`, `|b| ≤ 1/4` and `|b|G(s) ≥ 2`: `g(x) ≠ 0` and `V_d(x) = (ax/d)(q - 1)` with
`|q - 1| ≤ 1/s + 4/(|b|G(s)) + 16η`, `|q| ≥ 1/6`. -/
lemma kum_endpoint {d a x : ℝ} {b : ℂ} (hd : 0 < d) (hs : kumS ≤ a * x ^ 2 / (2 * d))
    (hb4 : ‖b‖ ≤ 1 / 4) (hη : 4 * ‖b‖ * kumW b (a * x ^ 2 / (2 * d)) ≤ 1 / 8)
    (hβ : 2 ≤ ‖b‖ * kumG (a * x ^ 2 / (2 * d))) :
    serSol d a 0 (2 * a * b - a) x ≠ 0 ∧
    ∃ q : ℂ, serSol1 d a 0 (2 * a * b - a) x / serSol d a 0 (2 * a * b - a) x =
        ((a * x / d : ℝ) : ℂ) * (q - 1) ∧
      ‖q - 1‖ ≤ 1 / (a * x ^ 2 / (2 * d)) + 4 / (‖b‖ * kumG (a * x ^ 2 / (2 * d))) +
        16 * (4 * ‖b‖ * kumW b (a * x ^ 2 / (2 * d))) ∧
      1 / 6 ≤ ‖q‖ := by
  set s := a * x ^ 2 / (2 * d) with hsdef
  have hS := kumS_ge
  have hs0 : 0 < s := by linarith
  have hG := kumG_pos hs0
  have hF := kumF_pos hs0.le
  have hW0 : 0 ≤ kumW b s := by
    unfold kumW; have := harmR_nonneg (⌈4 * s⌉₊ + 1); positivity
  set η := 4 * ‖b‖ * kumW b s with hηdef
  have hη0 : 0 ≤ η := by positivity
  have h1 : ‖kumM b s - (1 + b * kumG s)‖ ≤ η * ‖b * (kumG s : ℂ)‖ := by
    have k := kumM_small hb4 hs0.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG, hηdef]
    calc ‖kumM b s - (1 + b * kumG s)‖ = ‖kumM b s - 1 - b * kumG s‖ := by congr 1; ring
      _ ≤ 4 * ‖b‖ ^ 2 * kumW b s * kumG s := k
      _ = 4 * ‖b‖ * kumW b s * (‖b‖ * kumG s) := by ring
  have h1' : ‖kumM1 b s - b * kumF s‖ ≤ η * ‖b * (kumF s : ℂ)‖ := by
    have k := kumM1_small hb4 hs0.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF, hηdef]
    calc ‖kumM1 b s - b * kumF s‖ ≤ 4 * ‖b‖ ^ 2 * kumW b s * kumF s := k
      _ = 4 * ‖b‖ * kumW b s * (‖b‖ * kumF s) := by ring
  have hβ' : 2 ≤ ‖b * (kumG s : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG]; exact hβ
  obtain ⟨hq1, hq2, -⟩ := kum_q_bounds hs
  have hr0 : 1 / 2 ≤ kumF s / kumG s := by
    rw [le_div_iff₀ hG]; rw [div_le_iff₀ hF] at hq2; linarith
  have hr1 : kumF s / kumG s ≤ 2 := by
    rw [div_le_iff₀ hG]; rw [le_div_iff₀ hF] at hq1; linarith
  obtain ⟨hM0, hq, hqlow⟩ := kum_quotient hG hF hr0 hr1 hβ' hη0 hη h1 h1'
  obtain ⟨hg0, hV⟩ := even_logDeriv_kummer_at hd a b x hM0
  refine ⟨hg0, kumM1 b s / kumM b s, ?_, ?_, hqlow⟩
  · rw [hV]; ring
  · have hFG := kumF_div_kumG_sub_one hs
    have e : ‖b * (kumG s : ℂ)‖ = ‖b‖ * kumG s := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG]
    rw [e] at hq
    linarith

/-- `G(s) ≥ G(s')e^{-2δ}` for `s, s' ≥ S_*`, `|s - s'| ≤ δ`. -/
lemma kumG_near {s s' δ : ℝ} (hs : kumS ≤ s) (hs' : kumS ≤ s') (hδ : |s - s'| ≤ δ) :
    kumG s' * Real.exp (-(2 * δ)) ≤ kumG s := by
  have hS := kumS_ge
  have hG' := kumG_pos (show 0 < s' by linarith)
  rcases le_total s' s with h | h
  · have k := kumG_growth hs' h
    have e1 : 1 ≤ Real.exp ((s - s') / 2) := Real.one_le_exp (by linarith)
    have e2 : Real.exp (-(2 * δ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith [abs_nonneg (s - s')]
    calc kumG s' * Real.exp (-(2 * δ)) ≤ kumG s' * 1 := mul_le_mul_of_nonneg_left e2 hG'.le
      _ ≤ kumG s' * Real.exp ((s - s') / 2) := mul_le_mul_of_nonneg_left e1 hG'.le
      _ ≤ kumG s := k
  · have k := kumG_growth_upper hs h
    have hd : s' - s ≤ δ := by have := neg_abs_le (s - s'); linarith
    have e : Real.exp (2 * (s' - s)) * Real.exp (-(2 * δ)) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
    calc kumG s' * Real.exp (-(2 * δ)) ≤ kumG s * Real.exp (2 * (s' - s)) * Real.exp (-(2 * δ)) :=
          mul_le_mul_of_nonneg_right k (Real.exp_pos _).le
      _ = kumG s * (Real.exp (2 * (s' - s)) * Real.exp (-(2 * δ))) := by ring
      _ ≤ kumG s * 1 := mul_le_mul_of_nonneg_left e (kumG_pos (by linarith)).le
      _ = kumG s := mul_one _

set_option maxHeartbeats 1600000 in
/-- **The endpoint estimates at a fixed large `a`** (the quantitative core of
`pocket_endpoints`). -/
lemma pocket_endpoints_at {ν a N₀ μ x : ℝ} {b : ℂ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : 4 ≤ N₀) (ha3200 : 3200 ≤ a) (haS : 2 * kumS + 2 ≤ a)
    (h6 : 8064 * a ^ 6 ≤ (1 - ν) ^ 2 * (kumG kumS * Real.exp (-(kumS / 2))) * Real.exp (a / 4))
    (hκ : 64 * a ≤ Real.exp ((1 / ν - 1) / 4 * a))
    (hμ0 : 0 ≤ μ) (hμE : μ * kumG (a / 2) ≤ 4)
    (hb1 : N₀ ≤ ‖b‖ * kumG (a / 2)) (hb2 : ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν))
    (hx : |x - 1| ≤ 1 / a ^ 2) :
    ‖b‖ ≤ 1 / 8064 ∧ serSol 1 a 0 (2 * a * b - a) x ≠ 0 ∧ serSol ν a 0 (2 * a * b - a - μ) x ≠ 0 ∧
      2 * a * b - a ∈ lowDisc 1 a x ∧
      ‖serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x‖ ≤ 16 * (1 + a / N₀) ∧
      ‖serSol1 ν a 0 (2 * a * b - a - μ) x / serSol ν a 0 (2 * a * b - a - μ) x‖ ≤ 6 ∧
      ‖recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ)‖ ≤ 6 * ‖b‖ / x ∧
      a / 24 ≤ ‖serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x -
        recUlow 1 a x (2 * a * b - a)‖ ∧
      a / 24 ≤ (serSol1 ν a 0 (2 * a * b - a - μ) x / serSol ν a 0 (2 * a * b - a - μ) x +
        ((a * x / (2 * ν) : ℝ) : ℂ)).re := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hS := kumS_ge
  have ha0 : 0 < a := by linarith
  have hElow := kumG_half_lower (show 2 * kumS ≤ a by linarith)
  have hEν := kumG_growth (show kumS ≤ a / 2 by linarith)
    (show a / 2 ≤ a / (2 * ν) by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith)
  -- the point `x`
  have hx1 : 1 / a ^ 2 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hxlo : 99 / 100 ≤ x := by have := neg_abs_le (x - 1); linarith
  have hxhi : x ≤ 101 / 100 := by have := le_abs_self (x - 1); linarith
  have hx0 : 0 < x := by linarith
  have hx2 : |x ^ 2 - 1| ≤ 3 / a ^ 2 := by
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, abs_mul]
    have : |x + 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    calc |x - 1| * |x + 1| ≤ 1 / a ^ 2 * 3 := mul_le_mul hx this (abs_nonneg _) (by positivity)
      _ = 3 / a ^ 2 := by ring
  -- the scales
  have hs₁d : |a * x ^ 2 / (2 * 1) - a / 2| ≤ 3 / (2 * a) := by
    rw [show a * x ^ 2 / (2 * 1) - a / 2 = a / 2 * (x ^ 2 - 1) by ring, abs_mul,
      abs_of_pos (by positivity)]
    calc a / 2 * |x ^ 2 - 1| ≤ a / 2 * (3 / a ^ 2) := mul_le_mul_of_nonneg_left hx2 (by positivity)
      _ = 3 / (2 * a) := by field_simp
  have hsνd : |a * x ^ 2 / (2 * ν) - a / (2 * ν)| ≤ 3 / a := by
    rw [show a * x ^ 2 / (2 * ν) - a / (2 * ν) = a / (2 * ν) * (x ^ 2 - 1) by ring, abs_mul,
      abs_of_pos (by positivity)]
    calc a / (2 * ν) * |x ^ 2 - 1| ≤ a / (2 * ν) * (3 / a ^ 2) :=
          mul_le_mul_of_nonneg_left hx2 (by positivity)
      _ = 3 / (2 * ν * a) := by field_simp
      _ ≤ 3 / a := by rw [div_le_div_iff₀ (by positivity) ha0]; nlinarith
  have haνlo : a / 2 ≤ a / (2 * ν) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have haνhi : a / (2 * ν) ≤ a := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3a : 3 / (2 * a) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h3a' : 3 / a ≤ 1 := by rw [div_le_one ha0]; linarith
  set s₁ := a * x ^ 2 / (2 * 1) with hs₁
  set sν := a * x ^ 2 / (2 * ν) with hsν
  have hs₁S : kumS ≤ s₁ := by have := neg_abs_le (s₁ - a / 2); linarith
  have hsνS : kumS ≤ sν := by have := neg_abs_le (sν - a / (2 * ν)); linarith
  have hs₁hi : s₁ ≤ a := by have := le_abs_self (s₁ - a / 2); linarith
  have hsνhi : sν ≤ 2 * a := by have := le_abs_self (sν - a / (2 * ν)); linarith
  have hsνlo : a / 4 ≤ sν := by have := neg_abs_le (sν - a / (2 * ν)); linarith
  have hs₁0 : 0 < s₁ := by linarith
  have hsν0 : 0 < sν := by linarith
  -- `G` at the two scales
  set E := kumG (a / 2) with hE
  have hEp : 0 < E := kumG_pos (by positivity)
  have hexp3 : 1 / 2 ≤ Real.exp (-(2 * (3 / (2 * a)))) := by
    have := Real.add_one_le_exp (-(2 * (3 / (2 * a))))
    have : 2 * (3 / (2 * a)) ≤ 1 / 2 := by
      rw [show 2 * (3 / (2 * a)) = 3 / a by field_simp]
      rw [div_le_iff₀ ha0]; linarith
    linarith
  have hexp6 : 1 / 2 ≤ Real.exp (-(2 * (3 / a))) := by
    have := Real.add_one_le_exp (-(2 * (3 / a)))
    have : 2 * (3 / a) ≤ 1 / 2 := by
      rw [show 2 * (3 / a) = 6 / a by ring, div_le_iff₀ ha0]; linarith
    linarith
  have hG₁ : E / 2 ≤ kumG s₁ := by
    have k := kumG_near hs₁S (show kumS ≤ a / 2 by linarith) hs₁d
    have := mul_le_mul_of_nonneg_left hexp3 hEp.le
    linarith
  set Eν := kumG (a / (2 * ν)) with hEνdef
  have hEνp : 0 < Eν := kumG_pos (by positivity)
  have hGν : Eν / 2 ≤ kumG sν := by
    have k := kumG_near hsνS (show kumS ≤ a / (2 * ν) by linarith) hsνd
    have := mul_le_mul_of_nonneg_left hexp6 hEνp.le
    linarith
  have hκe : (a / (2 * ν) - a / 2) / 2 = (1 / ν - 1) / 4 * a := by field_simp; ring
  rw [hκe] at hEν
  set z := Real.exp ((1 / ν - 1) / 4 * a) with hz
  have hz0 : 0 < z := Real.exp_pos _
  -- the size of `b`
  have hnb0 : 0 ≤ ‖b‖ := norm_nonneg b
  have htiny : ‖b‖ * (4032 * a ^ 4) ≤ 1 - ν := by
    have hbE' : ‖b‖ * E * (1 - ν) ≤ 2 * a ^ 2 := by
      have := hb2; rw [le_div_iff₀ h1ν] at this; linarith [sq_nonneg a]
    exact pocket_b_tiny h1ν (mul_pos (kumG_pos (by linarith)) (Real.exp_pos _)) (Real.exp_pos _)
      hElow h6 hnb0 hbE'
  have ha1 : 1 ≤ a := by linarith
  have ha24 : a ^ 2 ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha12 : a ≤ a ^ 2 := by nlinarith
  have hba2 : ‖b‖ * a ^ 2 ≤ 1 / 8064 := by
    have := mul_le_mul_of_nonneg_left ha24 hnb0
    linarith
  have hba : ‖b‖ * a ≤ 1 / 8064 := by
    have := mul_le_mul_of_nonneg_left ha12 hnb0; linarith
  have hb1' : ‖b‖ ≤ 1 / 8064 := by
    have := mul_le_mul_of_nonneg_left ha1 hnb0; linarith
  -- the shifted parameter
  obtain ⟨bμ, hbμ⟩ : ∃ c : ℂ, c = b - μ / (2 * a) := ⟨_, rfl⟩
  have hμb : μ ≤ ‖b‖ := by
    have k : μ * E ≤ ‖b‖ * E := by linarith
    exact le_of_mul_le_mul_right k hEp
  have hshift : ‖(μ : ℂ) / (2 * a)‖ ≤ ‖b‖ / a := by
    rw [show ((μ : ℂ) / (2 * a)) = ((μ / (2 * a) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) ha0]
    have := mul_le_mul_of_nonneg_right hμb ha0.le
    have : 0 ≤ ‖b‖ * a := by positivity
    linarith
  have hba' : ‖b‖ / a ≤ ‖b‖ / 2 := div_le_div_of_nonneg_left hnb0 (by norm_num) (by linarith)
  have hbμhi : ‖bμ‖ ≤ 3 / 2 * ‖b‖ := by
    have k : ‖bμ‖ ≤ ‖b‖ + ‖(μ : ℂ) / (2 * a)‖ := by rw [hbμ]; exact norm_sub_le _ _
    linarith
  have hbμlo : ‖b‖ / 2 ≤ ‖bμ‖ := by
    have h := norm_sub_norm_le b ((μ : ℂ) / (2 * a))
    rw [← hbμ] at h
    linarith
  have hzμ : 2 * a * bμ - a = 2 * a * b - a - μ := by
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    have k : 2 * (a : ℂ) * (μ / (2 * a)) = μ := by field_simp
    rw [hbμ, mul_sub, k]; ring
  -- the weights
  have hL₁ : 1 + Real.log (4 * s₁ + 2) ≤ 7 * a := by
    have := log_le_lin (show 0 < 4 * s₁ + 2 by positivity); linarith
  have hLν : 1 + Real.log (4 * sν + 2) ≤ 9 * a := by
    have := log_le_lin (show 0 < 4 * sν + 2 by positivity); linarith
  have hLν0 : 0 ≤ 1 + Real.log (4 * sν + 2) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * sν + 2 by linarith); linarith
  have hbL₁ := mul_le_mul_of_nonneg_left hL₁ hnb0
  have hW₁ := kumW_le hs₁0.le (show ‖b‖ * (1 + Real.log (4 * s₁ + 2)) ≤ 1 by linarith)
  have hWν := kumW_le hsν0.le (show ‖bμ‖ * (1 + Real.log (4 * sν + 2)) ≤ 1 by
    have := mul_le_mul hbμhi hLν hLν0 (by positivity); linarith)
  have hη₁ : 4 * ‖b‖ * kumW b s₁ ≤ 84 * (‖b‖ * a) := by
    have := mul_le_mul_of_nonneg_left hW₁ (by positivity : (0 : ℝ) ≤ 4 * ‖b‖)
    linarith
  have hην : 4 * ‖bμ‖ * kumW bμ sν ≤ 162 * (‖b‖ * a) := by
    have hW0 : 0 ≤ kumW bμ sν := by
      unfold kumW; have := harmR_nonneg (⌈4 * sν⌉₊ + 1); positivity
    have := mul_le_mul (mul_le_mul_of_nonneg_left hbμhi (by norm_num : (0 : ℝ) ≤ 4)) (hWν.trans
      (by linarith : 3 * (1 + Real.log (4 * sν + 2)) ≤ 27 * a)) hW0 (by positivity)
    linarith
  -- the Kummer endpoint quotients
  have hW₁0 : 0 ≤ kumW b s₁ := by
    unfold kumW; have := harmR_nonneg (⌈4 * s₁⌉₊ + 1); positivity
  have hWν0 : 0 ≤ kumW bμ sν := by
    unfold kumW; have := harmR_nonneg (⌈4 * sν⌉₊ + 1); positivity
  have hba_s : ‖b‖ * a * 3200 ≤ 1 / 8064 := by
    have k := mul_le_mul_of_nonneg_left ha3200 (by positivity : (0 : ℝ) ≤ ‖b‖ * a)
    have e : ‖b‖ * a * a = ‖b‖ * a ^ 2 := by ring
    linarith
  have hβ₁ : N₀ / 2 ≤ ‖b‖ * kumG s₁ := by
    have := mul_le_mul_of_nonneg_left hG₁ hnb0; linarith
  have hβν : 64 * a ≤ ‖bμ‖ * kumG sν := by
    have k1 : ‖b‖ / 2 * (Eν / 2) ≤ ‖bμ‖ * kumG sν :=
      mul_le_mul hbμlo hGν (by positivity) (norm_nonneg _)
    have k2 : ‖b‖ * (E * z) ≤ ‖b‖ * Eν := mul_le_mul_of_nonneg_left hEν hnb0
    have k3 : N₀ * z ≤ ‖b‖ * E * z := mul_le_mul_of_nonneg_right hb1 hz0.le
    have k4 : 4 * (64 * a) ≤ N₀ * z := by
      have := mul_le_mul hN₀ hκ (by positivity) (by linarith); linarith
    linarith
  obtain ⟨hg1, q₁, hV1, hq₁, hq₁low⟩ := kum_endpoint (d := 1) (b := b) one_pos hs₁S
    (by linarith) (hη₁.trans (by linarith)) (le_trans (by linarith : (2 : ℝ) ≤ N₀ / 2) hβ₁)
  obtain ⟨hgν, qν, hVν, hqν, -⟩ := kum_endpoint (d := ν) (b := bμ) hν0 hsνS
    (by linarith) (hην.trans (by linarith)) (le_trans (by linarith : (2 : ℝ) ≤ 64 * a) hβν)
  rw [hzμ] at hgν hVν
  rw [← hs₁] at hq₁
  rw [← hsν] at hqν
  -- the thermal branch at `x`
  have hth := pocket_thermal_branch_at (x := x) ha3200 (by linarith)
    (show ‖b‖ < 1 / 2 by linarith)
  have hU : ‖recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ)‖ ≤ 6 * ‖b‖ / x := by
    have k1 : ‖(2 : ℂ) * b / x‖ = 2 * ‖b‖ / x := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; norm_num
    have k2 : 1248 * ‖b‖ / (a * x ^ 3) ≤ 4 * ‖b‖ / x := by
      rw [div_le_div_iff₀ (by positivity) hx0]
      have : 1248 ≤ 4 * (a * x ^ 2) := by nlinarith
      have k := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ ‖b‖ * x)
      have e : ‖b‖ * x * (4 * (a * x ^ 2)) = 4 * ‖b‖ * (a * x ^ 3) := by ring
      linarith
    calc ‖recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ)‖ =
        ‖(recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ) + 2 * b / x) - 2 * b / x‖ := by
          congr 1; ring
      _ ≤ ‖recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ) + 2 * b / x‖ + ‖(2 : ℂ) * b / x‖ :=
          norm_sub_le _ _
      _ ≤ 4 * ‖b‖ / x + 2 * ‖b‖ / x := by rw [k1]; linarith
      _ = 6 * ‖b‖ / x := by ring
  -- the disc
  have hdisc : 2 * (a : ℂ) * b - a ∈ lowDisc 1 a x := by
    show 32 * 1 * ‖2 * (a : ℂ) * b - a‖ < (a * x) ^ 2
    have k : ‖2 * (a : ℂ) * b - a‖ ≤ a * (2 * ‖b‖ + 1) := by
      calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = 2 * a * ‖b‖ + a := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
        _ = a * (2 * ‖b‖ + 1) := by ring
    have k2 : a * (2 * ‖b‖ + 1) ≤ a * 2 := mul_le_mul_of_nonneg_left (by linarith) ha0.le
    have k3 : (a * (99 / 100)) ^ 2 ≤ (a * x) ^ 2 := by
      have : a * (99 / 100) ≤ a * x := mul_le_mul_of_nonneg_left hxlo ha0.le
      exact pow_le_pow_left₀ (by positivity) this 2
    have k4 : a * 70 ≤ a * a := mul_le_mul_of_nonneg_left (by linarith) ha0.le
    have k5 : (a * (99 / 100)) ^ 2 = 9801 / 10000 * (a * a) := by ring
    linarith
  refine ⟨hb1', hg1, hgν, hdisc, ?_, ?_, hU, ?_, ?_⟩
  · -- `|V₁| ≤ 16(1 + a/N₀)`
    rw [hV1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have e1 : a * x / 1 * (1 / s₁) = 2 / x := by rw [hs₁]; field_simp
    have k1 : a * x / 1 * (4 / (‖b‖ * kumG s₁)) ≤ 16 * (a / N₀) := by
      have hN0 : 0 < N₀ := by linarith
      have q1 : 4 / (‖b‖ * kumG s₁) ≤ 8 / N₀ := by
        rw [div_le_div_iff₀ (by linarith) hN0]; linarith
      have q2 : a * x / 1 ≤ a * 2 := by
        rw [div_one]; exact mul_le_mul_of_nonneg_left (by linarith) ha0.le
      calc a * x / 1 * (4 / (‖b‖ * kumG s₁)) ≤ a * 2 * (8 / N₀) :=
            mul_le_mul q2 q1 (le_of_lt (div_pos (by norm_num) (by linarith))) (by positivity)
        _ = 16 * (a / N₀) := by ring
    have k2 : a * x / 1 * (16 * (4 * ‖b‖ * kumW b s₁)) ≤ 1 := by
      rw [div_one]
      have : a * x * (16 * (4 * ‖b‖ * kumW b s₁)) ≤ a * 2 * (16 * (84 * (‖b‖ * a))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) ha0.le)
          (by linarith) (by positivity) (by positivity)
      have e : a * 2 * (16 * (84 * (‖b‖ * a))) = 2688 * (‖b‖ * a ^ 2) := by ring
      linarith
    have k3 : 2 / x ≤ 3 := by rw [div_le_iff₀ hx0]; linarith
    calc a * x / 1 * ‖q₁ - 1‖ ≤ a * x / 1 * (1 / s₁ + 4 / (‖b‖ * kumG s₁) +
          16 * (4 * ‖b‖ * kumW b s₁)) := mul_le_mul_of_nonneg_left hq₁ (by positivity)
      _ = a * x / 1 * (1 / s₁) + a * x / 1 * (4 / (‖b‖ * kumG s₁)) +
          a * x / 1 * (16 * (4 * ‖b‖ * kumW b s₁)) := by ring
      _ ≤ 3 + 16 * (a / N₀) + 1 := by rw [e1]; linarith
      _ ≤ 16 * (1 + a / N₀) := by linarith
  · -- `|V_ν| ≤ 6`
    rw [hVν, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have e1 : a * x / ν * (1 / sν) = 2 / x := by rw [hsν]; field_simp
    have hax : a * x ≤ a * (101 / 100) := mul_le_mul_of_nonneg_left hxhi ha0.le
    have haν : a * (1 / 2) ≤ a * ν := mul_le_mul_of_nonneg_left hν1 ha0.le
    have hxν : a * x / ν ≤ 3 * a := by rw [div_le_iff₀ hν0]; linarith
    have k1 : a * x / ν * (4 / (‖bμ‖ * kumG sν)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by linarith)]
      linarith
    have k2 : a * x / ν * (16 * (4 * ‖bμ‖ * kumW bμ sν)) ≤ 1 := by
      have : a * x / ν * (16 * (4 * ‖bμ‖ * kumW bμ sν)) ≤ 3 * a * (16 * (162 * (‖b‖ * a))) :=
        mul_le_mul hxν (by linarith) (by positivity) (by positivity)
      have e : 3 * a * (16 * (162 * (‖b‖ * a))) = 7776 * (‖b‖ * a ^ 2) := by ring
      linarith
    have k3 : 2 / x ≤ 3 := by rw [div_le_iff₀ hx0]; linarith
    calc a * x / ν * ‖qν - 1‖ ≤ a * x / ν * (1 / sν + 4 / (‖bμ‖ * kumG sν) +
          16 * (4 * ‖bμ‖ * kumW bμ sν)) := mul_le_mul_of_nonneg_left hqν (by positivity)
      _ = a * x / ν * (1 / sν) + a * x / ν * (4 / (‖bμ‖ * kumG sν)) +
          a * x / ν * (16 * (4 * ‖bμ‖ * kumW bμ sν)) := by ring
      _ ≤ 3 + 1 + 1 := by rw [e1]; linarith
      _ ≤ 6 := by norm_num
  · -- `|V₁ - U| ≥ a/24`
    have e : serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x -
        recUlow 1 a x (2 * a * b - a) = ((a * x : ℝ) : ℂ) * q₁ -
          (recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ)) := by
      rw [hV1]; push_cast; ring
    rw [e]
    have k1 : ‖((a * x : ℝ) : ℂ) * q₁‖ = a * x * ‖q₁‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have k2 := norm_sub_norm_le (((a * x : ℝ) : ℂ) * q₁)
      (recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ))
    have k3 : a * x * (1 / 6) ≤ a * x * ‖q₁‖ := mul_le_mul_of_nonneg_left hq₁low (by positivity)
    have k4 : 6 * ‖b‖ / x ≤ 1 := by
      rw [div_le_one hx0]; linarith
    have k5 : a * (99 / 100) ≤ a * x := mul_le_mul_of_nonneg_left hxlo ha0.le
    linarith
  · -- `Re(V_ν + ax/(2ν)) ≥ a/24`
    have e : serSol1 ν a 0 (2 * a * b - a - μ) x / serSol ν a 0 (2 * a * b - a - μ) x +
        ((a * x / (2 * ν) : ℝ) : ℂ) = ((a * x / ν : ℝ) : ℂ) * ((qν - 1) + 1 / 2) := by
      rw [hVν]; push_cast; ring
    rw [e, show ((qν - 1) + 1 / 2 : ℂ) = (qν - 1) + ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    have hre : -(1 / 4) ≤ (qν - 1).re := by
      have k := Complex.abs_re_le_norm (qν - 1)
      have hsmall : ‖qν - 1‖ ≤ 1 / 4 := by
        have k1 : 1 / sν ≤ 4 / a := by
          rw [div_le_div_iff₀ hsν0 ha0]; linarith
        have k2 : 4 / (‖bμ‖ * kumG sν) ≤ 1 / (16 * a) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
        have k3 : 16 * (4 * ‖bμ‖ * kumW bμ sν) ≤ 16 * (162 * (‖b‖ * a)) := by linarith
        have k4 : 4 / a ≤ 1 / 100 := by rw [div_le_iff₀ ha0]; linarith
        have k5 : 1 / (16 * a) ≤ 1 / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have := neg_abs_le (qν - 1).re
      linarith
    have hxν : a * (99 / 100) ≤ a * x / ν := by
      rw [le_div_iff₀ hν0]
      have k1 := mul_le_mul_of_nonneg_left hxlo ha0.le
      have k2 : a * ν ≤ a * 1 := mul_le_mul_of_nonneg_left hν2.le ha0.le
      have e : a * (99 / 100) * ν = 99 / 100 * (a * ν) := by ring
      linarith
    have hpos : 0 ≤ a * x / ν := by positivity
    have k := mul_nonneg hpos (show 0 ≤ (qν - 1).re + 1 / 4 by linarith)
    have e : a * x / ν * ((qν - 1).re + 1 / 2) = a * x / ν * ((qν - 1).re + 1 / 4) +
        a * x / ν * (1 / 4) := by ring
    rw [e]
    linarith

/-- **Theorem `pocketv4:reduction`, the endpoint estimates `(pocketv4:endpoints)`.** For
`1/2 ≤ ν < 1` and `N₀ ≥ 4` there is `A` such that for `a ≥ A`, shifts `0 ≤ μ ≤ 4/ℰ_a`, `b` in the
annulus `N₀ ≤ |b|ℰ_a ≤ a²/(1 - ν)` and `|x - 1| ≤ a⁻²` (which contains `x = 1 + O(Z/P)`): both even
solutions are nonzero at `x`, `λ = 2ab - a` lies in the recessive disc at `x`, and with
`V₁ = g₁'/g₁`, `V_ν = g_ν'/g_ν`, `U` the recessive logarithmic derivative at `x`:
`|V₁| ≤ 16(1 + a/N₀)`, `|V_ν| ≤ 6`, `|U + ax| ≤ 6|b|/x`, `|V₁ - U| ≥ a/24`,
`Re(V_ν + ax/(2ν)) ≥ a/24` (and `|b| ≤ 1/8064`). -/
theorem pocket_endpoints {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {N₀ : ℝ} (hN₀ : 4 ≤ N₀) :
    ∃ A : ℝ, ∀ a, A ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 4 → ∀ b : ℂ,
      N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ∀ x : ℝ, |x - 1| ≤ 1 / a ^ 2 →
      ‖b‖ ≤ 1 / 8064 ∧ serSol 1 a 0 (2 * a * b - a) x ≠ 0 ∧ serSol ν a 0 (2 * a * b - a - μ) x ≠ 0 ∧
      2 * a * b - a ∈ lowDisc 1 a x ∧
      ‖serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x‖ ≤ 16 * (1 + a / N₀) ∧
      ‖serSol1 ν a 0 (2 * a * b - a - μ) x / serSol ν a 0 (2 * a * b - a - μ) x‖ ≤ 6 ∧
      ‖recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ)‖ ≤ 6 * ‖b‖ / x ∧
      a / 24 ≤ ‖serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x -
        recUlow 1 a x (2 * a * b - a)‖ ∧
      a / 24 ≤ (serSol1 ν a 0 (2 * a * b - a - μ) x / serSol ν a 0 (2 * a * b - a - μ) x +
        ((a * x / (2 * ν) : ℝ) : ℂ)).re := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hS := kumS_ge
  have hK₀ : 0 < kumG kumS * Real.exp (-(kumS / 2)) :=
    mul_pos (kumG_pos (by linarith)) (Real.exp_pos _)
  have hκ0 : 0 < (1 / ν - 1) / 4 := by
    have : 1 < 1 / ν := by rw [lt_div_iff₀ hν0]; linarith
    linarith
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (eventually_pow_mul_exp_le 6
    (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity : (0 : ℝ) < (1 - ν) ^ 2 * (kumG kumS * Real.exp (-(kumS / 2))) / 8064))
  obtain ⟨A₂, hA₂⟩ := eventually_atTop.mp
    (eventually_pow_mul_exp_le 1 hκ0 (by norm_num : (0 : ℝ) < 1 / 64))
  refine ⟨max (max A₁ A₂) (max 3200 (2 * kumS + 2)), ?_⟩
  intro a ha μ hμ0 hμE b hb1 hb2 x hx
  have haA₁ : A₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haA₂ : A₂ ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha3200 : 3200 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have haS : 2 * kumS + 2 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  have h6 := pow_le_mul_exp_of (hA₁ a haA₁)
  rw [show (1 : ℝ) / 4 * a = a / 4 by ring] at h6
  have h6' : 8064 * a ^ 6 ≤
      (1 - ν) ^ 2 * (kumG kumS * Real.exp (-(kumS / 2))) * Real.exp (a / 4) := by linarith
  have h1 := pow_le_mul_exp_of (hA₂ a haA₂)
  rw [pow_one] at h1
  have hκ : 64 * a ≤ Real.exp ((1 / ν - 1) / 4 * a) := by linarith
  exact pocket_endpoints_at hν1 hν2 hN₀ ha3200 haS h6' hκ hμ0 hμE hb1 hb2 hx

/-! ### The spatial derivative of the endpoint quotient (`pocketv4:reduction`) -/

/-- **The Riccati equation of a logarithmic derivative**: if `dg'' + axg' = λg` and `g(y) ≠ 0`,
then `V = g'/g` has `V' = (λ - ayV)/d - V²` at `y`. -/
lemma logDeriv_riccati {g g1 g2 : ℝ → ℂ} {d a y : ℝ} {lam : ℂ} (hd : d ≠ 0)
    (hg : HasDerivAt g (g1 y) y) (hg1 : HasDerivAt g1 (g2 y) y)
    (hode : (d : ℂ) * g2 y + ((a * y : ℝ) : ℂ) * g1 y = lam * g y) (hg0 : g y ≠ 0) :
    HasDerivAt (fun y => g1 y / g y)
      ((lam - ((a * y : ℝ) : ℂ) * (g1 y / g y)) / d - (g1 y / g y) ^ 2) y := by
  have h := hg1.div hg hg0
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  convert h using 1
  have hg2 : g2 y = (lam * g y - ((a * y : ℝ) : ℂ) * g1 y) / d := by
    rw [eq_div_iff hdc]; linear_combination hode
  rw [hg2]
  field_simp

/-- The recessive logarithmic derivative as a function of the base point: for `y ≥ 1/2` it is
the logarithmic derivative `gm'/gm` of one recessive solution. -/
lemma recUlow_eq_fixed {a : ℝ} {lam : ℂ} (ha : 800 ≤ a) (hlam : 32 * ‖lam‖ ≤ (a / 2) ^ 2) :
    ∃ gm gm1 gm2 : ℝ → ℂ, (∀ y, HasDerivAt gm (gm1 y) y) ∧ (∀ y, HasDerivAt gm1 (gm2 y) y) ∧
      (∀ y, 1 / 2 ≤ y → ((1 : ℝ) : ℂ) * gm2 y + ((a * y : ℝ) : ℂ) * gm1 y = lam * gm y) ∧
      (∀ y, gm y ≠ 0) ∧ ∀ y, 1 / 2 ≤ y → recUlow 1 a y lam = gm1 y / gm y := by
  have ha0 : 0 < a := by linarith
  have hl : 32 * 1 * ‖lam‖ ≤ (a * (1 / 2)) ^ 2 := by
    rw [show a * (1 / 2) = a / 2 by ring]; linarith
  obtain ⟨gm, gm1, gm2, hm, hm1, -, -, hodem, hmnz, -, hmb⟩ :=
    recessive_exists_low (d := 1) (lam := lam) (X₁ := 1 / 2) ha0 one_pos (by norm_num)
      (by nlinarith) hl
  refine ⟨gm, gm1, gm2, hm, hm1, fun y hy => hodem y hy, hmnz, ?_⟩
  intro y hy
  have hy0 : 0 < y := by linarith
  have haX : 200 * 1 ≤ a * y ^ 2 := by nlinarith
  have hly : 32 * 1 * ‖lam‖ ≤ (a * y) ^ 2 := by
    have : (a * (1 / 2)) ^ 2 ≤ (a * y) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hy ha0.le) 2
    linarith
  exact recUlow_eq ha0 one_pos hy0 haX hly hm hm1 (fun t ht => hodem t (le_trans hy ht))
    (fun t _ => hmnz t) (fun t ht => hmb t (le_trans hy ht))

end ThermoBlowup
