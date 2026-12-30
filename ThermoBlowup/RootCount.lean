/-
Copyright (c) 2026. All rights reserved.

# The root count by the argument principle (`lowv4:theorem`)

**Rouché for the logarithmic derivative** (`rouche_logDeriv`): if `‖f - g‖ < ‖g‖` on a circle and
both are holomorphic near it, then `∮f'/f = ∮g'/g` (`log(f/g)` is a primitive near the circle,
since `f/g` stays in the disc `|w - 1| < 1`). A zero-free holomorphic `f` on the closed disc has
`∮f'/f = 0` (`integral_logDeriv_eq_zero`); a quadratic with one root inside has `∮g'/g = 2πi`
(`integral_logDeriv_quadratic`). Hence a function uniformly close to such a quadratic has a zero
inside (`exists_zero_near_quadratic`); a derivative bound gives injectivity on the disc
(`eq_of_deriv_near`, mean value inequality) and simplicity.

**The frame roots** (`frame_root_count`): if `f` is holomorphic on an open `Ω` containing the closed
discs of radius `1/8` about `1` and `1/2`, and `|f(b) - κ(1 - b)(1 - 2b)| ≤ ‖κ‖/200` on `Ω`, then
`f` has exactly one zero in each disc of radius `1/16` about `1` and `1/2`, both simple, and no other
zero in `Ω`; if `f` is real (`f(b̄) = \overline{f(b)}`), both zeros are real
(`frame_roots_real`). This is the count of the characteristic values `z₁/a → 1`, `z₂/a → 2` in
the variable `b = z/(2a)`, from the reduction `lowv4:reduction`.
-/
import ThermoBlowup.LowAnnulus
import Mathlib.Analysis.Complex.Liouville

open Complex Metric Set Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup

/-- **Rouché for the logarithmic derivative.** -/
theorem rouche_logDeriv {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    (hsU : sphere c R ⊆ U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hfg : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖g z‖) :
    (∮ z in C(c, R), deriv f z / f z) = ∮ z in C(c, R), deriv g z / g z := by
  have hg0 : ∀ z ∈ sphere c R, g z ≠ 0 := fun z hz h => by
    have := hfg z hz; rw [h, norm_zero] at this; exact (not_lt.mpr (norm_nonneg _)) this
  have hf0 : ∀ z ∈ sphere c R, f z ≠ 0 := fun z hz h => by
    have := hfg z hz; rw [h, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  have hslit : ∀ z ∈ sphere c R, f z / g z ∈ slitPlane := by
    intro z hz
    have h1 : ‖f z / g z - 1‖ < 1 := by
      rw [div_sub_one (hg0 z hz), norm_div, div_lt_one (norm_pos_iff.mpr (hg0 z hz))]
      exact hfg z hz
    have h3 := mem_slitPlane_of_norm_lt_one h1
    rwa [add_sub_cancel] at h3
  have hdf : ∀ z ∈ U, DifferentiableAt ℂ f z := fun z hz => hf.differentiableAt (hU.mem_nhds hz)
  have hdg : ∀ z ∈ U, DifferentiableAt ℂ g z := fun z hz => hg.differentiableAt (hU.mem_nhds hz)
  have hdf' : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hdg' : DifferentiableOn ℂ (deriv g) U := hg.deriv hU
  have hL : ∀ z ∈ sphere c R, HasDerivAt (fun z => Complex.log (f z / g z))
      (deriv f z / f z - deriv g z / g z) z := by
    intro z hz
    have h1 := ((hdf z (hsU hz)).hasDerivAt.div (hdg z (hsU hz)).hasDerivAt (hg0 z hz)).clog
      (hslit z hz)
    simp only [Pi.div_apply] at h1
    convert h1 using 1
    have := hf0 z hz; have := hg0 z hz
    field_simp
  have hzero := circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR.le
    (fun z hz => (hL z hz).hasDerivWithinAt)
  have hcf : CircleIntegrable (fun z => deriv f z / f z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact (hdf'.continuousOn.mono hsU).div (hf.continuousOn.mono hsU) hf0
  have hcg : CircleIntegrable (fun z => deriv g z / g z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact (hdg'.continuousOn.mono hsU).div (hg.continuousOn.mono hsU) hg0
  rw [circleIntegral.integral_sub hcf hcg] at hzero
  exact sub_eq_zero.mp hzero

/-- A zero-free holomorphic function on the closed disc has `∮f'/f = 0`. -/
theorem integral_logDeriv_eq_zero {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {U : Set ℂ}
    (hU : IsOpen U) (hsU : closedBall c R ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hne : ∀ z ∈ closedBall c R, f z ≠ 0) :
    (∮ z in C(c, R), deriv f z / f z) = 0 := by
  have hdf' : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty
    ((hdf'.continuousOn.mono hsU).div (hf.continuousOn.mono hsU) hne) (fun z hz => ?_)
  have hzU : z ∈ U := hsU (ball_subset_closedBall hz.1)
  exact (hdf'.differentiableAt (hU.mem_nhds hzU)).div (hf.differentiableAt (hU.mem_nhds hzU))
    (hne z (ball_subset_closedBall hz.1))

/-- A quadratic `κ(z - p)(z - q)` with `p` inside and `q` outside the disc has `∮g'/g = 2πi`. -/
theorem integral_logDeriv_quadratic {κ p q c : ℂ} {R : ℝ} (hR : 0 < R) (hκ : κ ≠ 0)
    (hp : p ∈ ball c R) (hq : q ∉ closedBall c R) :
    (∮ z in C(c, R), deriv (fun z => κ * ((z - p) * (z - q))) z /
      (κ * ((z - p) * (z - q)))) = 2 * π * I := by
  have hderiv : ∀ z, deriv (fun z => κ * ((z - p) * (z - q))) z = κ * ((z - q) + (z - p)) := by
    intro z
    have h : HasDerivAt (fun z => κ * ((z - p) * (z - q))) (κ * ((z - q) + (z - p))) z := by
      have h1 : HasDerivAt (fun z : ℂ => z - p) 1 z := (hasDerivAt_id' z).sub_const p
      have h2 : HasDerivAt (fun z : ℂ => z - q) 1 z := (hasDerivAt_id' z).sub_const q
      have h3 := (h1.mul h2).const_mul κ
      convert h3 using 1; ring
    exact h.deriv
  have heq : EqOn (fun z => deriv (fun z => κ * ((z - p) * (z - q))) z /
      (κ * ((z - p) * (z - q)))) (fun z => (z - p)⁻¹ + (z - q)⁻¹) (sphere c R) := by
    intro z hz
    have hzp : z - p ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hz
      exact (ne_of_lt (mem_ball.mp hp)) (mem_sphere.mp hz)
    have hzq : z - q ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hz
      exact hq (sphere_subset_closedBall hz)
    simp only
    rw [hderiv]
    field_simp
  rw [circleIntegral.integral_congr hR.le heq]
  have hq' : ∀ z ∈ closedBall c R, z - q ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h; rw [h] at hz; exact hq hz
  have hp' : ∀ z ∈ sphere c R, z - p ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h; rw [h] at hz
    exact (ne_of_lt (mem_ball.mp hp)) (mem_sphere.mp hz)
  have hi1 : CircleIntegrable (fun z => (z - p)⁻¹) c R :=
    ContinuousOn.circleIntegrable hR.le
      ((by fun_prop : Continuous fun z : ℂ => z - p).continuousOn.inv₀ hp')
  have hi2 : CircleIntegrable (fun z => (z - q)⁻¹) c R :=
    ContinuousOn.circleIntegrable hR.le ((by fun_prop : Continuous fun z : ℂ => z - q).continuousOn.inv₀
      fun z hz => hq' z (sphere_subset_closedBall hz))
  rw [circleIntegral.integral_add hi1 hi2, circleIntegral.integral_sub_inv_of_mem_ball hp]
  have h0 : (∮ z in C(c, R), (z - q)⁻¹) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      countable_empty ((by fun_prop : Continuous fun z : ℂ => z - q).continuousOn.inv₀ hq')
      (fun z hz => ?_)
    exact ((differentiableAt_id.sub_const q).inv (hq' z (ball_subset_closedBall hz.1)))
  rw [h0, add_zero]

/-- **A function close to a quadratic with one root inside has a zero inside.** -/
theorem exists_zero_near_quadratic {f : ℂ → ℂ} {κ p q c : ℂ} {R : ℝ} (hR : 0 < R) (hκ : κ ≠ 0)
    (hp : p ∈ ball c R) (hq : q ∉ closedBall c R) {U : Set ℂ} (hU : IsOpen U)
    (hsU : closedBall c R ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hfg : ∀ z ∈ sphere c R, ‖f z - κ * ((z - p) * (z - q))‖ < ‖κ * ((z - p) * (z - q))‖) :
    ∃ u ∈ ball c R, f u = 0 := by
  by_contra hno
  push Not at hno
  have hg : DifferentiableOn ℂ (fun z => κ * ((z - p) * (z - q))) U := by fun_prop
  have hrou := rouche_logDeriv hR hU (sphere_subset_closedBall.trans hsU) hf hg hfg
  rw [integral_logDeriv_quadratic hR hκ hp hq] at hrou
  have hne : ∀ z ∈ closedBall c R, f z ≠ 0 := by
    intro z hz
    rcases (mem_closedBall.mp hz).lt_or_eq with h | h
    · exact hno z (mem_ball.mpr h)
    · intro h0
      have := hfg z (mem_sphere.mpr h)
      rw [h0, zero_sub, norm_neg] at this
      exact lt_irrefl _ this
  rw [integral_logDeriv_eq_zero hR.le hU hsU hf hne] at hrou
  have : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  exact this hrou.symm

/-- **Injectivity from a derivative bound** (mean value inequality): if `‖f' - A‖ ≤ δ < ‖A‖` on a
convex set, `f` is injective there. -/
theorem eq_of_deriv_near {f : ℂ → ℂ} {s : Set ℂ} (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) {A : ℂ} {δ : ℝ} (hδ : δ < ‖A‖)
    (hd : ∀ z ∈ s, ‖deriv f z - A‖ ≤ δ) {u v : ℂ} (hu : u ∈ s) (hv : v ∈ s) (h : f u = f v) :
    u = v := by
  set k : ℂ → ℂ := fun z => f z - A * z with hk
  have hkd : ∀ z ∈ s, DifferentiableAt ℂ k z := fun z hz =>
    (hf z hz).sub (differentiableAt_id.const_mul A)
  have hkderiv : ∀ z ∈ s, deriv k z = deriv f z - A := by
    intro z hz
    have h : HasDerivAt k (deriv f z - A) z := by
      have := (hf z hz).hasDerivAt.sub ((hasDerivAt_id' z).const_mul A)
      convert this using 1; ring
    exact h.deriv
  have hb := hs.norm_image_sub_le_of_norm_deriv_le hkd
    (fun z hz => by rw [hkderiv z hz]; exact hd z hz) hu hv
  have e : k v - k u = -(A * (v - u)) := by
    simp only [hk]; rw [h]; ring
  rw [e, norm_neg, norm_mul] at hb
  by_contra hne
  have hpos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have := lt_of_le_of_lt hb (mul_lt_mul_of_pos_right hδ hpos)
  exact lt_irrefl _ this

/-- **The Cauchy estimate for a difference.** -/
theorem norm_deriv_sub_le {f g : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    (hg : DifferentiableOn ℂ g Ω) {ε : ℝ} (hε : ∀ b ∈ Ω, ‖f b - g b‖ ≤ ε) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall z r ⊆ Ω) :
    ‖deriv f z - deriv g z‖ ≤ ε / r := by
  have hd : DifferentiableOn ℂ (fun b => f b - g b) Ω := hf.sub hg
  have hzΩ : z ∈ Ω := hsub (mem_closedBall_self hr.le)
  have hderiv : deriv (fun b => f b - g b) z = deriv f z - deriv g z :=
    deriv_sub (hf.differentiableAt (hΩ.mem_nhds hzΩ)) (hg.differentiableAt (hΩ.mem_nhds hzΩ))
  rw [← hderiv]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
  · exact hd.diffContOnCl_ball hsub
  · intro b hb
    exact hε b (hsub (sphere_subset_closedBall hb))

/-- The frame quadratic `κ(1 - b)(1 - 2b) = 2κ(b - 1)(b - 1/2)`. -/
lemma frame_quadratic_eq (κ b : ℂ) :
    κ * ((1 - b) * (1 - 2 * b)) = 2 * κ * ((b - 1) * (b - 1 / 2)) := by ring

/-- The derivative of the frame quadratic: `κ(4b - 3)`. -/
lemma deriv_frame_quadratic (κ b : ℂ) :
    deriv (fun b : ℂ => κ * ((1 - b) * (1 - 2 * b))) b = κ * (4 * b - 3) := by
  have h : HasDerivAt (fun b : ℂ => κ * ((1 - b) * (1 - 2 * b))) (κ * (4 * b - 3)) b := by
    have h1 : HasDerivAt (fun b : ℂ => 1 - b) (-1) b := (hasDerivAt_id' b).const_sub 1
    have h2 : HasDerivAt (fun b : ℂ => 1 - 2 * b) (-(2 * 1)) b :=
      ((hasDerivAt_id' b).const_mul 2).const_sub 1
    have h3 := (h1.mul h2).const_mul κ
    convert h3 using 1; ring
  exact h.deriv

/-- **One simple zero near a frame root.** -/
theorem frame_root_local {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {κ : ℂ} (hκ : κ ≠ 0) {ε : ℝ} (hε : ε ≤ ‖κ‖ / 200)
    (hclose : ∀ b ∈ Ω, ‖f b - κ * ((1 - b) * (1 - 2 * b))‖ ≤ ε) {p p' : ℂ}
    (hroots : (p = 1 ∧ p' = 1 / 2) ∨ (p = 1 / 2 ∧ p' = 1)) (hsub : closedBall p (1 / 8) ⊆ Ω) :
    (∃! u, u ∈ ball p (1 / 16) ∧ f u = 0) ∧ ∀ u ∈ ball p (1 / 16), deriv f u ≠ 0 := by
  have hκn : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hpp' : ‖p - p'‖ = 1 / 2 := by
    rcases hroots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  set g : ℂ → ℂ := fun b => κ * ((1 - b) * (1 - 2 * b)) with hgdef
  have hg2 : ∀ b, g b = 2 * κ * ((b - p) * (b - p')) := by
    intro b; rw [hgdef]; simp only
    rcases hroots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have hgd : DifferentiableOn ℂ g Ω := by rw [hgdef]; fun_prop
  have hball_sub : ball p (1 / 16) ⊆ Ω := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by norm_num))).trans hsub
  -- the derivative bound on the small ball
  have hderiv : ∀ z ∈ ball p (1 / 16), ‖deriv f z - deriv g p‖ ≤ ‖κ‖ / 2 := by
    intro z hz
    have hz' : ‖z - p‖ < 1 / 16 := by rw [← dist_eq_norm]; exact mem_ball.mp hz
    have hcb : closedBall z (1 / 16) ⊆ Ω := by
      refine (closedBall_subset_closedBall' ?_).trans hsub
      rw [dist_eq_norm]; linarith
    have h1 := norm_deriv_sub_le hΩ hf hgd hclose (by norm_num : (0 : ℝ) < 1 / 16) hcb
    have h2 : deriv g z - deriv g p = κ * (4 * (z - p)) := by
      rw [hgdef, deriv_frame_quadratic, deriv_frame_quadratic]; ring
    have h3 : ‖deriv g z - deriv g p‖ ≤ ‖κ‖ / 4 := by
      rw [h2, norm_mul, norm_mul]
      have : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [this]; nlinarith
    calc ‖deriv f z - deriv g p‖ = ‖(deriv f z - deriv g z) + (deriv g z - deriv g p)‖ := by
          congr 1; ring
      _ ≤ ‖deriv f z - deriv g z‖ + ‖deriv g z - deriv g p‖ := norm_add_le _ _
      _ ≤ ε / (1 / 16) + ‖κ‖ / 4 := add_le_add h1 h3
      _ ≤ ‖κ‖ / 2 := by
          have : ε / (1 / 16) = 16 * ε := by ring
          rw [this]; linarith
  have hgp : ‖deriv g p‖ = ‖κ‖ := by
    rw [hgdef, deriv_frame_quadratic, norm_mul]
    rcases hroots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hδ : ‖κ‖ / 2 < ‖deriv g p‖ := by rw [hgp]; linarith
  -- existence by the Rouché argument
  have hex : ∃ u ∈ ball p (1 / 16), f u = 0 := by
    have hp_in : p ∈ ball p (1 / 16) := mem_ball_self (by norm_num)
    have hq_out : p' ∉ closedBall p (1 / 16) := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hpp']; norm_num
    have hU' : closedBall p (1 / 16) ⊆ Ω :=
      (closedBall_subset_closedBall (by norm_num)).trans hsub
    refine exists_zero_near_quadratic (κ := 2 * κ) (by norm_num) (mul_ne_zero two_ne_zero hκ)
      hp_in hq_out hΩ hU' hf (fun z hz => ?_)
    rw [← hg2 z]
    have hzs : ‖z - p‖ = 1 / 16 := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
    have hzp' : 7 / 16 ≤ ‖z - p'‖ := by
      have h4 : ‖p - p'‖ ≤ ‖z - p'‖ + ‖z - p‖ := by
        calc ‖p - p'‖ = ‖(z - p') - (z - p)‖ := by congr 1; ring
          _ ≤ ‖z - p'‖ + ‖z - p‖ := norm_sub_le _ _
      rw [hpp', hzs] at h4; linarith
    have hgz : 7 * ‖κ‖ / 128 ≤ ‖g z‖ := by
      rw [hg2 z, norm_mul, norm_mul, norm_mul, hzs]
      have : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [this]
      nlinarith
    calc ‖f z - g z‖ ≤ ε := hclose z (hU' (sphere_subset_closedBall hz))
      _ ≤ ‖κ‖ / 200 := hε
      _ < 7 * ‖κ‖ / 128 := by linarith
      _ ≤ ‖g z‖ := hgz
  obtain ⟨u, hu, hfu⟩ := hex
  have hdiffb : ∀ z ∈ ball p (1 / 16), DifferentiableAt ℂ f z := fun z hz =>
    hf.differentiableAt (hΩ.mem_nhds (hball_sub hz))
  refine ⟨⟨u, ⟨hu, hfu⟩, fun v ⟨hv, hfv⟩ => ?_⟩, fun z hz => ?_⟩
  · exact (eq_of_deriv_near (convex_ball p (1 / 16)) hdiffb hδ hderiv hu hv
      (hfu.trans hfv.symm)).symm
  · intro h0
    have := hderiv z hz
    rw [h0, zero_sub, norm_neg] at this
    linarith

/-- **Theorem `lowv4:theorem`, the root count.** If `f` is holomorphic on an open `Ω` containing
the closed discs of radius `1/8` about `1` and `1/2`, and `|f(b) - κ(1 - b)(1 - 2b)| ≤ ‖κ‖/200` on
`Ω`, then `f` has exactly one zero in each disc of radius `1/16` about `1` and `1/2`, these zeros
are simple, and `f` has no other zero in `Ω`. -/
theorem frame_root_count {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {κ : ℂ} (hκ : κ ≠ 0) {ε : ℝ} (hε : ε ≤ ‖κ‖ / 200)
    (hclose : ∀ b ∈ Ω, ‖f b - κ * ((1 - b) * (1 - 2 * b))‖ ≤ ε)
    (h1 : closedBall (1 : ℂ) (1 / 8) ⊆ Ω) (h2 : closedBall (1 / 2 : ℂ) (1 / 8) ⊆ Ω) :
    (∃! u, u ∈ ball (1 : ℂ) (1 / 16) ∧ f u = 0) ∧
      (∃! u, u ∈ ball (1 / 2 : ℂ) (1 / 16) ∧ f u = 0) ∧
      (∀ u ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16), deriv f u ≠ 0) ∧
      (∀ b ∈ Ω, f b = 0 → b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16)) := by
  obtain ⟨e1, s1⟩ := frame_root_local hΩ hf hκ hε hclose (Or.inl ⟨rfl, rfl⟩) h1
  obtain ⟨e2, s2⟩ := frame_root_local hΩ hf hκ hε hclose (Or.inr ⟨rfl, rfl⟩) h2
  refine ⟨e1, e2, fun u hu => ?_, fun b hb hfb => ?_⟩
  · rcases hu with hu | hu
    · exact s1 u hu
    · exact s2 u hu
  · have hκn : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
    by_contra hout
    simp only [mem_union, mem_ball, dist_eq_norm, not_or, not_lt] at hout
    have hg : ‖κ * ((1 - b) * (1 - 2 * b))‖ ≥ ‖κ‖ / 128 := by
      rw [frame_quadratic_eq, norm_mul, norm_mul, norm_mul]
      have : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [this]
      have := mul_le_mul hout.1 hout.2 (by norm_num) (norm_nonneg _)
      nlinarith
    have := hclose b hb
    rw [hfb, zero_sub, norm_neg] at this
    linarith

/-- **The two roots are real** when `f` is real on the real axis (`f(b̄) = \overline{f(b)}`). -/
theorem frame_roots_real {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {κ : ℂ} (hκ : κ ≠ 0) {ε : ℝ} (hε : ε ≤ ‖κ‖ / 200)
    (hclose : ∀ b ∈ Ω, ‖f b - κ * ((1 - b) * (1 - 2 * b))‖ ≤ ε)
    (h1 : closedBall (1 : ℂ) (1 / 8) ⊆ Ω) (h2 : closedBall (1 / 2 : ℂ) (1 / 8) ⊆ Ω)
    (hreal : ∀ b, f (conj b) = conj (f b)) :
    ∀ u ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16), f u = 0 → u.im = 0 := by
  obtain ⟨e1, e2, -, -⟩ := frame_root_count hΩ hf hκ hε hclose h1 h2
  intro u hu hfu
  have hconj : f (conj u) = 0 := by rw [hreal, hfu, map_zero]
  have hdist : ∀ p : ℂ, p.im = 0 → dist (conj u) p = dist u p := by
    intro p hp
    have : p = conj p := by
      apply Complex.ext <;> simp [hp]
    rw [this, dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj, ← this]
  have key : conj u = u := by
    rcases hu with hu | hu
    · have hc : conj u ∈ ball (1 : ℂ) (1 / 16) := by
        rw [mem_ball, hdist 1 (by simp)]; exact hu
      exact e1.unique ⟨hc, hconj⟩ ⟨hu, hfu⟩
    · have hc : conj u ∈ ball (1 / 2 : ℂ) (1 / 16) := by
        rw [mem_ball, hdist (1 / 2) (by simp)]; exact hu
      exact e2.unique ⟨hc, hconj⟩ ⟨hu, hfu⟩
  have := congrArg Complex.im key
  simp at this
  linarith

end ThermoBlowup
