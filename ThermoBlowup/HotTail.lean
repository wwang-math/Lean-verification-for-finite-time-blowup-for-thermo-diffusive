/-
# The polynomial fuel branch at infinity (Lemma `htail:comparison`)

> **Lemma `htail:comparison`.** Fix `a, ν > 0` and `0 < μ < a`, and put `p = μ/a ∈ (0,1)`.
> Let `R > 0`, let `E ≥ 0` be continuous on `[R, ∞)` and of at most polynomial growth, and let
> `f > 0` be a `C²` solution of `ν f'' - a x f' + (μ - E) f = 0` which is of at most polynomial
> growth. Then `(f(x)/x^p)' < 0` and `0 < f(x) ≤ f(R) (x/R)^p` for `x ≥ R`.

We give a complete formal proof. The argument is a variant of the paper's: with `b = a/ν`, the
flux `w = e^{-bx²/2} (x^p f' - p x^{p-1} f)` (which is `𝒦 z'` for `z = x^{-p} f`,
`𝒦 = x^{2p} e^{-bx²/2}`) satisfies `w' = e^{-bx²/2} x^p f (E/ν + p(1-p)/x²) > 0`. If `w` were
nonnegative somewhere, it would be bounded below by a positive constant further out, forcing
`z' ≳ e^{bx²/2} x^{-2p}`, which is incompatible with polynomial growth of `f`. Hence `w < 0`,
i.e. `z' < 0`. This route does not use the limit of the flux at infinity, and needs neither
continuity nor polynomial growth of `E` (only `E ≥ 0`).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

open Real Set Filter Topology

namespace ThermoBlowup

/-- The flux `w = e^{-bx²/2} (x^p f' - p x^{p-1} f)`. -/
noncomputable def htailFlux (b p : ℝ) (f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  exp (-(b * x ^ 2) / 2) * (x ^ p * f' x - p * x ^ (p - 1) * f x)

/-- The flux identity: `w' = e^{-bx²/2} x^p f (E/ν + p(1-p)/x²)` along solutions of
`ν f'' - a x f' + (a p - E) f = 0`, where `b = a/ν`. -/
lemma hasDerivAt_htailFlux {a ν p x : ℝ} (hν : 0 < ν) (hx : 0 < x) {E f f' f'' : ℝ → ℝ}
    (hf : HasDerivAt f (f' x) x) (hf' : HasDerivAt f' (f'' x) x)
    (hode : ν * f'' x - a * x * f' x + (a * p - E x) * f x = 0) :
    HasDerivAt (htailFlux (a / ν) p f f')
      (exp (-((a / ν) * x ^ 2) / 2) * x ^ p * f x * (E x / ν + p * (1 - p) / x ^ 2)) x := by
  set b := a / ν with hb
  have hg : HasDerivAt (fun y : ℝ => exp (-(b * y ^ 2) / 2)) (exp (-(b * x ^ 2) / 2) * (-(b * x))) x := by
    have h1 : HasDerivAt (fun y : ℝ => -(b * y ^ 2) / 2) (-(b * x)) x := by
      have := (((hasDerivAt_pow 2 x).const_mul b).fun_neg).div_const 2
      convert this using 1
      norm_num
      ring
    exact h1.exp
  have hp1 : HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
    hasDerivAt_rpow_const (Or.inl hx.ne')
  have hp2 : HasDerivAt (fun y : ℝ => y ^ (p - 1)) ((p - 1) * x ^ (p - 1 - 1)) x :=
    hasDerivAt_rpow_const (Or.inl hx.ne')
  have hin : HasDerivAt (fun y => y ^ p * f' y - p * y ^ (p - 1) * f y)
      (p * x ^ (p - 1) * f' x + x ^ p * f'' x -
        (p * ((p - 1) * x ^ (p - 1 - 1)) * f x + p * x ^ (p - 1) * f' x)) x :=
    (hp1.mul hf').sub ((hp2.const_mul p).mul hf)
  have h := hg.mul hin
  unfold htailFlux
  convert h using 1
  -- algebra, using the equation and `x^{p-1} = x^p/x`, `x^{p-2} = x^p/x²`
  have e1 : x ^ (p - 1) = x ^ p / x := rpow_sub_one hx.ne' p
  have e2 : x ^ (p - 1 - 1) = x ^ p / x ^ 2 := by
    rw [sub_sub, show (1 : ℝ) + 1 = 2 by norm_num, rpow_sub hx, rpow_two]
  have hf'' : f'' x = (a * x * f' x - (a * p - E x) * f x) / ν := by
    field_simp; linarith
  rw [e1, e2, hf'', hb]
  field_simp
  ring

/-- **Lemma `htail:comparison`.** For `x ≥ R`: `(f(x)/x^p)' < 0` and `0 < f(x) ≤ f(R)(x/R)^p`,
where `p = μ/a`. -/
theorem htail_comparison {a ν μ R : ℝ} (ha : 0 < a) (hν : 0 < ν) (hμ : 0 < μ) (hμa : μ < a)
    (hR : 0 < R) {E f f' f'' : ℝ → ℝ}
    (hf : ∀ x ≥ R, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ R, HasDerivAt f' (f'' x) x)
    (hode : ∀ x ≥ R, ν * f'' x - a * x * f' x + (μ - E x) * f x = 0)
    (hE : ∀ x ≥ R, 0 ≤ E x) (hfpos : ∀ x ≥ R, 0 < f x)
    (hpoly : ∃ C : ℝ, ∃ N : ℕ, ∀ x ≥ R, f x ≤ C * (1 + x) ^ N) :
    (∀ x ≥ R, HasDerivAt (fun y => f y / y ^ (μ / a))
        ((f' x * x ^ (μ / a) - f x * ((μ / a) * x ^ (μ / a - 1))) / (x ^ (μ / a)) ^ 2) x ∧
      (f' x * x ^ (μ / a) - f x * ((μ / a) * x ^ (μ / a - 1))) / (x ^ (μ / a)) ^ 2 < 0) ∧
    ∀ x ≥ R, 0 < f x ∧ f x ≤ f R * (x / R) ^ (μ / a) := by
  set p := μ / a with hp
  set b := a / ν with hb
  have hp0 : 0 < p := div_pos hμ ha
  have hp1 : p < 1 := (div_lt_one ha).mpr hμa
  have hb0 : 0 < b := div_pos ha hν
  have hμp : μ = a * p := by rw [hp]; field_simp
  -- the flux and its positive derivative
  set w := htailFlux b p f f' with hw
  have hwd : ∀ x ≥ R, HasDerivAt w
      (exp (-(b * x ^ 2) / 2) * x ^ p * f x * (E x / ν + p * (1 - p) / x ^ 2)) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    have := hasDerivAt_htailFlux (a := a) (p := p) hν hx0 (hf x hx) (hf' x hx)
      (by rw [← hμp]; exact hode x hx)
    simpa [hb] using this
  have hwd_pos : ∀ x ≥ R,
      0 < exp (-(b * x ^ 2) / 2) * x ^ p * f x * (E x / ν + p * (1 - p) / x ^ 2) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    have h1 : 0 < p * (1 - p) / x ^ 2 := by
      have : 0 < 1 - p := by linarith
      positivity
    have h2 : 0 ≤ E x / ν := div_nonneg (hE x hx) hν.le
    have := hfpos x hx
    positivity
  have hwmono : StrictMonoOn w (Ici R) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici R) ?_ ?_
    · intro x hx; exact (hwd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hwd x hx.le).deriv]
      exact hwd_pos x hx.le
  -- the flux is negative
  have hwneg : ∀ x ≥ R, w x < 0 := by
    intro x₀ hx₀
    by_contra hge
    push Not at hge
    obtain ⟨C, N, hC⟩ := hpoly
    set x₁ := x₀ + 1 with hx₁
    have hc : 0 < w x₁ := lt_of_le_of_lt hge (hwmono hx₀ (show R ≤ x₁ by linarith) (by linarith))
    set c := w x₁
    -- lower bound for the derivative of `z = f/x^p`
    have hz : ∀ x ≥ R, HasDerivAt (fun y => f y / y ^ p)
        ((f' x * x ^ p - f x * (p * x ^ (p - 1))) / (x ^ p) ^ 2) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hR hx
      exact (hf x hx).div (hasDerivAt_rpow_const (Or.inl hx0.ne')) (rpow_pos_of_pos hx0 p).ne'
    have hzlow : ∀ x ≥ x₁, c * exp (b * x ^ 2 / 2) / x ^ (2 * p) ≤
        (f' x * x ^ p - f x * (p * x ^ (p - 1))) / (x ^ p) ^ 2 := by
      intro x hx
      have hxR : R ≤ x := by linarith
      have hx0 : 0 < x := lt_of_lt_of_le hR hxR
      have hwx : c ≤ w x := (hwmono.monotoneOn) (show R ≤ x₁ by linarith) hxR hx
      have hpow : (x ^ p) ^ 2 = x ^ (2 * p) := by
        rw [← rpow_natCast, ← rpow_mul hx0.le]; ring_nf
      have hexp : exp (-(b * x ^ 2) / 2) * exp (b * x ^ 2 / 2) = 1 := by
        rw [← exp_add]; ring_nf; simp
      rw [hpow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      simp only [hw, htailFlux] at hwx
      have he : 0 < exp (b * x ^ 2 / 2) := exp_pos _
      have : c * exp (b * x ^ 2 / 2) ≤
          exp (-(b * x ^ 2) / 2) * (x ^ p * f' x - p * x ^ (p - 1) * f x) * exp (b * x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hwx he.le
      calc c * exp (b * x ^ 2 / 2)
          ≤ exp (-(b * x ^ 2) / 2) * (x ^ p * f' x - p * x ^ (p - 1) * f x) *
              exp (b * x ^ 2 / 2) := this
        _ = (exp (-(b * x ^ 2) / 2) * exp (b * x ^ 2 / 2)) *
              (x ^ p * f' x - p * x ^ (p - 1) * f x) := by ring
        _ = f' x * x ^ p - f x * (p * x ^ (p - 1)) := by rw [hexp]; ring
    -- the mean value theorem on `[x, 2x]`
    have hgrowth : ∀ x ≥ max x₁ 1, c * x * exp (b * x ^ 2 / 2) / (2 * x) ^ (2 * p) ≤
        C * (3 * x) ^ N := by
      intro x hx
      have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
      have hx1' : 1 ≤ x := le_trans (le_max_right _ _) hx
      have hxR : R ≤ x := by linarith
      have hx0 : 0 < x := by linarith
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun y => f y / y ^ p)
        (fun y => (f' y * y ^ p - f y * (p * y ^ (p - 1))) / (y ^ p) ^ 2)
        (show x < 2 * x by linarith)
        (fun y hy => (hz y (by linarith [hy.1])).continuousAt.continuousWithinAt)
        (fun y hy => hz y (by linarith [hy.1]))
      have hξ0 : 0 < ξ := by linarith [hξ.1]
      -- lower bound for the slope
      have h1 : c * exp (b * x ^ 2 / 2) / (2 * x) ^ (2 * p) ≤
          c * exp (b * ξ ^ 2 / 2) / ξ ^ (2 * p) := by
        have hξx : x ≤ ξ := hξ.1.le
        have hξ2 : ξ ≤ 2 * x := hξ.2.le
        apply div_le_div₀ (by positivity) _ (by positivity)
          (rpow_le_rpow hξ0.le hξ2 (by positivity))
        apply mul_le_mul_of_nonneg_left _ hc.le
        apply exp_le_exp.mpr
        have : x ^ 2 ≤ ξ ^ 2 := pow_le_pow_left₀ hx0.le hξx 2
        have := mul_le_mul_of_nonneg_left this hb0.le
        linarith
      have h2 := hzlow ξ (by linarith [hξ.1])
      rw [hξeq] at h2
      -- upper bound for the increment
      have hz2 : f (2 * x) / (2 * x) ^ p ≤ C * (3 * x) ^ N := by
        have hf2 := hC (2 * x) (by linarith)
        have hpow1 : 1 ≤ (2 * x) ^ p := one_le_rpow (by linarith) hp0.le
        have hfpos2 := hfpos (2 * x) (by linarith)
        calc f (2 * x) / (2 * x) ^ p ≤ f (2 * x) := div_le_self hfpos2.le hpow1
          _ ≤ C * (1 + 2 * x) ^ N := hf2
          _ ≤ C * (3 * x) ^ N := by
            have hCnn : 0 ≤ C := by
              have : 0 < C * (1 + 2 * x) ^ N := lt_of_lt_of_le hfpos2 hf2
              by_contra hC0; push Not at hC0
              have : C * (1 + 2 * x) ^ N ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg hC0.le (by positivity)
              linarith
            apply mul_le_mul_of_nonneg_left _ hCnn
            exact pow_le_pow_left₀ (by linarith) (by linarith) N
      have hz1 : 0 < f x / x ^ p := div_pos (hfpos x hxR) (rpow_pos_of_pos hx0 p)
      have hslope : (f (2 * x) / (2 * x) ^ p - f x / x ^ p) / (2 * x - x) ≤ C * (3 * x) ^ N / x := by
        rw [show 2 * x - x = x by ring]
        apply div_le_div_of_nonneg_right _ hx0.le
        linarith
      have := le_trans (le_trans h1 h2) hslope
      rw [le_div_iff₀ hx0] at this
      calc c * x * exp (b * x ^ 2 / 2) / (2 * x) ^ (2 * p)
          = c * exp (b * x ^ 2 / 2) / (2 * x) ^ (2 * p) * x := by ring
        _ ≤ C * (3 * x) ^ N := this
    -- this contradicts the Gaussian growth
    have hlim : Tendsto (fun x : ℝ => x ^ ((N : ℝ) + 2 * p - 1) * exp (-(b / 2) * x)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by positivity)
    have hK : 0 < c / (C * 3 ^ N * 2 ^ (2 * p) + 1) := by
      have hCnn : 0 ≤ C := by
        have h := hC R le_rfl
        have := hfpos R le_rfl
        by_contra hC0; push Not at hC0
        have : C * (1 + R) ^ N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0.le (by positivity)
        linarith
      positivity
    obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hK))
    set x := max (max x₁ 1) x₂ with hxdef
    have hxa : max x₁ 1 ≤ x := le_max_left _ _
    have hx1' : 1 ≤ x := le_trans (le_max_right _ _) hxa
    have hx0 : 0 < x := by linarith
    have hg := hgrowth x hxa
    have hsmall := hx₂ x (le_max_right _ _)
    -- `e^{bx²/2} ≥ e^{(b/2) x}` and the polynomial bound give a contradiction
    have hexp : exp ((b / 2) * x) ≤ exp (b * x ^ 2 / 2) := by
      apply exp_le_exp.mpr
      have : x ≤ x ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this hb0.le
      linarith
    have hpowx : (2 * x) ^ (2 * p) = 2 ^ (2 * p) * x ^ (2 * p) := mul_rpow (by norm_num) hx0.le
    have hpow3 : (3 * x) ^ N = 3 ^ N * x ^ N := mul_pow 3 x N
    have hxN : x ^ ((N : ℝ) + 2 * p - 1) = x ^ N * x ^ (2 * p) / x := by
      rw [rpow_sub_one hx0.ne', rpow_add hx0, rpow_natCast]
    have hemul : exp (-(b / 2) * x) * exp ((b / 2) * x) = 1 := by
      rw [← exp_add, show -(b / 2) * x + b / 2 * x = 0 by ring, exp_zero]
    have hCnn : 0 ≤ C := by
      have h := hC R le_rfl
      have := hfpos R le_rfl
      by_contra hC0; push Not at hC0
      have : C * (1 + R) ^ N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0.le (by positivity)
      linarith
    -- from `hg`: `c x e^{bx²/2} ≤ C 3^N 2^{2p} x^{N+2p}`
    have h1 : c * x * exp ((b / 2) * x) ≤ C * 3 ^ N * 2 ^ (2 * p) * (x ^ N * x ^ (2 * p)) := by
      have h2 : c * x * exp (b * x ^ 2 / 2) ≤ C * (3 * x) ^ N * (2 * x) ^ (2 * p) := by
        rw [div_le_iff₀ (by positivity)] at hg; exact hg
      rw [hpowx, hpow3] at h2
      have h3 : c * x * exp ((b / 2) * x) ≤ c * x * exp (b * x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      linarith
    -- from `hsmall`: `x^{N+2p-1} e^{-(b/2)x} < c/(C 3^N 2^{2p} + 1)`
    rw [hxN] at hsmall
    have hD : 0 < C * 3 ^ N * 2 ^ (2 * p) + 1 := by positivity
    rw [lt_div_iff₀ hD] at hsmall
    have hX : 0 < x ^ N * x ^ (2 * p) := by positivity
    have hEx : 0 < exp ((b / 2) * x) := exp_pos _
    -- multiply `hsmall` by `x e^{(b/2)x}`
    have h4 : x ^ N * x ^ (2 * p) * (C * 3 ^ N * 2 ^ (2 * p) + 1) < c * x * exp ((b / 2) * x) := by
      have := mul_lt_mul_of_pos_right hsmall (show 0 < x * exp ((b / 2) * x) by positivity)
      have e : x ^ N * x ^ (2 * p) / x * exp (-(b / 2) * x) * (C * 3 ^ N * 2 ^ (2 * p) + 1) *
          (x * exp ((b / 2) * x)) = x ^ N * x ^ (2 * p) * (C * 3 ^ N * 2 ^ (2 * p) + 1) := by
        calc x ^ N * x ^ (2 * p) / x * exp (-(b / 2) * x) * (C * 3 ^ N * 2 ^ (2 * p) + 1) *
              (x * exp ((b / 2) * x))
            = x ^ N * x ^ (2 * p) * (C * 3 ^ N * 2 ^ (2 * p) + 1) *
              (exp (-(b / 2) * x) * exp ((b / 2) * x)) * (x / x) := by ring
          _ = x ^ N * x ^ (2 * p) * (C * 3 ^ N * 2 ^ (2 * p) + 1) := by
            rw [hemul, div_self hx0.ne']; ring
      rw [e] at this
      linarith
    nlinarith
  -- conclusions
  have hzder : ∀ x ≥ R, HasDerivAt (fun y => f y / y ^ p)
      ((f' x * x ^ p - f x * (p * x ^ (p - 1))) / (x ^ p) ^ 2) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    exact (hf x hx).div (hasDerivAt_rpow_const (Or.inl hx0.ne')) (rpow_pos_of_pos hx0 p).ne'
  have hzneg : ∀ x ≥ R, (f' x * x ^ p - f x * (p * x ^ (p - 1))) / (x ^ p) ^ 2 < 0 := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    have h := hwneg x hx
    simp only [hw, htailFlux] at h
    have he : 0 < exp (-(b * x ^ 2) / 2) := exp_pos _
    have hin : x ^ p * f' x - p * x ^ (p - 1) * f x < 0 := by
      by_contra hge; push Not at hge
      have : 0 ≤ exp (-(b * x ^ 2) / 2) * (x ^ p * f' x - p * x ^ (p - 1) * f x) :=
        mul_nonneg he.le hge
      linarith
    apply div_neg_of_neg_of_pos _ (by positivity)
    linarith
  refine ⟨fun x hx => ⟨hzder x hx, hzneg x hx⟩, fun x hx => ⟨hfpos x hx, ?_⟩⟩
  -- `z = f/x^p` is antitone on `[R, ∞)`
  have hanti : AntitoneOn (fun y => f y / y ^ p) (Ici R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici R) ?_ ?_ ?_
    · intro y hy; exact (hzder y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hzder y hy.le).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hzder y hy.le).deriv]
      exact (hzneg y hy.le).le
  have h := hanti self_mem_Ici hx hx
  simp only at h
  have hx0 : 0 < x := lt_of_lt_of_le hR hx
  have hxp : 0 < x ^ p := rpow_pos_of_pos hx0 p
  have hRp : 0 < R ^ p := rpow_pos_of_pos hR p
  rw [div_rpow hx0.le hR.le]
  rw [div_le_div_iff₀ hxp hRp] at h
  rw [mul_div_assoc', le_div_iff₀ hRp]
  linarith

/-- **Corollary `htail:far-burning`** (propagation of an exponentially small hot boundary value).
Under the hypotheses of Lemma `htail:comparison` with `R = 2`, if `E(x) ≤ C_E P²/(1+x)²` for
`x ≥ 2` and `f(2) ≤ C_f e^{-c_f P}`, then for every `ĉ ∈ (0, c_f)` and all sufficiently large
`P`, `E(x) f(x) ≤ e^{-ĉ P}/(1+x)` for `x ≥ 2` (positivity of `ĉ` is not needed). The threshold depends only on
`C_E, C_f, c_f, ĉ` (it is uniform in `a, ν, μ`, hence in `p ∈ (0,1)`). -/
theorem htail_far_burning {C_E C_f c_f ĉ : ℝ} (hCE : 0 < C_E) (hCf : 0 < C_f)
    (hĉc : ĉ < c_f) :
    ∃ P₀ : ℝ, ∀ P ≥ P₀, ∀ (a ν μ : ℝ) (E f f' f'' : ℝ → ℝ),
      0 < a → 0 < ν → 0 < μ → μ < a →
      (∀ x ≥ 2, HasDerivAt f (f' x) x) → (∀ x ≥ 2, HasDerivAt f' (f'' x) x) →
      (∀ x ≥ 2, ν * f'' x - a * x * f' x + (μ - E x) * f x = 0) →
      (∀ x ≥ 2, 0 ≤ E x) → (∀ x ≥ 2, 0 < f x) →
      (∃ C : ℝ, ∃ N : ℕ, ∀ x ≥ 2, f x ≤ C * (1 + x) ^ N) →
      (∀ x ≥ 2, E x ≤ C_E * P ^ 2 / (1 + x) ^ 2) → f 2 ≤ C_f * exp (-c_f * P) →
      ∀ x ≥ 2, E x * f x ≤ exp (-ĉ * P) / (1 + x) := by
  -- choose `P₀` with `C_E C_f P² e^{-(c_f - ĉ) P} / 2 ≤ 1` for `P ≥ P₀`
  have hlim : Tendsto (fun P : ℝ => P ^ (2 : ℝ) * exp (-(c_f - ĉ) * P)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by linarith)
  have hK : 0 < 2 / (C_E * C_f) := by positivity
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hK))
  refine ⟨max P₀ 0, fun P hP a ν μ E f f' f'' ha hν hμ hμa hf hf' hode hE hfpos hpoly hEb hf2 x hx => ?_⟩
  have hP0 : 0 ≤ P := le_trans (le_max_right _ _) hP
  have hsmall := hP₀ P (le_trans (le_max_left _ _) hP)
  rw [rpow_two, lt_div_iff₀ (by positivity)] at hsmall
  -- the comparison lemma
  obtain ⟨-, hcmp⟩ := htail_comparison ha hν hμ hμa (by norm_num : (0 : ℝ) < 2) hf hf' hode hE
    hfpos hpoly
  have hfx := (hcmp x hx).2
  have hp0 : 0 < μ / a := div_pos hμ ha
  have hp1 : μ / a < 1 := (div_lt_one ha).mpr hμa
  have hx2 : 1 ≤ x / 2 := by linarith
  have hpow : (x / 2) ^ (μ / a) ≤ x / 2 := by
    calc (x / 2) ^ (μ / a) ≤ (x / 2) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx2 hp1.le
      _ = x / 2 := rpow_one _
  have hf2pos := hfpos 2 le_rfl
  have hfx' : f x ≤ C_f * exp (-c_f * P) * (x / 2) := by
    calc f x ≤ f 2 * (x / 2) ^ (μ / a) := hfx
      _ ≤ C_f * exp (-c_f * P) * (x / 2) :=
          mul_le_mul hf2 hpow (by positivity) (by positivity)
  have hEx := hEb x hx
  have hx1 : 0 < 1 + x := by linarith
  -- combine: `E f ≤ C_E C_f P² e^{-c_f P} x / (2 (1+x)²) ≤ C_E C_f P² e^{-c_f P} / (2(1+x))`
  have h1 : E x * f x ≤ C_E * P ^ 2 / (1 + x) ^ 2 * (C_f * exp (-c_f * P) * (x / 2)) :=
    mul_le_mul hEx hfx' (hfpos x hx).le (by positivity)
  have h2 : C_E * P ^ 2 / (1 + x) ^ 2 * (C_f * exp (-c_f * P) * (x / 2)) ≤
      (C_E * C_f * P ^ 2 * exp (-c_f * P) / 2) / (1 + x) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hx1]
    have hxle : x ≤ 1 + x := by linarith
    have hpos : 0 ≤ C_E * C_f * P ^ 2 * exp (-c_f * P) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hxle hpos]
  have h3 : C_E * C_f * P ^ 2 * exp (-c_f * P) / 2 ≤ exp (-ĉ * P) := by
    have he : exp (-c_f * P) = exp (-(c_f - ĉ) * P) * exp (-ĉ * P) := by
      rw [← exp_add]; ring_nf
    rw [he]
    have hĉP : 0 < exp (-ĉ * P) := exp_pos _
    have : C_E * C_f * (P ^ 2 * exp (-(c_f - ĉ) * P)) ≤ 2 := by
      have := hsmall.le
      nlinarith
    nlinarith
  calc E x * f x ≤ (C_E * C_f * P ^ 2 * exp (-c_f * P) / 2) / (1 + x) := le_trans h1 h2
    _ ≤ exp (-ĉ * P) / (1 + x) := div_le_div_of_nonneg_right h3 hx1.le

end ThermoBlowup
