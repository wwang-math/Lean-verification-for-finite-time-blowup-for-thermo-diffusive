/-
# The weighted energy estimate (Lemma `uc8:energy`)

> **Lemma `uc8:energy`.** Let `λ ≥ 0.9a` and let `Y = (y_u, y_v) ∈ C²` with `Y'(0) = 0`, `Y` and
> `Y'` polynomially bounded, satisfy `(λ - 𝓛)Y = g`. Let the strip width `M` in `Y₀` be at least a
> fixed `M₁(L, c_f)`. Then
> `(λ/4)‖Y‖² + ν‖Y'‖² ≤ ‖g‖‖Y‖ + N(a)‖Y‖²_{Y₀} + 𝓗₁`,                         `(uc8:en1)`
> `(λ/4)‖xY‖² + ν‖xY'‖² ≤ ‖xg‖‖xY‖ + ‖Y‖² + N(a)‖Y‖²_{Y₀} + 𝓗_{x²}`,          `(uc8:en2)`
> where `𝓗_w = (L+1)∫_{η > M log P} wE|y_u||y_v|m dx ≤ N(a)P‖Y‖_{Y₀}‖√w Y‖`. Consequently
> `‖xY‖ + ‖DY‖ ≤ N(a)[‖(1+x)g‖ + ‖Y‖ + P‖Y‖_{Y₀}]`. ...

Here the norm is that of `X² = L²(m dx)` on `x ≥ 0` with the Gaussian weight `m = e^{-ax²/2}`
(`gw a`), and `𝓛` is the linearized operator, whose components are
`λy_u - A_ν y_u - μy_u + E(y_u + fy_v) = g_u` and `λy_v - A_1 y_v - LE(y_u + fy_v) = g_v` with
`A_d y = dy'' - axy'`.

The proof has two parts. The first is an exact computation: for a scalar `y` with `y'(0) = 0`,
integration by parts gives
`∫(-dy'' + axy')ym = d‖y'‖² + (1-d)(a/2)∫y²(ax² - 1)m` and
`∫(-dy'' + axy')x²ym = d‖xy'‖² - d‖y‖² + da‖xy‖² + (1-d)a[(a/2)‖x²y‖² - (3/2)‖xy‖²]`,
using `∫xyy'm = -½‖y‖² + (a/2)‖xy‖²` and `∫x³yy'm = -(3/2)‖xy‖² + (a/2)‖x²y‖²`. The second part
bounds the reaction terms by splitting the half-line into the cold part, the strip and the hot part
with (H1)–(H4); this gives the error `N(a)‖Y‖²_{Y₀} + 𝓗_w` and an absorbed multiple
`2P^{-3}‖√wY‖²`.

## What is formalized

* `PolyGrowth`: growth at most polynomial on `[0, ∞)`, with its closure properties; such
  functions, when continuous, are integrable against `m` on `(0, ∞)`
  (`PolyGrowth.integrableOn`), and `h·m → 0` at infinity (`PolyGrowth.tendsto_mul_gw`).
* `gauss_ibp_halfline`: integration by parts against `m` on `(0, ∞)` with no boundary term at
  infinity, `∫F'Gm = -∫F(G' - axG)m` when `F(0)G(0) = 0`.
* `energy_identity_one` and `energy_identity_sq` are the two identities above, for `C²` functions
  that grow polynomially together with `y'` and `y''` and satisfy `y'(0) = 0`.
* `pair_cs`: the Cauchy–Schwarz inequality `⟨g, Y⟩ ≤ ‖g‖‖Y‖` for two-component functions.
* `energy_estimate_one` and `energy_estimate_sq` are `(uc8:en1)` and `(uc8:en2)`. The reaction
  terms are kept abstract: the system is `λy_u - A_ν y_u - μy_u + Q_u = g_u`,
  `λy_v - A_1 y_v + Q_v = g_v`, and the hypothesis is the lower bound
  `∫w(Q_u y_u + Q_v y_v)m ≥ -(ρ‖√wY‖² + 𝓡_w)` that the paper derives from (H1)–(H4), with
  `ρ = 2P^{-3}` and `𝓡_w = N(a)‖Y‖²_{Y₀} + 𝓗_w`. The absorption conditions
  `(1-ν)a/2 + μ + ρ ≤ (3/4)λ` and `(3/2)(1-ν)a + μ + ρ ≤ (3/4)λ` are those of the paper (they
  hold for `ν ≥ 2/3`, `λ ≥ 0.9a` and large `β`).

Not formalized: the bound of the reaction terms from (H1)–(H4), the estimate of `𝓗_w`, and the
consequence `(uc8:Dbound)`.
-/
import ThermoBlowup.GaussianReserve
import ThermoBlowup.GaussPoincare

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### Polynomial growth on the half-line -/

/-- `h` grows at most polynomially on `[0, ∞)`. -/
def PolyGrowth (h : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ J : ℕ, ∀ x : ℝ, 0 ≤ x → |h x| ≤ C * (1 + x) ^ J

namespace PolyGrowth

lemma const (c : ℝ) : PolyGrowth fun _ => c :=
  ⟨|c|, 0, fun x _ => by simp⟩

lemma id' : PolyGrowth fun x => x :=
  ⟨1, 1, fun x hx => by rw [abs_of_nonneg hx, pow_one, one_mul]; linarith⟩

lemma add {f g : ℝ → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth fun x => f x + g x := by
  obtain ⟨C₁, J₁, h₁⟩ := hf
  obtain ⟨C₂, J₂, h₂⟩ := hg
  refine ⟨|C₁| + |C₂|, J₁ + J₂, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
  have p1 : (1 + x) ^ J₁ ≤ (1 + x) ^ (J₁ + J₂) := pow_le_pow_right₀ hx1 (by omega)
  have p2 : (1 + x) ^ J₂ ≤ (1 + x) ^ (J₁ + J₂) := pow_le_pow_right₀ hx1 (by omega)
  have q1 : 0 ≤ (1 + x) ^ J₁ := by positivity
  have q2 : 0 ≤ (1 + x) ^ J₂ := by positivity
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ C₁ * (1 + x) ^ J₁ + C₂ * (1 + x) ^ J₂ := add_le_add (h₁ x hx) (h₂ x hx)
    _ ≤ |C₁| * (1 + x) ^ (J₁ + J₂) + |C₂| * (1 + x) ^ (J₁ + J₂) :=
        add_le_add (mul_le_mul (le_abs_self _) p1 q1 (abs_nonneg _))
          (mul_le_mul (le_abs_self _) p2 q2 (abs_nonneg _))
    _ = (|C₁| + |C₂|) * (1 + x) ^ (J₁ + J₂) := by ring

lemma mul {f g : ℝ → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth fun x => f x * g x := by
  obtain ⟨C₁, J₁, h₁⟩ := hf
  obtain ⟨C₂, J₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, J₁ + J₂, fun x hx => ?_⟩
  have a1 := h₁ x hx
  have a2 := h₂ x hx
  rw [abs_mul]
  calc |f x| * |g x| ≤ C₁ * (1 + x) ^ J₁ * (C₂ * (1 + x) ^ J₂) :=
        mul_le_mul a1 a2 (abs_nonneg _) (le_trans (abs_nonneg _) a1)
    _ = C₁ * C₂ * (1 + x) ^ (J₁ + J₂) := by ring

lemma neg {f : ℝ → ℝ} (hf : PolyGrowth f) : PolyGrowth fun x => -f x := by
  obtain ⟨C, J, h⟩ := hf
  exact ⟨C, J, fun x hx => by rw [abs_neg]; exact h x hx⟩

lemma sub {f g : ℝ → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth fun x => f x - g x := by
  have h := hf.add hg.neg
  simpa only [← sub_eq_add_neg] using h

lemma const_mul (c : ℝ) {f : ℝ → ℝ} (hf : PolyGrowth f) : PolyGrowth fun x => c * f x :=
  (const c).mul hf

lemma pow {f : ℝ → ℝ} (hf : PolyGrowth f) (n : ℕ) : PolyGrowth fun x => f x ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Polynomial growth against the Gaussian weight decays at infinity. -/
lemma tendsto_poly_mul_gw {a : ℝ} (ha : 0 < a) (J : ℕ) :
    Tendsto (fun x : ℝ => (1 + x) ^ J * gw a x) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (J : ℝ) (a / 2) (by positivity)).const_mul
    ((2 : ℝ) ^ J)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (by positivity) (gw_pos a x).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have h1 : (1 + x) ^ J ≤ 2 ^ J * x ^ (J : ℝ) := by
      rw [Real.rpow_natCast, ← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) J
    have h2 : gw a x ≤ exp (-(a / 2) * x) := by
      unfold gw
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg (mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ x))
        (by linarith : (0 : ℝ) ≤ x - 1)]
    calc (1 + x) ^ J * gw a x ≤ 2 ^ J * x ^ (J : ℝ) * exp (-(a / 2) * x) :=
          mul_le_mul h1 h2 (gw_pos a x).le
            (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
      _ = 2 ^ J * (x ^ (J : ℝ) * exp (-(a / 2) * x)) := by ring

/-- A continuous function of polynomial growth is integrable against `m` on `(0, ∞)`. -/
lemma integrableOn {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ} (hp : PolyGrowth h)
    (hc : ContinuousOn h (Ici 0)) : IntegrableOn (fun x => h x * gw a x) (Ioi 0) := by
  obtain ⟨C, J, hb⟩ := hp
  have hI : IntegrableOn (fun x : ℝ => (1 + x) ^ (J : ℝ) * gw a x) (Ioi 0) :=
    integrableOn_poly_gw' (Nat.cast_nonneg J) ha
  refine Integrable.mono' (hI.const_mul C) ?_ ?_
  · exact ((hc.mono Ioi_subset_Ici_self).mul (continuous_gw a).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun x hx => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a x), Real.rpow_natCast]
    calc |h x| * gw a x ≤ C * (1 + x) ^ J * gw a x :=
          mul_le_mul_of_nonneg_right (hb x (le_of_lt hx)) (gw_pos a x).le
      _ = C * ((1 + x) ^ J * gw a x) := by ring

/-- A function of polynomial growth times `m` tends to zero at infinity. -/
lemma tendsto_mul_gw {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ} (hp : PolyGrowth h) :
    Tendsto (fun x => h x * gw a x) atTop (𝓝 0) := by
  obtain ⟨C, J, hb⟩ := hp
  have h0 := (tendsto_poly_mul_gw ha J).const_mul C
  rw [mul_zero] at h0
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a x)]
  calc |h x| * gw a x ≤ C * (1 + x) ^ J * gw a x :=
        mul_le_mul_of_nonneg_right (hb x hx) (gw_pos a x).le
    _ = C * ((1 + x) ^ J * gw a x) := by ring

end PolyGrowth

/-! ### Linear combinations of integrals -/

lemma setIntegral_lin2 {s : Set ℝ} {f g : ℝ → ℝ} (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (c₁ c₂ : ℝ) :
    ∫ x in s, (c₁ * f x + c₂ * g x) = c₁ * (∫ x in s, f x) + c₂ * ∫ x in s, g x := by
  rw [integral_add (hf.const_mul c₁) (hg.const_mul c₂), integral_const_mul, integral_const_mul]

lemma setIntegral_lin3 {s : Set ℝ} {f g h : ℝ → ℝ} (hf : IntegrableOn f s)
    (hg : IntegrableOn g s) (hh : IntegrableOn h s) (c₁ c₂ c₃ : ℝ) :
    ∫ x in s, (c₁ * f x + c₂ * g x + c₃ * h x) =
      c₁ * (∫ x in s, f x) + c₂ * (∫ x in s, g x) + c₃ * ∫ x in s, h x := by
  have H : IntegrableOn (fun x => c₁ * f x + c₂ * g x) s := (hf.const_mul c₁).add (hg.const_mul c₂)
  rw [integral_add H (hh.const_mul c₃), integral_add (hf.const_mul c₁) (hg.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-! ### Integration by parts against the Gaussian weight on the half-line -/

/-- **Integration by parts on `(0, ∞)` against `m = e^{-ax²/2}`.** If `F(0)G(0) = 0` and
`F, F', G, G'` grow polynomially, then `∫F'Gm = -∫F(G' - axG)m`. -/
theorem gauss_ibp_halfline {a : ℝ} (ha : 0 < a) {F F' G G' : ℝ → ℝ}
    (hF : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (F' x) x)
    (hG : ∀ x ∈ Ici (0 : ℝ), HasDerivAt G (G' x) x)
    (hF'c : ContinuousOn F' (Ici 0)) (hG'c : ContinuousOn G' (Ici 0))
    (pF : PolyGrowth F) (pF' : PolyGrowth F') (pG : PolyGrowth G) (pG' : PolyGrowth G')
    (h0 : F 0 * G 0 = 0) :
    ∫ x in Ioi 0, F' x * G x * gw a x = -∫ x in Ioi 0, F x * (G' x - a * x * G x) * gw a x := by
  have hFc : ContinuousOn F (Ici 0) := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Ici 0) := fun x hx => (hG x hx).continuousAt.continuousWithinAt
  have hu : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x => G x * gw a x) ((G' x - a * x * G x) * gw a x) x := by
    intro x hx
    have h := (hG x (Ioi_subset_Ici_self hx)).mul (hasDerivAt_gw a x)
    convert h using 1
    ring
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x := fun x hx => hF x (Ioi_subset_Ici_self hx)
  have i1 : IntegrableOn ((fun x => G x * gw a x) * F') (Ioi 0) := by
    refine ((pG.mul pF').integrableOn ha (hGc.mul hF'c)).congr_fun (fun x _ => ?_)
      measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  have i2 : IntegrableOn ((fun x => (G' x - a * x * G x) * gw a x) * F) (Ioi 0) := by
    refine (((pG'.sub (((PolyGrowth.const a).mul PolyGrowth.id').mul pG)).mul pF).integrableOn ha
      ((hG'c.sub ((continuousOn_const.mul continuousOn_id).mul hGc)).mul hFc)).congr_fun
      (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  have hz : Tendsto ((fun x => G x * gw a x) * F) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt ((fun x => G x * gw a x) * F) 0 :=
      ((hG 0 (mem_Ici.mpr le_rfl)).continuousAt.mul (continuous_gw a).continuousAt).mul
        (hF 0 (mem_Ici.mpr le_rfl)).continuousAt
    have hval : ((fun x => G x * gw a x) * F) 0 = 0 := by
      simp only [Pi.mul_apply]
      calc G 0 * gw a 0 * F 0 = gw a 0 * (F 0 * G 0) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have h : Tendsto ((fun x => G x * gw a x) * F) (𝓝[>] 0)
        (𝓝 (((fun x => G x * gw a x) * F) 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hval] at h
  have hi : Tendsto ((fun x => G x * gw a x) * F) atTop (𝓝 0) := by
    refine ((pG.mul pF).tendsto_mul_gw ha).congr' (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]
    ring
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv i1 i2 hz hi
  have e1 : ∫ x in Ioi 0, F' x * G x * gw a x = ∫ x in Ioi 0, G x * gw a x * F' x := by
    congr 1; ext x; ring
  have e2 : ∫ x in Ioi 0, F x * (G' x - a * x * G x) * gw a x =
      ∫ x in Ioi 0, (G' x - a * x * G x) * gw a x * F x := by
    congr 1; ext x; ring
  rw [e1, e2, key]
  ring

/-! ### The two energy identities -/

/-- `∫xyy'm = -½‖y‖² + (a/2)‖xy‖²` (in the doubled form). -/
lemma moment_identity_one {a : ℝ} (ha : 0 < a) {y y1 : ℝ → ℝ}
    (h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y (y1 x) x) (hc1 : ContinuousOn y1 (Ici 0))
    (p0 : PolyGrowth y) (p1 : PolyGrowth y1) :
    2 * ∫ x in Ioi 0, x * y1 x * y x * gw a x =
      -(∫ x in Ioi 0, y x ^ 2 * gw a x) + a * ∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x := by
  have hc0 : ContinuousOn y (Ici 0) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have px := PolyGrowth.id'
  have cx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  have ix : IntegrableOn (fun x => x * y1 x * y x * gw a x) (Ioi 0) :=
    ((px.mul p1).mul p0).integrableOn ha ((cx.mul hc1).mul hc0)
  have iyy : IntegrableOn (fun x => y x ^ 2 * gw a x) (Ioi 0) :=
    (p0.pow 2).integrableOn ha (hc0.pow 2)
  have ixx : IntegrableOn (fun x => x ^ 2 * y x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (p0.pow 2)).integrableOn ha ((cx.pow 2).mul (hc0.pow 2))
  have hGd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x => x * y x) (y x + x * y1 x) x := by
    intro x hx
    convert (hasDerivAt_id' x).mul (h1 x hx) using 1
    ring
  have h := gauss_ibp_halfline ha h1 hGd hc1 (hc0.add (cx.mul hc1)) p0 p1 (px.mul p0)
    (p0.add (px.mul p1)) (by simp)
  have e1 : ∀ x, y1 x * (x * y x) * gw a x = x * y1 x * y x * gw a x := fun x => by ring
  have e2 : ∀ x, y x * (y x + x * y1 x - a * x * (x * y x)) * gw a x =
      1 * (y x ^ 2 * gw a x) + 1 * (x * y1 x * y x * gw a x) +
        (-a) * (x ^ 2 * y x ^ 2 * gw a x) := fun x => by ring
  simp only [e1, e2] at h
  rw [setIntegral_lin3 iyy ix ixx] at h
  linarith

/-- `∫x³yy'm = -(3/2)‖xy‖² + (a/2)‖x²y‖²` (in the doubled form). -/
lemma moment_identity_three {a : ℝ} (ha : 0 < a) {y y1 : ℝ → ℝ}
    (h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y (y1 x) x) (hc1 : ContinuousOn y1 (Ici 0))
    (p0 : PolyGrowth y) (p1 : PolyGrowth y1) :
    2 * ∫ x in Ioi 0, x ^ 3 * y1 x * y x * gw a x =
      -(3 * ∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x) +
        a * ∫ x in Ioi 0, x ^ 4 * y x ^ 2 * gw a x := by
  have hc0 : ContinuousOn y (Ici 0) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have px := PolyGrowth.id'
  have cx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  have ix3 : IntegrableOn (fun x => x ^ 3 * y1 x * y x * gw a x) (Ioi 0) :=
    (((px.pow 3).mul p1).mul p0).integrableOn ha (((cx.pow 3).mul hc1).mul hc0)
  have ixx : IntegrableOn (fun x => x ^ 2 * y x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (p0.pow 2)).integrableOn ha ((cx.pow 2).mul (hc0.pow 2))
  have ix4 : IntegrableOn (fun x => x ^ 4 * y x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 4).mul (p0.pow 2)).integrableOn ha ((cx.pow 4).mul (hc0.pow 2))
  have hGd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => x ^ 3 * y x) (3 * x ^ 2 * y x + x ^ 3 * y1 x) x := by
    intro x hx
    convert (hasDerivAt_pow 3 x).mul (h1 x hx) using 1
  have pG' : PolyGrowth fun x => 3 * x ^ 2 * y x + x ^ 3 * y1 x :=
    (((PolyGrowth.const 3).mul (px.pow 2)).mul p0).add ((px.pow 3).mul p1)
  have cG' : ContinuousOn (fun x => 3 * x ^ 2 * y x + x ^ 3 * y1 x) (Ici 0) :=
    ((continuousOn_const.mul (cx.pow 2)).mul hc0).add ((cx.pow 3).mul hc1)
  have h := gauss_ibp_halfline ha h1 hGd hc1 cG' p0 p1 ((px.pow 3).mul p0) pG' (by simp)
  have e1 : ∀ x, y1 x * (x ^ 3 * y x) * gw a x = x ^ 3 * y1 x * y x * gw a x := fun x => by ring
  have e2 : ∀ x, y x * (3 * x ^ 2 * y x + x ^ 3 * y1 x - a * x * (x ^ 3 * y x)) * gw a x =
      3 * (x ^ 2 * y x ^ 2 * gw a x) + 1 * (x ^ 3 * y1 x * y x * gw a x) +
        (-a) * (x ^ 4 * y x ^ 2 * gw a x) := fun x => by ring
  simp only [e1, e2] at h
  rw [setIntegral_lin3 ixx ix3 ix4] at h
  linarith

/-- **The energy identity with weight `1`.** For `y ∈ C²[0, ∞)` with `y'(0) = 0` and polynomial
growth of `y, y', y''`:
`∫(-dy'' + axy')ym = d‖y'‖² + (1-d)(a/2)∫y²(ax² - 1)m`. -/
theorem energy_identity_one {a : ℝ} (ha : 0 < a) (d : ℝ) {y y1 y2 : ℝ → ℝ}
    (h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y (y1 x) x)
    (h2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y1 (y2 x) x) (hc2 : ContinuousOn y2 (Ici 0))
    (p0 : PolyGrowth y) (p1 : PolyGrowth y1) (p2 : PolyGrowth y2) (hneu : y1 0 = 0) :
    ∫ x in Ioi 0, (-d * y2 x + a * x * y1 x) * y x * gw a x =
      d * (∫ x in Ioi 0, y1 x ^ 2 * gw a x) +
        (1 - d) * (a / 2) * ∫ x in Ioi 0, y x ^ 2 * (a * x ^ 2 - 1) * gw a x := by
  have hc0 : ContinuousOn y (Ici 0) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn y1 (Ici 0) := fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have px := PolyGrowth.id'
  have cx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  have i2 : IntegrableOn (fun x => y2 x * y x * gw a x) (Ioi 0) :=
    (p2.mul p0).integrableOn ha (hc2.mul hc0)
  have ix : IntegrableOn (fun x => x * y1 x * y x * gw a x) (Ioi 0) :=
    ((px.mul p1).mul p0).integrableOn ha ((cx.mul hc1).mul hc0)
  have i11 : IntegrableOn (fun x => y1 x ^ 2 * gw a x) (Ioi 0) :=
    (p1.pow 2).integrableOn ha (hc1.pow 2)
  have iyy : IntegrableOn (fun x => y x ^ 2 * gw a x) (Ioi 0) :=
    (p0.pow 2).integrableOn ha (hc0.pow 2)
  have ixx : IntegrableOn (fun x => x ^ 2 * y x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (p0.pow 2)).integrableOn ha ((cx.pow 2).mul (hc0.pow 2))
  -- `∫y''ym = -‖y'‖² + a∫xyy'm`
  have hA : ∫ x in Ioi 0, y2 x * y x * gw a x =
      -((∫ x in Ioi 0, y1 x ^ 2 * gw a x) + (-a) * ∫ x in Ioi 0, x * y1 x * y x * gw a x) := by
    have h := gauss_ibp_halfline ha h2 h1 hc2 hc1 p1 p2 p0 p1 (by rw [hneu, zero_mul])
    have e : ∀ x, y1 x * (y1 x - a * x * y x) * gw a x =
        1 * (y1 x ^ 2 * gw a x) + (-a) * (x * y1 x * y x * gw a x) := fun x => by ring
    simp only [e] at h
    rw [setIntegral_lin2 i11 ix, one_mul] at h
    exact h
  have hB := moment_identity_one ha h1 hc1 p0 p1
  have hL : ∫ x in Ioi 0, (-d * y2 x + a * x * y1 x) * y x * gw a x =
      -d * (∫ x in Ioi 0, y2 x * y x * gw a x) + a * ∫ x in Ioi 0, x * y1 x * y x * gw a x := by
    have e : ∀ x, (-d * y2 x + a * x * y1 x) * y x * gw a x =
        -d * (y2 x * y x * gw a x) + a * (x * y1 x * y x * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 i2 ix _ _
  have hR : ∫ x in Ioi 0, y x ^ 2 * (a * x ^ 2 - 1) * gw a x =
      a * (∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x) + (-1) * ∫ x in Ioi 0, y x ^ 2 * gw a x := by
    have e : ∀ x, y x ^ 2 * (a * x ^ 2 - 1) * gw a x =
        a * (x ^ 2 * y x ^ 2 * gw a x) + (-1) * (y x ^ 2 * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 ixx iyy _ _
  rw [hL, hR]
  linear_combination (-d) * hA + ((1 - d) * (a / 2)) * hB

/-- **The energy identity with weight `x²`.** Under the hypotheses of `energy_identity_one`,
`∫(-dy'' + axy')x²ym = d‖xy'‖² - d‖y‖² + da‖xy‖² + (1-d)a[(a/2)‖x²y‖² - (3/2)‖xy‖²]`. -/
theorem energy_identity_sq {a : ℝ} (ha : 0 < a) (d : ℝ) {y y1 y2 : ℝ → ℝ}
    (h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y (y1 x) x)
    (h2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y1 (y2 x) x) (hc2 : ContinuousOn y2 (Ici 0))
    (p0 : PolyGrowth y) (p1 : PolyGrowth y1) (p2 : PolyGrowth y2) :
    ∫ x in Ioi 0, (-d * y2 x + a * x * y1 x) * (x ^ 2 * y x) * gw a x =
      d * (∫ x in Ioi 0, x ^ 2 * y1 x ^ 2 * gw a x) - d * (∫ x in Ioi 0, y x ^ 2 * gw a x) +
        d * a * (∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x) +
        (1 - d) * a * (a / 2 * (∫ x in Ioi 0, x ^ 4 * y x ^ 2 * gw a x) -
          3 / 2 * ∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x) := by
  have hc0 : ContinuousOn y (Ici 0) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn y1 (Ici 0) := fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have px := PolyGrowth.id'
  have cx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  have i2x : IntegrableOn (fun x => y2 x * (x ^ 2 * y x) * gw a x) (Ioi 0) :=
    (p2.mul ((px.pow 2).mul p0)).integrableOn ha (hc2.mul ((cx.pow 2).mul hc0))
  have ix : IntegrableOn (fun x => x * y1 x * y x * gw a x) (Ioi 0) :=
    ((px.mul p1).mul p0).integrableOn ha ((cx.mul hc1).mul hc0)
  have ix3 : IntegrableOn (fun x => x ^ 3 * y1 x * y x * gw a x) (Ioi 0) :=
    (((px.pow 3).mul p1).mul p0).integrableOn ha (((cx.pow 3).mul hc1).mul hc0)
  have ixx11 : IntegrableOn (fun x => x ^ 2 * y1 x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (p1.pow 2)).integrableOn ha ((cx.pow 2).mul (hc1.pow 2))
  -- `∫y''x²ym = -2∫xyy'm - ‖xy'‖² + a∫x³yy'm`
  have hD : ∫ x in Ioi 0, y2 x * (x ^ 2 * y x) * gw a x =
      -(2 * (∫ x in Ioi 0, x * y1 x * y x * gw a x) +
        1 * (∫ x in Ioi 0, x ^ 2 * y1 x ^ 2 * gw a x) +
        (-a) * ∫ x in Ioi 0, x ^ 3 * y1 x * y x * gw a x) := by
    have hGd : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun x => x ^ 2 * y x) (2 * x * y x + x ^ 2 * y1 x) x := by
      intro x hx
      convert (hasDerivAt_pow 2 x).mul (h1 x hx) using 1
      norm_num
    have pG' : PolyGrowth fun x => 2 * x * y x + x ^ 2 * y1 x :=
      (((PolyGrowth.const 2).mul px).mul p0).add ((px.pow 2).mul p1)
    have cG' : ContinuousOn (fun x => 2 * x * y x + x ^ 2 * y1 x) (Ici 0) :=
      ((continuousOn_const.mul cx).mul hc0).add ((cx.pow 2).mul hc1)
    have h := gauss_ibp_halfline ha h2 hGd hc2 cG' p1 p2 ((px.pow 2).mul p0) pG' (by simp)
    have e : ∀ x, y1 x * (2 * x * y x + x ^ 2 * y1 x - a * x * (x ^ 2 * y x)) * gw a x =
        2 * (x * y1 x * y x * gw a x) + 1 * (x ^ 2 * y1 x ^ 2 * gw a x) +
          (-a) * (x ^ 3 * y1 x * y x * gw a x) := fun x => by ring
    simp only [e] at h
    rw [setIntegral_lin3 ix ixx11 ix3] at h
    exact h
  have hB := moment_identity_one ha h1 hc1 p0 p1
  have hC := moment_identity_three ha h1 hc1 p0 p1
  have hL : ∫ x in Ioi 0, (-d * y2 x + a * x * y1 x) * (x ^ 2 * y x) * gw a x =
      -d * (∫ x in Ioi 0, y2 x * (x ^ 2 * y x) * gw a x) +
        a * ∫ x in Ioi 0, x ^ 3 * y1 x * y x * gw a x := by
    have e : ∀ x, (-d * y2 x + a * x * y1 x) * (x ^ 2 * y x) * gw a x =
        -d * (y2 x * (x ^ 2 * y x) * gw a x) + a * (x ^ 3 * y1 x * y x * gw a x) :=
      fun x => by ring
    simp only [e]
    exact setIntegral_lin2 i2x ix3 _ _
  rw [hL]
  linear_combination (-d) * hD + d * hB + ((1 - d) * a / 2) * hC

/-! ### Cauchy–Schwarz for two components -/

/-- `∫(AC + BD)w ≤ (∫(A² + B²)w)^{1/2}(∫(C² + D²)w)^{1/2}` for a nonnegative weight. -/
lemma pair_cs {s : Set ℝ} (hs : MeasurableSet s) {w A B C D : ℝ → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    (hAB : IntegrableOn (fun x => (A x ^ 2 + B x ^ 2) * w x) s)
    (hCD : IntegrableOn (fun x => (C x ^ 2 + D x ^ 2) * w x) s)
    (hX : IntegrableOn (fun x => (A x * C x + B x * D x) * w x) s) :
    ∫ x in s, (A x * C x + B x * D x) * w x ≤
      √(∫ x in s, (A x ^ 2 + B x ^ 2) * w x) * √(∫ x in s, (C x ^ 2 + D x ^ 2) * w x) := by
  have hq : ∀ t : ℝ, 0 ≤ (∫ x in s, (C x ^ 2 + D x ^ 2) * w x) * (t * t) +
      (-2 * ∫ x in s, (A x * C x + B x * D x) * w x) * t +
        ∫ x in s, (A x ^ 2 + B x ^ 2) * w x := by
    intro t
    have h0 : 0 ≤ ∫ x in s, ((A x - t * C x) ^ 2 + (B x - t * D x) ^ 2) * w x :=
      setIntegral_nonneg hs fun x hx => mul_nonneg (by positivity) (hw x hx)
    have e : ∫ x in s, ((A x - t * C x) ^ 2 + (B x - t * D x) ^ 2) * w x =
        (t * t) * (∫ x in s, (C x ^ 2 + D x ^ 2) * w x) +
          (-2 * t) * (∫ x in s, (A x * C x + B x * D x) * w x) +
          1 * ∫ x in s, (A x ^ 2 + B x ^ 2) * w x := by
      rw [← setIntegral_lin3 hCD hX hAB]
      congr 1; ext x; ring
    rw [e] at h0
    linarith
  have hsq := sq_le_of_quadratic hq
  have hP : 0 ≤ ∫ x in s, (A x ^ 2 + B x ^ 2) * w x :=
    setIntegral_nonneg hs fun x hx => mul_nonneg (by positivity) (hw x hx)
  rw [← Real.sqrt_mul hP]
  calc _ ≤ |∫ x in s, (A x * C x + B x * D x) * w x| := le_abs_self _
    _ = √((∫ x in s, (A x * C x + B x * D x) * w x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq

/-! ### The energy estimates -/

/-- The pairing of `λy - A_d y + q` with `ym`, by `energy_identity_one`. -/
lemma pairing_identity_one {a : ℝ} (ha : 0 < a) (lam d : ℝ) {y y1 y2 q : ℝ → ℝ}
    (h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y (y1 x) x)
    (h2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y1 (y2 x) x) (hc2 : ContinuousOn y2 (Ici 0))
    (hcq : ContinuousOn q (Ici 0)) (p0 : PolyGrowth y) (p1 : PolyGrowth y1)
    (p2 : PolyGrowth y2) (pq : PolyGrowth q) (hneu : y1 0 = 0) :
    ∫ x in Ioi 0, (lam * y x - (d * y2 x - a * x * y1 x) + q x) * y x * gw a x =
      lam * (∫ x in Ioi 0, y x ^ 2 * gw a x) + (d * (∫ x in Ioi 0, y1 x ^ 2 * gw a x) +
        (1 - d) * (a / 2) * ∫ x in Ioi 0, y x ^ 2 * (a * x ^ 2 - 1) * gw a x) +
        ∫ x in Ioi 0, q x * y x * gw a x := by
  have hc0 : ContinuousOn y (Ici 0) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn y1 (Ici 0) := fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have iyy : IntegrableOn (fun x => y x ^ 2 * gw a x) (Ioi 0) :=
    (p0.pow 2).integrableOn ha (hc0.pow 2)
  have iop : IntegrableOn (fun x => (-d * y2 x + a * x * y1 x) * y x * gw a x) (Ioi 0) :=
    ((((PolyGrowth.const (-d)).mul p2).add (((PolyGrowth.const a).mul PolyGrowth.id').mul
      p1)).mul p0).integrableOn ha (((continuousOn_const.mul hc2).add
        ((continuousOn_const.mul continuousOn_id).mul hc1)).mul hc0)
  have iq : IntegrableOn (fun x => q x * y x * gw a x) (Ioi 0) :=
    (pq.mul p0).integrableOn ha (hcq.mul hc0)
  have e : ∀ x, (lam * y x - (d * y2 x - a * x * y1 x) + q x) * y x * gw a x =
      lam * (y x ^ 2 * gw a x) + 1 * ((-d * y2 x + a * x * y1 x) * y x * gw a x) +
        1 * (q x * y x * gw a x) := fun x => by ring
  simp only [e]
  rw [setIntegral_lin3 iyy iop iq, energy_identity_one ha d h1 h2 hc2 p0 p1 p2 hneu]
  ring

/-- The pairing of `λy - A_d y + q` with `x²ym`, by `energy_identity_sq`. -/
lemma pairing_identity_sq {a : ℝ} (ha : 0 < a) (lam d : ℝ) {y y1 y2 q : ℝ → ℝ}
    (h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y (y1 x) x)
    (h2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y1 (y2 x) x) (hc2 : ContinuousOn y2 (Ici 0))
    (hcq : ContinuousOn q (Ici 0)) (p0 : PolyGrowth y) (p1 : PolyGrowth y1)
    (p2 : PolyGrowth y2) (pq : PolyGrowth q) :
    ∫ x in Ioi 0, (lam * y x - (d * y2 x - a * x * y1 x) + q x) * (x ^ 2 * y x) * gw a x =
      lam * (∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x) +
        (d * (∫ x in Ioi 0, x ^ 2 * y1 x ^ 2 * gw a x) - d * (∫ x in Ioi 0, y x ^ 2 * gw a x) +
          d * a * (∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x) +
          (1 - d) * a * (a / 2 * (∫ x in Ioi 0, x ^ 4 * y x ^ 2 * gw a x) -
            3 / 2 * ∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x)) +
        ∫ x in Ioi 0, x ^ 2 * q x * y x * gw a x := by
  have hc0 : ContinuousOn y (Ici 0) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn y1 (Ici 0) := fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have px := PolyGrowth.id'
  have cx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  have ixx : IntegrableOn (fun x => x ^ 2 * y x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (p0.pow 2)).integrableOn ha ((cx.pow 2).mul (hc0.pow 2))
  have iop : IntegrableOn (fun x => (-d * y2 x + a * x * y1 x) * (x ^ 2 * y x) * gw a x)
      (Ioi 0) :=
    ((((PolyGrowth.const (-d)).mul p2).add (((PolyGrowth.const a).mul px).mul p1)).mul
      ((px.pow 2).mul p0)).integrableOn ha (((continuousOn_const.mul hc2).add
        ((continuousOn_const.mul cx).mul hc1)).mul ((cx.pow 2).mul hc0))
  have iq : IntegrableOn (fun x => x ^ 2 * q x * y x * gw a x) (Ioi 0) :=
    (((px.pow 2).mul pq).mul p0).integrableOn ha (((cx.pow 2).mul hcq).mul hc0)
  have e : ∀ x, (lam * y x - (d * y2 x - a * x * y1 x) + q x) * (x ^ 2 * y x) * gw a x =
      lam * (x ^ 2 * y x ^ 2 * gw a x) +
        1 * ((-d * y2 x + a * x * y1 x) * (x ^ 2 * y x) * gw a x) +
        1 * (x ^ 2 * q x * y x * gw a x) := fun x => by ring
  simp only [e]
  rw [setIntegral_lin3 ixx iop iq, energy_identity_sq ha d h1 h2 hc2 p0 p1 p2]
  ring

/-- If `g` agrees on `(0, ∞)` with a continuous function of polynomial growth, then `g·m` is
integrable on `(0, ∞)`. -/
lemma integrableOn_of_eqOn {a : ℝ} (ha : 0 < a) {g G : ℝ → ℝ} (hG : PolyGrowth G)
    (hcG : ContinuousOn G (Ici 0)) (heq : ∀ x ∈ Ioi (0 : ℝ), G x = g x) :
    IntegrableOn (fun x => g x * gw a x) (Ioi 0) :=
  (hG.integrableOn ha hcG).congr_fun (fun x hx => by simp only [heq x hx]) measurableSet_Ioi

/-- **Lemma `uc8:energy`, estimate `(uc8:en1)`.** Let `Y = (u, v)` be `C²` on `[0, ∞)` with
`Y'(0) = 0`, with `Y, Y', Y''` and the reaction terms `Q_u, Q_v` of polynomial growth, and let
`λu - A_ν u - μu + Q_u = g_u`, `λv - A_1 v + Q_v = g_v` on `(0, ∞)`, `A_d y = dy'' - axy'`. If
the reaction terms satisfy `∫(Q_u u + Q_v v)m ≥ -(ρ‖Y‖² + 𝓡)` and
`(1-ν)a/2 + μ + ρ ≤ (3/4)λ`, then `(λ/4)‖Y‖² + ν‖u'‖² + ‖v'‖² ≤ ‖g‖‖Y‖ + 𝓡`. -/
theorem energy_estimate_one {a ν lam μ ρ R : ℝ} (ha : 0 < a) (hν1 : ν ≤ 1) (hμ : 0 ≤ μ)
    (hmargin : (1 - ν) * (a / 2) + μ + ρ ≤ 3 / 4 * lam)
    {u u1 u2 v v1 v2 Qu Qv gu gv : ℝ → ℝ}
    (hu1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u (u1 x) x)
    (hu2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u1 (u2 x) x)
    (hv1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v (v1 x) x)
    (hv2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v1 (v2 x) x)
    (hcu2 : ContinuousOn u2 (Ici 0)) (hcv2 : ContinuousOn v2 (Ici 0))
    (hcQu : ContinuousOn Qu (Ici 0)) (hcQv : ContinuousOn Qv (Ici 0))
    (pu : PolyGrowth u) (pu1 : PolyGrowth u1) (pu2 : PolyGrowth u2)
    (pv : PolyGrowth v) (pv1 : PolyGrowth v1) (pv2 : PolyGrowth v2)
    (pQu : PolyGrowth Qu) (pQv : PolyGrowth Qv) (hneu : u1 0 = 0) (hnev : v1 0 = 0)
    (hequ : ∀ x ∈ Ioi (0 : ℝ), lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x = gu x)
    (heqv : ∀ x ∈ Ioi (0 : ℝ), lam * v x - (v2 x - a * x * v1 x) + Qv x = gv x)
    (hreact : -(ρ * (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + R) ≤
      ∫ x in Ioi 0, (Qu x * u x + Qv x * v x) * gw a x) :
    lam / 4 * (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) +
        ν * (∫ x in Ioi 0, u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, v1 x ^ 2 * gw a x ≤
      √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) *
        √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + R := by
  have hcu : ContinuousOn u (Ici 0) := fun x hx => (hu1 x hx).continuousAt.continuousWithinAt
  have hcu1 : ContinuousOn u1 (Ici 0) := fun x hx => (hu2 x hx).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Ici 0) := fun x hx => (hv1 x hx).continuousAt.continuousWithinAt
  have hcv1 : ContinuousOn v1 (Ici 0) := fun x hx => (hv2 x hx).continuousAt.continuousWithinAt
  have px := PolyGrowth.id'
  have cx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  -- the right-hand sides as continuous functions of polynomial growth
  have pGu : PolyGrowth fun x => lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x :=
    ((((PolyGrowth.const lam).mul pu).sub (((PolyGrowth.const ν).mul pu2).sub
      (((PolyGrowth.const a).mul px).mul pu1))).sub ((PolyGrowth.const μ).mul pu)).add pQu
  have cGu : ContinuousOn (fun x => lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x)
      (Ici 0) :=
    (((continuousOn_const.mul hcu).sub ((continuousOn_const.mul hcu2).sub
      ((continuousOn_const.mul cx).mul hcu1))).sub (continuousOn_const.mul hcu)).add hcQu
  have pGv : PolyGrowth fun x => lam * v x - (v2 x - a * x * v1 x) + Qv x :=
    (((PolyGrowth.const lam).mul pv).sub (pv2.sub (((PolyGrowth.const a).mul px).mul pv1))).add
      pQv
  have cGv : ContinuousOn (fun x => lam * v x - (v2 x - a * x * v1 x) + Qv x) (Ici 0) :=
    ((continuousOn_const.mul hcv).sub (hcv2.sub ((continuousOn_const.mul cx).mul hcv1))).add hcQv
  -- integrability
  have iuu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) :=
    (pu.pow 2).integrableOn ha (hcu.pow 2)
  have ivv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0) :=
    (pv.pow 2).integrableOn ha (hcv.pow 2)
  have iuxx : IntegrableOn (fun x => x ^ 2 * u x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (pu.pow 2)).integrableOn ha ((cx.pow 2).mul (hcu.pow 2))
  have iQu : IntegrableOn (fun x => Qu x * u x * gw a x) (Ioi 0) :=
    (pQu.mul pu).integrableOn ha (hcQu.mul hcu)
  have iQv : IntegrableOn (fun x => Qv x * v x * gw a x) (Ioi 0) :=
    (pQv.mul pv).integrableOn ha (hcQv.mul hcv)
  have igu : IntegrableOn (fun x => gu x * u x * gw a x) (Ioi 0) :=
    integrableOn_of_eqOn ha (pGu.mul pu) (cGu.mul hcu) fun x hx => by rw [hequ x hx]
  have igv : IntegrableOn (fun x => gv x * v x * gw a x) (Ioi 0) :=
    integrableOn_of_eqOn ha (pGv.mul pv) (cGv.mul hcv) fun x hx => by rw [heqv x hx]
  have igg : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) :=
    integrableOn_of_eqOn ha ((pGu.pow 2).add (pGv.pow 2)) ((cGu.pow 2).add (cGv.pow 2))
      fun x hx => by rw [hequ x hx, heqv x hx]
  have iYY : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    ((pu.pow 2).add (pv.pow 2)).integrableOn ha ((hcu.pow 2).add (hcv.pow 2))
  have igY : IntegrableOn (fun x => (gu x * u x + gv x * v x) * gw a x) (Ioi 0) :=
    integrableOn_of_eqOn ha ((pGu.mul pu).add (pGv.mul pv)) ((cGu.mul hcu).add (cGv.mul hcv))
      fun x hx => by rw [hequ x hx, heqv x hx]
  -- Cauchy–Schwarz
  have hcs := pair_cs measurableSet_Ioi (fun x _ => (gw_pos a x).le) igg iYY igY
  -- the pairing, component by component
  have Pu := pairing_identity_one ha lam ν (q := fun x => -μ * u x + Qu x) hu1 hu2 hcu2
    ((continuousOn_const.mul hcu).add hcQu)
    pu pu1 pu2 (((PolyGrowth.const (-μ)).mul pu).add pQu) hneu
  have Pv := pairing_identity_one ha lam 1 hv1 hv2 hcv2 hcQv pv pv1 pv2 pQv hnev
  have Gu : ∫ x in Ioi 0, gu x * u x * gw a x =
      ∫ x in Ioi 0, (lam * u x - (ν * u2 x - a * x * u1 x) + (-μ * u x + Qu x)) * u x *
        gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [← hequ x hx]
    ring
  have Gv : ∫ x in Ioi 0, gv x * v x * gw a x =
      ∫ x in Ioi 0, (lam * v x - (1 * v2 x - a * x * v1 x) + Qv x) * v x * gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [← heqv x hx]
    ring
  have hsplit : ∫ x in Ioi 0, (gu x * u x + gv x * v x) * gw a x =
      (∫ x in Ioi 0, gu x * u x * gw a x) + ∫ x in Ioi 0, gv x * v x * gw a x := by
    have e : ∀ x, (gu x * u x + gv x * v x) * gw a x =
        1 * (gu x * u x * gw a x) + 1 * (gv x * v x * gw a x) := fun x => by ring
    simp only [e]
    rw [setIntegral_lin2 igu igv]
    ring
  have hqu : ∫ x in Ioi 0, (-μ * u x + Qu x) * u x * gw a x =
      -μ * (∫ x in Ioi 0, u x ^ 2 * gw a x) + 1 * ∫ x in Ioi 0, Qu x * u x * gw a x := by
    have e : ∀ x, (-μ * u x + Qu x) * u x * gw a x =
        -μ * (u x ^ 2 * gw a x) + 1 * (Qu x * u x * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iuu iQu _ _
  have hQ : ∫ x in Ioi 0, (Qu x * u x + Qv x * v x) * gw a x =
      1 * (∫ x in Ioi 0, Qu x * u x * gw a x) + 1 * ∫ x in Ioi 0, Qv x * v x * gw a x := by
    have e : ∀ x, (Qu x * u x + Qv x * v x) * gw a x =
        1 * (Qu x * u x * gw a x) + 1 * (Qv x * v x * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iQu iQv _ _
  have hYY : ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x =
      1 * (∫ x in Ioi 0, u x ^ 2 * gw a x) + 1 * ∫ x in Ioi 0, v x ^ 2 * gw a x := by
    have e : ∀ x, (u x ^ 2 + v x ^ 2) * gw a x =
        1 * (u x ^ 2 * gw a x) + 1 * (v x ^ 2 * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iuu ivv _ _
  have hKu : ∫ x in Ioi 0, u x ^ 2 * (a * x ^ 2 - 1) * gw a x =
      a * (∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x) + (-1) * ∫ x in Ioi 0, u x ^ 2 * gw a x := by
    have e : ∀ x, u x ^ 2 * (a * x ^ 2 - 1) * gw a x =
        a * (x ^ 2 * u x ^ 2 * gw a x) + (-1) * (u x ^ 2 * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iuxx iuu _ _
  -- signs
  have nuu : 0 ≤ ∫ x in Ioi 0, u x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have nvv : 0 ≤ ∫ x in Ioi 0, v x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have nuxx : 0 ≤ ∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  set S := √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) *
    √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) with hS
  rw [Pu, hqu] at Gu
  rw [Pv] at Gv
  rw [hsplit, Gu, Gv, hKu] at hcs
  rw [hQ, hYY] at hreact
  rw [hYY]
  have hc1 : 0 ≤ (1 - ν) * (a / 2) * (a * ∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg ha.le nuxx)
  have hc2 : lam / 4 * (∫ x in Ioi 0, u x ^ 2 * gw a x) ≤
      (lam - μ - (1 - ν) * (a / 2) - ρ) * ∫ x in Ioi 0, u x ^ 2 * gw a x :=
    mul_le_mul_of_nonneg_right (by linarith) nuu
  have hc3 : lam / 4 * (∫ x in Ioi 0, v x ^ 2 * gw a x) ≤
      (lam - ρ) * ∫ x in Ioi 0, v x ^ 2 * gw a x := by
    have : 0 ≤ (1 - ν) * (a / 2) := mul_nonneg (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) nvv
  linarith

/-- **Lemma `uc8:energy`, estimate `(uc8:en2)`.** Under the hypotheses of `energy_estimate_one`
with `0 ≤ ν`, the bound `∫x²(Q_u u + Q_v v)m ≥ -(ρ‖xY‖² + 𝓡)` on the reaction terms and
`(3/2)(1-ν)a + μ + ρ ≤ (3/4)λ`:
`(λ/4)‖xY‖² + ν‖xu'‖² + ‖xv'‖² ≤ ‖xg‖‖xY‖ + ‖Y‖² + 𝓡`. -/
theorem energy_estimate_sq {a ν lam μ ρ R : ℝ} (ha : 0 < a) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hμ : 0 ≤ μ) (hmargin : 3 / 2 * (1 - ν) * a + μ + ρ ≤ 3 / 4 * lam)
    {u u1 u2 v v1 v2 Qu Qv gu gv : ℝ → ℝ}
    (hu1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u (u1 x) x)
    (hu2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u1 (u2 x) x)
    (hv1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v (v1 x) x)
    (hv2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v1 (v2 x) x)
    (hcu2 : ContinuousOn u2 (Ici 0)) (hcv2 : ContinuousOn v2 (Ici 0))
    (hcQu : ContinuousOn Qu (Ici 0)) (hcQv : ContinuousOn Qv (Ici 0))
    (pu : PolyGrowth u) (pu1 : PolyGrowth u1) (pu2 : PolyGrowth u2)
    (pv : PolyGrowth v) (pv1 : PolyGrowth v1) (pv2 : PolyGrowth v2)
    (pQu : PolyGrowth Qu) (pQv : PolyGrowth Qv)
    (hequ : ∀ x ∈ Ioi (0 : ℝ), lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x = gu x)
    (heqv : ∀ x ∈ Ioi (0 : ℝ), lam * v x - (v2 x - a * x * v1 x) + Qv x = gv x)
    (hreact : -(ρ * (∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) + R) ≤
      ∫ x in Ioi 0, x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x) :
    lam / 4 * (∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        ν * (∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x) +
        ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x ≤
      √(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) *
        √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + R := by
  have hcu : ContinuousOn u (Ici 0) := fun x hx => (hu1 x hx).continuousAt.continuousWithinAt
  have hcu1 : ContinuousOn u1 (Ici 0) := fun x hx => (hu2 x hx).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Ici 0) := fun x hx => (hv1 x hx).continuousAt.continuousWithinAt
  have hcv1 : ContinuousOn v1 (Ici 0) := fun x hx => (hv2 x hx).continuousAt.continuousWithinAt
  have px := PolyGrowth.id'
  have cx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  have pGu : PolyGrowth fun x => lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x :=
    ((((PolyGrowth.const lam).mul pu).sub (((PolyGrowth.const ν).mul pu2).sub
      (((PolyGrowth.const a).mul px).mul pu1))).sub ((PolyGrowth.const μ).mul pu)).add pQu
  have cGu : ContinuousOn (fun x => lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x)
      (Ici 0) :=
    (((continuousOn_const.mul hcu).sub ((continuousOn_const.mul hcu2).sub
      ((continuousOn_const.mul cx).mul hcu1))).sub (continuousOn_const.mul hcu)).add hcQu
  have pGv : PolyGrowth fun x => lam * v x - (v2 x - a * x * v1 x) + Qv x :=
    (((PolyGrowth.const lam).mul pv).sub (pv2.sub (((PolyGrowth.const a).mul px).mul pv1))).add
      pQv
  have cGv : ContinuousOn (fun x => lam * v x - (v2 x - a * x * v1 x) + Qv x) (Ici 0) :=
    ((continuousOn_const.mul hcv).sub (hcv2.sub ((continuousOn_const.mul cx).mul hcv1))).add hcQv
  -- integrability
  have iuu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) :=
    (pu.pow 2).integrableOn ha (hcu.pow 2)
  have ivv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0) :=
    (pv.pow 2).integrableOn ha (hcv.pow 2)
  have iuxx : IntegrableOn (fun x => x ^ 2 * u x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (pu.pow 2)).integrableOn ha ((cx.pow 2).mul (hcu.pow 2))
  have ivxx : IntegrableOn (fun x => x ^ 2 * v x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (pv.pow 2)).integrableOn ha ((cx.pow 2).mul (hcv.pow 2))
  have iQu : IntegrableOn (fun x => x ^ 2 * Qu x * u x * gw a x) (Ioi 0) :=
    (((px.pow 2).mul pQu).mul pu).integrableOn ha (((cx.pow 2).mul hcQu).mul hcu)
  have iQv : IntegrableOn (fun x => x ^ 2 * Qv x * v x * gw a x) (Ioi 0) :=
    (((px.pow 2).mul pQv).mul pv).integrableOn ha (((cx.pow 2).mul hcQv).mul hcv)
  have igu : IntegrableOn (fun x => gu x * (x ^ 2 * u x) * gw a x) (Ioi 0) :=
    integrableOn_of_eqOn ha (pGu.mul ((px.pow 2).mul pu)) (cGu.mul ((cx.pow 2).mul hcu))
      fun x hx => by rw [hequ x hx]
  have igv : IntegrableOn (fun x => gv x * (x ^ 2 * v x) * gw a x) (Ioi 0) :=
    integrableOn_of_eqOn ha (pGv.mul ((px.pow 2).mul pv)) (cGv.mul ((cx.pow 2).mul hcv))
      fun x hx => by rw [heqv x hx]
  have igg : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * (x ^ 2 * gw a x)) (Ioi 0) := by
    have h := integrableOn_of_eqOn ha (g := fun x => (gu x ^ 2 + gv x ^ 2) * x ^ 2)
      (((pGu.pow 2).add (pGv.pow 2)).mul (px.pow 2)) (((cGu.pow 2).add (cGv.pow 2)).mul
        (cx.pow 2)) fun x hx => by simp only [hequ x hx, heqv x hx]
    exact h.congr_fun (fun x _ => mul_assoc _ _ _) measurableSet_Ioi
  have iYY : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * (x ^ 2 * gw a x)) (Ioi 0) := by
    have h := (((pu.pow 2).add (pv.pow 2)).mul (px.pow 2)).integrableOn ha
      (((hcu.pow 2).add (hcv.pow 2)).mul (cx.pow 2))
    exact h.congr_fun (fun x _ => mul_assoc _ _ _) measurableSet_Ioi
  have igY : IntegrableOn (fun x => (gu x * u x + gv x * v x) * (x ^ 2 * gw a x)) (Ioi 0) := by
    have h := integrableOn_of_eqOn ha (g := fun x => (gu x * u x + gv x * v x) * x ^ 2)
      (((pGu.mul pu).add (pGv.mul pv)).mul (px.pow 2)) (((cGu.mul hcu).add (cGv.mul hcv)).mul
        (cx.pow 2)) fun x hx => by simp only [hequ x hx, heqv x hx]
    exact h.congr_fun (fun x _ => mul_assoc _ _ _) measurableSet_Ioi
  -- Cauchy–Schwarz with the weight `x²m`
  have hcs := pair_cs measurableSet_Ioi (fun x _ => mul_nonneg (sq_nonneg x) (gw_pos a x).le)
    igg iYY igY
  have r1 : ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * (x ^ 2 * gw a x) =
      ∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x := by
    congr 1; ext x; ring
  have r2 : ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * (x ^ 2 * gw a x) =
      ∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x := by
    congr 1; ext x; ring
  rw [r1, r2] at hcs
  -- the pairing, component by component
  have Pu := pairing_identity_sq ha lam ν (q := fun x => -μ * u x + Qu x) hu1 hu2 hcu2
    ((continuousOn_const.mul hcu).add hcQu)
    pu pu1 pu2 (((PolyGrowth.const (-μ)).mul pu).add pQu)
  have Pv := pairing_identity_sq ha lam 1 hv1 hv2 hcv2 hcQv pv pv1 pv2 pQv
  have Gu : ∫ x in Ioi 0, gu x * (x ^ 2 * u x) * gw a x =
      ∫ x in Ioi 0, (lam * u x - (ν * u2 x - a * x * u1 x) + (-μ * u x + Qu x)) *
        (x ^ 2 * u x) * gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [← hequ x hx]
    ring
  have Gv : ∫ x in Ioi 0, gv x * (x ^ 2 * v x) * gw a x =
      ∫ x in Ioi 0, (lam * v x - (1 * v2 x - a * x * v1 x) + Qv x) * (x ^ 2 * v x) *
        gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [← heqv x hx]
    ring
  have hsplit : ∫ x in Ioi 0, (gu x * u x + gv x * v x) * (x ^ 2 * gw a x) =
      (∫ x in Ioi 0, gu x * (x ^ 2 * u x) * gw a x) +
        ∫ x in Ioi 0, gv x * (x ^ 2 * v x) * gw a x := by
    have e : ∀ x, (gu x * u x + gv x * v x) * (x ^ 2 * gw a x) =
        1 * (gu x * (x ^ 2 * u x) * gw a x) + 1 * (gv x * (x ^ 2 * v x) * gw a x) :=
      fun x => by ring
    simp only [e]
    rw [setIntegral_lin2 igu igv]
    ring
  have hqu : ∫ x in Ioi 0, x ^ 2 * (-μ * u x + Qu x) * u x * gw a x =
      -μ * (∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x) +
        1 * ∫ x in Ioi 0, x ^ 2 * Qu x * u x * gw a x := by
    have e : ∀ x, x ^ 2 * (-μ * u x + Qu x) * u x * gw a x =
        -μ * (x ^ 2 * u x ^ 2 * gw a x) + 1 * (x ^ 2 * Qu x * u x * gw a x) :=
      fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iuxx iQu _ _
  have hQ : ∫ x in Ioi 0, x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x =
      1 * (∫ x in Ioi 0, x ^ 2 * Qu x * u x * gw a x) +
        1 * ∫ x in Ioi 0, x ^ 2 * Qv x * v x * gw a x := by
    have e : ∀ x, x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x =
        1 * (x ^ 2 * Qu x * u x * gw a x) + 1 * (x ^ 2 * Qv x * v x * gw a x) :=
      fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iQu iQv _ _
  have hYx : ∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x =
      1 * (∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x) +
        1 * ∫ x in Ioi 0, x ^ 2 * v x ^ 2 * gw a x := by
    have e : ∀ x, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x =
        1 * (x ^ 2 * u x ^ 2 * gw a x) + 1 * (x ^ 2 * v x ^ 2 * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iuxx ivxx _ _
  have hYY : ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x =
      1 * (∫ x in Ioi 0, u x ^ 2 * gw a x) + 1 * ∫ x in Ioi 0, v x ^ 2 * gw a x := by
    have e : ∀ x, (u x ^ 2 + v x ^ 2) * gw a x =
        1 * (u x ^ 2 * gw a x) + 1 * (v x ^ 2 * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iuu ivv _ _
  -- signs
  have nuu : 0 ≤ ∫ x in Ioi 0, u x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have nuxx : 0 ≤ ∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have nvxx : 0 ≤ ∫ x in Ioi 0, x ^ 2 * v x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have nux4 : 0 ≤ ∫ x in Ioi 0, x ^ 4 * u x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (gw_pos a x).le
  set S := √(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) *
    √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) with hS
  rw [Pu, hqu] at Gu
  rw [Pv] at Gv
  rw [hsplit, Gu, Gv] at hcs
  rw [hQ, hYx] at hreact
  rw [hYx, hYY]
  set Iuu := ∫ x in Ioi 0, u x ^ 2 * gw a x
  set Iuxx := ∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x
  set Ivxx := ∫ x in Ioi 0, x ^ 2 * v x ^ 2 * gw a x
  set Iux4 := ∫ x in Ioi 0, x ^ 4 * u x ^ 2 * gw a x
  have hc1 : 0 ≤ ν * a * Iuxx := mul_nonneg (mul_nonneg hν0 ha.le) nuxx
  have hc1' : 0 ≤ 1 * a * Ivxx := mul_nonneg (by linarith) nvxx
  have hc2 : 0 ≤ (1 - ν) * a * (a / 2 * Iux4) :=
    mul_nonneg (mul_nonneg (by linarith) ha.le) (mul_nonneg (by positivity) nux4)
  have hc3 : lam / 4 * Iuxx ≤ (lam - μ - 3 / 2 * (1 - ν) * a - ρ) * Iuxx :=
    mul_le_mul_of_nonneg_right (by linarith) nuxx
  have hc4 : lam / 4 * Ivxx ≤ (lam - ρ) * Ivxx := by
    have : 0 ≤ 3 / 2 * (1 - ν) * a := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ν) ha.le
      linarith
    exact mul_le_mul_of_nonneg_right (by linarith) nvxx
  have hc5 : ν * Iuu ≤ 1 * Iuu := mul_le_mul_of_nonneg_right hν1 nuu
  linarith

end ThermoBlowup
