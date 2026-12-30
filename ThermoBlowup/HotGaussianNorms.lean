/-
# Hot common and natural Gaussian norms (Corollary `hotfuelgradv5:gaussian`)

> **Corollary `hotfuelgradv5:gaussian`.** Let `ℋ(s) = [b₁(s), R_g/λ(s)]`, `m₁ = e^{-ax²/2}` and
> `m_ν = e^{-aLx²/2}`. Then
> `‖Du‖_{L²(m₁;ℋ)} ≤ N(a)δ²P^{-J-3/2}`,
> `∫_ℋ m_ν|Du| ≤ N(a)δ²P^{-J-1-L} ≤ N(a)δ²P^{-J-1}μ`,
> `‖Du‖_{L²(m_ν;ℋ)} ≤ N(a)δ²P^{-J-1-L/2} ≤ N(a)δ²P^{-J-1}√μ`,
> `‖√E e^{Q_B(y_h)}Du‖_{L²(m₁;ℋ)} ≤ N(a)δ²P^{-J-1/2}`.

The inputs are the pointwise bounds of Theorem `hotfuelgradv5:theorem`,
`|Du| ≤ N(a)δ²P^{-J-1}{x^{5/2} + (a/P)x^{7/2}}` and
`√E e^{Q_B(y_h)}|Du| ≤ N(a)δ²P^{-J}{x^{3/2} + (a/P)x^{5/2}}` on `ℋ`, the scale bound
`P ≤ c_P√a e^{a/2}`, `a/P ≤ 1`, and the comparison `P^{-L} ≤ N'(a)μ`; they are hypotheses here.
The weight `√E e^{Q_B(y_h)}` is an arbitrary measurable function `w`, `ℋ = [b₁, R]` with
`b₁ ≥ 1`, and `N`, `N'` are the values of the polynomials at `a`. The proof is the paper's:
`∫_1^∞ (1+x)^d e^{-γax²/2} dx ≤ C_{d,γ} e^{-γa/2}` for `a ≥ 1` (`window_gauss_bound`), and the
scale bound turns `e^{-γa/2}` into `c_P^γ (1+a)^{γ/2} P^{-γ}`. One constant `C` serves all four
estimates; the polynomial `N(a)` of the paper is `C N (1+a)^{γ/4}` or `C N (1+a)^{γ/2}`.
-/
import ThermoBlowup.GaussianReserve

open Real Set Filter MeasureTheory

namespace ThermoBlowup

/-- `e^{-γa/2} ≤ c_P^γ (1+a)^{γ/2} P^{-γ}` when `P ≤ c_P√a e^{a/2}`. -/
lemma exp_gamma_le_scale {a P cP γ : ℝ} (ha : 1 ≤ a) (hP : 0 < P) (hcP : 0 < cP) (hγ : 0 ≤ γ)
    (hscale : P ≤ cP * √a * exp (a / 2)) :
    exp (-(γ * a) / 2) ≤ cP ^ γ * (1 + a) ^ (γ / 2) * P ^ (-γ) := by
  have ha0 : 0 < a := by linarith
  have hb : exp (-a / 2) ≤ cP * √a / P := by
    rw [le_div_iff₀ hP]
    have h1 : exp (-a / 2) * exp (a / 2) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
    calc exp (-a / 2) * P ≤ exp (-a / 2) * (cP * √a * exp (a / 2)) :=
          mul_le_mul_of_nonneg_left hscale (exp_pos _).le
      _ = cP * √a * (exp (-a / 2) * exp (a / 2)) := by ring
      _ = cP * √a := by rw [h1, mul_one]
  have he : exp (-(γ * a) / 2) = exp (-a / 2) ^ γ := by
    rw [← exp_mul]; congr 1; ring
  have hp : exp (-a / 2) ^ γ ≤ (cP * √a / P) ^ γ := rpow_le_rpow (exp_pos _).le hb hγ
  have hq : (cP * √a / P) ^ γ = cP ^ γ * a ^ (γ / 2) * P ^ (-γ) := by
    rw [div_rpow (by positivity) hP.le, mul_rpow hcP.le (sqrt_nonneg _), sqrt_eq_rpow,
      ← rpow_mul ha0.le, rpow_neg hP.le, div_eq_mul_inv, show 1 / 2 * γ = γ / 2 by ring]
  have hr : a ^ (γ / 2) ≤ (1 + a) ^ (γ / 2) := rpow_le_rpow ha0.le (by linarith) (by linarith)
  rw [he]
  calc exp (-a / 2) ^ γ ≤ cP ^ γ * a ^ (γ / 2) * P ^ (-γ) := hq ▸ hp
    _ ≤ cP ^ γ * (1 + a) ^ (γ / 2) * P ^ (-γ) := by
        apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos hP _).le
        exact mul_le_mul_of_nonneg_left hr (rpow_nonneg hcP.le _)

/-- **The Gaussian window integral.** For fixed `d ≥ 0`, `γ > 0`, `c_P > 0` there is `C ≥ 0` such
that, for `a ≥ 1`, `P ≤ c_P√a e^{a/2}`, `b₁ ≥ 1` and `|f| ≤ K(1+x)^d` on `[b₁, R]`,
`∫_{b₁}^R |f| e^{-γax²/2} ≤ C K (1+a)^{γ/2} P^{-γ}`. -/
lemma window_gauss_bound {d γ cP : ℝ} (hd : 0 ≤ d) (hγ : 0 < γ) (hcP : 0 < cP) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a P K b₁ R : ℝ} {f : ℝ → ℝ}, 1 ≤ a → 0 < P →
      P ≤ cP * √a * exp (a / 2) → 1 ≤ b₁ → Measurable f → 0 ≤ K →
      (∀ x ∈ Icc b₁ R, |f x| ≤ K * (1 + x) ^ d) →
      IntegrableOn (fun x => |f x| * gw (γ * a) x) (Icc b₁ R) ∧
        ∫ x in Icc b₁ R, |f x| * gw (γ * a) x ≤ C * K * (1 + a) ^ (γ / 2) * P ^ (-γ) := by
  have hMi : IntegrableOn (fun x : ℝ => (1 + x) ^ d * gw γ x) (Ioi 0) :=
    integrableOn_poly_gw' hd hγ
  set M := ∫ x in Ioi 0, (1 + x) ^ d * gw γ x with hM
  have hnn : ∀ x : ℝ, 0 < x → 0 ≤ (1 + x) ^ d * gw γ x := fun x hx =>
    mul_nonneg (rpow_nonneg (by linarith) _) (gw_pos _ _).le
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun x hx => hnn x hx
  refine ⟨exp (γ / 2) * M * cP ^ γ, by positivity, ?_⟩
  intro a P K b₁ R f ha hP hscale hb₁ hf hK hbound
  set Ea := exp (-(γ * a) / 2) with hEa
  have hgw : ∀ x, 1 ≤ x → gw (γ * a) x ≤ Ea * (exp (γ / 2) * gw γ x) := by
    intro x hx
    unfold gw; rw [← exp_add, ← exp_add]; apply exp_le_exp.mpr
    have h1 : 0 ≤ (a - 1) * (x ^ 2 - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith [mul_nonneg hγ.le h1]
  have hpt : ∀ x ∈ Icc b₁ R, |f x| * gw (γ * a) x ≤
      K * Ea * exp (γ / 2) * ((1 + x) ^ d * gw γ x) := by
    intro x hx
    have hx1 : 1 ≤ x := hb₁.trans hx.1
    have h0 : 0 ≤ K * (1 + x) ^ d := mul_nonneg hK (rpow_nonneg (by linarith) _)
    calc |f x| * gw (γ * a) x ≤ (K * (1 + x) ^ d) * (Ea * (exp (γ / 2) * gw γ x)) :=
          mul_le_mul (hbound x hx) (hgw x hx1) (gw_pos _ _).le h0
      _ = _ := by ring
  have hsub : Icc b₁ R ⊆ Ioi 0 := fun x hx => by show (0 : ℝ) < x; linarith [hx.1]
  have hdom : IntegrableOn (fun x : ℝ => K * Ea * exp (γ / 2) * ((1 + x) ^ d * gw γ x))
      (Icc b₁ R) := Integrable.const_mul (hMi.mono_set hsub) _
  have hgm : Measurable (gw (γ * a)) := (continuous_gw _).measurable
  have hfm : Measurable fun x => |f x| * gw (γ * a) x := by fun_prop
  have hI : IntegrableOn (fun x => |f x| * gw (γ * a) x) (Icc b₁ R) := by
    refine Integrable.mono' hdom hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (gw_pos _ _).le)]
    exact hpt x hx
  refine ⟨hI, ?_⟩
  have h1 := setIntegral_mono_on hI hdom measurableSet_Icc hpt
  rw [integral_const_mul] at h1
  have h2 : ∫ x in Icc b₁ R, (1 + x) ^ d * gw γ x ≤ M := by
    refine setIntegral_mono_set hMi ?_ (ae_of_all _ hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hnn x hx
  have hE := exp_gamma_le_scale ha hP hcP hγ.le hscale
  rw [← hEa] at hE
  have hKE : 0 ≤ K * Ea * exp (γ / 2) := by positivity
  calc ∫ x in Icc b₁ R, |f x| * gw (γ * a) x
      ≤ K * Ea * exp (γ / 2) * ∫ x in Icc b₁ R, (1 + x) ^ d * gw γ x := h1
    _ ≤ K * Ea * exp (γ / 2) * M := mul_le_mul_of_nonneg_left h2 hKE
    _ ≤ K * (cP ^ γ * (1 + a) ^ (γ / 2) * P ^ (-γ)) * exp (γ / 2) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hE hK) (exp_pos _).le) hM0
    _ = exp (γ / 2) * M * cP ^ γ * K * (1 + a) ^ (γ / 2) * P ^ (-γ) := by ring

/-- `x^p + rx^q ≤ 2(1+x)^q` for `x ≥ 0`, `0 ≤ p ≤ q`, `r ≤ 1`. -/
lemma two_term_le {x p q r : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q) (hr1 : r ≤ 1) : x ^ p + r * x ^ q ≤ 2 * (1 + x) ^ q := by
  have h1 : x ^ p ≤ (1 + x) ^ p := rpow_le_rpow hx (by linarith) hp
  have h2 : (1 + x) ^ p ≤ (1 + x) ^ q := rpow_le_rpow_of_exponent_le (by linarith) hpq
  have h3 : x ^ q ≤ (1 + x) ^ q := rpow_le_rpow hx (by linarith) (by linarith)
  have h4 : r * x ^ q ≤ x ^ q := mul_le_of_le_one_left (rpow_nonneg hx _) hr1
  linarith

/-- **Corollary `hotfuelgradv5:gaussian`.** -/
theorem hot_gaussian_norms {L cP : ℝ} (hL : 0 < L) (hcP : 0 < cP) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a P δ J N N' μ b₁ R : ℝ} {Du w : ℝ → ℝ}, 1 ≤ a → 1 ≤ P → a ≤ P →
      P ≤ cP * √a * exp (a / 2) → 1 ≤ b₁ → 0 ≤ N → 0 ≤ N' → 0 ≤ μ →
      Measurable Du → Measurable w →
      (∀ x ∈ Icc b₁ R, |Du x| ≤
        N * δ ^ 2 * P ^ (-J - 1) * (x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ))) →
      (∀ x ∈ Icc b₁ R, |w x * Du x| ≤
        N * δ ^ 2 * P ^ (-J) * (x ^ (3 / 2 : ℝ) + a / P * x ^ (5 / 2 : ℝ))) →
      P ^ (-L) ≤ N' * μ →
      √(∫ x in Icc b₁ R, Du x ^ 2 * gw a x) ≤
          C * N * (1 + a) ^ (1 / 4 : ℝ) * δ ^ 2 * P ^ (-J - 3 / 2) ∧
        ∫ x in Icc b₁ R, |Du x| * gw (L * a) x ≤
          C * N * (1 + a) ^ (L / 2) * δ ^ 2 * P ^ (-J - 1 - L) ∧
        ∫ x in Icc b₁ R, |Du x| * gw (L * a) x ≤
          C * N * N' * (1 + a) ^ (L / 2) * δ ^ 2 * P ^ (-J - 1) * μ ∧
        √(∫ x in Icc b₁ R, Du x ^ 2 * gw (L * a) x) ≤
          C * N * (1 + a) ^ (L / 4) * δ ^ 2 * P ^ (-J - 1 - L / 2) ∧
        √(∫ x in Icc b₁ R, Du x ^ 2 * gw (L * a) x) ≤
          C * N * √N' * (1 + a) ^ (L / 4) * δ ^ 2 * P ^ (-J - 1) * √μ ∧
        √(∫ x in Icc b₁ R, (w x * Du x) ^ 2 * gw a x) ≤
          C * N * (1 + a) ^ (1 / 4 : ℝ) * δ ^ 2 * P ^ (-J - 1 / 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := window_gauss_bound (d := 7) (γ := 1) (by norm_num) one_pos hcP
  obtain ⟨C₂, hC₂, h₂⟩ := window_gauss_bound (d := 7 / 2) (γ := L) (by norm_num) hL hcP
  obtain ⟨C₃, hC₃, h₃⟩ := window_gauss_bound (d := 7) (γ := L) (by norm_num) hL hcP
  obtain ⟨C₄, hC₄, h₄⟩ := window_gauss_bound (d := 5) (γ := 1) (by norm_num) one_pos hcP
  set C := 2 * √C₁ + 2 * C₂ + 2 * √C₃ + 2 * √C₄ with hC
  have hs₁ := sqrt_nonneg C₁
  have hs₃ := sqrt_nonneg C₃
  have hs₄ := sqrt_nonneg C₄
  refine ⟨C, by positivity, ?_⟩
  intro a P δ J N N' μ b₁ R Du w ha hP haP hscale hb₁ hN hN' hμ hDu hw hpt1 hpt2 hμP
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < 1 + a := by linarith
  have haP1 : a / P ≤ 1 := (div_le_one hP0).mpr haP
  set K₂ := N * δ ^ 2 * P ^ (-J - 1) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set K₄ := N * δ ^ 2 * P ^ (-J) with hK₄
  have hK₄0 : 0 ≤ K₄ := by positivity
  -- pointwise envelopes
  have e1 : ∀ x ∈ Icc b₁ R, |Du x| ≤ 2 * K₂ * (1 + x) ^ (7 / 2 : ℝ) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have := two_term_le (q := 7 / 2) hx0 (by norm_num : (0 : ℝ) ≤ 5 / 2) (by norm_num) haP1
    calc |Du x| ≤ K₂ * (x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ)) := hpt1 x hx
      _ ≤ K₂ * (2 * (1 + x) ^ (7 / 2 : ℝ)) := mul_le_mul_of_nonneg_left this hK₂0
      _ = 2 * K₂ * (1 + x) ^ (7 / 2 : ℝ) := by ring
  have e1sq : ∀ x ∈ Icc b₁ R, |Du x ^ 2| ≤ 4 * K₂ ^ 2 * (1 + x) ^ (7 : ℝ) := by
    intro x hx
    have hx0 : 0 < 1 + x := by linarith [hx.1]
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (abs_nonneg _) (e1 x hx) 2
    rw [sq_abs] at h
    calc Du x ^ 2 ≤ (2 * K₂ * (1 + x) ^ (7 / 2 : ℝ)) ^ 2 := h
      _ = 4 * K₂ ^ 2 * ((1 + x) ^ (7 / 2 : ℝ)) ^ 2 := by ring
      _ = 4 * K₂ ^ 2 * (1 + x) ^ (7 : ℝ) := by
          rw [rpow_sq_eq hx0.le, show (2 : ℝ) * (7 / 2) = 7 by norm_num]
  have e4sq : ∀ x ∈ Icc b₁ R, |(w x * Du x) ^ 2| ≤ 4 * K₄ ^ 2 * (1 + x) ^ (5 : ℝ) := by
    intro x hx
    have hx0' : 0 ≤ x := by linarith [hx.1]
    have hx0 : 0 < 1 + x := by linarith
    have ht := two_term_le hx0' (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num) haP1
      (q := 5 / 2)
    have hb : |w x * Du x| ≤ 2 * K₄ * (1 + x) ^ (5 / 2 : ℝ) := by
      calc |w x * Du x| ≤ K₄ * (x ^ (3 / 2 : ℝ) + a / P * x ^ (5 / 2 : ℝ)) := hpt2 x hx
        _ ≤ K₄ * (2 * (1 + x) ^ (5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left ht hK₄0
        _ = 2 * K₄ * (1 + x) ^ (5 / 2 : ℝ) := by ring
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at h
    calc (w x * Du x) ^ 2 ≤ (2 * K₄ * (1 + x) ^ (5 / 2 : ℝ)) ^ 2 := h
      _ = 4 * K₄ ^ 2 * ((1 + x) ^ (5 / 2 : ℝ)) ^ 2 := by ring
      _ = 4 * K₄ ^ 2 * (1 + x) ^ (5 : ℝ) := by
          rw [rpow_sq_eq hx0.le, show (2 : ℝ) * (5 / 2) = 5 by norm_num]
  have hm1 : Measurable fun x => Du x ^ 2 := by fun_prop
  have hm4 : Measurable fun x => (w x * Du x) ^ 2 := by fun_prop
  -- the four window integrals
  obtain ⟨-, I₁⟩ := h₁ ha hP0 hscale hb₁ hm1 (by positivity) e1sq
  obtain ⟨-, I₂⟩ := h₂ ha hP0 hscale hb₁ hDu (by positivity) e1
  obtain ⟨-, I₃⟩ := h₃ ha hP0 hscale hb₁ hm1 (by positivity) e1sq
  obtain ⟨-, I₄⟩ := h₄ ha hP0 hscale hb₁ hm4 (by positivity) e4sq
  have habs : ∀ (g : ℝ → ℝ) (c : ℝ), (fun x => |g x ^ 2| * gw c x) = fun x => g x ^ 2 * gw c x :=
    fun g c => funext fun x => by rw [abs_of_nonneg (sq_nonneg _)]
  rw [habs Du, one_mul] at I₁
  rw [habs Du] at I₃
  rw [habs (fun x => w x * Du x), one_mul] at I₄
  -- power bookkeeping
  have hPa : ∀ u v : ℝ, P ^ u * P ^ v = P ^ (u + v) := fun u v => (rpow_add hP0 u v).symm
  have hsq : ∀ u : ℝ, (P ^ u) ^ 2 = P ^ (2 * u) := fun u => rpow_sq_eq hP0.le u
  have hsqa : ∀ u : ℝ, ((1 + a) ^ u) ^ 2 = (1 + a) ^ (2 * u) := fun u => rpow_sq_eq ha0.le u
  have hC1 : 2 * √C₁ ≤ C := by linarith [hC₂, hs₃, hs₄]
  have hC2 : 2 * C₂ ≤ C := by linarith [hs₁, hs₃, hs₄]
  have hC3 : 2 * √C₃ ≤ C := by linarith [hC₂, hs₁, hs₄]
  have hC4 : 2 * √C₄ ≤ C := by linarith [hC₂, hs₁, hs₃]
  have hsqC : ∀ c : ℝ, 0 ≤ c → 2 * √c ≤ C → 4 * c ≤ C ^ 2 := fun c hc h => by
    have := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, sq_sqrt hc] at this
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `‖Du‖_{L²(m₁)}`
    rw [sqrt_le_left (by positivity)]
    have hX : C₁ * (4 * K₂ ^ 2) * (1 + a) ^ (1 / 2 : ℝ) * P ^ (-1 : ℝ) =
        4 * C₁ * (N ^ 2 * ((1 + a) ^ (1 / 4 : ℝ)) ^ 2 * (δ ^ 2) ^ 2 * (P ^ (-J - 3 / 2)) ^ 2) := by
      rw [hK₂, hsqa, hsq, mul_pow, mul_pow, hsq]
      rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      have : P ^ (2 * (-J - 1)) * P ^ (-1 : ℝ) = P ^ (2 * (-J - 3 / 2)) := by
        rw [hPa]; congr 1; ring
      rw [← this]; ring
    calc ∫ x in Icc b₁ R, Du x ^ 2 * gw a x
        ≤ C₁ * (4 * K₂ ^ 2) * (1 + a) ^ (1 / 2 : ℝ) * P ^ (-1 : ℝ) := I₁
      _ = 4 * C₁ * (N ^ 2 * ((1 + a) ^ (1 / 4 : ℝ)) ^ 2 * (δ ^ 2) ^ 2 *
            (P ^ (-J - 3 / 2)) ^ 2) := hX
      _ ≤ C ^ 2 * (N ^ 2 * ((1 + a) ^ (1 / 4 : ℝ)) ^ 2 * (δ ^ 2) ^ 2 *
            (P ^ (-J - 3 / 2)) ^ 2) :=
          mul_le_mul_of_nonneg_right (hsqC C₁ hC₁ hC1) (by positivity)
      _ = (C * N * (1 + a) ^ (1 / 4 : ℝ) * δ ^ 2 * P ^ (-J - 3 / 2)) ^ 2 := by ring
  · -- `∫ m_ν |Du|`
    calc ∫ x in Icc b₁ R, |Du x| * gw (L * a) x ≤ C₂ * (2 * K₂) * (1 + a) ^ (L / 2) * P ^ (-L) := I₂
      _ = 2 * C₂ * N * (1 + a) ^ (L / 2) * δ ^ 2 * (P ^ (-J - 1) * P ^ (-L)) := by rw [hK₂]; ring
      _ = 2 * C₂ * N * (1 + a) ^ (L / 2) * δ ^ 2 * P ^ (-J - 1 - L) := by
          rw [hPa, show -J - 1 + -L = -J - 1 - L by ring]
      _ ≤ C * N * (1 + a) ^ (L / 2) * δ ^ 2 * P ^ (-J - 1 - L) := by
          apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos hP0 _).le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hC2 hN
  · -- `… ≤ N(a)δ²P^{-J-1}μ`
    have h := I₂
    calc ∫ x in Icc b₁ R, |Du x| * gw (L * a) x ≤ C₂ * (2 * K₂) * (1 + a) ^ (L / 2) * P ^ (-L) := h
      _ ≤ C₂ * (2 * K₂) * (1 + a) ^ (L / 2) * (N' * μ) :=
          mul_le_mul_of_nonneg_left hμP (by positivity)
      _ = 2 * C₂ * N * N' * (1 + a) ^ (L / 2) * δ ^ 2 * P ^ (-J - 1) * μ := by rw [hK₂]; ring
      _ ≤ C * N * N' * (1 + a) ^ (L / 2) * δ ^ 2 * P ^ (-J - 1) * μ := by
          apply mul_le_mul_of_nonneg_right _ hμ
          apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos hP0 _).le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hN'
          exact mul_le_mul_of_nonneg_right hC2 hN
  · -- `‖Du‖_{L²(m_ν)}`
    rw [sqrt_le_left (by positivity)]
    have hX : C₃ * (4 * K₂ ^ 2) * (1 + a) ^ (L / 2) * P ^ (-L) =
        4 * C₃ * (N ^ 2 * ((1 + a) ^ (L / 4)) ^ 2 * (δ ^ 2) ^ 2 * (P ^ (-J - 1 - L / 2)) ^ 2) := by
      rw [hK₂, hsqa, hsq, mul_pow, mul_pow, hsq]
      rw [show 2 * (L / 4) = L / 2 by ring]
      have : P ^ (2 * (-J - 1)) * P ^ (-L) = P ^ (2 * (-J - 1 - L / 2)) := by
        rw [hPa]; congr 1; ring
      rw [← this]; ring
    calc ∫ x in Icc b₁ R, Du x ^ 2 * gw (L * a) x
        ≤ C₃ * (4 * K₂ ^ 2) * (1 + a) ^ (L / 2) * P ^ (-L) := I₃
      _ = 4 * C₃ * (N ^ 2 * ((1 + a) ^ (L / 4)) ^ 2 * (δ ^ 2) ^ 2 *
            (P ^ (-J - 1 - L / 2)) ^ 2) := hX
      _ ≤ C ^ 2 * (N ^ 2 * ((1 + a) ^ (L / 4)) ^ 2 * (δ ^ 2) ^ 2 *
            (P ^ (-J - 1 - L / 2)) ^ 2) :=
          mul_le_mul_of_nonneg_right (hsqC C₃ hC₃ hC3) (by positivity)
      _ = (C * N * (1 + a) ^ (L / 4) * δ ^ 2 * P ^ (-J - 1 - L / 2)) ^ 2 := by ring
  · -- `… ≤ N(a)δ²P^{-J-1}√μ`
    have hhalf : P ^ (-(L / 2)) ≤ √N' * √μ := by
      rw [← sqrt_mul hN']
      have : P ^ (-(L / 2)) = √(P ^ (-L)) := by
        rw [show -L = 2 * -(L / 2) by ring, ← rpow_sq_eq hP0.le,
          sqrt_sq (rpow_pos_of_pos hP0 _).le]
      rw [this]; exact sqrt_le_sqrt hμP
    rw [sqrt_le_left (by positivity)]
    have hX : C₃ * (4 * K₂ ^ 2) * (1 + a) ^ (L / 2) * P ^ (-L) =
        4 * C₃ * (N ^ 2 * ((1 + a) ^ (L / 4)) ^ 2 * (δ ^ 2) ^ 2 * (P ^ (-J - 1)) ^ 2 *
          (P ^ (-(L / 2))) ^ 2) := by
      rw [hK₂, hsqa, hsq, mul_pow, mul_pow, hsq, hsq]
      rw [show 2 * (L / 4) = L / 2 by ring, show 2 * -(L / 2) = -L by ring]
      ring
    have hY : (P ^ (-(L / 2))) ^ 2 ≤ (√N' * √μ) ^ 2 :=
      pow_le_pow_left₀ (rpow_pos_of_pos hP0 _).le hhalf 2
    calc ∫ x in Icc b₁ R, Du x ^ 2 * gw (L * a) x
        ≤ C₃ * (4 * K₂ ^ 2) * (1 + a) ^ (L / 2) * P ^ (-L) := I₃
      _ = 4 * C₃ * (N ^ 2 * ((1 + a) ^ (L / 4)) ^ 2 * (δ ^ 2) ^ 2 * (P ^ (-J - 1)) ^ 2 *
            (P ^ (-(L / 2))) ^ 2) := hX
      _ ≤ C ^ 2 * (N ^ 2 * ((1 + a) ^ (L / 4)) ^ 2 * (δ ^ 2) ^ 2 * (P ^ (-J - 1)) ^ 2 *
            (√N' * √μ) ^ 2) := by
          apply mul_le_mul (hsqC C₃ hC₃ hC3) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hY (by positivity)
      _ = (C * N * √N' * (1 + a) ^ (L / 4) * δ ^ 2 * P ^ (-J - 1) * √μ) ^ 2 := by ring
  · -- `‖√E e^{Q_B} Du‖_{L²(m₁)}`
    rw [sqrt_le_left (by positivity)]
    have hX : C₄ * (4 * K₄ ^ 2) * (1 + a) ^ (1 / 2 : ℝ) * P ^ (-1 : ℝ) =
        4 * C₄ * (N ^ 2 * ((1 + a) ^ (1 / 4 : ℝ)) ^ 2 * (δ ^ 2) ^ 2 * (P ^ (-J - 1 / 2)) ^ 2) := by
      rw [hK₄, hsqa, hsq, mul_pow, mul_pow, hsq]
      rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      have : P ^ (2 * -J) * P ^ (-1 : ℝ) = P ^ (2 * (-J - 1 / 2)) := by
        rw [hPa]; congr 1; ring
      rw [← this]; ring
    calc ∫ x in Icc b₁ R, (w x * Du x) ^ 2 * gw a x
        ≤ C₄ * (4 * K₄ ^ 2) * (1 + a) ^ (1 / 2 : ℝ) * P ^ (-1 : ℝ) := I₄
      _ = 4 * C₄ * (N ^ 2 * ((1 + a) ^ (1 / 4 : ℝ)) ^ 2 * (δ ^ 2) ^ 2 *
            (P ^ (-J - 1 / 2)) ^ 2) := hX
      _ ≤ C ^ 2 * (N ^ 2 * ((1 + a) ^ (1 / 4 : ℝ)) ^ 2 * (δ ^ 2) ^ 2 *
            (P ^ (-J - 1 / 2)) ^ 2) :=
          mul_le_mul_of_nonneg_right (hsqC C₄ hC₄ hC4) (by positivity)
      _ = (C * N * (1 + a) ^ (1 / 4 : ℝ) * δ ^ 2 * P ^ (-J - 1 / 2)) ^ 2 := by ring

end ThermoBlowup
