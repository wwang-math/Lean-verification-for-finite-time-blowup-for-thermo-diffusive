/-
# The temperature slope on the hot side and the size of `K_h`
# (Lemma `directv4:lem:psiv-hot` and `(directv4:eq:K)` of Lemma `directv4:lem:hot`)

> **Lemma `directv4:lem:psiv-hot`.** For `ξ₊ ≤ ξ ≤ 2`,
> `|ψ_v'(ξ)| ≤ 3a^{-1}|λ|S_v + CP^{1-c_fM}e^{-c_f(η(ξ)-Z)}(A₊ + S_v)`,
> and for `ξ ≥ 2`, `|ψ_v'(ξ)| ≤ 3a^{-1}|λ|S_v + Ca^{-1}e^{-c_fP}(A₊ + S_v)`. Consequently, ...

The paper's proof: by the second form of `(directv4:eq:F1)`,
`|ψ_v'(ξ)| ≤ m(ξ)^{-1}∫_ξ^∞ m(|λ||ψ_v| + Ef|ς|)`. For `ξ ≥ ½`,
`m(ξ)^{-1}∫_ξ^∞ m(t)(1+t)dt ≤ (1 + ξ^{-1})/a ≤ 3/a` and `|ψ_v(t)| ≤ S_v(1+t)`. On `[ξ₊, 2]`,
`|ς| ≤ A₊ + 18LS_v` (Lemma `directv4:lem:fuelhot`), and since `m` is decreasing,
`m(ξ)^{-1}∫_ξ^2 mEf|ς| ≤ (A₊ + 18LS_v)∫_ξ^2 Ef dt`; the last integral is `νP∫q_βf_β dη`,
bounded by (H3)(iii). On `[2, ∞)`, `|ς| ≤ A₊ + 6LS_v(1+t)`, `Ef ≤ e^{-c_fP}(1+t)^{-1}`, and the
Gaussian tail inequality `m(ξ)^{-1}∫_{max(ξ,2)}^∞ m ≤ 1/(2a)` bounds this part by
`(A₊ + 6LS_v)e^{-c_fP}/(2a)`.

> `(directv4:eq:K)`: `K_h ≤ Ca²P^{-2}S_v + CaP^{-1-c_fM}A₊`. By Lemma `directv4:lem:psiv-hot`,
> `|ψ_v'| ≤ 3a^{-1}|λ|S_v + CP^{1-c_fM}(A₊ + S_v)`; with `|ψ_v| ≤ S_v(1+ξ)` and
> `|V₁ - λ| ≤ Ca²(1+ξ)²`, `|F_ς| ≤ Ca²(1+ξ)³S_v + CaP^{1-c_fM}(1+ξ)(A₊ + S_v)`, and
> `W(1+ξ)⁵ ≥ ½c_hP²(1+ξ)³`.

## What is formalized

* `gauss_tail_first_moment`, `gauss_tail_le`, `gauss_tail_linear`: `∫_ξ^∞ tm = m(ξ)/a`,
  `∫_ξ^∞ m ≤ m(ξ)/(aξ)` and `∫_ξ^∞ (1+t)m ≤ (1 + ξ^{-1})m(ξ)/a`, for `m = e^{-at²/2}`.
* `slope_from_flux`: if `m(ξ)ψ'(ξ) = -∫_ξ^∞ mG` and `|G(t)| ≤ α(1+t) + h(t)`, then
  `|ψ'(ξ)| ≤ α(1 + ξ^{-1})/a + m(ξ)^{-1}∫_ξ^∞ mh`.
* `psiv_hot_far`: the bound for `ξ ≥ 2`:
  `|ψ_v'(ξ)| ≤ 3|λ|S_v/a + (A₊ + 6LS_v)e^{-c_fP}/(2a)`.
* `psiv_hot_near`: the bound for `½ ≤ ξ ≤ 2`:
  `|ψ_v'(ξ)| ≤ 3|λ|S_v/a + (A₊ + 18LS_v)∫_ξ^2 Ef + (A₊ + 6LS_v)e^{-c_fP}/(2a)`. The paper bounds
  `∫_ξ^2 Ef` further by the change of variables `η = c₀ + P(ξ - 1)` and (H3)(iii); that last step
  is not formalized, and the integral stays in the statement.
* `hot_K_bound`: `(directv4:eq:K)` in the form needed by `hot_sigma_bound`: from
  `|ψ_v'| ≤ 3|λ|S_v/a + Φ`, `|ψ_v| ≤ S_v(1+ξ)`, `|V₁ - λ| ≤ C_Va²(1+ξ)²` and
  `W(1+ξ)⁵ ≥ ½c_hP²(1+ξ)³`, the forcing `F_ς = L(L-1)aξψ_v' - L(V₁ - λ)ψ_v` satisfies
  `|F_ς| ≤ (K/2)W(1+ξ)⁵` with
  `K = 4(c_hP²)^{-1}[(3L(L-1)/16 + LC_V)a²S_v + L(L-1)aΦ]`. With
  `Φ = CP^{1-c_fM}(A₊ + S_v)` this is `K ≤ Ca²P^{-2}S_v + CaP^{-1-c_fM}(A₊ + S_v)`.

The flux identity is the formalized Lemma `directv4:lem:flux` (`flux_F1`); here it enters as a
hypothesis at the point `ξ`, together with the integrability of its integrand.
-/
import ThermoBlowup.WeightedEnergy

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### Gaussian tail integrals -/

lemma gw_le_of_le {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hst : s ≤ t) : gw a t ≤ gw a s := by
  unfold gw
  apply exp_le_exp.mpr
  have h1 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  linarith

lemma integrableOn_gw_Ioi {a ξ : ℝ} (ha : 0 < a) (hξ : 0 ≤ ξ) : IntegrableOn (gw a) (Ioi ξ) :=
  (integrableOn_gw ha).mono_set (Ioi_subset_Ioi hξ)

/-- `∫_ξ^∞ t e^{-at²/2} dt = e^{-aξ²/2}/a` for `ξ ≥ 0`. -/
lemma gauss_tail_first_moment {a ξ : ℝ} (ha : 0 < a) (hξ : 0 ≤ ξ) :
    IntegrableOn (fun t => t * gw a t) (Ioi ξ) ∧ ∫ t in Ioi ξ, t * gw a t = gw a ξ / a := by
  have hd : ∀ x ∈ Ici ξ, HasDerivAt (fun t => -gw a t / a) (x * gw a x) x := fun x _ =>
    ((hasDerivAt_gw a x).neg.div_const a).congr_deriv (by
      rw [show -(-(a * x) * gw a x) / a = a * (x * gw a x) / a by ring]
      exact mul_div_cancel_left₀ _ ha.ne')
  have hnn : ∀ x ∈ Ioi ξ, 0 ≤ x * gw a x := fun x hx =>
    mul_nonneg (le_trans hξ (le_of_lt hx)) (gw_pos a x).le
  have hlim : Tendsto (fun t => -gw a t / a) atTop (𝓝 0) := by
    have h := ((PolyGrowth.const 1).tendsto_mul_gw ha).neg.div_const a
    simpa using h
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]
  ring

/-- `∫_ξ^∞ e^{-at²/2} dt ≤ e^{-aξ²/2}/(aξ)` for `ξ > 0`. -/
lemma gauss_tail_le {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) :
    ∫ t in Ioi ξ, gw a t ≤ gw a ξ / (a * ξ) := by
  obtain ⟨hint, hval⟩ := gauss_tail_first_moment ha hξ.le
  have h1 : ∫ t in Ioi ξ, gw a t ≤ ∫ t in Ioi ξ, 1 / ξ * (t * gw a t) := by
    refine setIntegral_mono_on (integrableOn_gw_Ioi ha hξ.le) (hint.const_mul _)
      measurableSet_Ioi fun t ht => ?_
    have ht' : ξ < t := ht
    have hg := gw_pos a t
    have e : 1 / ξ * (t * gw a t) = t / ξ * gw a t := by ring
    rw [e]
    have h2 : 1 ≤ t / ξ := by
      rw [le_div_iff₀ hξ]
      linarith
    calc gw a t = 1 * gw a t := (one_mul _).symm
      _ ≤ t / ξ * gw a t := mul_le_mul_of_nonneg_right h2 hg.le
  rw [integral_const_mul, hval] at h1
  calc ∫ t in Ioi ξ, gw a t ≤ 1 / ξ * (gw a ξ / a) := h1
    _ = gw a ξ / (a * ξ) := by ring

/-- `∫_ξ^∞ (1+t)e^{-at²/2} dt ≤ (1 + ξ^{-1})e^{-aξ²/2}/a` for `ξ > 0`. -/
lemma gauss_tail_linear {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) :
    IntegrableOn (fun t => (1 + t) * gw a t) (Ioi ξ) ∧
      ∫ t in Ioi ξ, (1 + t) * gw a t ≤ gw a ξ * (1 + 1 / ξ) / a := by
  obtain ⟨hint, hval⟩ := gauss_tail_first_moment ha hξ.le
  have hint0 := integrableOn_gw_Ioi ha hξ.le
  have hI : IntegrableOn (fun t => (1 + t) * gw a t) (Ioi ξ) := by
    refine (hint0.add hint).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    ring
  refine ⟨hI, ?_⟩
  have e : ∫ t in Ioi ξ, (1 + t) * gw a t =
      (∫ t in Ioi ξ, gw a t) + ∫ t in Ioi ξ, t * gw a t := by
    rw [← integral_add hint0 hint]
    congr 1
    ext t
    ring
  rw [e, hval]
  have h1 := gauss_tail_le ha hξ
  have e2 : gw a ξ * (1 + 1 / ξ) / a = gw a ξ / (a * ξ) + gw a ξ / a := by ring
  rw [e2]
  linarith

/-! ### The slope from the flux identity -/

/-- **The slope from the flux.** If `m(ξ)ψ' = -∫_ξ^∞ mG` and `|G(t)| ≤ α(1+t) + h(t)` for
`t > ξ`, then `|ψ'| ≤ α(1 + ξ^{-1})/a + m(ξ)^{-1}∫_ξ^∞ mh`. -/
theorem slope_from_flux {a ξ α ψ' : ℝ} {G h : ℝ → ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hα : 0 ≤ α)
    (hflux : gw a ξ * ψ' = -∫ t in Ioi ξ, gw a t * G t)
    (hG : IntegrableOn (fun t => gw a t * G t) (Ioi ξ))
    (hh : IntegrableOn (fun t => gw a t * h t) (Ioi ξ))
    (hbound : ∀ t ∈ Ioi ξ, |G t| ≤ α * (1 + t) + h t) :
    |ψ'| ≤ α * (1 + 1 / ξ) / a + (∫ t in Ioi ξ, gw a t * h t) / gw a ξ := by
  obtain ⟨hI, hlin⟩ := gauss_tail_linear ha hξ
  have hg := gw_pos a ξ
  have h1 : |∫ t in Ioi ξ, gw a t * G t| ≤ ∫ t in Ioi ξ, |gw a t * G t| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict (Ioi ξ)) (fun t => gw a t * G t)
  have h2 : ∫ t in Ioi ξ, |gw a t * G t| ≤
      ∫ t in Ioi ξ, (α * ((1 + t) * gw a t) + gw a t * h t) := by
    refine setIntegral_mono_on hG.abs ((hI.const_mul α).add hh) measurableSet_Ioi
      fun t ht => ?_
    rw [abs_mul, abs_of_pos (gw_pos a t)]
    calc gw a t * |G t| ≤ gw a t * (α * (1 + t) + h t) :=
          mul_le_mul_of_nonneg_left (hbound t ht) (gw_pos a t).le
      _ = α * ((1 + t) * gw a t) + gw a t * h t := by ring
  have h3 : ∫ t in Ioi ξ, (α * ((1 + t) * gw a t) + gw a t * h t) =
      α * (∫ t in Ioi ξ, (1 + t) * gw a t) + ∫ t in Ioi ξ, gw a t * h t := by
    rw [integral_add (hI.const_mul α) hh, integral_const_mul]
  have e : |∫ t in Ioi ξ, gw a t * G t| = gw a ξ * |ψ'| := by
    rw [← abs_neg, ← hflux, abs_mul, abs_of_pos hg]
  have h4 : α * (∫ t in Ioi ξ, (1 + t) * gw a t) ≤ α * (gw a ξ * (1 + 1 / ξ) / a) :=
    mul_le_mul_of_nonneg_left hlin hα
  have h5 : (|ψ'| - α * (1 + 1 / ξ) / a) * gw a ξ ≤ ∫ t in Ioi ξ, gw a t * h t := by
    have e2 : α * (gw a ξ * (1 + 1 / ξ) / a) = α * (1 + 1 / ξ) / a * gw a ξ := by ring
    have e3 : (|ψ'| - α * (1 + 1 / ξ) / a) * gw a ξ =
        gw a ξ * |ψ'| - α * (1 + 1 / ξ) / a * gw a ξ := by ring
    linarith
  have h6 := (le_div_iff₀ hg).mpr h5
  linarith

/-! ### Lemma `directv4:lem:psiv-hot` -/

/-- **Lemma `directv4:lem:psiv-hot`, `ξ ≥ 2`.** From the flux identity
`m(ξ)ψ_v'(ξ) = -∫_ξ^∞ m(λψ_v - Efς)`, `|ψ_v| ≤ S_v(1+t)`, `0 ≤ Ef ≤ e^{-c_fP}(1+t)^{-1}` and
`|ς| ≤ A₊ + 6LS_v(1+t)` on `[ξ, ∞)`:
`|ψ_v'(ξ)| ≤ 3|λ|S_v/a + (A₊ + 6LS_v)e^{-c_fP}/(2a)`. -/
theorem psiv_hot_far {a lam L Sv Ap cfP ξ ψv' : ℝ} {ψv E f ς : ℝ → ℝ}
    (ha : 0 < a) (hξ : 2 ≤ ξ) (hL : 0 ≤ L) (hSv : 0 ≤ Sv) (hAp : 0 ≤ Ap)
    (hflux : gw a ξ * ψv' = -∫ t in Ioi ξ, gw a t * (lam * ψv t - E t * f t * ς t))
    (hGint : IntegrableOn (fun t => gw a t * (lam * ψv t - E t * f t * ς t)) (Ioi ξ))
    (hψv : ∀ t ≥ ξ, |ψv t| ≤ Sv * (1 + t))
    (hEf0 : ∀ t ≥ ξ, 0 ≤ E t * f t)
    (hEf : ∀ t ≥ ξ, E t * f t * (1 + t) ≤ exp (-cfP))
    (hς : ∀ t ≥ ξ, |ς t| ≤ Ap + 6 * L * Sv * (1 + t)) :
    |ψv'| ≤ 3 * |lam| * Sv / a + (Ap + 6 * L * Sv) * exp (-cfP) / (2 * a) := by
  have hξ0 : 0 < ξ := by linarith
  set H := (Ap + 6 * L * Sv) * exp (-cfP) with hH
  have hH0 : 0 ≤ H := by positivity
  have hbound : ∀ t ∈ Ioi ξ, |lam * ψv t - E t * f t * ς t| ≤ |lam| * Sv * (1 + t) + H := by
    intro t ht
    have ht' : ξ ≤ t := le_of_lt ht
    have ht0 : 0 ≤ t := by linarith
    have h1 : |lam * ψv t - E t * f t * ς t| ≤ |lam| * |ψv t| + E t * f t * |ς t| := by
      calc |lam * ψv t - E t * f t * ς t| ≤ |lam * ψv t| + |E t * f t * ς t| := abs_sub _ _
        _ = |lam| * |ψv t| + E t * f t * |ς t| := by
          rw [abs_mul, abs_mul (E t * f t), abs_of_nonneg (hEf0 t ht')]
    have h2 : |lam| * |ψv t| ≤ |lam| * (Sv * (1 + t)) :=
      mul_le_mul_of_nonneg_left (hψv t ht') (abs_nonneg _)
    have h3 : E t * f t * |ς t| ≤ E t * f t * (Ap + 6 * L * Sv * (1 + t)) :=
      mul_le_mul_of_nonneg_left (hς t ht') (hEf0 t ht')
    have h4 : E t * f t * Ap ≤ E t * f t * (1 + t) * Ap := by
      have hp : 0 ≤ E t * f t * t * Ap := mul_nonneg (mul_nonneg (hEf0 t ht') ht0) hAp
      have e : E t * f t * (1 + t) * Ap = E t * f t * Ap + E t * f t * t * Ap := by ring
      linarith
    have h5 : E t * f t * (1 + t) * Ap ≤ exp (-cfP) * Ap :=
      mul_le_mul_of_nonneg_right (hEf t ht') hAp
    have h6 : E t * f t * (1 + t) * (6 * L * Sv) ≤ exp (-cfP) * (6 * L * Sv) :=
      mul_le_mul_of_nonneg_right (hEf t ht') (by positivity)
    have e : E t * f t * (Ap + 6 * L * Sv * (1 + t)) =
        E t * f t * Ap + E t * f t * (1 + t) * (6 * L * Sv) := by ring
    have e2 : H = exp (-cfP) * Ap + exp (-cfP) * (6 * L * Sv) := by rw [hH]; ring
    linarith
  have hh : IntegrableOn (fun t => gw a t * H) (Ioi ξ) :=
    (integrableOn_gw_Ioi ha hξ0.le).mul_const H
  have hs := slope_from_flux ha hξ0 (mul_nonneg (abs_nonneg lam) hSv) hflux hGint hh hbound
  have htail : ∫ t in Ioi ξ, gw a t * H ≤ gw a ξ / (a * ξ) * H := by
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (gauss_tail_le ha hξ0) hH0
  have hg := gw_pos a ξ
  have h7 : (∫ t in Ioi ξ, gw a t * H) / gw a ξ ≤ H / (2 * a) := by
    rw [div_le_iff₀ hg]
    have e : gw a ξ / (a * ξ) * H = H / (a * ξ) * gw a ξ := by ring
    have h8 : H / (a * ξ) ≤ H / (2 * a) :=
      div_le_div_of_nonneg_left hH0 (by positivity) (by nlinarith)
    have h9 : H / (a * ξ) * gw a ξ ≤ H / (2 * a) * gw a ξ :=
      mul_le_mul_of_nonneg_right h8 hg.le
    linarith
  have h10 : |lam| * Sv * (1 + 1 / ξ) / a ≤ 3 * |lam| * Sv / a := by
    have h11 : 1 / ξ ≤ 1 := by
      rw [div_le_one hξ0]
      linarith
    have h12 : 0 ≤ |lam| * Sv := mul_nonneg (abs_nonneg _) hSv
    have h13 : |lam| * Sv * (1 + 1 / ξ) ≤ 3 * |lam| * Sv := by nlinarith
    exact div_le_div_of_nonneg_right h13 ha.le
  linarith

/-- **Lemma `directv4:lem:psiv-hot`, `½ ≤ ξ ≤ 2`.** Under the hypotheses of `psiv_hot_far` (with
`Ef ≤ e^{-c_fP}(1+t)^{-1}` required only for `t ≥ 2`) and continuity of `E, f, ς` on `[ξ, ∞)`:
`|ψ_v'(ξ)| ≤ 3|λ|S_v/a + (A₊ + 18LS_v)∫_ξ^2 Ef + (A₊ + 6LS_v)e^{-c_fP}/(2a)`. -/
theorem psiv_hot_near {a lam L Sv Ap cfP ξ ψv' : ℝ} {ψv E f ς : ℝ → ℝ}
    (ha : 0 < a) (hξ1 : 1 / 2 ≤ ξ) (hξ2 : ξ ≤ 2) (hL : 0 ≤ L) (hSv : 0 ≤ Sv) (hAp : 0 ≤ Ap)
    (hflux : gw a ξ * ψv' = -∫ t in Ioi ξ, gw a t * (lam * ψv t - E t * f t * ς t))
    (hGint : IntegrableOn (fun t => gw a t * (lam * ψv t - E t * f t * ς t)) (Ioi ξ))
    (hEc : ContinuousOn E (Ici ξ)) (hfc : ContinuousOn f (Ici ξ))
    (hςc : ContinuousOn ς (Ici ξ))
    (hψv : ∀ t ≥ ξ, |ψv t| ≤ Sv * (1 + t))
    (hEf0 : ∀ t ≥ ξ, 0 ≤ E t * f t)
    (hEf : ∀ t ≥ 2, E t * f t * (1 + t) ≤ exp (-cfP))
    (hς : ∀ t ≥ ξ, |ς t| ≤ Ap + 6 * L * Sv * (1 + t)) :
    |ψv'| ≤ 3 * |lam| * Sv / a + (Ap + 18 * L * Sv) * (∫ t in ξ..2, E t * f t) +
      (Ap + 6 * L * Sv) * exp (-cfP) / (2 * a) := by
  have hξ0 : 0 < ξ := by linarith
  set H := (Ap + 6 * L * Sv) * exp (-cfP) with hH
  have hH0 : 0 ≤ H := by positivity
  set hfun : ℝ → ℝ := fun t => E t * f t * |ς t| with hhfun
  have hcont : ContinuousOn (fun t => gw a t * hfun t) (Ici ξ) :=
    (continuous_gw a).continuousOn.mul ((hEc.mul hfc).mul hςc.abs)
  -- the integrand on `(2, ∞)` is at most `H m`
  have hfar : ∀ t ≥ 2, hfun t ≤ H := by
    intro t ht
    have ht' : ξ ≤ t := le_trans hξ2 ht
    have h3 : E t * f t * |ς t| ≤ E t * f t * (Ap + 6 * L * Sv * (1 + t)) :=
      mul_le_mul_of_nonneg_left (hς t ht') (hEf0 t ht')
    have h4 : E t * f t * Ap ≤ E t * f t * (1 + t) * Ap := by
      have ht0 : 0 ≤ t := by linarith
      have hp : 0 ≤ E t * f t * t * Ap := mul_nonneg (mul_nonneg (hEf0 t ht') ht0) hAp
      have e : E t * f t * (1 + t) * Ap = E t * f t * Ap + E t * f t * t * Ap := by ring
      linarith
    have h5 : E t * f t * (1 + t) * Ap ≤ exp (-cfP) * Ap :=
      mul_le_mul_of_nonneg_right (hEf t ht) hAp
    have h6 : E t * f t * (1 + t) * (6 * L * Sv) ≤ exp (-cfP) * (6 * L * Sv) :=
      mul_le_mul_of_nonneg_right (hEf t ht) (by positivity)
    have e : E t * f t * (Ap + 6 * L * Sv * (1 + t)) =
        E t * f t * Ap + E t * f t * (1 + t) * (6 * L * Sv) := by ring
    have e2 : H = exp (-cfP) * Ap + exp (-cfP) * (6 * L * Sv) := by rw [hH]; ring
    simp only [hhfun]
    linarith
  -- integrability of `m h` on `(ξ, 2]` and `(2, ∞)`
  have hint1 : IntegrableOn (fun t => gw a t * hfun t) (Ioc ξ 2) :=
    ((hcont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun t => gw a t * hfun t) (Ioi 2) := by
    refine Integrable.mono' ((integrableOn_gw_Ioi ha (by norm_num)).mul_const H) ?_ ?_
    · exact (hcont.mono (Ioi_subset_Ici (by linarith))).aestronglyMeasurable measurableSet_Ioi
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun t ht => ?_
      have ht2 : (2 : ℝ) ≤ t := le_of_lt ht
      have hn : 0 ≤ hfun t := mul_nonneg (hEf0 t (le_trans hξ2 ht2)) (abs_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gw_pos a t).le hn)]
      exact mul_le_mul_of_nonneg_left (hfar t ht2) (gw_pos a t).le
  have hunion : Ioc ξ 2 ∪ Ioi 2 = Ioi ξ := Ioc_union_Ioi_eq_Ioi hξ2
  have hh : IntegrableOn (fun t => gw a t * hfun t) (Ioi ξ) := by
    rw [← hunion]
    exact hint1.union hint2
  have hbound : ∀ t ∈ Ioi ξ, |lam * ψv t - E t * f t * ς t| ≤ |lam| * Sv * (1 + t) + hfun t := by
    intro t ht
    have ht' : ξ ≤ t := le_of_lt ht
    calc |lam * ψv t - E t * f t * ς t| ≤ |lam * ψv t| + |E t * f t * ς t| := abs_sub _ _
      _ = |lam| * |ψv t| + hfun t := by
          rw [abs_mul, abs_mul (E t * f t), abs_of_nonneg (hEf0 t ht')]
      _ ≤ |lam| * (Sv * (1 + t)) + hfun t := by
          have := mul_le_mul_of_nonneg_left (hψv t ht') (abs_nonneg lam)
          linarith
      _ = |lam| * Sv * (1 + t) + hfun t := by ring
  have hs := slope_from_flux ha hξ0 (mul_nonneg (abs_nonneg lam) hSv) hflux hGint hh hbound
  have hg := gw_pos a ξ
  -- split the tail integral at `2`
  have hsplit : ∫ t in Ioi ξ, gw a t * hfun t =
      (∫ t in Ioc ξ 2, gw a t * hfun t) + ∫ t in Ioi 2, gw a t * hfun t := by
    rw [← hunion]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2
  -- the part on `(ξ, 2]`
  have hEfint : IntegrableOn (fun t => E t * f t) (Ioc ξ 2) :=
    (((hEc.mul hfc).mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnear : ∫ t in Ioc ξ 2, gw a t * hfun t ≤
      gw a ξ * (Ap + 18 * L * Sv) * ∫ t in Ioc ξ 2, E t * f t := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint1 (hEfint.const_mul _) measurableSet_Ioc fun t ht => ?_
    have ht' : ξ ≤ t := le_of_lt ht.1
    have ht2 : t ≤ 2 := ht.2
    have hEft := hEf0 t ht'
    have h1 : gw a t ≤ gw a ξ := gw_le_of_le ha.le hξ0.le ht'
    have h2 : |ς t| ≤ Ap + 18 * L * Sv := by
      have := hς t ht'
      have : 6 * L * Sv * (1 + t) ≤ 18 * L * Sv := by
        have h3 : 0 ≤ L * Sv := mul_nonneg hL hSv
        nlinarith
      linarith
    have h3 : hfun t ≤ E t * f t * (Ap + 18 * L * Sv) := mul_le_mul_of_nonneg_left h2 hEft
    have hn : 0 ≤ hfun t := mul_nonneg hEft (abs_nonneg _)
    calc gw a t * hfun t ≤ gw a ξ * (E t * f t * (Ap + 18 * L * Sv)) :=
          mul_le_mul h1 h3 hn hg.le
      _ = gw a ξ * (Ap + 18 * L * Sv) * (E t * f t) := by ring
  -- the part on `(2, ∞)`
  have hfar' : ∫ t in Ioi 2, gw a t * hfun t ≤ gw a ξ * (H / (2 * a)) := by
    have h1 : ∫ t in Ioi 2, gw a t * hfun t ≤ ∫ t in Ioi 2, gw a t * H := by
      refine setIntegral_mono_on hint2 ((integrableOn_gw_Ioi ha (by norm_num)).mul_const H)
        measurableSet_Ioi fun t ht => ?_
      exact mul_le_mul_of_nonneg_left (hfar t (le_of_lt ht)) (gw_pos a t).le
    rw [integral_mul_const] at h1
    have h2 := gauss_tail_le ha (by norm_num : (0 : ℝ) < 2)
    have h3 : gw a 2 ≤ gw a ξ := gw_le_of_le ha.le hξ0.le hξ2
    have h4 : (∫ t in Ioi 2, gw a t) * H ≤ gw a 2 / (a * 2) * H :=
      mul_le_mul_of_nonneg_right h2 hH0
    have h5 : gw a 2 / (a * 2) * H ≤ gw a ξ / (a * 2) * H :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3 (by positivity)) hH0
    have e : gw a ξ / (a * 2) * H = gw a ξ * (H / (2 * a)) := by ring
    linarith
  have hEfnn : 0 ≤ ∫ t in Ioc ξ 2, E t * f t :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => hEf0 t (le_of_lt ht.1)
  have h7 : (∫ t in Ioi ξ, gw a t * hfun t) / gw a ξ ≤
      (Ap + 18 * L * Sv) * (∫ t in Ioc ξ 2, E t * f t) + H / (2 * a) := by
    rw [div_le_iff₀ hg, hsplit]
    have e : ((Ap + 18 * L * Sv) * (∫ t in Ioc ξ 2, E t * f t) + H / (2 * a)) * gw a ξ =
        gw a ξ * (Ap + 18 * L * Sv) * (∫ t in Ioc ξ 2, E t * f t) + gw a ξ * (H / (2 * a)) := by
      ring
    linarith
  have h10 : |lam| * Sv * (1 + 1 / ξ) / a ≤ 3 * |lam| * Sv / a := by
    have h11 : 1 / ξ ≤ 2 := by
      rw [div_le_iff₀ hξ0]
      linarith
    have h12 : 0 ≤ |lam| * Sv := mul_nonneg (abs_nonneg _) hSv
    have h13 : |lam| * Sv * (1 + 1 / ξ) ≤ 3 * |lam| * Sv := by nlinarith
    exact div_le_div_of_nonneg_right h13 ha.le
  rw [intervalIntegral.integral_of_le hξ2]
  have e3 : H / (2 * a) = (Ap + 6 * L * Sv) * exp (-cfP) / (2 * a) := by rw [hH]
  linarith

/-! ### The bound `(directv4:eq:K)` -/

/-- **`(directv4:eq:K)`, pointwise.** If `|ψ_v'| ≤ 3|λ|S_v/a + Φ`, `|ψ_v| ≤ S_v(1+ξ)`,
`|V₁ - λ| ≤ C_Va²(1+ξ)²`, `|λ| ≤ a/16` and `W(1+ξ)⁵ ≥ ½c_hP²(1+ξ)³`, then the forcing
`F_ς = L(L-1)aξψ_v' - L(V₁ - λ)ψ_v` satisfies `|F_ς| ≤ (K/2)W(1+ξ)⁵` with
`K = 4(c_hP²)^{-1}[(3L(L-1)/16 + LC_V)a²S_v + L(L-1)aΦ]`. -/
theorem hot_K_bound {L a lam ξ P ch CV Sv Φ ψv ψv' V₁ W : ℝ}
    (hL : 1 ≤ L) (ha : 1 ≤ a) (hξ : 0 ≤ ξ) (hlam : |lam| ≤ a / 16) (hP : 0 < P)
    (hch : 0 < ch) (hCV : 0 ≤ CV) (hSv : 0 ≤ Sv) (hΦ : 0 ≤ Φ)
    (hψv : |ψv| ≤ Sv * (1 + ξ)) (hψv' : |ψv'| ≤ 3 * |lam| * Sv / a + Φ)
    (hV : |V₁ - lam| ≤ CV * a ^ 2 * (1 + ξ) ^ 2)
    (hW : 1 / 2 * ch * P ^ 2 * (1 + ξ) ^ 3 ≤ W * (1 + ξ) ^ 5) :
    |L * (L - 1) * a * ξ * ψv' - L * (V₁ - lam) * ψv| ≤
      4 / (ch * P ^ 2) * ((3 * L * (L - 1) / 16 + L * CV) * a ^ 2 * Sv +
        L * (L - 1) * a * Φ) / 2 * W * (1 + ξ) ^ 5 := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 0 ≤ L - 1 := by linarith
  have hLL : 0 ≤ L * (L - 1) := mul_nonneg hL0 hL1
  have hcoef : 0 ≤ L * (L - 1) * a * ξ := by positivity
  set s := 1 + ξ with hs
  have hs0 : 0 ≤ s := by linarith
  have hξ3 : ξ ≤ s ^ 3 := by
    have e : s ^ 3 = 1 + 3 * ξ + 3 * ξ ^ 2 + ξ ^ 3 := by rw [hs]; ring
    have h1 := sq_nonneg ξ
    have h2 := pow_nonneg hξ 3
    linarith
  set Q := (3 * L * (L - 1) / 16 + L * CV) * a ^ 2 * Sv + L * (L - 1) * a * Φ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- the triangle inequality
  have h1 : |L * (L - 1) * a * ξ * ψv' - L * (V₁ - lam) * ψv| ≤
      L * (L - 1) * a * ξ * |ψv'| + L * |V₁ - lam| * |ψv| := by
    calc _ ≤ |L * (L - 1) * a * ξ * ψv'| + |L * (V₁ - lam) * ψv| := abs_sub _ _
      _ = L * (L - 1) * a * ξ * |ψv'| + L * |V₁ - lam| * |ψv| := by
          rw [abs_mul, abs_of_nonneg hcoef, abs_mul, abs_mul, abs_of_nonneg hL0]
  -- the derivative term
  have h3 : L * (L - 1) * a * ξ * |ψv'| ≤ L * (L - 1) * a * ξ * (3 * |lam| * Sv / a + Φ) :=
    mul_le_mul_of_nonneg_left hψv' hcoef
  have e1 : L * (L - 1) * a * ξ * (3 * |lam| * Sv / a + Φ) =
      3 * (L * (L - 1)) * ξ * |lam| * Sv * (a / a) + L * (L - 1) * a * ξ * Φ := by ring
  rw [e1, div_self ha0.ne', mul_one] at h3
  have h4 : |lam| ≤ a ^ 2 / 16 := by
    have : a ≤ a ^ 2 := by nlinarith
    linarith
  have h5 : 3 * (L * (L - 1)) * ξ * |lam| * Sv ≤ 3 * (L * (L - 1)) * ξ * (a ^ 2 / 16) * Sv :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) hSv
  have h6 : 3 * (L * (L - 1)) * ξ * (a ^ 2 / 16) * Sv ≤
      3 * (L * (L - 1)) * (a ^ 2 / 16) * Sv * s ^ 3 := by
    have h7 : 0 ≤ 3 * (L * (L - 1)) * (a ^ 2 / 16) * Sv := by positivity
    calc 3 * (L * (L - 1)) * ξ * (a ^ 2 / 16) * Sv =
        3 * (L * (L - 1)) * (a ^ 2 / 16) * Sv * ξ := by ring
      _ ≤ 3 * (L * (L - 1)) * (a ^ 2 / 16) * Sv * s ^ 3 := mul_le_mul_of_nonneg_left hξ3 h7
  have h8 : L * (L - 1) * a * ξ * Φ ≤ L * (L - 1) * a * Φ * s ^ 3 := by
    have h9 : 0 ≤ L * (L - 1) * a * Φ := by positivity
    calc L * (L - 1) * a * ξ * Φ = L * (L - 1) * a * Φ * ξ := by ring
      _ ≤ L * (L - 1) * a * Φ * s ^ 3 := mul_le_mul_of_nonneg_left hξ3 h9
  -- the potential term
  have h11 : |V₁ - lam| * |ψv| ≤ CV * a ^ 2 * s ^ 2 * (Sv * s) :=
    mul_le_mul hV hψv (abs_nonneg _) (by positivity)
  have h10 : L * |V₁ - lam| * |ψv| ≤ L * CV * a ^ 2 * Sv * s ^ 3 := by
    calc L * |V₁ - lam| * |ψv| = L * (|V₁ - lam| * |ψv|) := by ring
      _ ≤ L * (CV * a ^ 2 * s ^ 2 * (Sv * s)) := mul_le_mul_of_nonneg_left h11 hL0
      _ = L * CV * a ^ 2 * Sv * s ^ 3 := by ring
  -- `|F_ς| ≤ Q(1+ξ)³ ≤ (K/2)W(1+ξ)⁵`
  have h12 : |L * (L - 1) * a * ξ * ψv' - L * (V₁ - lam) * ψv| ≤ Q * s ^ 3 := by
    have e : Q * s ^ 3 = 3 * (L * (L - 1)) * (a ^ 2 / 16) * Sv * s ^ 3 +
        L * (L - 1) * a * Φ * s ^ 3 + L * CV * a ^ 2 * Sv * s ^ 3 := by rw [hQ]; ring
    linarith
  have hchP : 0 < ch * P ^ 2 := by positivity
  have h14 : Q * s ^ 3 ≤ 4 / (ch * P ^ 2) * Q / 2 * W * s ^ 5 := by
    have e : 4 / (ch * P ^ 2) * Q / 2 * W * s ^ 5 = 2 * Q / (ch * P ^ 2) * (W * s ^ 5) := by
      ring
    rw [e]
    have h15 : 2 * Q / (ch * P ^ 2) * (1 / 2 * ch * P ^ 2 * s ^ 3) ≤
        2 * Q / (ch * P ^ 2) * (W * s ^ 5) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    have e2 : 2 * Q / (ch * P ^ 2) * (1 / 2 * ch * P ^ 2 * s ^ 3) =
        Q * s ^ 3 * ((ch * P ^ 2) / (ch * P ^ 2)) := by ring
    rw [e2, div_self hchP.ne', mul_one] at h15
    exact h15
  linarith

end ThermoBlowup
