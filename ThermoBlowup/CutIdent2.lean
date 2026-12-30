/-
# Task I, part 2: strong solutions of the Robin problem and their kernel representation

For a Robin `Problem` (`SectorGreen2`) with bilinear form
`𝔟(u, v) = ∫ u'v' + ∫ W uv + θ u(L)v(L)` (`bform`; `⟨T(conj u), v⟩ = 𝔟(u, v)` is the project's
sesquilinear form, `bform_eq_inner`):

* `weak_of_strong`: if `p ∈ V` has derivative `Dp` with the flux identity
  `Dp(t) = Dp(L) + ∫_L^t (W p - f)` and the Robin condition `Dp(L) = θ p(L)`, `f ∈ L²`, then
  `𝔟(p, v) = ∫ f v` for every `v ∈ V` (integration by parts on `[L, X]`, and `X → ∞` along points
  where `Dp·v` is small, `exists_small_of_integrableOn`).
* `kernel_rep`: such a `p` is given by the Green kernel, `p(y) = ∫_L^∞ G(y, t) f(t) dt` for `y ≥ L`
  (from `green_spec`, the symmetry of `𝔟` and `kernel_symm`).
-/
import ThermoBlowup.CutIdent

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.CutIdent

open SectorGreen SectorGreen.Robin

/-- An integrable function on a half-line is small at arbitrarily large points. -/
lemma exists_small_of_integrableOn {F : ℝ → ℂ} {L : ℝ} (hF : IntegrableOn F (Ioi L)) {ε : ℝ}
    (hε : 0 < ε) (X₀ : ℝ) : ∃ X, X₀ ≤ X ∧ L < X ∧ ‖F X‖ ≤ ε := by
  by_contra hcon
  push Not at hcon
  set M := max X₀ (L + 1) with hM
  have hLM : L ≤ M := by have := le_max_right X₀ (L + 1); linarith
  have hint : IntegrableOn (fun _ : ℝ => ε) (Ioi M) := by
    refine Integrable.mono' (IntegrableOn.mono_set hF.norm (Ioi_subset_Ioi hLM))
      aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    rw [Real.norm_eq_abs, abs_of_pos hε]
    have h1 : X₀ ≤ X := (le_max_left X₀ (L + 1)).trans hX.out.le
    have h2 : L < X := by have := le_max_right X₀ (L + 1); have := hX.out; linarith
    exact (hcon X h1 h2).le
  rcases (integrableOn_const_iff (C := ε)).mp hint with h | h
  · simp at h; linarith
  · rw [Real.volume_Ioi] at h; exact absurd h (by simp)

namespace Robin

variable {S : Robin}

/-- Products of `L²(μ₁)` functions are integrable. -/
lemma integrable_mul_μ₁ {f g : ℝ → ℂ} (hf : MemLp f 2 S.μ₁) (hg : MemLp g 2 S.μ₁) :
    Integrable (fun t => f t * g t) S.μ₁ :=
  hf.integrable_mul hg

end Robin

section Bilinear

variable (P : Problem)

/-- **The bilinear form** `𝔟(u, v) = ∫ u'v' + ∫ W uv + θ u(L)v(L)`. -/
noncomputable def bform (u v : P.S.H) : ℂ :=
  (∫ t, (dw u : ℝ → ℂ) t * (dw v : ℝ → ℂ) t ∂P.S.μ₁) +
    (∫ t, P.W t * ((fn u : ℝ → ℂ) t * (fn v : ℝ → ℂ) t) ∂P.S.μ₁) + P.θ * (bv u * bv v)

lemma bform_symm (u v : P.S.H) : bform P u v = bform P v u := by
  unfold bform
  congr 1
  · congr 1
    · exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
    · exact integral_congr_ae (ae_of_all _ fun t => by simp only; ring)
  · ring

/-- The sesquilinear form through the bilinear one: `⟨Tu, v⟩ = 𝔟(ū, v)`. -/
lemma inner_eq_bform_conj (u v : P.S.H) : inner ℂ (P.opT u) v = bform P (conjH u) v := by
  rw [P.form_eq]
  unfold bform
  simp only [conjH, dw_mk, fn_mk, bv_mk]
  congr 2
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [conjLp_ae (dw u)] with t ht
    rw [RCLike.inner_apply', ht]
  · refine integral_congr_ae ?_
    filter_upwards [μ₁_ac.ae_le (conjLp_ae (fn u))] with t ht
    rw [ht]

lemma inner_conjH_eq_bform (u v : P.S.H) : inner ℂ (P.opT (conjH u)) v = bform P u v := by
  rw [P.form_eq]
  unfold bform
  simp only [conjH, dw_mk, fn_mk, bv_mk, Complex.conj_conj]
  congr 2
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [conjLp_ae (dw u)] with t ht
    rw [RCLike.inner_apply', ht, Complex.conj_conj]
  · refine integral_congr_ae ?_
    filter_upwards [μ₁_ac.ae_le (conjLp_ae (fn u))] with t ht
    rw [ht, Complex.conj_conj]

/-- **Kernel representation**: if `𝔟(p, v) = ∫ f v` for all `v ∈ V`, then
`p(y) = ∫ G(y, t) f(t) dμ₁(t)` for `y ≥ L`. -/
theorem kernel_rep {p : P.S.H} {f : ℝ → ℂ}
    (hp : ∀ v ∈ P.S.V, bform P p v = ∫ t, f t * (fn v : ℝ → ℂ) t ∂P.S.μ₁) {y : ℝ}
    (hy : P.S.L ≤ y) (hpV : p ∈ P.S.V) :
    rep p y = ∫ t, P.kernel y t * f t ∂P.S.μ₁ := by
  have h1 := P.green_spec hy ⟨p, hpV⟩
  simp only at h1
  rw [← h1, inner_eq_bform_conj, bform_symm,
    hp _ (conjH_mem (P.green y).2)]
  refine integral_congr_ae ?_
  filter_upwards [μ₁_ac.ae_le (conjLp_ae (fn ((P.green y : P.S.V) : P.S.H))),
    fn_ae_rep (P.green y).2, ae_gt_L] with t h1 h2 h3
  simp only [conjH, fn_mk]
  rw [h1, h2, P.kernel_symm hy h3.le, Problem.kernel]
  ring

/-- **Weak form from the strong form**: a `p ∈ V` with derivative `Dp`, the flux identity
`Dp(t) = Dp(L) + ∫_L^t (W p - f)` and the Robin condition `Dp(L) = θp(L)` satisfies
`𝔟(p, v) = ∫ f v` for all `v ∈ V`. -/
theorem weak_of_strong {p : P.S.H} (hpV : p ∈ P.S.V) {Dp f : ℝ → ℂ}
    (hD : (dw p : ℝ → ℂ) =ᵐ[P.S.μ₁] Dp)
    (hflux : ∀ t, P.S.L ≤ t → Dp t = Dp P.S.L + ∫ r in P.S.L..t, (P.W r * rep p r - f r))
    (hloc : ∀ t, P.S.L ≤ t →
      IntervalIntegrable (fun r => P.W r * rep p r - f r) volume P.S.L t)
    (hrobin : Dp P.S.L = P.θ * bv p) (hf : MemLp f 2 P.S.μ₁) :
    ∀ v ∈ P.S.V, bform P p v = ∫ t, f t * (fn v : ℝ → ℂ) t ∂P.S.μ₁ := by
  intro v hv
  set L := P.S.L with hL
  -- integrability of the pieces on `(L, ∞)`
  have hmD : MemLp Dp 2 P.S.μ₁ := (Lp.memLp (dw p)).ae_eq hD
  have hmv : MemLp (rep v) 2 P.S.μ₁ := (memLp_fn_μ₁ (fn v)).ae_eq (fn_ae_rep hv)
  have i1 : IntegrableOn (fun t => Dp t * (dw v : ℝ → ℂ) t) (Ioi L) :=
    hmD.integrable_mul (Lp.memLp (dw v))
  have i2 : IntegrableOn (fun t => P.W t * (rep p t * rep v t)) (Ioi L) := by
    have h := P.integrable_W_mul (conjLp (fn p)) (fn v)
    refine (h.congr ?_ : Integrable _ P.S.μ₁)
    filter_upwards [μ₁_ac.ae_le (conjLp_ae (fn p)), fn_ae_rep hpV, fn_ae_rep hv] with t h1 h2 h3
    rw [h1, Complex.conj_conj, h2, h3]
  have i3 : IntegrableOn (fun t => f t * rep v t) (Ioi L) := hf.integrable_mul hmv
  have i4 : IntegrableOn (fun t => Dp t * rep v t) (Ioi L) := hmD.integrable_mul hmv
  -- integration by parts on `[L, X]`
  have hDc : ∀ X, L ≤ X → ContinuousOn Dp (Icc L X) := by
    intro X hX
    have hc : ContinuousOn (fun t => Dp L + ∫ r in L..t, (P.W r * rep p r - f r)) (Icc L X) := by
      refine continuousOn_const.add ?_
      have := intervalIntegral.continuousOn_primitive_interval' (hloc X hX)
        (by rw [uIcc_of_le hX]; exact left_mem_Icc.mpr hX)
      rwa [uIcc_of_le hX] at this
    exact hc.congr fun t ht => hflux t ht.1
  have hibp : ∀ X, L ≤ X → (∫ r in L..X, Dp r * (dw v : ℝ → ℂ) r) +
      (∫ r in L..X, P.W r * (rep p r * rep v r)) - (∫ r in L..X, f r * rep v r) +
        P.θ * (bv p * bv v) = Dp X * rep v X := by
    intro X hX
    have hpr := prod_rule (m := Dp) (m' := fun r => P.W r * rep p r - f r) (G := rep v)
      (w := (dw v : ℝ → ℂ)) hX (fun r hr => hflux r hr.1) (fun r _ => by rw [rep_L]; rfl)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mp (hloc X hX))
      (integrableOn_dw (dw v) X) (hDc X hX) ((continuousOn_rep v).mono fun r hr => hr.1)
    rw [rep_L, hrobin] at hpr
    have j1 : IntervalIntegrable (fun r => Dp r * (dw v : ℝ → ℂ) r) volume L X :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr (i1.mono_set Ioc_subset_Ioi_self)
    have j2 : IntervalIntegrable (fun r => P.W r * (rep p r * rep v r)) volume L X :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr (i2.mono_set Ioc_subset_Ioi_self)
    have j3 : IntervalIntegrable (fun r => f r * rep v r) volume L X :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr (i3.mono_set Ioc_subset_Ioi_self)
    have e : ∫ r in L..X, ((P.W r * rep p r - f r) * rep v r + Dp r * (dw v : ℝ → ℂ) r) =
        (∫ r in L..X, Dp r * (dw v : ℝ → ℂ) r) + (∫ r in L..X, P.W r * (rep p r * rep v r)) -
          (∫ r in L..X, f r * rep v r) := by
      rw [← intervalIntegral.integral_add j1 j2, ← intervalIntegral.integral_sub (j1.add j2) j3]
      refine intervalIntegral.integral_congr fun r _ => ?_
      ring
    rw [e] at hpr
    linear_combination hpr
  -- the limit `X → ∞`
  set Λ := (∫ t in Ioi L, Dp t * (dw v : ℝ → ℂ) t) + (∫ t in Ioi L, P.W t * (rep p t * rep v t)) -
    (∫ t in Ioi L, f t * rep v t) + P.θ * (bv p * bv v) with hΛ
  have hlim : Tendsto (fun X => (∫ r in L..X, Dp r * (dw v : ℝ → ℂ) r) +
      (∫ r in L..X, P.W r * (rep p r * rep v r)) - (∫ r in L..X, f r * rep v r) +
        P.θ * (bv p * bv v)) atTop (𝓝 Λ) :=
    ((((intervalIntegral_tendsto_integral_Ioi L i1 tendsto_id).add
      (intervalIntegral_tendsto_integral_Ioi L i2 tendsto_id)).sub
        (intervalIntegral_tendsto_integral_Ioi L i3 tendsto_id)).add tendsto_const_nhds)
  have hΛ0 : Λ = 0 := by
    by_contra hne
    have hpos : 0 < ‖Λ‖ / 2 := by positivity
    obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp hlim) (‖Λ‖ / 2) hpos
    obtain ⟨X, hX1, hX2, hX3⟩ := exists_small_of_integrableOn i4 (ε := ‖Λ‖ / 4)
      (by positivity) (max X₁ L)
    have h1 := hX₁ X ((le_max_left _ _).trans hX1)
    rw [dist_eq_norm, hibp X hX2.le] at h1
    have h2 : ‖Λ‖ ≤ ‖Dp X * rep v X - Λ‖ + ‖Dp X * rep v X‖ := by
      calc ‖Λ‖ = ‖-(Dp X * rep v X - Λ) + Dp X * rep v X‖ := by ring_nf
        _ ≤ ‖-(Dp X * rep v X - Λ)‖ + ‖Dp X * rep v X‖ := norm_add_le _ _
        _ = _ := by rw [norm_neg]
    linarith
  -- identify `Λ`
  have e1 : ∫ t in Ioi L, Dp t * (dw v : ℝ → ℂ) t = ∫ t, (dw p : ℝ → ℂ) t * (dw v : ℝ → ℂ) t ∂P.S.μ₁ := by
    refine integral_congr_ae ?_
    filter_upwards [hD] with t ht
    rw [ht]
  have e2 : ∫ t in Ioi L, P.W t * (rep p t * rep v t) =
      ∫ t, P.W t * ((fn p : ℝ → ℂ) t * (fn v : ℝ → ℂ) t) ∂P.S.μ₁ := by
    refine integral_congr_ae ?_
    filter_upwards [fn_ae_rep hpV, fn_ae_rep hv] with t h1 h2
    rw [h1, h2]
  have e3 : ∫ t in Ioi L, f t * rep v t = ∫ t, f t * (fn v : ℝ → ℂ) t ∂P.S.μ₁ := by
    refine integral_congr_ae ?_
    filter_upwards [fn_ae_rep hv] with t h1
    rw [h1]
  rw [hΛ, e1, e2, e3] at hΛ0
  unfold bform
  linear_combination hΛ0

end Bilinear

end ThermoBlowup.CutIdent
