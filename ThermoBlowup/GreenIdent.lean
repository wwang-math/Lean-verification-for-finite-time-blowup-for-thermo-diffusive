/-
# Task L (self-assigned), part 1: the weak form with a point source and a Robin mismatch

For a Robin `Problem` `P` (`SectorGreen2`) with bilinear form `𝔟` (`CutIdent.bform`):

* `weak_of_strong_jump`: let `p ∈ V` have derivative `Dp` with
  `Dp(t) = Dp(L) + ∫_L^t (Wp − f)` on `[L, y]`, the same minus `1` for `t > y` (a unit point
  source at `y > L`, i.e. `−p'' + Wp = f + δ_y`), and the Robin condition `Dp(L) = θ'p(L)` with an
  arbitrary `θ'`. Then `𝔟(p, v) = ∫fv + v(y) + (θ − θ')p(L)v(L)` for every `v ∈ V`.
* `kernel_rep_gen`: if `𝔟(p, v) = ∫fv + c₁v(y₀) + c₂v(L)` for all `v ∈ V`, then
  `p(η) = ∫G(η, t)f(t)dt + c₁G(η, y₀) + c₂G(η, L)`.

Together they give the exact Green identity between the Robin kernel `G` and any comparison
column in strong form (part 2).
-/
import ThermoBlowup.CutIdent2

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.GreenIdent

open SectorGreen SectorGreen.Robin CutIdent

section Weak

variable (P : Problem)

/-- The finite-interval identity behind `weak_of_strong_jump`. -/
theorem jump_ibp {p : P.S.H} {Dp f : ℝ → ℂ} {y : ℝ} (hy : P.S.L < y) {θ' : ℂ}
    (hflux1 : ∀ t ∈ Icc P.S.L y,
      Dp t = Dp P.S.L + ∫ r in P.S.L..t, (P.W r * rep p r - f r))
    (hflux2 : ∀ t, y < t →
      Dp t = Dp P.S.L + (∫ r in P.S.L..t, (P.W r * rep p r - f r)) - 1)
    (hloc : ∀ t, P.S.L ≤ t →
      IntervalIntegrable (fun r => P.W r * rep p r - f r) volume P.S.L t)
    (hrobin : Dp P.S.L = θ' * bv p) (v : P.S.H)
    (j1 : ∀ X, P.S.L ≤ X → IntervalIntegrable (fun r => Dp r * (dw v : ℝ → ℂ) r) volume P.S.L X)
    {X : ℝ} (hX : y < X) :
    (∫ r in P.S.L..X, Dp r * (dw v : ℝ → ℂ) r) +
        (∫ r in P.S.L..X, (P.W r * rep p r - f r) * rep v r) =
      Dp X * rep v X + rep v y - θ' * (bv p * bv v) := by
  set L := P.S.L with hL
  have hLX : L ≤ X := hy.le.trans hX.le
  have hyX : y ≤ X := hX.le
  set Dm : ℝ → ℂ := fun t => Dp L + ∫ r in L..t, (P.W r * rep p r - f r) with hDm
  have hDmc : ∀ T, L ≤ T → ContinuousOn Dm (Icc L T) := by
    intro T hT
    refine continuousOn_const.add ?_
    have := intervalIntegral.continuousOn_primitive_interval' (hloc T hT)
      (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
    rwa [uIcc_of_le hT] at this
  have hrepc : ContinuousOn (rep v) (Icc L X) := (continuousOn_rep v).mono fun r hr => hr.1
  have hm'1 : IntervalIntegrable (fun r => P.W r * rep p r - f r) volume L y := hloc y hy.le
  have hm'2 : IntervalIntegrable (fun r => P.W r * rep p r - f r) volume y X :=
    (hloc X hLX).mono_set (by rw [uIcc_of_le hyX, uIcc_of_le hLX]; exact Icc_subset_Icc_left hy.le)
  -- the two product rules
  have hpr1 := prod_rule (m := Dm) (m' := fun r => P.W r * rep p r - f r) (G := rep v)
    (w := (dw v : ℝ → ℂ)) hy.le
    (fun r _ => by simp only [hDm, intervalIntegral.integral_same, add_zero])
    (fun r _ => by rw [rep_L]; rfl)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp hm'1)
    (integrableOn_dw (dw v) y) (hDmc y hy.le) ((continuousOn_rep v).mono fun r hr => hr.1)
  have hpr2 := prod_rule (m := fun t => Dm t - 1) (m' := fun r => P.W r * rep p r - f r)
    (G := rep v) (w := (dw v : ℝ → ℂ)) hyX
    (fun r hr => by
      simp only [hDm]
      rw [← intervalIntegral.integral_interval_sub_left (hloc r (hy.le.trans hr.1)) hm'1]
      ring)
    (fun r hr => by rw [← rep_sub hy.le hr.1]; ring)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hyX).mp hm'2)
    ((integrableOn_dw (dw v) X).mono_set (Ioc_subset_Ioc_left hy.le))
    (((hDmc X hLX).mono (Icc_subset_Icc_left hy.le)).sub continuousOn_const)
    ((continuousOn_rep v).mono fun r hr => (hy.le.trans hr.1))
  -- splitting the integrals at `y`
  have hj1 := j1 X hLX
  have hjL : IntervalIntegrable (fun r => Dp r * (dw v : ℝ → ℂ) r) volume L y :=
    hj1.mono_set (by rw [uIcc_of_le hy.le, uIcc_of_le hLX]; exact Icc_subset_Icc_right hyX)
  have hjR : IntervalIntegrable (fun r => Dp r * (dw v : ℝ → ℂ) r) volume y X :=
    hj1.mono_set (by rw [uIcc_of_le hyX, uIcc_of_le hLX]; exact Icc_subset_Icc_left hy.le)
  have hrv : ∀ a b : ℝ, L ≤ a → a ≤ b →
      IntervalIntegrable (fun r => (P.W r * rep p r - f r) * rep v r) volume a b := by
    intro a b ha hab
    refine IntervalIntegrable.mul_continuousOn ?_ ?_
    · exact (hloc b (ha.trans hab)).mono_set
        (by rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc_left ha)
    · rw [uIcc_of_le hab]; exact (continuousOn_rep v).mono fun r hr => ha.trans hr.1
  have hdL : IntervalIntegrable (fun r => Dm r * (dw v : ℝ → ℂ) r) volume L y :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mpr (integrableOn_dw (dw v) y)).continuousOn_mul
      (by rw [uIcc_of_le hy.le]; exact hDmc y hy.le)
  have hdR : IntervalIntegrable (fun r => (Dm r - 1) * (dw v : ℝ → ℂ) r) volume y X :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hyX).mpr
      ((integrableOn_dw (dw v) X).mono_set (Ioc_subset_Ioc_left hy.le))).continuousOn_mul
      (by
        rw [uIcc_of_le hyX]
        exact ContinuousOn.sub ((hDmc X hLX).mono (Icc_subset_Icc_left hy.le)) continuousOn_const)
  have eL : ∫ r in L..y, Dp r * (dw v : ℝ → ℂ) r = ∫ r in L..y, Dm r * (dw v : ℝ → ℂ) r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hy.le] at hr
    simp only [hflux1 r hr, hDm]
  have eR : ∫ r in y..X, Dp r * (dw v : ℝ → ℂ) r =
      ∫ r in y..X, (Dm r - 1) * (dw v : ℝ → ℂ) r := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
    rw [uIoc_of_le hyX] at hr
    simp only [hflux2 r hr.1, hDm]
  rw [← intervalIntegral.integral_add_adjacent_intervals hjL hjR,
    ← intervalIntegral.integral_add_adjacent_intervals (hrv L y le_rfl hy.le) (hrv y X hy.le hyX),
    eL, eR]
  have s1 := intervalIntegral.integral_add (hrv L y le_rfl hy.le) hdL
  have s2 := intervalIntegral.integral_add (hrv y X hy.le hyX) hdR
  have hDmL : Dm L = Dp L := by simp only [hDm, intervalIntegral.integral_same, add_zero]
  have hDmX : Dp X = Dm X - 1 := by simp only [hDm]; exact hflux2 X hX
  have hrepL : rep v L = bv v := rep_L v
  linear_combination hpr1 + hpr2 - s1 - s2 - rep v L * hDmL - rep v L * hrobin -
    θ' * bv p * hrepL - rep v X * hDmX

/-- **The weak form with a point source and a Robin mismatch**. -/
theorem weak_of_strong_jump {p : P.S.H} (hpV : p ∈ P.S.V) {Dp f : ℝ → ℂ} {y : ℝ}
    (hy : P.S.L < y) {θ' : ℂ} (hD : (dw p : ℝ → ℂ) =ᵐ[P.S.μ₁] Dp)
    (hflux1 : ∀ t ∈ Icc P.S.L y,
      Dp t = Dp P.S.L + ∫ r in P.S.L..t, (P.W r * rep p r - f r))
    (hflux2 : ∀ t, y < t →
      Dp t = Dp P.S.L + (∫ r in P.S.L..t, (P.W r * rep p r - f r)) - 1)
    (hloc : ∀ t, P.S.L ≤ t →
      IntervalIntegrable (fun r => P.W r * rep p r - f r) volume P.S.L t)
    (hrobin : Dp P.S.L = θ' * bv p) (hf : MemLp f 2 P.S.μ₁) :
    ∀ v ∈ P.S.V, bform P p v = (∫ t, f t * (fn v : ℝ → ℂ) t ∂P.S.μ₁) + rep v y +
      (P.θ - θ') * (bv p * bv v) := by
  intro v hv
  set L := P.S.L with hL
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
  have j1 : ∀ X, L ≤ X → IntervalIntegrable (fun r => Dp r * (dw v : ℝ → ℂ) r) volume L X :=
    fun X hX => (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr
      (i1.mono_set Ioc_subset_Ioi_self)
  have hibp : ∀ X, y < X → (∫ r in L..X, Dp r * (dw v : ℝ → ℂ) r) +
      (∫ r in L..X, P.W r * (rep p r * rep v r)) - (∫ r in L..X, f r * rep v r) +
        P.θ * (bv p * bv v) - (rep v y + (P.θ - θ') * (bv p * bv v)) = Dp X * rep v X := by
    intro X hX
    have hLX : L ≤ X := hy.le.trans hX.le
    have h := jump_ibp P hy hflux1 hflux2 hloc hrobin v j1 hX
    have j2 : IntervalIntegrable (fun r => P.W r * (rep p r * rep v r)) volume L X :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hLX).mpr (i2.mono_set Ioc_subset_Ioi_self)
    have j3 : IntervalIntegrable (fun r => f r * rep v r) volume L X :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hLX).mpr (i3.mono_set Ioc_subset_Ioi_self)
    have e : ∫ r in L..X, (P.W r * rep p r - f r) * rep v r =
        (∫ r in L..X, P.W r * (rep p r * rep v r)) - (∫ r in L..X, f r * rep v r) := by
      rw [← intervalIntegral.integral_sub j2 j3]
      exact intervalIntegral.integral_congr fun r _ => by ring
    rw [e] at h
    linear_combination h
  -- the limit `X → ∞`
  set c := rep v y + (P.θ - θ') * (bv p * bv v) with hc
  set Λ := (∫ t in Ioi L, Dp t * (dw v : ℝ → ℂ) t) + (∫ t in Ioi L, P.W t * (rep p t * rep v t)) -
    (∫ t in Ioi L, f t * rep v t) + P.θ * (bv p * bv v) - c with hΛ
  have hlim : Tendsto (fun X => (∫ r in L..X, Dp r * (dw v : ℝ → ℂ) r) +
      (∫ r in L..X, P.W r * (rep p r * rep v r)) - (∫ r in L..X, f r * rep v r) +
        P.θ * (bv p * bv v) - c) atTop (𝓝 Λ) :=
    (((((intervalIntegral_tendsto_integral_Ioi L i1 tendsto_id).add
      (intervalIntegral_tendsto_integral_Ioi L i2 tendsto_id)).sub
        (intervalIntegral_tendsto_integral_Ioi L i3 tendsto_id)).add tendsto_const_nhds).sub
          tendsto_const_nhds)
  have hΛ0 : Λ = 0 := by
    by_contra hne
    have hpos : 0 < ‖Λ‖ / 2 := by positivity
    obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp hlim) (‖Λ‖ / 2) hpos
    obtain ⟨X, hX1, hX2, hX3⟩ := exists_small_of_integrableOn i4 (ε := ‖Λ‖ / 4)
      (by positivity) (max X₁ (y + 1))
    have hXy : y < X := by have := le_max_right X₁ (y + 1); linarith
    have h1 := hX₁ X ((le_max_left _ _).trans hX1)
    rw [dist_eq_norm, hibp X hXy] at h1
    have h2 : ‖Λ‖ ≤ ‖Dp X * rep v X - Λ‖ + ‖Dp X * rep v X‖ := by
      calc ‖Λ‖ = ‖-(Dp X * rep v X - Λ) + Dp X * rep v X‖ := by ring_nf
        _ ≤ ‖-(Dp X * rep v X - Λ)‖ + ‖Dp X * rep v X‖ := norm_add_le _ _
        _ = _ := by rw [norm_neg]
    linarith
  -- identify `Λ`
  have e1 : ∫ t in Ioi L, Dp t * (dw v : ℝ → ℂ) t =
      ∫ t, (dw p : ℝ → ℂ) t * (dw v : ℝ → ℂ) t ∂P.S.μ₁ := by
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

/-- **The kernel representation with point evaluations**: if
`𝔟(p, v) = ∫fv + c₁v(y₀) + c₂v(L)` for all `v ∈ V`, then
`p(η) = ∫G(η, t)f(t) + c₁G(η, y₀) + c₂G(η, L)`. -/
theorem kernel_rep_gen {p : P.S.H} {f : ℝ → ℂ} {y₀ : ℝ} (hy₀ : P.S.L ≤ y₀) {c₁ c₂ : ℂ}
    (hp : ∀ v ∈ P.S.V, bform P p v =
      (∫ t, f t * (fn v : ℝ → ℂ) t ∂P.S.μ₁) + c₁ * rep v y₀ + c₂ * bv v)
    {η : ℝ} (hη : P.S.L ≤ η) (hpV : p ∈ P.S.V) :
    rep p η = (∫ t, P.kernel η t * f t ∂P.S.μ₁) + c₁ * P.kernel η y₀ +
      c₂ * P.kernel η P.S.L := by
  have h1 := P.green_spec hη ⟨p, hpV⟩
  simp only at h1
  rw [← h1, inner_eq_bform_conj, bform_symm, hp _ (conjH_mem (P.green η).2)]
  have hint : ∫ t, f t * (fn (conjH ((P.green η : P.S.V) : P.S.H)) : ℝ → ℂ) t ∂P.S.μ₁ =
      ∫ t, P.kernel η t * f t ∂P.S.μ₁ := by
    refine integral_congr_ae ?_
    filter_upwards [μ₁_ac.ae_le (conjLp_ae (fn ((P.green η : P.S.V) : P.S.H))),
      fn_ae_rep (P.green η).2, ae_gt_L] with t h1 h2 h3
    simp only [conjH, fn_mk]
    rw [h1, h2, P.kernel_symm hη h3.le, Problem.kernel]
    ring
  have hy : rep (conjH ((P.green η : P.S.V) : P.S.H)) y₀ = P.kernel η y₀ := by
    rw [rep_conjH _ hy₀, P.kernel_symm hη hy₀, Problem.kernel]
  have hb : bv (conjH ((P.green η : P.S.V) : P.S.H)) = P.kernel η P.S.L := by
    rw [P.kernel_symm hη le_rfl, Problem.kernel, rep_L]
    simp only [conjH, bv_mk]
  rw [hint, hy, hb]

end Weak

end ThermoBlowup.GreenIdent
