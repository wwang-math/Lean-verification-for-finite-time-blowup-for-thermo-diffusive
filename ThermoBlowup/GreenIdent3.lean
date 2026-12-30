/-
# Task M (self-assigned), part 1: the Green identity for solutions with an `L²` source

For a Robin `Problem` `P` (`SectorGreen2`) with bilinear form `𝔟` (`CutIdent.bform`):

* `weak_of_strong_robin`: let `p ∈ V` have derivative `Dp` with `Dp(t) = Dp(L) + ∫_L^t (Wp − f)`
  for `t ≥ L` (i.e. `−p'' + Wp = f`), and the Robin condition `Dp(L) = θ'p(L)` with an arbitrary
  `θ'`. Then `𝔟(p, v) = ∫fv + (θ − θ')p(L)v(L)` for every `v ∈ V`.
* `memLp_kernel_row`: every kernel row `t ↦ G(η, t)` (`η ≥ L`) lies in `L²(dt)` on `(L, ∞)`.

For the native kernel `G_z` of `nativesectorv4:green` this gives (`native_green_solution`): if
`R` solves `−R'' + W_cR = s` in strong form with `R'(−Z) = θ'R(−Z)`, then for `η ≥ −Z`
`R(η) − ∫G_z(η, t)s(t)dt = ∫G_z(η, t)(W − W_c)(t)R(t)dt + (θ_c − θ')R(−Z)G_z(η, −Z)`.
This is the Green identity of `transv4:theorem`, Step 3, integrated against a source.
-/
import ThermoBlowup.GreenIdent2

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.GreenIdent

open SectorGreen SectorGreen.Robin CutIdent

section Weak

variable (P : Problem)

/-- The finite-interval identity behind `weak_of_strong_robin`. -/
theorem robin_ibp {p : P.S.H} {Dp f : ℝ → ℂ} {θ' : ℂ}
    (hflux : ∀ t, P.S.L ≤ t → Dp t = Dp P.S.L + ∫ r in P.S.L..t, (P.W r * rep p r - f r))
    (hloc : ∀ t, P.S.L ≤ t →
      IntervalIntegrable (fun r => P.W r * rep p r - f r) volume P.S.L t)
    (hrobin : Dp P.S.L = θ' * bv p) (v : P.S.H) {X : ℝ} (hX : P.S.L ≤ X) :
    (∫ r in P.S.L..X, Dp r * (dw v : ℝ → ℂ) r) +
        (∫ r in P.S.L..X, (P.W r * rep p r - f r) * rep v r) =
      Dp X * rep v X - θ' * (bv p * bv v) := by
  set L := P.S.L with hL
  set Dm : ℝ → ℂ := fun t => Dp L + ∫ r in L..t, (P.W r * rep p r - f r) with hDm
  have hDmc : ContinuousOn Dm (Icc L X) := by
    refine continuousOn_const.add ?_
    have := intervalIntegral.continuousOn_primitive_interval' (hloc X hX)
      (by rw [uIcc_of_le hX]; exact left_mem_Icc.mpr hX)
    rwa [uIcc_of_le hX] at this
  have hpr := prod_rule (m := Dm) (m' := fun r => P.W r * rep p r - f r) (G := rep v)
    (w := (dw v : ℝ → ℂ)) hX
    (fun r _ => by simp only [hDm, intervalIntegral.integral_same, add_zero])
    (fun r _ => by rw [rep_L]; rfl)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mp (hloc X hX))
    (integrableOn_dw (dw v) X) hDmc ((continuousOn_rep v).mono fun r hr => hr.1)
  have hrv : IntervalIntegrable (fun r => (P.W r * rep p r - f r) * rep v r) volume L X := by
    refine IntervalIntegrable.mul_continuousOn (hloc X hX) ?_
    rw [uIcc_of_le hX]; exact (continuousOn_rep v).mono fun r hr => hr.1
  have hd : IntervalIntegrable (fun r => Dm r * (dw v : ℝ → ℂ) r) volume L X :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr
      (integrableOn_dw (dw v) X)).continuousOn_mul (by rw [uIcc_of_le hX]; exact hDmc)
  have e : ∫ r in L..X, Dp r * (dw v : ℝ → ℂ) r = ∫ r in L..X, Dm r * (dw v : ℝ → ℂ) r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hX] at hr
    simp only [hflux r hr.1, hDm]
  rw [e]
  have s1 := intervalIntegral.integral_add hrv hd
  have hDmL : Dm L = Dp L := by simp only [hDm, intervalIntegral.integral_same, add_zero]
  have hDmX : Dp X = Dm X := by simp only [hDm]; exact hflux X hX
  have hrepL : rep v L = bv v := rep_L v
  linear_combination hpr - s1 - rep v L * hDmL - rep v L * hrobin -
    θ' * bv p * hrepL - rep v X * hDmX

/-- **The weak form with a Robin mismatch**: `−p'' + Wp = f`, `p'(L) = θ'p(L)` give
`𝔟(p, v) = ∫fv + (θ − θ')p(L)v(L)` for every `v ∈ V`. -/
theorem weak_of_strong_robin {p : P.S.H} (hpV : p ∈ P.S.V) {Dp f : ℝ → ℂ} {θ' : ℂ}
    (hD : (dw p : ℝ → ℂ) =ᵐ[P.S.μ₁] Dp)
    (hflux : ∀ t, P.S.L ≤ t → Dp t = Dp P.S.L + ∫ r in P.S.L..t, (P.W r * rep p r - f r))
    (hloc : ∀ t, P.S.L ≤ t →
      IntervalIntegrable (fun r => P.W r * rep p r - f r) volume P.S.L t)
    (hrobin : Dp P.S.L = θ' * bv p) (hf : MemLp f 2 P.S.μ₁) :
    ∀ v ∈ P.S.V, bform P p v = (∫ t, f t * (fn v : ℝ → ℂ) t ∂P.S.μ₁) +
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
  have hibp : ∀ X, L ≤ X → (∫ r in L..X, Dp r * (dw v : ℝ → ℂ) r) +
      (∫ r in L..X, P.W r * (rep p r * rep v r)) - (∫ r in L..X, f r * rep v r) +
        P.θ * (bv p * bv v) - (P.θ - θ') * (bv p * bv v) = Dp X * rep v X := by
    intro X hLX
    have h := robin_ibp P hflux hloc hrobin v hLX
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
  set c := (P.θ - θ') * (bv p * bv v) with hc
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
      (by positivity) (max X₁ L)
    have hXL : L ≤ X := (le_max_right X₁ L).trans hX1
    have h1 := hX₁ X ((le_max_left _ _).trans hX1)
    rw [dist_eq_norm, hibp X hXL] at h1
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

/-- **Kernel rows are square integrable**: `t ↦ G(η, t)` lies in `L²(dt)` on `(L, ∞)`. -/
theorem memLp_kernel_row {η : ℝ} (hη : P.S.L ≤ η) :
    MemLp (fun t => P.kernel η t) 2 P.S.μ₁ := by
  refine (memLp_fn_μ₁ (fn (conjH ((P.green η : P.S.V) : P.S.H)))).ae_eq ?_
  filter_upwards [μ₁_ac.ae_le (conjLp_ae (fn ((P.green η : P.S.V) : P.S.H))),
    fn_ae_rep (P.green η).2, ae_gt_L] with t h1 h2 h3
  simp only [conjH, fn_mk]
  rw [h1, h2, P.kernel_symm hη h3.le, Problem.kernel]

end Weak

/-- **The native Green identity for solutions** (proof of `transv4:theorem`, Step 3, integrated
against a source): if `R` solves `−R'' + W_cR = s` on `[−Z, ∞)` in strong form, with
`R ∈ L²(W₀dη)`, `R' ∈ L²`, `R'(−Z) = θ'R(−Z)`, `s ∈ L²` and `(W − W_c)R ∈ L²`, then for `η ≥ −Z`
`R(η) − ∫G_z(η, t)s(t)dt = ∫G_z(η, t)(W − W_c)(t)R(t)dt + (θ_c − θ')R(−Z)G_z(η, −Z)`. -/
theorem native_green_solution (N : Native) {Z : ℝ} {R DR Wc s : ℝ → ℂ} {θ' : ℂ}
    (hR2 : MemLp R 2 (N.robin Z).μ₂) (hDR2 : MemLp DR 2 (N.robin Z).μ₁)
    (hftc : ∀ t, -Z ≤ t → R t = R (-Z) + ∫ r in (-Z)..t, DR r)
    (hflux : ∀ t, -Z ≤ t → DR t = DR (-Z) + ∫ r in (-Z)..t, (Wc r * R r - s r))
    (hloc : ∀ t, -Z ≤ t → IntervalIntegrable (fun r => Wc r * R r - s r) volume (-Z) t)
    (hrobin : DR (-Z) = θ' * R (-Z)) (hs : MemLp s 2 (N.robin Z).μ₁)
    (hf : MemLp (fun t => (N.W t - Wc t) * R t) 2 (N.robin Z).μ₁) {η : ℝ} (hη : -Z ≤ η) :
    R η - ∫ t in Ioi (-Z), N.green Z η t * s t =
      (∫ t in Ioi (-Z), N.green Z η t * ((N.W t - Wc t) * R t)) +
        (N.θc - θ') * R (-Z) * N.green Z η (-Z) := by
  -- the element of the form domain
  set p : (N.robin Z).H := trip (hDR2.toLp _) (hR2.toLp _) (R (-Z)) with hp
  have hrep : ∀ t, -Z ≤ t → rep p t = R t := by
    intro t ht
    rw [rep, hp, dw_mk, bv_mk, intervalIntegral_congr_μ₁ hDR2.coeFn_toLp le_rfl ht]
    exact (hftc t ht).symm
  have hpV : p ∈ (N.robin Z).V := by
    refine mem_V_of_ae ?_
    have h1 : ((fn p : Lp ℂ 2 (N.robin Z).μ₂) : ℝ → ℂ) =ᵐ[(N.robin Z).μ₁] R := by
      rw [hp, fn_mk]; exact μ₁_ac.ae_le hR2.coeFn_toLp
    filter_upwards [h1, ae_gt_L (S := N.robin Z)] with t ht1 ht3
    rw [ht1, hrep t ht3.le]
  set f : ℝ → ℂ := fun t => s t + (N.W t - Wc t) * R t with hfd
  have hfL : MemLp f 2 (N.robin Z).μ₁ := hs.add hf
  have hint_eq : ∀ t, -Z ≤ t →
      ∫ r in (-Z)..t, ((N.prob Z).W r * rep p r - f r) = ∫ r in (-Z)..t, (Wc r * R r - s r) :=
    fun t ht => intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le ht] at hr
      rw [hrep r hr.1]
      show N.W r * R r - (s r + (N.W r - Wc r) * R r) = Wc r * R r - s r
      ring
  have hw := weak_of_strong_robin (N.prob Z) hpV (Dp := DR) (f := f) (θ' := θ')
    hDR2.coeFn_toLp
    (fun t ht => by
      show DR t = DR (-Z) + ∫ r in (-Z)..t, ((N.prob Z).W r * rep p r - f r)
      rw [hint_eq t ht]; exact hflux t ht)
    (fun t ht => by
      refine (hloc t ht).congr (fun r hr => ?_)
      rw [uIoc_of_le ht] at hr
      show Wc r * R r - s r = (N.prob Z).W r * rep p r - f r
      rw [hrep r hr.1.le]
      show Wc r * R r - s r = N.W r * R r - (s r + (N.W r - Wc r) * R r)
      ring)
    hrobin hfL
  have hk := kernel_rep_gen (N.prob Z) (p := p) (f := f)
    (c₁ := 0) (c₂ := ((N.prob Z).θ - θ') * @bv (N.prob Z).S p) (y₀ := (N.prob Z).S.L) le_rfl
    (fun v hv => by rw [hw v hv]; ring) hη hpV
  have hrep' : @rep (N.prob Z).S p η = R η := hrep η hη
  rw [hrep'] at hk
  have hbv : @bv (N.prob Z).S p = R (-Z) := rfl
  -- split `∫ G f = ∫ G s + ∫ G (W − W_c) R`
  have hrow := memLp_kernel_row (N.prob Z) hη
  have i1 : Integrable (fun t => (N.prob Z).kernel η t * s t) (N.prob Z).S.μ₁ :=
    hrow.integrable_mul hs
  have i2 : Integrable (fun t => (N.prob Z).kernel η t * ((N.W t - Wc t) * R t))
      (N.prob Z).S.μ₁ := hrow.integrable_mul hf
  have hsplit : ∫ t, (N.prob Z).kernel η t * f t ∂(N.prob Z).S.μ₁ =
      (∫ t, (N.prob Z).kernel η t * s t ∂(N.prob Z).S.μ₁) +
        ∫ t, (N.prob Z).kernel η t * ((N.W t - Wc t) * R t) ∂(N.prob Z).S.μ₁ := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hfd]; ring
  rw [hsplit] at hk
  change R η - ∫ t, (N.prob Z).kernel η t * s t ∂(N.prob Z).S.μ₁ =
    (∫ t, (N.prob Z).kernel η t * ((N.W t - Wc t) * R t) ∂(N.prob Z).S.μ₁) +
      ((N.prob Z).θ - θ') * R (-Z) * (N.prob Z).kernel η (N.prob Z).S.L
  rw [hk, hbv]
  ring

end ThermoBlowup.GreenIdent
