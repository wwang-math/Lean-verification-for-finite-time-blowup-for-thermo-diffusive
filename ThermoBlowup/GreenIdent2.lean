/-
# Task L (self-assigned), part 2: the exact Green identity for the native Robin kernel

**Theorem (`native_green_identity`).** Let `N` be the data of Theorem `nativesectorv4:green` and
`G_z = N.green Z` the Green kernel of `𝓕_z = −∂² + W` on `[−Z, ∞)` with the Robin condition
`u'(−Z) = θ_c u(−Z)`. Let `R` be a comparison column with a unit point source at `y > −Z`, given
in strong form: `R' = DR` with `R ∈ L²(W₀dη)`, `DR ∈ L²(dη)`, and

* `DR(t) = DR(−Z) + ∫_{−Z}^t W_c R` for `−Z ≤ t ≤ y`, the same minus `1` for `t > y`
  (i.e. `−R'' + W_c R = δ_y`),
* `DR(−Z) = θ'R(−Z)`,

for an arbitrary potential `W_c` and Robin coefficient `θ'`, with `(W − W_c)R ∈ L²`. Then for
every `η ≥ −Z`
`R(η) − G_z(η, y) = ∫_{−Z}^∞ G_z(η, t)(W(t) − W_c(t))R(t) dt + (θ_c − θ')R(−Z)G_z(η, −Z)`.

This is the Green identity of the proof of `transv4:theorem`, Step 3 ("Green's identity on
`(−Z, ∞)`"), which is used again in the proofs of `largeinterv4:lower` and
`sectorcoupledv4:reduction` ("the same Green identity as before"): with `R = R_0(·, y)`, the
limiting Green function `u_−(min)ϑ(max)` of `−∂² + q` (`W_c = q`,
`θ' = θ_0 = u_−'(−Z)/u_−(−Z)`), the two terms are the potential difference (`q_β − q` plus the
spectral and confining part) and the Robin difference (`θ_c − θ_0`) of the paper.
`native_green_identity_paper` states it in the paper's orientation.
-/
import ThermoBlowup.GreenIdent

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.GreenIdent

open SectorGreen SectorGreen.Robin CutIdent

/-- **The exact native Green identity** for a comparison column in strong form. -/
theorem native_green_identity (N : Native) {Z y : ℝ} (hy : -Z < y) {R DR Wc : ℝ → ℂ}
    {θ' : ℂ} (hR2 : MemLp R 2 (N.robin Z).μ₂) (hDR2 : MemLp DR 2 (N.robin Z).μ₁)
    (hftc : ∀ t, -Z ≤ t → R t = R (-Z) + ∫ r in (-Z)..t, DR r)
    (hflux1 : ∀ t ∈ Icc (-Z) y, DR t = DR (-Z) + ∫ r in (-Z)..t, Wc r * R r)
    (hflux2 : ∀ t, y < t → DR t = DR (-Z) + (∫ r in (-Z)..t, Wc r * R r) - 1)
    (hloc : ∀ t, -Z ≤ t → IntervalIntegrable (fun r => Wc r * R r) volume (-Z) t)
    (hrobin : DR (-Z) = θ' * R (-Z))
    (hf : MemLp (fun t => (N.W t - Wc t) * R t) 2 (N.robin Z).μ₁) {η : ℝ} (hη : -Z ≤ η) :
    R η - N.green Z η y = (∫ t in Ioi (-Z), N.green Z η t * ((N.W t - Wc t) * R t)) +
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
  -- the strong form in the language of `N.prob Z`
  have hint_eq : ∀ t, -Z ≤ t → ∫ r in (-Z)..t, ((N.prob Z).W r * rep p r - (N.W r - Wc r) * R r) =
      ∫ r in (-Z)..t, Wc r * R r := fun t ht =>
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le ht] at hr
      rw [hrep r hr.1]
      show N.W r * R r - (N.W r - Wc r) * R r = Wc r * R r
      ring
  have hw := weak_of_strong_jump (N.prob Z) hpV (Dp := DR) (f := fun t => (N.W t - Wc t) * R t)
    hy (θ' := θ') hDR2.coeFn_toLp
    (fun t ht => by
      show DR t = DR (-Z) + ∫ r in (-Z)..t, ((N.prob Z).W r * rep p r - (N.W r - Wc r) * R r)
      rw [hint_eq t ht.1]; exact hflux1 t ht)
    (fun t ht => by
      show DR t = DR (-Z) + (∫ r in (-Z)..t, ((N.prob Z).W r * rep p r - (N.W r - Wc r) * R r)) - 1
      rw [hint_eq t (by linarith)]; exact hflux2 t ht)
    (fun t ht => by
      refine (hloc t ht).congr (fun r hr => ?_)
      rw [uIoc_of_le ht] at hr
      show Wc r * R r = (N.prob Z).W r * rep p r - (N.W r - Wc r) * R r
      rw [hrep r hr.1.le]
      show Wc r * R r = N.W r * R r - (N.W r - Wc r) * R r
      ring)
    hrobin hf
  have hk := kernel_rep_gen (N.prob Z) (p := p) (f := fun t => (N.W t - Wc t) * R t)
    (c₁ := 1) (c₂ := ((N.prob Z).θ - θ') * @bv (N.prob Z).S p) (y₀ := y) hy.le
    (fun v hv => by rw [hw v hv]; ring) hη hpV
  have hrep' : @rep (N.prob Z).S p η = R η := hrep η hη
  rw [hrep'] at hk
  have hbv : @bv (N.prob Z).S p = R (-Z) := rfl
  change R η - (N.prob Z).kernel η y =
    (∫ t, (N.prob Z).kernel η t * ((N.W t - Wc t) * R t) ∂(N.prob Z).S.μ₁) +
      ((N.prob Z).θ - θ') * R (-Z) * (N.prob Z).kernel η (N.prob Z).S.L
  rw [hk, hbv]
  ring

/-- **The native Green identity in the paper's orientation** (proof of `transv4:theorem`, Step 3):
`G_z(η, y) − R(η) = (θ' − θ_c)G_z(η, −Z)R(−Z) − ∫_{−Z}^∞ G_z(η, t)(W(t) − W_c(t))R(t) dt`.
With `R = R_0(·, y)`, `W_c = q` and `θ' = θ_0` this is the displayed identity
`G_β(x, y) − R_0(x, y) = (θ_0 − θ_c)G_β(x, −Z)R_0(−Z, y) − ∫G_β(x, t)(Q_β(t) − q(t))R_0(t, y)dt`. -/
theorem native_green_identity_paper (N : Native) {Z y : ℝ} (hy : -Z < y) {R DR Wc : ℝ → ℂ}
    {θ' : ℂ} (hR2 : MemLp R 2 (N.robin Z).μ₂) (hDR2 : MemLp DR 2 (N.robin Z).μ₁)
    (hftc : ∀ t, -Z ≤ t → R t = R (-Z) + ∫ r in (-Z)..t, DR r)
    (hflux1 : ∀ t ∈ Icc (-Z) y, DR t = DR (-Z) + ∫ r in (-Z)..t, Wc r * R r)
    (hflux2 : ∀ t, y < t → DR t = DR (-Z) + (∫ r in (-Z)..t, Wc r * R r) - 1)
    (hloc : ∀ t, -Z ≤ t → IntervalIntegrable (fun r => Wc r * R r) volume (-Z) t)
    (hrobin : DR (-Z) = θ' * R (-Z))
    (hf : MemLp (fun t => (N.W t - Wc t) * R t) 2 (N.robin Z).μ₁) {η : ℝ} (hη : -Z ≤ η) :
    N.green Z η y - R η = (θ' - N.θc) * N.green Z η (-Z) * R (-Z) -
      ∫ t in Ioi (-Z), N.green Z η t * ((N.W t - Wc t) * R t) := by
  have h := native_green_identity N hy hR2 hDR2 hftc hflux1 hflux2 hloc hrobin hf hη
  linear_combination -h

end ThermoBlowup.GreenIdent
