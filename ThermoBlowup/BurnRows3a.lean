/-
Copyright (c) 2026. All rights reserved.

# Track B — Step-by-step analytical engine for `prelowv4:theorem` (and `preinterv4:pin`)

Self-contained building blocks used in `BurnRows3.lean` (Theorem `prelowv4:theorem`) and
reused in `BurnRows6.lean` (`preinterv4:pin`, `preinterv4:transition`):

1. **Global conjugated point bounds & exact resolvent transfer** (`Section 1`):
   * `conjRep_le_of_norm_form`: pointwise bound for `conjRep ha u x` and `ouRep ha u x` from
     `‖u‖` and `formNormSq ha u` via `conjRep_pow_four_le_form`.
   * `scalar_conjRep_bounds`: global `O(a^{-3/4})` conjugated row bounds for `Γ z`, `Φ z`,
     and `𝒦 z = Γ z (1 - E Φ z) = B_z Φ z` on the low annulus.
   * `resolvent_transfer_Phi`, `resolvent_transfer_K`: the exact operator identities transferring
     the reaction columns `Φ z √r` and `𝒦 z √r` from a single fixed real point `z₀ = (1/64) a`
     to any `z` in the low annulus.
   * `coupled_res_classical`: classical `C²` ODEs on `(0, ∞)` for `(ouRep ha U.1, ouRep ha U.2)`
     when `z • U - 𝓛 U = g` with continuous representatives `(gu, gv)` on `[0, ∞)`.

2. **Elementary ODE derivative bounds, Kato hot barrier, and remote tail IBP** (`Section 2`):
   * `ode_deriv_bound_on_interval`: length-`L` interior derivative bound for `C²` complex
     solutions of `|y''| ≤ A|y'| + B` when `A L ≤ 1/2`.
   * `ode_weighted_endpoint_deriv`: two-step weighted integration at an endpoint of a physical
     interval `[x₁, x₂] ⊆ [1/2, 3/2]` of length `L ≤ 1/(4a)` for `d y'' - a x y' = F`.
   * `hot_kato_barrier`: comparison on `[s, 3]` via `complex_interval_comparison` with
     `Ω(x) = M_b (e^{-γ P (x - s)} + e^{-γ P (3 - x)}) + M_s`.
   * `quinticCutoff` & `remote_hot_tail_ibp`: explicit `C²` cutoff on `[7/4, 2]` and direct
     integration by parts on `[7/4, R]` (`R → ∞`) giving `prelowv4:remote-tail`.

3. **Inner strip constant sum, Wronskian, and reduction of order** (`Section 3`):
   * `inner_constant_sum`: integrating `d''` on `[-Z, Z]` from `-Z`.
   * `inner_wronskian_d0`: Wronskian identity with `ϑ' = fundY1` removing `d₀`.
   * `inner_reduction_of_order`: exact two-sided reduction of order with `h = thw = -ϑ' > 0`
     on `[-Z, 0]` and `[0, Z]`.
-/
import ThermoBlowup.BurnRows2
import ThermoBlowup.ComplexComparison
import ThermoBlowup.FuelClassical
import ThermoBlowup.CentralPinLimit
import ThermoBlowup.RelFinal
import ThermoBlowup.CPCold
import ThermoBlowup.FLAnnulusRatio

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.BurnRows

open ThermoBlowup.AgmonScalar

/-! ### Section 1: Global conjugated rows, resolvent transfer, and classical ODEs -/

section GlobalAndTransfer

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Pointwise bound on `conjRep` from `‖u‖ ≤ A` and `formNormSq ha u ≤ D`. -/
lemma conjRep_le_of_norm_form (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha)
    {A D : ℝ} (_hA : 0 ≤ A) (_hD : 0 ≤ D) (hAn : ‖u‖ ≤ A) (hDn : formNormSq ha u ≤ D)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep ha u x‖ ≤ Real.sqrt (Real.sqrt (4 * A ^ 2 * (D + a / 2 * A ^ 2))) := by
  have hp := conjRep_pow_four_le_form ha hu hx
  have hA2 : ‖u‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAn 2
  have h4 : (‖conjRep ha u x‖ ^ 2) ^ 2 ≤ 4 * A ^ 2 * (D + a / 2 * A ^ 2) := by
    calc (‖conjRep ha u x‖ ^ 2) ^ 2 = ‖conjRep ha u x‖ ^ 4 := by ring
      _ ≤ 4 * ‖u‖ ^ 2 * (formNormSq ha u + a / 2 * ‖u‖ ^ 2) := hp
      _ ≤ 4 * A ^ 2 * (D + a / 2 * A ^ 2) := by
          have := formNormSq_nonneg' ha u
          gcongr
  exact Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le h4)

/-- Converting a `conjRep` bound to an `ouRep` bound:
`‖ouRep ha u x‖ = exp (a x² / 4) * ‖conjRep ha u x‖`. -/
lemma norm_ouRep_eq_exp_mul_conjRep (ha : 0 < a) (u : 𝓗) (x : ℝ) :
    ‖ouRep ha u x‖ = Real.exp (a * x ^ 2 / 4) * ‖conjRep ha u x‖ := by
  unfold conjRep
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc,
    ← Real.exp_add, show a * x ^ 2 / 4 + -(a * x ^ 2) / 4 = 0 by ring, Real.exp_zero, one_mul]

/-- Exact Gaussian undo factor on `[0, 1 + c / a]`:
if `0 ≤ x ≤ 1 + c / a` with `0 ≤ c` and `1 ≤ a`, then
`exp (a x² / 4) ≤ exp (c / 2 + c² / 4) * exp (a / 4)`. -/
lemma exp_quarter_le_on_phys {a c x : ℝ} (ha1 : 1 ≤ a) (_hc : 0 ≤ c) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 + c / a) :
    Real.exp (a * x ^ 2 / 4) ≤ Real.exp (c / 2 + c ^ 2 / 4) * Real.exp (a / 4) := by
  have ha0 : 0 < a := by linarith
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : x ^ 2 ≤ (1 + c / a) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have hc2 : c ^ 2 / a ≤ c ^ 2 := div_le_self (sq_nonneg c) ha1
  have e : a * (1 + c / a) ^ 2 / 4 = a / 4 + c / 2 + c ^ 2 / (4 * a) := by
    field_simp; ring
  have h1 : a * x ^ 2 / 4 ≤ a * (1 + c / a) ^ 2 / 4 := by gcongr
  have h2 : c ^ 2 / (4 * a) ≤ c ^ 2 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg c]
  linarith

/-- Global conjugated point bounds for `Γ z`, `Φ z`, and `𝒦 z = Γ z (1 - E Φ z)` at any point
`z` with `-(a / 8) ≤ z.re`, `δ * a ≤ ‖z‖ ≤ B * a`, and `‖Φ z‖ ≤ Nφ / a`. -/
lemma scalar_conjRep_bounds (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a)
    {ν δ B Nφ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hδ : 0 < δ) (hB : 0 < B) (hNφ : 0 ≤ Nφ)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hz8 : -(a / 8) ≤ z.re) (hzδ : δ * a ≤ ‖z‖) (hzB : ‖z‖ ≤ B * a)
    (hΦn : ‖Φ z‖ ≤ Nφ / a) :
    let 𝒦 := (Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z))
    let Dφ := 2 * (Nφ + (B + 2) * Nφ ^ 2)
    let CΓ := Real.sqrt (Real.sqrt (16 / δ ^ 3 + 32 / δ ^ 4))
    let CΦ := Real.sqrt (Real.sqrt (4 * Nφ ^ 2 * (Dφ + Nφ ^ 2 / 2)))
    let CK := Real.sqrt (Real.sqrt (4 * ((9 + 6 / δ) * Nφ) ^ 2 *
      (16 * Dφ + ((9 + 6 / δ) * Nφ) ^ 2 / 2)))
    (∀ g : 𝓗, Γ z g ∈ formDomain ha ∧ Φ z g ∈ formDomain ha ∧ 𝒦 g ∈ formDomain ha) ∧
    (∀ g : 𝓗, ∀ x ≥ 0,
      ‖conjRep ha (Γ z g) x‖ ≤ CΓ * a ^ (-(3 / 4 : ℝ)) * ‖g‖ ∧
      ‖conjRep ha (Φ z g) x‖ ≤ CΦ * a ^ (-(3 / 4 : ℝ)) * ‖g‖ ∧
      ‖conjRep ha (𝒦 g) x‖ ≤ CK * a ^ (-(3 / 4 : ℝ)) * ‖g‖) := by
  intro 𝒦 Dφ CΓ CΦ CK
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzδ
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzn
  have hμa : Pr.μ ≤ a := by linarith
  obtain ⟨_, _, _, _, hBnorm, hBform⟩ := framev4_lemma (z := z) (ν := ν) (μ := Pr.μ) ha
    hδ hν1 hν2.le hμ0 hμa hz8 hzδ
  set Bz := frameB ha hz8 hz0 ν Pr.μ with hBzd
  have hΓeq : Γ z = freeResolvent ha hz8 hz0 := resolvent_eq_freeResolvent ha HΓ hzΓ hz8 hz0
  have hKeq : ∀ g, 𝒦 g = Bz (Φ z g) := fun g => by
    show Γ z (g - Pr.ME.op (Φ z g)) = Bz (Φ z g)
    rw [hΓeq]
    exact bracket_frame Pr ha hν1 hν2.le hz8 hz0 (Φ z) (HΦ.mem z hzΦ) (HΦ.right z hzΦ) g
  have hΓf : ∀ g, Γ z g ∈ formDomain ha := fun g =>
    mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ g⟩
  have hΦf : ∀ g, Φ z g ∈ formDomain ha := fun g =>
    mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ g⟩
  have h𝒦f : ∀ g, 𝒦 g ∈ formDomain ha := fun g => by
    rw [hKeq g]; exact (hBform _ (hΦf g)).1
  -- Form bound for `Φ z g`: `formNormSq ha (Φ z g) ≤ Dφ / a * ‖g‖²`
  have hΦD : ∀ g : 𝓗, formNormSq ha (Φ z g) ≤ (Dφ / a) * ‖g‖ ^ 2 := by
    intro g
    set u : ouDomain ha := ⟨Φ z g, HΦ.mem z hzΦ g⟩
    have heq : z • (u : 𝓗) - commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u = g :=
      HΦ.right z hzΦ g
    have hre := re_inner_neg_le_of_resolvent heq
    have hen := fuel_energy_le ha hν1 hν2.le Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ u hre
    have hEint_nn : 0 ≤ ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha (u : 𝓗) x‖ ^ 2 ∂(ouMeasure a) :=
      integral_nonneg fun x => by
        have h1 : Pr.μ - Pr.Vm.f x = Pr.E x := by show Pr.μ - (Pr.μ - Pr.E x) = Pr.E x; ring
        rw [h1]; exact mul_nonneg (Pr.hE0 x) (sq_nonneg _)
    have hun : ‖(u : 𝓗)‖ ≤ (Nφ / a) * ‖g‖ :=
      ((Φ z).le_opNorm g).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg g))
    have hre_z : |z.re| ≤ B * a := (Complex.abs_re_le_norm z).trans hzB
    have hcoeff : |z.re| + (1 - ν) * a / 2 + Pr.μ ≤ (B + 2) * a := by
      have : (1 - ν) * a / 2 ≤ a := by nlinarith
      linarith
    have hun2 : ‖(u : 𝓗)‖ ^ 2 ≤ (Nφ / a) ^ 2 * ‖g‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hun 2
      rwa [mul_pow] at this
    have h1 : ν * formNormSq ha (u : 𝓗) ≤ (Nφ / a) * ‖g‖ ^ 2 + ((B + 2) * a) * ((Nφ / a) ^ 2 * ‖g‖ ^ 2) := by
      have hug : ‖(u : 𝓗)‖ * ‖g‖ ≤ (Nφ / a) * ‖g‖ ^ 2 := by
        calc ‖(u : 𝓗)‖ * ‖g‖ ≤ ((Nφ / a) * ‖g‖) * ‖g‖ :=
              mul_le_mul_of_nonneg_right hun (norm_nonneg g)
          _ = (Nφ / a) * ‖g‖ ^ 2 := by ring
      have hterm2 : (|z.re| + (1 - ν) * a / 2 + Pr.μ) * ‖(u : 𝓗)‖ ^ 2 ≤
          ((B + 2) * a) * ((Nφ / a) ^ 2 * ‖g‖ ^ 2) :=
        mul_le_mul hcoeff hun2 (sq_nonneg _) (by positivity)
      linarith
    have h2 : (Nφ / a) * ‖g‖ ^ 2 + ((B + 2) * a) * ((Nφ / a) ^ 2 * ‖g‖ ^ 2) =
        (Nφ + (B + 2) * Nφ ^ 2) / a * ‖g‖ ^ 2 := by
      field_simp
    have hDnn := formNormSq_nonneg' ha (u : 𝓗)
    have hhalf : (1 / 2 : ℝ) * formNormSq ha (u : 𝓗) ≤ ν * formNormSq ha (u : 𝓗) :=
      mul_le_mul_of_nonneg_right hν1 hDnn
    have : formNormSq ha (u : 𝓗) ≤ 2 * ((Nφ + (B + 2) * Nφ ^ 2) / a * ‖g‖ ^ 2) := by
      linarith [h1, h2, hhalf]
    calc formNormSq ha (Φ z g) ≤ 2 * ((Nφ + (B + 2) * Nφ ^ 2) / a * ‖g‖ ^ 2) := this
      _ = (Dφ / a) * ‖g‖ ^ 2 := by simp only [Dφ]; ring
  -- Useful power identity: `√(√(c / a³)) = √(√c) * a^{-(3/4)}`
  have hpow34 : ∀ c : ℝ, 0 ≤ c →
      Real.sqrt (Real.sqrt (c / a ^ 3)) = Real.sqrt (Real.sqrt c) * a ^ (-(3 / 4 : ℝ)) := by
    intro c hc
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_div' _ (by positivity), div_eq_mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show a ^ 3 = a ^ (3 : ℝ) by norm_cast, ← Real.rpow_mul ha.le,
      ← Real.rpow_neg ha.le]
    congr 1; norm_num
  have hDφ0 : 0 ≤ Dφ := by simp only [Dφ]; positivity
  refine ⟨fun g => ⟨hΓf g, hΦf g, h𝒦f g⟩, fun g x hx => ⟨?_, ?_, ?_⟩⟩
  · -- `Γ z g`
    obtain ⟨k, hk4, hkg⟩ := freeResolvent_kernel_row ha hz8 hz0 hx
    rw [← hΓeq] at hkg
    have hinv : 1 / ‖z‖ ≤ 1 / (δ * a) := div_le_div_of_nonneg_left zero_le_one (by positivity) hzδ
    have hk_le : 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ≤ (16 / δ ^ 3 + 32 / δ ^ 4) / a ^ 3 := by
      have h3 : (1 / ‖z‖) ^ 3 ≤ (1 / (δ * a)) ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3
      have h4 : (1 / ‖z‖) ^ 4 ≤ (1 / (δ * a)) ^ 4 := pow_le_pow_left₀ (by positivity) hinv 4
      calc 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4
          = 16 * (1 / ‖z‖) ^ 3 + 32 * a * (1 / ‖z‖) ^ 4 := by field_simp
        _ ≤ 16 * (1 / (δ * a)) ^ 3 + 32 * a * (1 / (δ * a)) ^ 4 := by gcongr
        _ = (16 / δ ^ 3 + 32 / δ ^ 4) / a ^ 3 := by field_simp
    have hkn : ‖k‖ ≤ CΓ * a ^ (-(3 / 4 : ℝ)) := by
      have h1 : (‖k‖ ^ 2) ^ 2 ≤ (16 / δ ^ 3 + 32 / δ ^ 4) / a ^ 3 := by
        rw [← pow_mul]; exact hk4.trans hk_le
      have h2 := Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le h1)
      rwa [hpow34 _ (by positivity)] at h2
    rw [hkg]
    exact (norm_inner_le_norm k g).trans (mul_le_mul_of_nonneg_right hkn (norm_nonneg g))
  · -- `Φ z g`
    have h1 := conjRep_le_of_norm_form ha (hΦf g) (A := Nφ / a * ‖g‖) (D := Dφ / a * ‖g‖ ^ 2)
      (by positivity) (by positivity)
      (((Φ z).le_opNorm g).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg g)))
      (hΦD g) hx
    have e : 4 * (Nφ / a * ‖g‖) ^ 2 * (Dφ / a * ‖g‖ ^ 2 + a / 2 * (Nφ / a * ‖g‖) ^ 2) =
        (4 * Nφ ^ 2 * (Dφ + Nφ ^ 2 / 2) / a ^ 3) * (‖g‖ ^ 2) ^ 2 := by
      field_simp
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg ‖g‖),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg g),
      hpow34 _ (by positivity)] at h1
    exact h1
  · -- `𝒦 g = Bz (Φ z g)`
    set NK : ℝ := (9 + 6 / δ) * Nφ with hNKd
    have hNK0 : 0 ≤ NK := by rw [hNKd]; positivity
    have hKn : ‖𝒦 g‖ ≤ (NK / a) * ‖g‖ := by
      rw [hKeq g]
      have h1 := (Bz.le_opNorm (Φ z g)).trans (mul_le_mul_of_nonneg_right hBnorm (norm_nonneg _))
      have h2 := ((Φ z).le_opNorm g).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg g))
      calc ‖Bz (Φ z g)‖ ≤ (9 + 6 / δ) * ‖Φ z g‖ := h1
        _ ≤ (9 + 6 / δ) * (Nφ / a * ‖g‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = NK / a * ‖g‖ := by rw [hNKd]; ring
    have hKD : formNormSq ha (𝒦 g) ≤ (16 * Dφ / a) * ‖g‖ ^ 2 := by
      rw [hKeq g]
      refine (hBform _ (hΦf g)).2.trans ?_
      have := hΦD g
      calc 16 * formNormSq ha (Φ z g) ≤ 16 * (Dφ / a * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left this (by norm_num)
        _ = 16 * Dφ / a * ‖g‖ ^ 2 := by ring
    have h1 := conjRep_le_of_norm_form ha (h𝒦f g) (A := NK / a * ‖g‖)
      (D := 16 * Dφ / a * ‖g‖ ^ 2) (by positivity) (by positivity) hKn hKD hx
    have e : 4 * (NK / a * ‖g‖) ^ 2 * (16 * Dφ / a * ‖g‖ ^ 2 + a / 2 * (NK / a * ‖g‖) ^ 2) =
        (4 * NK ^ 2 * (16 * Dφ + NK ^ 2 / 2) / a ^ 3) * (‖g‖ ^ 2) ^ 2 := by
      field_simp
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg ‖g‖),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg g),
      hpow34 _ (by positivity)] at h1
    exact h1

/-- Exact first resolvent identity for `Φ`: `Φ z = Φ z₀ + (z₀ - z) • (Φ z).comp (Φ z₀)`. -/
lemma resolvent_transfer_Phi (Pr : CoupledProfile) (ha : 0 < a) {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm)
      (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z z₀ : ℂ} (hz : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hz₀ : z₀ ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) :
    Φ z = Φ z₀ + (z₀ - z) • (Φ z).comp (Φ z₀) := by
  apply ContinuousLinearMap.ext; intro g
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply]
  have hm : Φ z₀ g ∈ ouDomain ha := HΦ.mem z₀ hz₀ g
  have h1 := HΦ.right z₀ hz₀ g
  have h2 := HΦ.left z hz ⟨Φ z₀ g, hm⟩
  have h3 : z • Φ z₀ g - commonLin ha hν1 hν2 Pr.Vm ⟨Φ z₀ g, hm⟩ = g + (z - z₀) • Φ z₀ g := by
    rw [sub_smul]; linear_combination (norm := module) h1
  rw [h3, map_add, map_smul] at h2
  have h4 : (z₀ - z) • Φ z (Φ z₀ g) = -((z - z₀) • Φ z (Φ z₀ g)) := by
    rw [← neg_smul, neg_sub]
  rw [h4]
  linear_combination (norm := module) h2

/-- Exact bracket transfer identity:
`𝒦 z = 𝒦 z₀ + (z₀ - z) • (Γ z).comp (𝒦 z₀) - (z₀ - z) • (Γ z - 𝒦 z).comp (Φ z₀)`
where `𝒦 w = Γ w ∘ (1 - E Φ w)`. -/
lemma resolvent_transfer_K (Pr : CoupledProfile) (ha : 0 < a) {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm)
      (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z z₀ : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hz₀Γ : z₀ ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hz₀Φ : z₀ ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) :
    let 𝒦 := fun w => (Γ w).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ w))
    𝒦 z = 𝒦 z₀ + (z₀ - z) • (Γ z).comp (𝒦 z₀) -
      (z₀ - z) • (Γ z - 𝒦 z).comp (Φ z₀) := by
  intro 𝒦
  have hΓid : Γ z = Γ z₀ + (z₀ - z) • (Γ z).comp (Γ z₀) := by
    apply ContinuousLinearMap.ext; intro g
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply]
    have hm : Γ z₀ g ∈ ouDomain ha := HΓ.mem z₀ hz₀Γ g
    have h1 := HΓ.right z₀ hz₀Γ g
    have h2 := HΓ.left z hzΓ ⟨Γ z₀ g, hm⟩
    have h3 : z • Γ z₀ g - ouGenLin ha ⟨Γ z₀ g, hm⟩ = g + (z - z₀) • Γ z₀ g := by
      rw [sub_smul]; linear_combination (norm := module) h1
    rw [h3, map_add, map_smul] at h2
    have h4 : (z₀ - z) • Γ z (Γ z₀ g) = -((z - z₀) • Γ z (Γ z₀ g)) := by
      rw [← neg_smul, neg_sub]
    rw [h4]
    linear_combination (norm := module) h2
  have hΦid := resolvent_transfer_Phi Pr ha hν1 hν2 HΦ hzΦ hz₀Φ
  apply ContinuousLinearMap.ext; intro g
  simp only [𝒦, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self]
  have hE : Γ z (Φ z₀ g) - Γ z (Φ z₀ g - Pr.ME.op (Φ z (Φ z₀ g))) =
      Γ z (Pr.ME.op (Φ z (Φ z₀ g))) := by
    rw [map_sub, sub_sub_cancel]
  rw [hE]
  have h1 : Φ z g = Φ z₀ g + (z₀ - z) • Φ z (Φ z₀ g) := by
    have := congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T g) hΦid
    simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply] using this
  have h2 : Γ z (g - Pr.ME.op (Φ z₀ g)) =
      Γ z₀ (g - Pr.ME.op (Φ z₀ g)) + (z₀ - z) • Γ z (Γ z₀ (g - Pr.ME.op (Φ z₀ g))) := by
    have := congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T (g - Pr.ME.op (Φ z₀ g))) hΓid
    simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply] using this
  rw [h1, map_add, map_smul, sub_add_eq_sub_sub, map_sub, map_smul, h2]

/-- Classical `C²` ODEs for the coupled resolvent solution `U = (u, v) ∈ D(𝓛)` solving
`z • U - 𝓛 U = g` with continuous representatives `(gu, gv)` on `[0, ∞)` and continuous
`Pr.E, Pr.F`:
* `ouRep ha U.1` has derivative `ouRepD ha U.1` and
  `ν u'' = a x u' + (z - μ + E) u + F v - gu` on `(0, ∞)`,
* `ouRep ha U.2` has derivative `ouRepD ha U.2` and
  `v'' = a x v' + z v - ν⁻¹ E u - ν⁻¹ F v - gv` on `(0, ∞)`. -/
theorem coupled_res_classical (Pr : CoupledProfile) (ha : 0 < a) {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν)
    (hEc : Continuous Pr.E) (hFc : Continuous Pr.F)
    (U : (ouDomain ha).prod (ouDomain ha)) {z : ℂ} {g : 𝓗 × 𝓗}
    (hU : z • (U : 𝓗 × 𝓗) - coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U = g)
    {gu gv : ℝ → ℂ} (hguc : ContinuousOn gu (Ici 0)) (hgvc : ContinuousOn gv (Ici 0))
    (hgu_ae : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu) (hgv_ae : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv) :
    let u := ouRep ha (U : 𝓗 × 𝓗).1
    let u' := ouRepD ha (U : 𝓗 × 𝓗).1
    let v := ouRep ha (U : 𝓗 × 𝓗).2
    let v' := ouRepD ha (U : 𝓗 × 𝓗).2
    (∀ x > 0, HasDerivAt u (u' x) x) ∧
    (∀ x > 0, HasDerivAt v (v' x) x) ∧
    (∀ x > 0, HasDerivAt u' ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u' x +
      (z - (Pr.μ : ℂ) + (Pr.E x : ℂ)) * u x + (Pr.F x : ℂ) * v x - gu x)) x) ∧
    (∀ x > 0, HasDerivAt v' (((a * x : ℝ) : ℂ) * v' x +
      z * v x - ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * u x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * v x - gv x) x) := by
  intro u u' v v'
  set U1 : ouDomain ha := ⟨(U : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp U.2).1⟩
  set U2 : ouDomain ha := ⟨(U : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp U.2).2⟩
  have hf1 := mem_formDomain_of_ouDomain ha U1
  have hf2 := mem_formDomain_of_ouDomain ha U2
  have h1 := congrArg Prod.fst hU
  have h2 := congrArg Prod.snd hU
  simp only [coupledOp, blockOp, couplingOp_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h1 h2
  have hT1 : commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound U1 =
      z • (U1 : 𝓗) - Pr.Bm.op (U2 : 𝓗) - g.1 := by
    rw [← h1]; abel
  have hT2 : ouGen ha U2 = z • (U2 : 𝓗) - (Pr.Cm hν0).op (U1 : 𝓗) - (Pr.Rm hν0).op (U2 : 𝓗) - g.2 := by
    rw [← h2]; abel
  have hVmc : Continuous Pr.Vm.f := continuous_const.sub hEc
  have hBmc : Continuous Pr.Bm.f := hFc.neg
  have hCmc : Continuous (Pr.Cm hν0).f := continuous_const.mul hEc
  have hRmc : Continuous (Pr.Rm hν0).f := continuous_const.mul hFc
  have hae1 : (commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound U1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun t => z * u t + (Pr.F t : ℂ) * v t - gu t := by
    rw [hT1]
    filter_upwards [Lp.coeFn_sub (z • (U1 : 𝓗) - Pr.Bm.op (U2 : 𝓗)) g.1,
      Lp.coeFn_sub (z • (U1 : 𝓗)) (Pr.Bm.op (U2 : 𝓗)), Lp.coeFn_smul z (U1 : 𝓗),
      Pr.Bm.op_ae (U2 : 𝓗), hgu_ae, (ouRep_spec ha hf1).2.1, (ouRep_spec ha hf2).2.1] with
      t e1 e2 e3 e4 e5 e6 e7
    rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, e5, e6, e7, smul_eq_mul]
    show z * u t - ((-Pr.F t : ℝ) : ℂ) * v t - gu t = z * u t + (Pr.F t : ℂ) * v t - gu t
    push_cast; ring
  have hae2 : (ouGen ha U2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun t => z * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t - ((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t - gv t := by
    rw [hT2]
    filter_upwards [Lp.coeFn_sub (z • (U2 : 𝓗) - (Pr.Cm hν0).op (U1 : 𝓗) - (Pr.Rm hν0).op (U2 : 𝓗)) g.2,
      Lp.coeFn_sub (z • (U2 : 𝓗) - (Pr.Cm hν0).op (U1 : 𝓗)) ((Pr.Rm hν0).op (U2 : 𝓗)),
      Lp.coeFn_sub (z • (U2 : 𝓗)) ((Pr.Cm hν0).op (U1 : 𝓗)), Lp.coeFn_smul z (U2 : 𝓗),
      (Pr.Cm hν0).op_ae (U1 : 𝓗), (Pr.Rm hν0).op_ae (U2 : 𝓗), hgv_ae,
      (ouRep_spec ha hf1).2.1, (ouRep_spec ha hf2).2.1] with
      t e1 e2 e3 e4 e5 e6 e7 e8 e9
    rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.sub_apply, e4, Pi.smul_apply, e5, e6, e7, e8, e9,
      smul_eq_mul]
    rfl
  have hc1 : ContinuousOn (fun t => z * u t + (Pr.F t : ℂ) * v t - gu t) (Ici 0) :=
    ((continuousOn_const.mul (ouRep_spec ha hf1).1).add
      ((Complex.continuous_ofReal.comp hFc).continuousOn.mul (ouRep_spec ha hf2).1)).sub hguc
  have hc2 : ContinuousOn (fun t => z * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t -
      ((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t - gv t) (Ici 0) :=
    (((continuousOn_const.mul (ouRep_spec ha hf2).1).sub
      ((Complex.continuous_ofReal.comp hCmc).continuousOn.mul (ouRep_spec ha hf1).1)).sub
      ((Complex.continuous_ofReal.comp hRmc).continuousOn.mul (ouRep_spec ha hf2).1)).sub hgvc
  refine ⟨fun x hx => (ouRep_domain ha U1).2.2.1 x hx, fun x hx => (ouRep_domain ha U2).2.2.1 x hx,
    fun x hx => ?_, fun x hx => ?_⟩
  · refine (commonOp_classical_ae ha hν1 hν2.le Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound hVmc U1 hc1
      hae1 hx).congr_deriv ?_
    show (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u' x + (z * u x + (Pr.F x : ℂ) * v x - gu x) -
      ((Pr.μ - Pr.E x : ℝ) : ℂ) * u x) = _
    push_cast; ring
  · refine (ouGen_classical ha U2 hc2 hae2 hx).congr_deriv ?_
    ring

/-- Classical `C²` ODE for a scalar fuel resolvent solution `u = Φ z g` with continuous
representative `G₀` on `[0, ∞)`. -/
theorem fuel_res_classical (Pr : CoupledProfile) (ha : 0 < a) {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hEc : Continuous Pr.E)
    (u : ouDomain ha) {z : ℂ} {g : 𝓗}
    (hu : z • (u : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u = g)
    {G₀ : ℝ → ℂ} (hGc : ContinuousOn G₀ (Ici 0)) (hG_ae : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) :
    (∀ x > 0, HasDerivAt (ouRep ha (u : 𝓗)) (ouRepD ha (u : 𝓗) x) x) ∧
    (∀ x > 0, HasDerivAt (ouRepD ha (u : 𝓗)) ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha (u : 𝓗) x +
      (z - (Pr.μ : ℂ) + (Pr.E x : ℂ)) * ouRep ha (u : 𝓗) x - G₀ x)) x) := by
  have hf := mem_formDomain_of_ouDomain ha u
  have hT : commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u = z • (u : 𝓗) - g := by
    rw [← hu]; abel
  have hVmc : Continuous Pr.Vm.f := continuous_const.sub hEc
  have hae : (commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun t => z * ouRep ha (u : 𝓗) t - G₀ t := by
    rw [hT]
    filter_upwards [Lp.coeFn_sub (z • (u : 𝓗)) g, Lp.coeFn_smul z (u : 𝓗), hG_ae,
      (ouRep_spec ha hf).2.1] with t e1 e2 e3 e4
    rw [e1, Pi.sub_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul]
  have hc : ContinuousOn (fun t => z * ouRep ha (u : 𝓗) t - G₀ t) (Ici 0) :=
    (continuousOn_const.mul (ouRep_spec ha hf).1).sub hGc
  refine ⟨fun x hx => (ouRep_domain ha u).2.2.1 x hx, fun x hx => ?_⟩
  refine (commonOp_classical_ae ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound hVmc u hc
    hae hx).congr_deriv ?_
  show (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha (u : 𝓗) x +
    (z * ouRep ha (u : 𝓗) x - G₀ x) - ((Pr.μ - Pr.E x : ℝ) : ℂ) * ouRep ha (u : 𝓗) x) = _
  push_cast; ring

end GlobalAndTransfer

/-! ### Section 2: Elementary ODE derivative bounds, Kato barrier, and remote tail IBP -/

section ODEAndBarrier

/-- **Elementary interior ODE derivative bound** on `[a₀, b₀]` of length `L = b₀ - a₀ > 0`:
if `y` is `C²` on `[a₀, b₀]` with `‖y‖ ≤ M₀`, `‖y''‖ ≤ A ‖y'‖ + B`, and `A * L ≤ 1 / 2`,
then `‖y' t‖ ≤ (4 / L) * M₀ + 2 * L * B` for every `t ∈ [a₀, b₀]`. -/
theorem ode_deriv_bound_on_interval {a₀ b₀ M₀ A B : ℝ} {y y' y'' : ℝ → ℂ}
    (hab : a₀ < b₀) (_hM₀ : 0 ≤ M₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAL : A * (b₀ - a₀) ≤ 1 / 2)
    (hy : ∀ t ∈ Icc a₀ b₀, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Icc a₀ b₀, HasDerivAt y' (y'' t) t)
    (hy''c : ContinuousOn y'' (Icc a₀ b₀))
    (hMy : ∀ t ∈ Icc a₀ b₀, ‖y t‖ ≤ M₀)
    (hode : ∀ t ∈ Icc a₀ b₀, ‖y'' t‖ ≤ A * ‖y' t‖ + B) :
    ∀ t ∈ Icc a₀ b₀, ‖y' t‖ ≤ 4 / (b₀ - a₀) * M₀ + 2 * (b₀ - a₀) * B := by
  set L := b₀ - a₀ with hLd
  have hL : 0 < L := by linarith
  have hy'c : ContinuousOn y' (Icc a₀ b₀) := fun t ht => (hy' t ht).continuousAt.continuousWithinAt
  obtain ⟨t₀, ht₀, ht₀max⟩ := isCompact_Icc.exists_isMaxOn ⟨a₀, left_mem_Icc.mpr hab.le⟩ hy'c.norm
  set S := ‖y' t₀‖ with hSd
  have hS0 : 0 ≤ S := norm_nonneg _
  have hSbound : ∀ t ∈ Icc a₀ b₀, ‖y' t‖ ≤ S := fun t ht => ht₀max ht
  -- `y(b₀) - y(a₀) = ∫_{a₀}^{b₀} y'(s) ds`
  have hftc : ∫ s in a₀..b₀, y' s = y b₀ - y a₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hy s (by rwa [uIcc_of_le hab.le] at hs))
      (hy'c.intervalIntegrable_of_Icc hab.le)
  -- For every `s ∈ [a₀, b₀]`, `‖y'(s) - y'(t₀)‖ ≤ L * (A * S + B)`
  have hdiff : ∀ s ∈ Icc a₀ b₀, ‖y' s - y' t₀‖ ≤ L * (A * S + B) := by
    intro s hs
    have hftc' : ∫ τ in t₀..s, y'' τ = y' s - y' t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ => hy' τ (uIcc_subset_Icc ht₀ hs hτ))
        ((hy''c.mono (uIcc_subset_Icc ht₀ hs)).intervalIntegrable)
    rw [← hftc']
    have hbd : ∀ τ ∈ uIoc t₀ s, ‖y'' τ‖ ≤ A * S + B := fun τ hτ => by
      have hτI : τ ∈ Icc a₀ b₀ := uIcc_subset_Icc ht₀ hs (uIoc_subset_uIcc hτ)
      have hmul : A * ‖y' τ‖ ≤ A * S := mul_le_mul_of_nonneg_left (hSbound τ hτI) hA
      exact (hode τ hτI).trans (by linarith)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |s - t₀| ≤ L := abs_le.mpr ⟨by linarith [hs.1, ht₀.2], by linarith [hs.2, ht₀.1]⟩
    exact hnorm.trans (mul_le_mul_of_nonneg_left hlen (by positivity) |>.trans_eq (mul_comm _ _))
  -- `L • y'(t₀) = (y b₀ - y a₀) - ∫_{a₀}^{b₀} (y'(s) - y'(t₀)) ds`
  have hid : (L : ℂ) * y' t₀ = (y b₀ - y a₀) - ∫ s in a₀..b₀, (y' s - y' t₀) := by
    rw [intervalIntegral.integral_sub (hy'c.intervalIntegrable_of_Icc hab.le)
        intervalIntegrable_const, hftc, intervalIntegral.integral_const, Complex.real_smul]
    simp only [hLd]; push_cast; ring
  have hint_bd : ‖∫ s in a₀..b₀, (y' s - y' t₀)‖ ≤ L * (L * (A * S + B)) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := L * (A * S + B))
      (f := fun s => y' s - y' t₀) (a := a₀) (b := b₀) fun s hs =>
        hdiff s (by rw [uIoc_of_le hab.le] at hs; exact ⟨hs.1.le, hs.2⟩)
    rw [abs_of_pos hL] at h1
    linarith [mul_comm (L * (A * S + B)) L]
  have hLS : L * S ≤ 2 * M₀ + L ^ 2 * (A * S + B) := by
    have hLHS : ‖(L : ℂ) * y' t₀‖ = L * S := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    have h1 : L * S ≤ ‖y b₀ - y a₀‖ + ‖∫ s in a₀..b₀, (y' s - y' t₀)‖ := by
      rw [← hLHS, hid]; exact norm_sub_le _ _
    have h2 : ‖y b₀ - y a₀‖ ≤ 2 * M₀ :=
      (norm_sub_le _ _).trans (by
        have := hMy b₀ (right_mem_Icc.mpr hab.le)
        have := hMy a₀ (left_mem_Icc.mpr hab.le)
        linarith)
    nlinarith [h1, h2, hint_bd]
  have hS_fin : S ≤ 4 / L * M₀ + 2 * L * B := by
    have hAL' : L ^ 2 * (A * S) ≤ L / 2 * S := by
      have : L * A ≤ 1 / 2 := by linarith [mul_comm A L]
      calc L ^ 2 * (A * S) = L * (L * A) * S := by ring
        _ ≤ L * (1 / 2) * S := by gcongr
        _ = L / 2 * S := by ring
    have hhalf : L / 2 * S ≤ 2 * M₀ + L ^ 2 * B := by linarith
    have : S ≤ (2 * M₀ + L ^ 2 * B) / (L / 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc S ≤ (2 * M₀ + L ^ 2 * B) / (L / 2) := this
      _ = 4 / L * M₀ + 2 * L * B := by field_simp; ring
  exact fun t ht => (hSbound t ht).trans hS_fin

/-- **Two-step weighted endpoint derivative bound** (`prelowv4:endpoints`, paper lines 11760–11780):
if `y` is `C²` on `[x₁, x₂] ⊆ [1/2, 3/2]` with `0 < L = x₂ - x₁ ≤ 1 / (4 * a)`, `a > 0`,
`1/2 ≤ d ≤ 1`, and solves `d * y'' x - a * x * y' x = F x` with `‖y‖ ≤ M₀` and `‖F‖ ≤ MF`,
then at either endpoint `x* ∈ {x₁, x₂}`:
`‖y' x*‖ ≤ (2 * exp 1 / L) * M₀ + (exp 2 * L / d) * MF`. -/
theorem ode_weighted_endpoint_deriv {a d x₁ x₂ M₀ MF : ℝ} {y y' y'' F : ℝ → ℂ}
    (ha : 0 < a) (hd1 : 1 / 2 ≤ d) (_hd2 : d ≤ 1) (hx1 : 1 / 2 ≤ x₁) (hx2 : x₂ ≤ 3 / 2)
    (hx12 : x₁ < x₂) (hLa : x₂ - x₁ ≤ 1 / (4 * a)) (_hM₀ : 0 ≤ M₀) (hMF : 0 ≤ MF)
    (hy : ∀ t ∈ Icc x₁ x₂, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Icc x₁ x₂, HasDerivAt y' (y'' t) t)
    (hFc : ContinuousOn F (Icc x₁ x₂))
    (hode : ∀ t ∈ Icc x₁ x₂, (d : ℂ) * y'' t - ((a * t : ℝ) : ℂ) * y' t = F t)
    (hMy : ∀ t ∈ Icc x₁ x₂, ‖y t‖ ≤ M₀)
    (hMFb : ∀ t ∈ Icc x₁ x₂, ‖F t‖ ≤ MF)
    {xs : ℝ} (hxs : xs ∈ Icc x₁ x₂) :
    ‖y' xs‖ ≤ (2 * Real.exp 1 / (x₂ - x₁)) * M₀ + (Real.exp 2 * (x₂ - x₁) / d) * MF := by
  set L := x₂ - x₁ with hLd
  have hL : 0 < L := by linarith
  have hd0 : 0 < d := by linarith
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
  set md : ℝ → ℝ := fun t => Real.exp (-(a * t ^ 2 / (2 * d))) with hmdd
  have hmd_pos : ∀ t, 0 < md t := fun t => Real.exp_pos _
  -- Weight ratio on `[x₁, x₂]`: `e^{-1} ≤ md s / md t ≤ e`
  have hratio : ∀ s ∈ Icc x₁ x₂, ∀ t ∈ Icc x₁ x₂,
      Real.exp (-1) ≤ md s / md t ∧ md s / md t ≤ Real.exp 1 := by
    intro s hs t ht
    have e : md s / md t = Real.exp (a * (t ^ 2 - s ^ 2) / (2 * d)) := by
      rw [hmdd, ← Real.exp_sub]; congr 1; ring
    rw [e]
    have hts : |t ^ 2 - s ^ 2| ≤ 3 * L := by
      rw [show t ^ 2 - s ^ 2 = (t - s) * (t + s) by ring, abs_mul]
      have h1 : |t - s| ≤ L := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
      have h2 : |t + s| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
      calc |t - s| * |t + s| ≤ L * 3 := mul_le_mul h1 h2 (abs_nonneg _) hL.le
        _ = 3 * L := by ring
    have hbound : |a * (t ^ 2 - s ^ 2) / (2 * d)| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by positivity : 0 < 2 * d),
        div_le_one (by positivity)]
      have hLa' : a * L ≤ 1 / 4 := by
        have h1 : L ≤ (1 / 4) / a := by
          calc L ≤ 1 / (4 * a) := hLa
            _ = (1 / 4) / a := by ring
        have := (le_div_iff₀ ha).mp h1
        linarith [mul_comm L a]
      nlinarith
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp hbound).1, Real.exp_le_exp.mpr (abs_le.mp hbound).2⟩
  -- Derivative `(md * y')' = (md / d) * F` on `[x₁, x₂]`
  have hmd_deriv : ∀ t, HasDerivAt (fun s => (md s : ℂ))
      ((-(a * t / d) * md t : ℝ) : ℂ) t := by
    intro t
    have h1 : HasDerivAt (fun s => -(a * s ^ 2 / (2 * d))) (-(a * t / d)) t := by
      have := (((hasDerivAt_pow 2 t).const_mul a).div_const (2 * d)).neg
      refine this.congr_deriv ?_
      field_simp; ring
    refine h1.exp.ofReal_comp.congr_deriv ?_
    simp only [hmdd]; push_cast; ring
  have hprod_deriv : ∀ t ∈ Icc x₁ x₂,
      HasDerivAt (fun s => (md s : ℂ) * y' s) ((md t : ℂ) / (d : ℂ) * F t) t := by
    intro t ht
    refine ((hmd_deriv t).mul (hy' t ht)).congr_deriv ?_
    have ho := hode t ht
    have hy2 : y'' t = (d : ℂ)⁻¹ * (F t + ((a * t : ℝ) : ℂ) * y' t) := by
      rw [← ho]; field_simp [hd_ne]; ring
    rw [hy2]; push_cast; field_simp [hd_ne]; ring
  have hmd_cont : Continuous md := by unfold md; fun_prop
  have hF_int : ∀ t ∈ Icc x₁ x₂,
      IntervalIntegrable (fun s => (md s : ℂ) / (d : ℂ) * F s) volume xs t := by
    intro t ht
    refine ContinuousOn.intervalIntegrable ?_
    refine ((Complex.continuous_ofReal.comp hmd_cont).continuousOn.div_const _).mul
      (hFc.mono (uIcc_subset_Icc hxs ht))
  -- First integration: `y'(t) = (md xs / md t) * y'(xs) + (md t)⁻¹ * ∫_{xs}^t (md s / d) F s ds`
  have hfirst : ∀ t ∈ Icc x₁ x₂,
      y' t = ((md xs / md t : ℝ) : ℂ) * y' xs +
        ((md t)⁻¹ : ℂ) * ∫ s in xs..t, (md s : ℂ) / (d : ℂ) * F s := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hprod_deriv s (uIcc_subset_Icc hxs ht hs)) (hF_int t ht)
    have hmt : (md t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmd_pos t).ne'
    have heq : (md t : ℂ) * y' t = (md xs : ℂ) * y' xs + ∫ s in xs..t, (md s : ℂ) / (d : ℂ) * F s := by
      linear_combination -hftc
    calc y' t = (md t : ℂ)⁻¹ * ((md t : ℂ) * y' t) := by rw [inv_mul_cancel_left₀ hmt]
      _ = (md t : ℂ)⁻¹ * ((md xs : ℂ) * y' xs + ∫ s in xs..t, (md s : ℂ) / (d : ℂ) * F s) := by
          rw [heq]
      _ = ((md xs / md t : ℝ) : ℂ) * y' xs +
          ((md t)⁻¹ : ℂ) * ∫ s in xs..t, (md s : ℂ) / (d : ℂ) * F s := by
          push_cast; field_simp [hmt]
  -- Second integration on `[x₁, x₂]`
  set G : ℝ → ℂ := fun t => ((md t)⁻¹ : ℂ) * ∫ s in xs..t, (md s : ℂ) / (d : ℂ) * F s with hGd
  have hy'c : ContinuousOn y' (Icc x₁ x₂) := fun t ht => (hy' t ht).continuousAt.continuousWithinAt
  have hrat_c : ContinuousOn (fun t => ((md xs / md t : ℝ) : ℂ) * y' xs) (Icc x₁ x₂) :=
    ((Complex.continuous_ofReal.comp (continuous_const.div hmd_cont fun t => (hmd_pos t).ne')).mul
      continuous_const).continuousOn
  have hGc : ContinuousOn G (Icc x₁ x₂) := by
    refine ContinuousOn.congr (hy'c.sub hrat_c) fun t ht => ?_
    simp only [Pi.sub_apply, hfirst t ht, hGd]; abel
  have hsecond : y x₂ - y x₁ =
      ((∫ t in x₁..x₂, md xs / md t : ℝ) : ℂ) * y' xs + ∫ t in x₁..x₂, G t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hy t (by rwa [uIcc_of_le hx12.le] at ht))
      (hy'c.intervalIntegrable_of_Icc hx12.le)
    rw [← hftc]
    have hcongr : ∫ t in x₁..x₂, y' t =
        ∫ t in x₁..x₂, (((md xs / md t : ℝ) : ℂ) * y' xs + G t) :=
      intervalIntegral.integral_congr fun t ht => hfirst t (by rwa [uIcc_of_le hx12.le] at ht)
    rw [hcongr, intervalIntegral.integral_add (hrat_c.intervalIntegrable_of_Icc hx12.le)
      (hGc.intervalIntegrable_of_Icc hx12.le), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal]
  -- Lower bound on positive real coefficient `I_w = ∫_{x₁}^{x₂} md xs / md t dt ≥ e^{-1} L`
  set Iw : ℝ := ∫ t in x₁..x₂, md xs / md t with hIwd
  have hIw_lo : Real.exp (-1) * L ≤ Iw := by
    have h1 : ∫ _ in x₁..x₂, Real.exp (-1) ≤ Iw :=
      intervalIntegral.integral_mono_on hx12.le intervalIntegrable_const
        ((continuous_const.div hmd_cont fun t => (hmd_pos t).ne').intervalIntegrable _ _)
        fun t ht => (hratio xs hxs t ht).1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1
    exact h1
  have hIw_pos : 0 < Iw := lt_of_lt_of_le (by positivity) hIw_lo
  -- Upper bound on `‖G t‖ ≤ exp 1 * L * MF / d` for `t ∈ [x₁, x₂]`
  have hGb : ∀ t ∈ Icc x₁ x₂, ‖G t‖ ≤ Real.exp 1 * L * MF / d := by
    intro t ht
    simp only [hGd, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hmd_pos t)]
    have hinner : ‖∫ s in xs..t, (md s : ℂ) / (d : ℂ) * F s‖ ≤
        (md t * Real.exp 1 / d * MF) * |t - xs| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      have hsI : s ∈ Icc x₁ x₂ := uIcc_subset_Icc hxs ht (uIoc_subset_uIcc hs)
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (hmd_pos s), abs_of_pos hd0]
      have hms : md s ≤ md t * Real.exp 1 := by
        have := (hratio s hsI t ht).2
        rwa [div_le_iff₀ (hmd_pos t), mul_comm] at this
      have hFs := hMFb s hsI
      calc md s / d * ‖F s‖ ≤ (md t * Real.exp 1) / d * MF :=
            mul_le_mul (div_le_div_of_nonneg_right hms hd0.le) hFs (norm_nonneg _) (by positivity)
        _ = md t * Real.exp 1 / d * MF := by ring
    have hlen : |t - xs| ≤ L := abs_le.mpr ⟨by linarith [ht.1, hxs.2], by linarith [ht.2, hxs.1]⟩
    calc (md t)⁻¹ * ‖∫ s in xs..t, (md s : ℂ) / (d : ℂ) * F s‖
        ≤ (md t)⁻¹ * ((md t * Real.exp 1 / d * MF) * L) :=
          mul_le_mul_of_nonneg_left (hinner.trans (mul_le_mul_of_nonneg_left hlen (by positivity)))
            (inv_nonneg.mpr (hmd_pos t).le)
      _ = Real.exp 1 * L * MF / d := by
          have := (hmd_pos t).ne'; field_simp
  have hGint : ‖∫ t in x₁..x₂, G t‖ ≤ Real.exp 1 * L ^ 2 * MF / d := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp 1 * L * MF / d)
      (f := G) (a := x₁) (b := x₂) fun t ht =>
        hGb t (by rw [uIoc_of_le hx12.le] at ht; exact ⟨ht.1.le, ht.2⟩)
    rw [abs_of_pos hL] at h1
    calc ‖∫ t in x₁..x₂, G t‖ ≤ Real.exp 1 * L * MF / d * L := h1
      _ = Real.exp 1 * L ^ 2 * MF / d := by ring
  -- Combine
  have hIw_mul : Iw * ‖y' xs‖ ≤ 2 * M₀ + Real.exp 1 * L ^ 2 * MF / d := by
    have h1 : ((Iw : ℝ) : ℂ) * y' xs = (y x₂ - y x₁) - ∫ t in x₁..x₂, G t := by
      linear_combination -hsecond
    have hLHS : ‖((Iw : ℝ) : ℂ) * y' xs‖ = Iw * ‖y' xs‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hIw_pos]
    have h2 : ‖y x₂ - y x₁‖ ≤ 2 * M₀ := (norm_sub_le _ _).trans (by
      have := hMy x₂ (right_mem_Icc.mpr hx12.le)
      have := hMy x₁ (left_mem_Icc.mpr hx12.le); linarith)
    calc Iw * ‖y' xs‖ = ‖(y x₂ - y x₁) - ∫ t in x₁..x₂, G t‖ := by rw [← hLHS, h1]
      _ ≤ ‖y x₂ - y x₁‖ + ‖∫ t in x₁..x₂, G t‖ := norm_sub_le _ _
      _ ≤ 2 * M₀ + Real.exp 1 * L ^ 2 * MF / d := add_le_add h2 hGint
  have hexp_inv : (Real.exp (-1))⁻¹ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
  have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hstep : ‖y' xs‖ ≤ (2 * M₀ + Real.exp 1 * L ^ 2 * MF / d) / (Real.exp (-1) * L) := by
    rw [le_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hIw_lo (norm_nonneg _)).trans hIw_mul
  calc ‖y' xs‖ ≤ (2 * M₀ + Real.exp 1 * L ^ 2 * MF / d) / (Real.exp (-1) * L) := hstep
    _ = (Real.exp (-1))⁻¹ * (2 * M₀ / L + Real.exp 1 * L * MF / d) := by field_simp
    _ = Real.exp 1 * (2 * M₀ / L + Real.exp 1 * L * MF / d) := by rw [hexp_inv]
    _ = 2 * Real.exp 1 / L * M₀ + (Real.exp 1 * Real.exp 1) * L / d * MF := by ring
    _ = 2 * Real.exp 1 / L * M₀ + Real.exp 2 * L / d * MF := by rw [hexp2]

/-- **Hot Kato barrier on `[s, b_end]`** (`prelowv4:hot-barrier`, paper lines 11678–11710):
for a `C²` complex solution `u` of `-ν u'' + a x u' + (E + z - μ) u = F` on `[s, b_end]` with
`0 < s < b_end`, `E + z.re - μ ≥ cE * P²`, `γ > 0` satisfying
`ν γ² + a b_end γ / P ≤ cE / 2`, boundary bounds `‖u s‖, ‖u b_end‖ ≤ Mb`, and forcing
`‖F x‖ ≤ cE / 2 * P² * (Mb * e^{-γ P (x - s)} + Ms)` on `(s, b_end)`,
one has `‖u x‖ ≤ Mb * (e^{-γ P (x - s)} + e^{-γ P (b_end - x)}) + Ms` on `[s, b_end]`. -/
theorem hot_kato_barrier {a ν μ P cE γ s b_end Mbl Mbr Ms : ℝ} {z : ℂ}
    {E : ℝ → ℝ} {u u' u'' F : ℝ → ℂ}
    (ha : 0 < a) (hν : 0 < ν) (hP : 0 < P) (hcE : 0 < cE) (hγ : 0 < γ)
    (hs0 : 0 < s) (_hsb : s < b_end) (hMbl : 0 ≤ Mbl) (hMbr : 0 ≤ Mbr) (hMs : 0 ≤ Ms)
    (hγ_small : ν * γ ^ 2 + a * b_end * γ / P ≤ cE / 2)
    (hE_lo : ∀ x ∈ Ioo s b_end, cE * P ^ 2 ≤ E x + z.re - μ)
    (hu : ∀ x > 0, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Ioo s b_end, HasDerivAt u' (u'' x) x)
    (hode : ∀ x ∈ Ioo s b_end,
      -(ν : ℂ) * u'' x + ((a * x : ℝ) : ℂ) * u' x +
        (((E x + z.re - μ : ℝ) : ℂ) + (z.im : ℂ) * I) * u x = F x)
    (hF : ∀ x ∈ Ioo s b_end,
      ‖F x‖ ≤ (cE / 2) * P ^ 2 * (Mbl * Real.exp (-(γ * P * (x - s))) + Ms))
    (hs_bd : ‖u s‖ ≤ Mbl) (hb_bd : ‖u b_end‖ ≤ Mbr) :
    ∀ x ∈ Icc s b_end,
      ‖u x‖ ≤ Mbl * Real.exp (-(γ * P * (x - s))) + Mbr * Real.exp (-(γ * P * (b_end - x))) + Ms := by
  set Ω : ℝ → ℝ := fun x =>
    Mbl * Real.exp (-(γ * P * (x - s))) + Mbr * Real.exp (-(γ * P * (b_end - x))) + Ms with hΩd
  have hΩ1 : ∀ x : ℝ, HasDerivAt Ω
      (Mbl * (-(γ * P) * Real.exp (-(γ * P * (x - s)))) +
        Mbr * ((γ * P) * Real.exp (-(γ * P * (b_end - x))))) x := by
    intro x
    have h1 : HasDerivAt (fun t => -(γ * P * (t - s))) (-(γ * P)) x := by
      have := (((hasDerivAt_id x).sub_const s).const_mul (γ * P)).neg
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun t => -(γ * P * (b_end - t))) (γ * P) x := by
      have := (((hasDerivAt_id x).const_sub b_end).const_mul (γ * P)).neg
      refine this.congr_deriv ?_; ring
    refine (((h1.exp.const_mul Mbl).add (h2.exp.const_mul Mbr)).add_const Ms).congr_deriv ?_
    ring
  have hΩ2 : ∀ x : ℝ, HasDerivAt (deriv Ω)
      (Mbl * ((γ * P) ^ 2 * Real.exp (-(γ * P * (x - s)))) +
        Mbr * ((γ * P) ^ 2 * Real.exp (-(γ * P * (b_end - x))))) x := by
    intro x
    have heq : deriv Ω = fun t => Mbl * (-(γ * P) * Real.exp (-(γ * P * (t - s)))) +
        Mbr * ((γ * P) * Real.exp (-(γ * P * (b_end - t)))) := funext fun t => (hΩ1 t).deriv
    rw [heq]
    have h1 : HasDerivAt (fun t => -(γ * P * (t - s))) (-(γ * P)) x := by
      have := (((hasDerivAt_id x).sub_const s).const_mul (γ * P)).neg
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun t => -(γ * P * (b_end - t))) (γ * P) x := by
      have := (((hasDerivAt_id x).const_sub b_end).const_mul (γ * P)).neg
      refine this.congr_deriv ?_; ring
    refine (((h1.exp.const_mul (-(γ * P))).const_mul Mbl).add
      ((h2.exp.const_mul (γ * P)).const_mul Mbr)).congr_deriv ?_
    ring
  have hdu : ∀ x > 0, deriv u x = u' x := fun x hx => (hu x hx).deriv
  have hd2u : ∀ x ∈ Ioo s b_end, deriv (deriv u) x = u'' x := by
    intro x hx
    have hev : deriv u =ᶠ[𝓝 x] u' := by
      filter_upwards [Ioi_mem_nhds (lt_trans hs0 hx.1)] with t ht
      exact hdu t ht
    rw [hev.deriv_eq, (hu' x hx).deriv]
  refine complex_interval_comparison (d := ν) (b := fun x => a * x)
    (κ := fun x => E x + z.re - μ) (s := fun _ => z.im) (Ω := Ω) (U := u) (V := Ioi 0)
    hν.le isOpen_Ioi (fun x hx => lt_of_lt_of_le hs0 hx.1)
    (fun x hx => (hu x hx).differentiableAt)
    (fun x hx => by
      have hev : deriv u =ᶠ[𝓝 x] u' := by
        filter_upwards [Ioi_mem_nhds (lt_trans hs0 hx.1)] with t ht
        exact hdu t ht
      exact (hu' x hx).differentiableAt.congr_of_eventuallyEq hev)
    (fun x _ => (hΩ1 x).differentiableAt)
    (fun x _ => (hΩ2 x).differentiableAt)
    (fun x hx => lt_of_lt_of_le (by positivity) (hE_lo x hx))
    (fun x hx => ?_) ?_ ?_
  · -- Differential inequality `‖odeOpC ... u x‖ ≤ odeOp ... Ω x`
    have hx0 : 0 < x := lt_trans hs0 hx.1
    have hop_u : odeOpC ν (fun t => a * t) (fun t => E t + z.re - μ) (fun _ => z.im) u x = F x := by
      unfold odeOpC
      rw [hd2u x hx, hdu x hx0]
      exact hode x hx
    rw [hop_u]
    unfold odeOp
    rw [(hΩ2 x).deriv, (hΩ1 x).deriv]
    simp only [hΩd]
    set e1 := Real.exp (-(γ * P * (x - s)))
    set e2 := Real.exp (-(γ * P * (b_end - x)))
    have he1 : 0 ≤ e1 := (Real.exp_pos _).le
    have he2 : 0 ≤ e2 := (Real.exp_pos _).le
    have hκ := hE_lo x hx
    have h1 : (cE / 2) * P ^ 2 ≤ (E x + z.re - μ) - ν * (γ * P) ^ 2 - a * x * (γ * P) := by
      have hxb : a * x * (γ * P) ≤ a * b_end * (γ * P) := by
        have := hx.2.le; gcongr
      have hmul : ν * (γ * P) ^ 2 + a * b_end * (γ * P) ≤ (cE / 2) * P ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hγ_small (sq_nonneg P)
        have e : (ν * γ ^ 2 + a * b_end * γ / P) * P ^ 2 =
            ν * (γ * P) ^ 2 + a * b_end * (γ * P) := by field_simp
        linarith
      linarith
    have h2 : 0 ≤ (E x + z.re - μ) - ν * (γ * P) ^ 2 + a * x * (γ * P) := by
      have ha1 : 0 ≤ a * x * (γ * P) := by positivity
      have ha2 : 0 ≤ (cE / 2) * P ^ 2 := by positivity
      linarith
    have hterm1 : (cE / 2) * P ^ 2 * (Mbl * e1) ≤
        ((E x + z.re - μ) - ν * (γ * P) ^ 2 - a * x * (γ * P)) * (Mbl * e1) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hterm2 : 0 ≤ ((E x + z.re - μ) - ν * (γ * P) ^ 2 + a * x * (γ * P)) * (Mbr * e2) :=
      mul_nonneg h2 (by positivity)
    have hterm3 : (cE / 2) * P ^ 2 * Ms ≤ (E x + z.re - μ) * Ms := by
      have hhalf : (cE / 2) * P ^ 2 ≤ cE * P ^ 2 := by
        have : 0 ≤ cE * P ^ 2 := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right (hhalf.trans hκ) hMs
    have halg : -ν * (Mbl * ((γ * P) ^ 2 * e1) + Mbr * ((γ * P) ^ 2 * e2)) +
        a * x * (Mbl * (-(γ * P) * e1) + Mbr * (γ * P * e2)) +
        (E x + z.re - μ) * (Mbl * e1 + Mbr * e2 + Ms) =
        ((E x + z.re - μ) - ν * (γ * P) ^ 2 - a * x * (γ * P)) * (Mbl * e1) +
        ((E x + z.re - μ) - ν * (γ * P) ^ 2 + a * x * (γ * P)) * (Mbr * e2) +
        (E x + z.re - μ) * Ms := by ring
    rw [halg]
    exact (hF x hx).trans (by linarith)
  · -- Left boundary `x = s`
    simp only [hΩd, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have : 0 ≤ Mbr * Real.exp (-(γ * P * (b_end - s))) := by positivity
    linarith
  · -- Right boundary `x = b_end`
    simp only [hΩd, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have : 0 ≤ Mbl * Real.exp (-(γ * P * (b_end - s))) := by positivity
    linarith

/-! #### Explicit `C²` cutoff on `[7/4, 2]` and remote tail IBP (`prelowv4:remote-tail`) -/

/-- The quintic Hermite step `p(t) = 10t³ - 15t⁴ + 6t⁵` on `[0, 1]`, `0` on `t ≤ 0`, `1` on `t ≥ 1`. -/
noncomputable def quinticStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5

noncomputable def quinticStep' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4

noncomputable def quinticStep'' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 60 * t - 180 * t ^ 2 + 120 * t ^ 3

lemma hasDerivAt_quinticStep (t : ℝ) : HasDerivAt quinticStep (quinticStep' t) t := by
  have hp : ∀ x, HasDerivAt (fun s : ℝ => 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5)
      (30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4) x := fun x => by
    have h3 := (hasDerivAt_pow 3 x).const_mul (10 : ℝ)
    have h4 := (hasDerivAt_pow 4 x).const_mul (15 : ℝ)
    have h5 := (hasDerivAt_pow 5 x).const_mul (6 : ℝ)
    exact ((h3.sub h4).add h5).congr_deriv (by ring)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : quinticStep =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      have hs0 : s ≤ 0 := (mem_Iio.mp hs).le
      simp [quinticStep, hs0]
    simpa [quinticStep', ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [quinticStep, quinticStep', le_refl, ↓reduceIte, sub_zero, zero_add]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : -(1 : ℝ) < 0)
      (lt_min one_pos (by positivity : (0 : ℝ) < ε / 16)))] with s hs
    simp only [dist_zero_right, Real.norm_eq_abs]
    by_cases hs0 : s ≤ 0
    · simp [hs0, hε]
    · push Not at hs0
      have hs1 : ¬ (1 ≤ s) := by linarith [hs.2, min_le_left 1 (ε / 16)]
      have hsε : s < ε / 16 := lt_of_lt_of_le hs.2 (min_le_right _ _)
      simp only [ite_eq_right_iff.mpr (fun h => absurd h hs0.not_ge),
        ite_eq_right_iff.mpr (fun h => absurd h hs1), smul_eq_mul]
      have heq : s⁻¹ * (10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) = s ^ 2 * (10 - 15 * s + 6 * s ^ 2) := by
        rw [inv_mul_eq_iff_eq_mul₀ hs0.ne']; ring
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg s)]
      have hs1' : s ≤ 1 := by linarith [hs.2, min_le_left 1 (ε / 16)]
      have h1 : |10 - 15 * s + 6 * s ^ 2| ≤ 16 :=
        abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hs2 : s ^ 2 ≤ s := by nlinarith
      nlinarith
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : quinticStep =ᶠ[𝓝 t] fun s => 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5 := by
        filter_upwards [Ioo_mem_nhds ht ht1] with s hs
        simp [quinticStep, hs.1.not_ge, hs.2.not_ge]
      simpa [quinticStep', ht.not_ge, ht1.not_ge] using (hp t).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [quinticStep, quinticStep', show ¬ ((1 : ℝ) ≤ 0) by norm_num, le_refl, ↓reduceIte]
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith [lt_min one_pos (show 0 < ε / 16 by positivity)] :
          -(min (1 : ℝ) (ε / 16)) < 0) (by norm_num : (0 : ℝ) < 1))] with s hs
      simp only [dist_zero_right, Real.norm_eq_abs]
      by_cases hs0 : 0 ≤ s
      · have h1 : 1 ≤ 1 + s := by linarith
        have h0 : ¬ (1 + s ≤ 0) := by linarith
        simp [h0, h1, hε]
      · push Not at hs0
        have h0 : ¬ (1 + s ≤ 0) := by linarith [hs.1, min_le_left (1 : ℝ) (ε / 16)]
        have h1 : ¬ (1 ≤ 1 + s) := by linarith
        simp only [ite_eq_right_iff.mpr (fun h => absurd h h0),
          ite_eq_right_iff.mpr (fun h => absurd h h1), smul_eq_mul]
        have heq : s⁻¹ * (10 * (1 + s) ^ 3 - 15 * (1 + s) ^ 4 + 6 * (1 + s) ^ 5 - 1) =
            s ^ 2 * (10 + 15 * s + 6 * s ^ 2) := by
          rw [inv_mul_eq_iff_eq_mul₀ hs0.ne]; ring
        rw [heq, abs_mul, abs_of_nonneg (sq_nonneg s)]
        have hsb : -1 ≤ s := by linarith [hs.1, min_le_left (1 : ℝ) (ε / 16)]
        have hsε : -s < ε / 16 := by linarith [hs.1, min_le_right (1 : ℝ) (ε / 16)]
        have hb : |10 + 15 * s + 6 * s ^ 2| ≤ 16 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have hs2 : s ^ 2 ≤ -s := by nlinarith
        nlinarith
    · have hev : quinticStep =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        have hs1 : 1 < s := mem_Ioi.mp hs
        simp [quinticStep, (by linarith : ¬ s ≤ 0), hs1.le]
      simpa [quinticStep', ht.not_ge, ht1.le] using (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

lemma hasDerivAt_quinticStep' (t : ℝ) : HasDerivAt quinticStep' (quinticStep'' t) t := by
  have hp : ∀ x, HasDerivAt (fun s : ℝ => 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4)
      (60 * x - 180 * x ^ 2 + 120 * x ^ 3) x := fun x => by
    have h2 := (hasDerivAt_pow 2 x).const_mul (30 : ℝ)
    have h3 := (hasDerivAt_pow 3 x).const_mul (60 : ℝ)
    have h4 := (hasDerivAt_pow 4 x).const_mul (30 : ℝ)
    exact ((h2.sub h3).add h4).congr_deriv (by ring)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : quinticStep' =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      have hs0 : s ≤ 0 := (mem_Iio.mp hs).le
      simp [quinticStep', hs0]
    simpa [quinticStep'', ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [quinticStep', quinticStep'', le_refl, ↓reduceIte, sub_zero, zero_add]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : -(1 : ℝ) < 0)
      (lt_min one_pos (by positivity : (0 : ℝ) < ε / 60)))] with s hs
    simp only [dist_zero_right, Real.norm_eq_abs]
    by_cases hs0 : s ≤ 0
    · simp [hs0, hε]
    · push Not at hs0
      have hs1 : ¬ (1 ≤ s) := by linarith [hs.2, min_le_left 1 (ε / 60)]
      have hsε : s < ε / 60 := lt_of_lt_of_le hs.2 (min_le_right _ _)
      simp only [ite_eq_right_iff.mpr (fun h => absurd h hs0.not_ge),
        ite_eq_right_iff.mpr (fun h => absurd h hs1), smul_eq_mul]
      have heq : s⁻¹ * (30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4) = s * (30 * (1 - s) ^ 2) := by
        field_simp [hs0.ne']; ring
      rw [heq, abs_mul, abs_of_pos hs0, abs_of_nonneg (by positivity)]
      have hs1' : s ≤ 1 := by linarith [hs.2, min_le_left 1 (ε / 60)]
      have : 30 * (1 - s) ^ 2 ≤ 60 := by nlinarith
      nlinarith
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : quinticStep' =ᶠ[𝓝 t] fun s => 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4 := by
        filter_upwards [Ioo_mem_nhds ht ht1] with s hs
        simp [quinticStep', hs.1.not_ge, hs.2.not_ge]
      simpa [quinticStep'', ht.not_ge, ht1.not_ge] using (hp t).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [quinticStep', quinticStep'', show ¬ ((1 : ℝ) ≤ 0) by norm_num, le_refl,
        ↓reduceIte, sub_zero]
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith [lt_min one_pos (show 0 < ε / 60 by positivity)] :
          -(min (1 : ℝ) (ε / 60)) < 0) (by norm_num : (0 : ℝ) < 1))] with s hs
      simp only [dist_zero_right, Real.norm_eq_abs]
      by_cases hs0 : 0 ≤ s
      · have h1 : 1 ≤ 1 + s := by linarith
        have h0 : ¬ (1 + s ≤ 0) := by linarith
        simp [h0, h1, hε]
      · push Not at hs0
        have h0 : ¬ (1 + s ≤ 0) := by linarith [hs.1, min_le_left (1 : ℝ) (ε / 60)]
        have h1 : ¬ (1 ≤ 1 + s) := by linarith
        simp only [ite_eq_right_iff.mpr (fun h => absurd h h0),
          ite_eq_right_iff.mpr (fun h => absurd h h1), smul_eq_mul]
        have heq : s⁻¹ * (30 * (1 + s) ^ 2 - 60 * (1 + s) ^ 3 + 30 * (1 + s) ^ 4) =
            s * (30 * (1 + s) ^ 2) := by
          rw [inv_mul_eq_iff_eq_mul₀ hs0.ne]; ring
        rw [heq, abs_mul, abs_of_neg hs0, abs_of_nonneg (by positivity)]
        have hsb : -1 ≤ s := by linarith [hs.1, min_le_left (1 : ℝ) (ε / 60)]
        have hsε : -s < ε / 60 := by linarith [hs.1, min_le_right (1 : ℝ) (ε / 60)]
        have : 30 * (1 + s) ^ 2 ≤ 60 := by nlinarith
        nlinarith
    · have hev : quinticStep' =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        have hs1 : 1 < s := mem_Ioi.mp hs
        simp [quinticStep', (by linarith : ¬ s ≤ 0), hs1.le]
      simpa [quinticStep'', ht.not_ge, ht1.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- The explicit `C²` cutoff `χ(x) = quinticStep (4 * (x - 7/4))`:
`0` on `x ≤ 7/4`, `1` on `x ≥ 2`, `0 ≤ χ ≤ 1`, `|χ'| ≤ 8`, `|χ''| ≤ 100`. -/
noncomputable def remoteChi (x : ℝ) : ℝ := quinticStep (4 * (x - 7 / 4))
noncomputable def remoteChi' (x : ℝ) : ℝ := 4 * quinticStep' (4 * (x - 7 / 4))
noncomputable def remoteChi'' (x : ℝ) : ℝ := 16 * quinticStep'' (4 * (x - 7 / 4))

lemma remoteChi_bounds (x : ℝ) :
    0 ≤ remoteChi x ∧ remoteChi x ≤ 1 ∧ |remoteChi' x| ≤ 8 ∧ |remoteChi'' x| ≤ 100 := by
  unfold remoteChi remoteChi' remoteChi'' quinticStep quinticStep' quinticStep''
  set t := 4 * (x - 7 / 4)
  by_cases h0 : t ≤ 0
  · simp [h0]
  · push Not at h0
    by_cases h1 : 1 ≤ t
    · simp [h0.not_ge, h1]
    · push Not at h1
      simp only [ite_eq_right_iff.mpr (fun h => absurd h h0.not_ge),
        ite_eq_right_iff.mpr (fun h => absurd h h1.not_ge)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 = t ^ 3 * (6 * (t - 1) ^ 2 + 4 - 3 * t) := by ring
        rw [this]; nlinarith [pow_nonneg h0.le 3, sq_nonneg (t - 1)]
      · have : 1 - (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) =
            (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by ring
        nlinarith [pow_nonneg (show 0 ≤ 1 - t by linarith) 3, sq_nonneg t]
      · have e : 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 = 30 * (t * (1 - t)) ^ 2 := by ring
        rw [e, abs_of_nonneg (by positivity)]
        have htm : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
        have ht0 : 0 ≤ t * (1 - t) := by nlinarith
        have : (t * (1 - t)) ^ 2 ≤ 1 / 16 := by nlinarith
        linarith
      · have e : 60 * t - 180 * t ^ 2 + 120 * t ^ 3 = 60 * t * (1 - t) * (1 - 2 * t) := by ring
        rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        have hcubic : |t * (1 - t) * (1 - 2 * t)| ≤ 1 / 10 := by
          set u := 2 * t - 1 with hud
          have hu1 : u ^ 2 ≤ 1 := by
            have : -1 ≤ u := by linarith
            have : u ≤ 1 := by linarith
            nlinarith
          have e' : t * (1 - t) * (1 - 2 * t) = -(u * (1 - u ^ 2)) / 4 := by
            rw [hud]; ring
          rw [e', abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            div_le_iff₀ (by norm_num)]
          have hsq : (u * (1 - u ^ 2)) ^ 2 ≤ (2 / 5) ^ 2 := by
            have h3 : 27 * u ^ 2 * (1 - u ^ 2) ^ 2 ≤ 4 := by
              have hfac : 4 - 27 * u ^ 2 * (1 - u ^ 2) ^ 2 = (1 - 3 * u ^ 2) ^ 2 * (4 - 3 * u ^ 2) := by
                ring
              have : 0 ≤ 4 - 3 * u ^ 2 := by linarith
              have : 0 ≤ (1 - 3 * u ^ 2) ^ 2 * (4 - 3 * u ^ 2) := by positivity
              linarith
            nlinarith
          exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num))
        have h60 : |60 * t * (1 - t) * (1 - 2 * t)| ≤ 6 := by
          rw [show 60 * t * (1 - t) * (1 - 2 * t) = 60 * (t * (1 - t) * (1 - 2 * t)) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60)]
          linarith
        linarith

lemma remoteChi_eq_zero {x : ℝ} (hx : x ≤ 7 / 4) : remoteChi x = 0 := by
  unfold remoteChi quinticStep; simp [show 4 * (x - 7 / 4) ≤ 0 by linarith]

lemma remoteChi_eq_one {x : ℝ} (hx : 2 ≤ x) : remoteChi x = 1 := by
  unfold remoteChi quinticStep
  simp [show ¬ 4 * (x - 7 / 4) ≤ 0 by linarith, show 1 ≤ 4 * (x - 7 / 4) by linarith]

lemma remoteChi'_eq_zero_of_le {x : ℝ} (hx : x ≤ 7 / 4) : remoteChi' x = 0 := by
  unfold remoteChi' quinticStep'; simp [show 4 * (x - 7 / 4) ≤ 0 by linarith]

lemma remoteChi'_eq_zero_of_ge {x : ℝ} (hx : 2 ≤ x) : remoteChi' x = 0 := by
  unfold remoteChi' quinticStep'
  simp [show ¬ 4 * (x - 7 / 4) ≤ 0 by linarith, show 1 ≤ 4 * (x - 7 / 4) by linarith]

lemma remoteChi''_eq_zero_of_ge {x : ℝ} (hx : 2 ≤ x) : remoteChi'' x = 0 := by
  unfold remoteChi'' quinticStep''
  simp [show ¬ 4 * (x - 7 / 4) ≤ 0 by linarith, show 1 ≤ 4 * (x - 7 / 4) by linarith]

lemma hasDerivAt_remoteChi (x : ℝ) : HasDerivAt remoteChi (remoteChi' x) x := by
  have hl : HasDerivAt (fun s : ℝ => 4 * (s - 7 / 4)) 4 x := by
    have h1 : HasDerivAt (fun s : ℝ => s - 7 / 4) 1 x := (hasDerivAt_id' x).sub_const (7 / 4)
    exact ((hasDerivAt_const x (4 : ℝ)).mul h1).congr_deriv (by ring)
  have h1 : HasDerivAt (quinticStep ∘ fun s : ℝ => 4 * (s - 7 / 4))
      (quinticStep' (4 * (x - 7 / 4)) * 4) x :=
    HasDerivAt.comp x (hasDerivAt_quinticStep (4 * (x - 7 / 4))) hl
  exact h1.congr_deriv (mul_comm _ _)

lemma hasDerivAt_remoteChi' (x : ℝ) : HasDerivAt remoteChi' (remoteChi'' x) x := by
  have hl : HasDerivAt (fun s : ℝ => 4 * (s - 7 / 4)) 4 x := by
    have h1 : HasDerivAt (fun s : ℝ => s - 7 / 4) 1 x := (hasDerivAt_id' x).sub_const (7 / 4)
    exact ((hasDerivAt_const x (4 : ℝ)).mul h1).congr_deriv (by ring)
  have h1 : HasDerivAt (quinticStep' ∘ fun s : ℝ => 4 * (s - 7 / 4))
      (quinticStep'' (4 * (x - 7 / 4)) * 4) x :=
    HasDerivAt.comp x (hasDerivAt_quinticStep' (4 * (x - 7 / 4))) hl
  have h2 := (hasDerivAt_const x (4 : ℝ)).mul h1
  exact h2.congr_deriv (by unfold remoteChi''; simp only [zero_mul, zero_add]; ring)

/-- **Remote Gaussian tail IBP** (`prelowv4:remote-tail`, paper lines 11731–11754):
for `u ∈ ouDomain ha` solving `-ν u'' + a x u' + (E + z - μ) u = F` classically on `(0, ∞)`,
with `1/2 ≤ ν < 1`, `a ≥ 1`, `((1 - ν) / 2) * a * (3 * a - 1) + z.re - μ ≥ a`, and `E ≥ 0`,
multiplying the cut-off equation for `w = χ u` (`χ = remoteChi`) by `ouW a x * conj(w x)` and
integrating on `[7/4, R]` (`R → ∞`) gives
`(a / 2) * ∫_{x ≥ 2} ouW a x * ‖u x‖² + ∫_{x ≥ 2} E x * ouW a x * ‖u x‖² ≤
  (1 / (2 * a)) * ∫_{x ≥ 7/4} ouW a x * ‖χ F - 2ν χ' u' - ν χ'' u + a x χ' u‖²`. -/
theorem remote_hot_tail_ibp {a ν μ : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {z : ℂ} {E : ℝ → ℝ} (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    (hcoer : ((1 - ν) / 2) * a * (3 * a - 1) + z.re - μ ≥ a)
    (U : ouDomain ha) {F : ℝ → ℂ} (hFc : ContinuousOn F (Ici 0))
    (hode : ∀ x > 0, HasDerivAt (ouRepD ha (U : Lp ℂ 2 (ouMeasure a))) ((ν : ℂ)⁻¹ *
      (((a * x : ℝ) : ℂ) * ouRepD ha (U : Lp ℂ 2 (ouMeasure a)) x +
        (z - (μ : ℂ) + (E x : ℂ)) * ouRep ha (U : Lp ℂ 2 (ouMeasure a)) x - F x)) x)
    (hS_int : IntegrableOn (fun x => ouW a x *
      ‖(remoteChi x : ℂ) * F x - 2 * (ν : ℂ) * (remoteChi' x : ℂ) * ouRepD ha (U : Lp ℂ 2 (ouMeasure a)) x -
        (ν : ℂ) * (remoteChi'' x : ℂ) * ouRep ha (U : Lp ℂ 2 (ouMeasure a)) x +
        ((a * x * remoteChi' x : ℝ) : ℂ) * ouRep ha (U : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2) (Ioi (7 / 4)))
    (hEu_int : IntegrableOn (fun x => E x * ouW a x * ‖ouRep ha (U : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2) (Ioi 2)) :
    (a / 2) * (∫ x in Ioi (2 : ℝ), ouW a x * ‖ouRep ha (U : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2) +
        (∫ x in Ioi (2 : ℝ), E x * ouW a x * ‖ouRep ha (U : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2) ≤
      (1 / (2 * a)) * (∫ x in Ioi (7 / 4 : ℝ), ouW a x *
        ‖(remoteChi x : ℂ) * F x - 2 * (ν : ℂ) * (remoteChi' x : ℂ) * ouRepD ha (U : Lp ℂ 2 (ouMeasure a)) x -
          (ν : ℂ) * (remoteChi'' x : ℂ) * ouRep ha (U : Lp ℂ 2 (ouMeasure a)) x +
          ((a * x * remoteChi' x : ℝ) : ℂ) * ouRep ha (U : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2) := by
  set u := ouRep ha (U : Lp ℂ 2 (ouMeasure a))
  set u' := ouRepD ha (U : Lp ℂ 2 (ouMeasure a))
  set w : ℝ → ℂ := fun x => (remoteChi x : ℂ) * u x
  set w' : ℝ → ℂ := fun x => (remoteChi x : ℂ) * u' x + (remoteChi' x : ℂ) * u x
  set S : ℝ → ℂ := fun x =>
    (remoteChi x : ℂ) * F x - 2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x -
      (ν : ℂ) * (remoteChi'' x : ℂ) * u x + ((a * x * remoteChi' x : ℝ) : ℂ) * u x
  have hν0 : 0 < ν := by linarith
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
  have hf := mem_formDomain_of_ouDomain ha U
  have hu_d : ∀ x > 0, HasDerivAt u (u' x) x := fun x hx => (ouRep_domain ha U).2.2.1 x hx
  -- Key real-part identity for `R ≥ 2`:
  -- `∫_{7/4}^R (ν m |w'|² + (E + ((1-ν)/2) a (a x² - 1) + z.re - μ) m |w|²) + ((1-ν)/2) a R m(R) |w(R)|²`
  -- `= ν m(R) Re(w'(R) conj(w(R))) + Re ∫_{7/4}^R m S conj(w)`
  have hkey : ∀ R : ℝ, 2 ≤ R →
      (a / 2) * (∫ x in (2 : ℝ)..R, ouW a x * ‖u x‖ ^ 2) +
        (∫ x in (2 : ℝ)..R, E x * ouW a x * ‖u x‖ ^ 2) ≤
      ν * ouW a R * (u' R * conj (u R)).re +
        (1 / (2 * a)) * (∫ x in Ioi (7 / 4 : ℝ), ouW a x * ‖S x‖ ^ 2) := by
    intro R hR2
    -- Define the exact antiderivative `Φ(x) = -ν m(x) Re(w'(x) conj(w(x))) + ((1-ν)/2) a x m(x) |w(x)|²`
    set Φ : ℝ → ℝ := fun x =>
      -(ν * ouW a x * (w' x * conj (w x)).re) +
        ((1 - ν) / 2) * a * x * ouW a x * ‖w x‖ ^ 2
    have hmd : ∀ x, HasDerivAt (ouW a) (-(a * x) * ouW a x) x := fun x => by
      have h1 : HasDerivAt (fun t => -(a * t ^ 2 / 2)) (-(a * x)) x := by
        have := (((hasDerivAt_pow 2 x).const_mul a).div_const 2).neg
        refine this.congr_deriv ?_; ring
      exact h1.exp.congr_deriv (by unfold ouW; ring)
    have hwd : ∀ x > 0, HasDerivAt w (w' x) x := fun x hx => by
      have h := ((hasDerivAt_remoteChi x).ofReal_comp).mul (hu_d x hx)
      exact h.congr_deriv (by simp only [w']; ring)
    have hw'd : ∀ x > 0, HasDerivAt w'
        ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * w' x + (z - (μ : ℂ) + (E x : ℂ)) * w x - S x)) x := by
      intro x hx
      have h1 := ((hasDerivAt_remoteChi x).ofReal_comp).mul (hode x hx)
      have h2 := ((hasDerivAt_remoteChi' x).ofReal_comp).mul (hu_d x hx)
      refine (h1.add h2).congr_deriv ?_
      simp only [w, w', S]; field_simp [hνc]; push_cast; ring
    have hwnorm_d : ∀ x > 0, HasDerivAt (fun t => ‖w t‖ ^ 2) (2 * (w' x * conj (w x)).re) x := by
      intro x hx
      have h1 : (fun t => ‖w t‖ ^ 2) = fun t => (w t * conj (w t)).re := funext fun t => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hd1 : HasDerivAt (fun t => (w t * conj (w t)).re)
          ((w' x * conj (w x) + w x * conj (w' x)).re) x := by
        have hcw : HasDerivAt (fun t => conj (w t)) (conj (w' x)) x :=
          Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hwd x hx)
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((hwd x hx).mul hcw)
      have hsimp : (w' x * conj (w x) + w x * conj (w' x)).re = 2 * (w' x * conj (w x)).re := by
        rw [Complex.add_re]
        have : (w x * conj (w' x)).re = (w' x * conj (w x)).re := by
          have := Complex.conj_re (w' x * conj (w x))
          rw [map_mul, Complex.conj_conj, mul_comm] at this; exact this
        linarith
      rw [h1]
      exact hd1.congr_deriv hsimp
    have hre_d : ∀ x > 0, HasDerivAt (fun t => (w' t * conj (w t)).re)
        (((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * w' x + (z - (μ : ℂ) + (E x : ℂ)) * w x - S x) *
          conj (w x) + w' x * conj (w' x)).re) x := fun x hx => by
      have hcw : HasDerivAt (fun t => conj (w t)) (conj (w' x)) x :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hwd x hx)
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((hw'd x hx).mul hcw)
    have hΦ_d : ∀ x > 0, HasDerivAt Φ
        (-(ν * ouW a x * ‖w' x‖ ^ 2) -
          (E x + ((1 - ν) / 2) * a * (a * x ^ 2 - 1) + z.re - μ) * ouW a x * ‖w x‖ ^ 2 +
          ouW a x * (S x * conj (w x)).re) x := by
      intro x hx
      have ht1 := ((hmd x).const_mul ν).mul (hre_d x hx)
      have ht2 := ((((hasDerivAt_id x).const_mul (((1 - ν) / 2) * a)).mul (hmd x)).mul
        (hwnorm_d x hx))
      refine (ht1.neg.add ht2).congr_deriv ?_
      have hww' : (w' x * conj (w' x)).re = ‖w' x‖ ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hzw : ((z - (μ : ℂ) + (E x : ℂ)) * w x * conj (w x)).re =
          (z.re - μ + E x) * ‖w x‖ ^ 2 := by
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_mul_ofReal]
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      have hre_split :
          ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * w' x + (z - (μ : ℂ) + (E x : ℂ)) * w x - S x) *
            conj (w x) + w' x * conj (w' x)).re =
          ν⁻¹ * (a * x * (w' x * conj (w x)).re + (z.re - μ + E x) * ‖w x‖ ^ 2 -
            (S x * conj (w x)).re) + ‖w' x‖ ^ 2 := by
        have e1 : (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * w' x + (z - (μ : ℂ) + (E x : ℂ)) * w x - S x) *
            conj (w x) =
            ((ν⁻¹ : ℝ) : ℂ) * ((((a * x : ℝ) : ℂ) * (w' x * conj (w x)) +
              (z - (μ : ℂ) + (E x : ℂ)) * w x * conj (w x)) - S x * conj (w x)) := by
          push_cast; ring
        rw [Complex.add_re, e1, Complex.re_ofReal_mul, Complex.sub_re, Complex.add_re,
          Complex.re_ofReal_mul, hzw, hww']
      rw [hre_split]
      simp only [Pi.mul_apply, id]
      field_simp [hν0.ne']; ring
    set G : ℝ → ℝ := fun x =>
      ν * ouW a x * ‖w' x‖ ^ 2 +
        (E x + ((1 - ν) / 2) * a * (a * x ^ 2 - 1) + z.re - μ) * ouW a x * ‖w x‖ ^ 2 -
        ouW a x * (S x * conj (w x)).re
    have hGc : ContinuousOn G (Icc (7 / 4) R) := by
      have hsub0 : Icc (7 / 4 : ℝ) R ⊆ Ici 0 := fun x hx => show (0 : ℝ) ≤ x by linarith [hx.1]
      have hc_u : ContinuousOn u (Icc (7 / 4) R) := (ouRep_spec ha hf).1.mono hsub0
      have hc_u' : ContinuousOn u' (Icc (7 / 4) R) := (ouRep_domain ha U).1.mono hsub0
      have hc_c : Continuous remoteChi := continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_remoteChi t).continuousAt
      have hc_c' : Continuous remoteChi' := continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_remoteChi' t).continuousAt
      have hc_c'' : ContinuousOn remoteChi'' (Icc (7 / 4) R) := by
        -- `remoteChi''` is continuous everywhere!
        have hc2 : Continuous quinticStep'' := by
          refine continuous_iff_continuousAt.mpr fun t => ?_
          rcases lt_trichotomy t 0 with ht | rfl | ht
          · exact (continuousAt_const (y := (0 : ℝ))).congr (by
              filter_upwards [Iio_mem_nhds ht] with s hs
              have hs0 : s ≤ 0 := (mem_Iio.mp hs).le
              simp [quinticStep'', hs0])
          · refine Metric.continuousAt_iff.mpr fun ε hε => ⟨min 1 (ε / 360), by positivity, fun s hs => ?_⟩
            simp only [dist_zero_right, Real.norm_eq_abs, quinticStep'', le_refl, ↓reduceIte] at hs ⊢
            by_cases hs0 : s ≤ 0
            · simp [hs0, hε]
            · push Not at hs0
              have hs1 : s < 1 := lt_of_lt_of_le (by rwa [abs_of_pos hs0] at hs) (min_le_left _ _)
              have hsε : s < ε / 360 := lt_of_lt_of_le (by rwa [abs_of_pos hs0] at hs) (min_le_right _ _)
              simp only [ite_eq_right_iff.mpr (fun h => absurd h hs0.not_ge),
                ite_eq_right_iff.mpr (fun h => absurd h hs1.not_ge)]
              have : |60 * s - 180 * s ^ 2 + 120 * s ^ 3| ≤ 360 * s :=
                abs_le.mpr ⟨by nlinarith, by nlinarith⟩
              linarith
          · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
            · exact (by fun_prop : Continuous fun s : ℝ => 60 * s - 180 * s ^ 2 + 120 * s ^ 3).continuousAt.congr
                (by filter_upwards [Ioo_mem_nhds ht ht1] with s hs; simp [quinticStep'', hs.1.not_ge, hs.2.not_ge])
            · refine Metric.continuousAt_iff.mpr fun ε hε => ⟨min 1 (ε / 360), by positivity, fun s hs => ?_⟩
              simp only [Real.dist_eq, quinticStep'', show ¬ ((1 : ℝ) ≤ 0) by norm_num, le_refl,
                ↓reduceIte, sub_zero] at hs ⊢
              by_cases hs1 : 1 ≤ s
              · simp [show ¬ s ≤ 0 by linarith, hs1, hε]
              · push Not at hs1
                have hs0 : 0 < s := by
                  have := (abs_lt.mp (lt_of_lt_of_le hs (min_le_left _ _))).1; linarith
                have hsε : 1 - s < ε / 360 := by
                  have := (abs_lt.mp (lt_of_lt_of_le hs (min_le_right _ _))).1; linarith
                simp only [ite_eq_right_iff.mpr (fun h => absurd h hs0.not_ge),
                  ite_eq_right_iff.mpr (fun h => absurd h hs1.not_ge)]
                have e : 60 * s - 180 * s ^ 2 + 120 * s ^ 3 = (1 - s) * (-60 * s * (2 * s - 1)) := by ring
                rw [e, abs_mul, abs_of_pos (by linarith)]
                have : |-60 * s * (2 * s - 1)| ≤ 360 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
                nlinarith
            · exact (continuousAt_const (y := (0 : ℝ))).congr (by
                filter_upwards [Ioi_mem_nhds ht1] with s hs
                have hs1 : 1 < s := mem_Ioi.mp hs
                simp [quinticStep'', show ¬ s ≤ 0 by linarith, hs1.le])
        exact (continuous_const.mul (hc2.comp (by fun_prop))).continuousOn
      have hc_w : ContinuousOn w (Icc (7 / 4) R) :=
        (Complex.continuous_ofReal.comp hc_c).continuousOn.mul hc_u
      have hc_w' : ContinuousOn w' (Icc (7 / 4) R) :=
        ((Complex.continuous_ofReal.comp hc_c).continuousOn.mul hc_u').add
          ((Complex.continuous_ofReal.comp hc_c').continuousOn.mul hc_u)
      have hc_S : ContinuousOn S (Icc (7 / 4) R) :=
        ((((Complex.continuous_ofReal.comp hc_c).continuousOn.mul (hFc.mono hsub0)).sub
          ((continuousOn_const.mul (Complex.continuous_ofReal.comp hc_c').continuousOn).mul hc_u')).sub
          ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc_c'')).mul hc_u)).add
          ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul hc_c')).continuousOn.mul hc_u)
      have hc_m : Continuous (ouW a) := by unfold ouW; fun_prop
      have hc_re : ContinuousOn (fun x => (S x * conj (w x)).re) (Icc (7 / 4) R) :=
        Complex.continuous_re.comp_continuousOn (hc_S.mul (Complex.continuous_conj.comp_continuousOn hc_w))
      exact (((continuousOn_const.mul hc_m.continuousOn).mul (hc_w'.norm.pow 2)).add
        ((((hEc.continuousOn.add ((continuousOn_const.mul ((continuousOn_const.mul (continuous_pow 2).continuousOn).sub continuousOn_const)))).add continuousOn_const).sub continuousOn_const).mul
          hc_m.continuousOn |>.mul (hc_w.norm.pow 2))).sub (hc_m.continuousOn.mul hc_re)
    have hftc : ∫ x in (7 / 4 : ℝ)..R, (-G x) = Φ R - Φ (7 / 4) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => by
          rw [uIcc_of_le (by linarith : (7 / 4 : ℝ) ≤ R)] at hx
          refine (hΦ_d x (by linarith [hx.1])).congr_deriv ?_
          simp only [G]; ring)
        (hGc.neg.intervalIntegrable_of_Icc (by linarith))
    have hΦ74 : Φ (7 / 4) = 0 := by
      simp only [Φ, w, w', remoteChi_eq_zero le_rfl, remoteChi'_eq_zero_of_le le_rfl,
        Complex.ofReal_zero, zero_mul, add_zero, map_zero, mul_zero, Complex.zero_re, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero]
    have hΦR : -Φ R ≤ ν * ouW a R * (u' R * conj (u R)).re := by
      have hwR : w R = u R := by simp [w, remoteChi_eq_one hR2]
      have hw'R : w' R = u' R := by simp [w', remoteChi_eq_one hR2, remoteChi'_eq_zero_of_ge hR2]
      simp only [Φ, hwR, hw'R]
      have hnn : 0 ≤ ((1 - ν) / 2) * a * R * ouW a R * ‖u R‖ ^ 2 := by
        have hm := (ouW_pos a R).le
        have h1ν : 0 ≤ 1 - ν := by linarith
        have hR0 : 0 ≤ R := by linarith
        positivity
      linarith
    have hGint : ∫ x in (7 / 4 : ℝ)..R, G x ≤ ν * ouW a R * (u' R * conj (u R)).re := by
      rw [intervalIntegral.integral_neg, hΦ74, sub_zero] at hftc
      linarith
    -- Pointwise lower bound on `G x` for `x ∈ [7/4, R]`:
    -- `G x ≥ (a / 2) m |w|² + E m |w|² - (1 / (2a)) m |S|²`
    have hGlow : ∀ x ∈ Icc (7 / 4 : ℝ) R,
        ((a / 2) * ouW a x * ‖w x‖ ^ 2 + E x * ouW a x * ‖w x‖ ^ 2) -
          (1 / (2 * a)) * (ouW a x * ‖S x‖ ^ 2) ≤ G x := by
      intro x hx
      have hm0 := (ouW_pos a x).le
      have hx2 : 3 ≤ x ^ 2 := by nlinarith [hx.1]
      have hc1 : a ≤ ((1 - ν) / 2) * a * (a * x ^ 2 - 1) + z.re - μ := by
        have : 3 * a - 1 ≤ a * x ^ 2 - 1 := by nlinarith
        have h1ν' : 0 ≤ 1 - ν := by linarith
        have h1ν : 0 ≤ ((1 - ν) / 2) * a := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h1ν]
      have hcs : (S x * conj (w x)).re ≤ (1 / (2 * a)) * ‖S x‖ ^ 2 + (a / 2) * ‖w x‖ ^ 2 := by
        have h1 : (S x * conj (w x)).re ≤ ‖S x‖ * ‖w x‖ := by
          calc (S x * conj (w x)).re ≤ ‖S x * conj (w x)‖ := Complex.re_le_norm _
            _ = ‖S x‖ * ‖w x‖ := by rw [norm_mul, Complex.norm_conj]
        have h2a : 2 * a * (‖S x‖ * ‖w x‖) ≤ ‖S x‖ ^ 2 + a ^ 2 * ‖w x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖S x‖ - a * ‖w x‖)]
        have h2 : ‖S x‖ * ‖w x‖ ≤ (1 / (2 * a)) * ‖S x‖ ^ 2 + (a / 2) * ‖w x‖ ^ 2 := by
          have : (2 * a) * (‖S x‖ * ‖w x‖) ≤ (2 * a) * ((1 / (2 * a)) * ‖S x‖ ^ 2 + (a / 2) * ‖w x‖ ^ 2) := by
            have e : (2 * a) * ((1 / (2 * a)) * ‖S x‖ ^ 2 + (a / 2) * ‖w x‖ ^ 2) =
                ‖S x‖ ^ 2 + a ^ 2 * ‖w x‖ ^ 2 := by field_simp [ha.ne']
            linarith
          exact le_of_mul_le_mul_left this (by positivity)
        linarith
      have hνw' : 0 ≤ ν * ouW a x * ‖w' x‖ ^ 2 := by positivity
      have hmul1 : a * ouW a x * ‖w x‖ ^ 2 ≤
          (((1 - ν) / 2) * a * (a * x ^ 2 - 1) + z.re - μ) * ouW a x * ‖w x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hm0) (sq_nonneg _)
      have hmul2 := mul_le_mul_of_nonneg_left hcs hm0
      simp only [G]; linarith
    -- Integrate `hGlow` on `[7/4, R]`
    have hsub0' : Icc (7 / 4 : ℝ) R ⊆ Ici 0 := fun x hx => show (0 : ℝ) ≤ x by linarith [hx.1]
    have hc_u : ContinuousOn u (Icc (7 / 4) R) := (ouRep_spec ha hf).1.mono hsub0'
    have hc_c : Continuous remoteChi := continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_remoteChi t).continuousAt
    have hc_w : ContinuousOn w (Icc (7 / 4) R) := (Complex.continuous_ofReal.comp hc_c).continuousOn.mul hc_u
    have hc_m : Continuous (ouW a) := by unfold ouW; fun_prop
    have hi1 : IntervalIntegrable (fun x => (a / 2) * ouW a x * ‖w x‖ ^ 2 + E x * ouW a x * ‖w x‖ ^ 2)
        volume (7 / 4) R :=
      (((continuousOn_const.mul hc_m.continuousOn).mul (hc_w.norm.pow 2)).add
        ((hEc.continuousOn.mul hc_m.continuousOn).mul (hc_w.norm.pow 2))).intervalIntegrable_of_Icc
        (by linarith)
    have hiS : IntervalIntegrable (fun x => (1 / (2 * a)) * (ouW a x * ‖S x‖ ^ 2)) volume (7 / 4) R := by
      have h1 : IntegrableOn (fun x => ouW a x * ‖S x‖ ^ 2) (Ioc (7 / 4) R) :=
        hS_int.mono_set Ioc_subset_Ioi_self
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (h1.const_mul (1 / (2 * a)))
    have hmon := intervalIntegral.integral_mono_on (by linarith : (7 / 4 : ℝ) ≤ R)
      (hi1.sub hiS) (hGc.intervalIntegrable_of_Icc (by linarith)) hGlow
    rw [intervalIntegral.integral_sub hi1 hiS] at hmon
    have hS_le : ∫ x in (7 / 4 : ℝ)..R, (1 / (2 * a)) * (ouW a x * ‖S x‖ ^ 2) ≤
        (1 / (2 * a)) * ∫ x in Ioi (7 / 4 : ℝ), ouW a x * ‖S x‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hS_int
        (ae_of_all _ fun x => mul_nonneg (ouW_pos a x).le (sq_nonneg _))
        (Eventually.of_forall fun x hx => hx.1)) (by positivity)
    -- Restrict LHS integral from `[7/4, R]` to `[2, R]` where `w = u`
    have hLHS_ge : (a / 2) * (∫ x in (2 : ℝ)..R, ouW a x * ‖u x‖ ^ 2) +
        (∫ x in (2 : ℝ)..R, E x * ouW a x * ‖u x‖ ^ 2) ≤
        ∫ x in (7 / 4 : ℝ)..R, ((a / 2) * ouW a x * ‖w x‖ ^ 2 + E x * ouW a x * ‖w x‖ ^ 2) := by
      have hspl := intervalIntegral.integral_add_adjacent_intervals
        (hi1.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith)]; exact ⟨by norm_num, hR2⟩)))
        (hi1.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact ⟨by norm_num, hR2⟩)))
      have h74_2_nn : 0 ≤ ∫ x in (7 / 4 : ℝ)..2, ((a / 2) * ouW a x * ‖w x‖ ^ 2 + E x * ouW a x * ‖w x‖ ^ 2) :=
        intervalIntegral.integral_nonneg (by norm_num) fun x _ =>
          add_nonneg (mul_nonneg (mul_nonneg (by positivity) (ouW_pos a x).le) (sq_nonneg _))
            (mul_nonneg (mul_nonneg (hE0 x) (ouW_pos a x).le) (sq_nonneg _))
      have h2R_eq : ∫ x in (2 : ℝ)..R, ((a / 2) * ouW a x * ‖w x‖ ^ 2 + E x * ouW a x * ‖w x‖ ^ 2) =
          (a / 2) * (∫ x in (2 : ℝ)..R, ouW a x * ‖u x‖ ^ 2) +
            ∫ x in (2 : ℝ)..R, E x * ouW a x * ‖u x‖ ^ 2 := by
        have hcongr : ∫ x in (2 : ℝ)..R, ((a / 2) * ouW a x * ‖w x‖ ^ 2 + E x * ouW a x * ‖w x‖ ^ 2) =
            ∫ x in (2 : ℝ)..R, ((a / 2) * (ouW a x * ‖u x‖ ^ 2) + E x * ouW a x * ‖u x‖ ^ 2) :=
          intervalIntegral.integral_congr fun x hx => by
            rw [uIcc_of_le hR2] at hx
            simp only [w, remoteChi_eq_one hx.1, Complex.ofReal_one, one_mul]; ring
        rw [hcongr, intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
        · exact (continuousOn_const.mul ((hc_m.continuousOn.mul (hc_u.norm.pow 2)).mono
            (Icc_subset_Icc (by norm_num : (7 / 4 : ℝ) ≤ 2) le_rfl))).intervalIntegrable_of_Icc hR2
        · exact (((hEc.continuousOn.mul hc_m.continuousOn).mul (hc_u.norm.pow 2)).mono
            (Icc_subset_Icc (by norm_num : (7 / 4 : ℝ) ≤ 2) le_rfl)).intervalIntegrable_of_Icc hR2
      linarith
    linarith
  -- Now let `R → ∞` along a sequence where `ouW a R * ‖u' R‖ * ‖u R‖ → 0`
  have hu_int : IntegrableOn (fun x => ouW a x * ‖u x‖ ^ 2) (Ioi (2 : ℝ)) := by
    have h1 := AgmonScalar.integrableOn_sq_of_memLp ha
      ((Lp.memLp (U : Lp ℂ 2 (ouMeasure a))).ae_eq (ouRep_spec ha hf).2.1)
    exact h1.mono_set (Ioi_subset_Ioi (by norm_num))
  have hu'_int : IntegrableOn (fun x => ouW a x * ‖u' x‖ ^ 2) (Ioi (2 : ℝ)) :=
    (AgmonScalar.integrableOn_sq_of_memLp ha (ouRepD_L2 ha U).1).mono_set
      (Ioi_subset_Ioi (by norm_num))
  have hprod_int : IntegrableOn (fun x => ouW a x * (‖u' x‖ ^ 2 + ‖u x‖ ^ 2)) (Ioi (2 : ℝ)) := by
    refine (hu'_int.add hu_int).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  -- Show LHS ≤ RHS by showing LHS ≤ RHS + ε for every `ε > 0`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have ht1 : Tendsto (fun R : ℝ => ∫ x in (2 : ℝ)..R, ouW a x * ‖u x‖ ^ 2) atTop
      (𝓝 (∫ x in Ioi (2 : ℝ), ouW a x * ‖u x‖ ^ 2)) :=
    intervalIntegral_tendsto_integral_Ioi 2 hu_int tendsto_id
  have ht2 : Tendsto (fun R : ℝ => ∫ x in (2 : ℝ)..R, E x * ouW a x * ‖u x‖ ^ 2) atTop
      (𝓝 (∫ x in Ioi (2 : ℝ), E x * ouW a x * ‖u x‖ ^ 2)) :=
    intervalIntegral_tendsto_integral_Ioi 2 hEu_int tendsto_id
  have ht := (ht1.const_mul (a / 2)).add ht2
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (by positivity)
  -- No `R₁ ≥ max 2 R₀` can have `ouW a R * (‖u' R‖² + ‖u R‖²) ≥ ε` for all `R ≥ R₁`,
  -- otherwise the integral on `(R₁, ∞)` would be infinite!
  have hex : ∃ R ≥ max 2 R₀, ouW a R * (‖u' R‖ ^ 2 + ‖u R‖ ^ 2) < ε := by
    by_contra hall
    push Not at hall
    set R₁ := max 2 R₀
    have hsub : Ioi R₁ ⊆ Ioi (2 : ℝ) := Ioi_subset_Ioi (le_max_left 2 R₀)
    have hint1 : IntegrableOn (fun x => ouW a x * (‖u' x‖ ^ 2 + ‖u x‖ ^ 2)) (Ioi R₁) :=
      hprod_int.mono_set hsub
    set I0 := ∫ x in Ioi R₁, ouW a x * (‖u' x‖ ^ 2 + ‖u x‖ ^ 2)
    have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (ouW_pos a x).le (by positivity)
    set M := I0 / ε + 1
    have hM : 0 < M := by positivity
    have hsub2 : Ioc R₁ (R₁ + M) ⊆ Ioi R₁ := fun x hx => hx.1
    have hmono : ∫ _ in Ioc R₁ (R₁ + M), ε ≤
        ∫ x in Ioc R₁ (R₁ + M), ouW a x * (‖u' x‖ ^ 2 + ‖u x‖ ^ 2) :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint1.mono_set hsub2) measurableSet_Ioc fun x hx => hall x hx.1.le
    have hle_I0 : ∫ x in Ioc R₁ (R₁ + M), ouW a x * (‖u' x‖ ^ 2 + ‖u x‖ ^ 2) ≤ I0 :=
      setIntegral_mono_set hint1 (ae_of_all _ fun x => mul_nonneg (ouW_pos a x).le (by positivity))
        (Eventually.of_forall hsub2)
    have heval : ∫ _ in Ioc R₁ (R₁ + M), ε = M * ε := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
      ring
    have hMε : M * ε = I0 + ε := by simp only [M]; field_simp [hε.ne']
    linarith
  obtain ⟨R, hR, hRsm⟩ := hex
  have hR2 : 2 ≤ R := (le_max_left 2 R₀).trans hR
  have hRR₀ : R₀ ≤ R := (le_max_right 2 R₀).trans hR
  have hclose := hR₀ R hRR₀
  rw [Real.dist_eq] at hclose
  have hbd := hkey R hR2
  have hcross : ν * ouW a R * (u' R * conj (u R)).re ≤ ε / 2 := by
    have h1 : (u' R * conj (u R)).re ≤ (‖u' R‖ ^ 2 + ‖u R‖ ^ 2) / 2 := by
      calc (u' R * conj (u R)).re ≤ ‖u' R * conj (u R)‖ := Complex.re_le_norm _
        _ = ‖u' R‖ * ‖u R‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ (‖u' R‖ ^ 2 + ‖u R‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖u' R‖ - ‖u R‖)]
    have h2 : ν * ouW a R * (u' R * conj (u R)).re ≤
        1 * ouW a R * ((‖u' R‖ ^ 2 + ‖u R‖ ^ 2) / 2) := by
      have hm0 := (ouW_pos a R).le
      have hnn : 0 ≤ (‖u' R‖ ^ 2 + ‖u R‖ ^ 2) / 2 := by positivity
      calc ν * ouW a R * (u' R * conj (u R)).re
          ≤ ν * ouW a R * ((‖u' R‖ ^ 2 + ‖u R‖ ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1 * ouW a R * ((‖u' R‖ ^ 2 + ‖u R‖ ^ 2) / 2) := by gcongr
    linarith
  linarith [(abs_le.mp hclose.le).1, hbd, hcross]

end ODEAndBarrier

/-! ### Section 3: Inner strip constant sum, Wronskian, and reduction of order -/

section InnerEngine

/-- **Constant-sum integration on `[-Z, Z]`** (`prelowv4:constant-sum`, paper lines 11799–11814):
if `d` is `C²` on `[-Z, Z]` (`Z > 0`), `‖d' (-Z)‖ ≤ ε_e`, and `‖d'' η‖ ≤ ε_d` on `[-Z, Z]`, then
for all `η ∈ [-Z, Z]`, `‖d' η‖ ≤ ε_e + 2 Z ε_d` and `‖d η - d (-Z)‖ ≤ 2 Z ε_e + 4 Z² ε_d`. -/
theorem inner_constant_sum {Z εe εd : ℝ} {d d' d'' : ℝ → ℂ}
    (hZ : 0 < Z) (hεe : 0 ≤ εe) (hεd : 0 ≤ εd)
    (hd : ∀ η ∈ Icc (-Z) Z, HasDerivAt d (d' η) η)
    (hd' : ∀ η ∈ Icc (-Z) Z, HasDerivAt d' (d'' η) η)
    (hd''c : ContinuousOn d'' (Icc (-Z) Z))
    (hinit : ‖d' (-Z)‖ ≤ εe)
    (hb : ∀ η ∈ Icc (-Z) Z, ‖d'' η‖ ≤ εd) :
    ∀ η ∈ Icc (-Z) Z,
      ‖d' η‖ ≤ εe + 2 * Z * εd ∧ ‖d η - d (-Z)‖ ≤ 2 * Z * εe + 4 * Z ^ 2 * εd := by
  have hd'c : ContinuousOn d' (Icc (-Z) Z) := fun t ht => (hd' t ht).continuousAt.continuousWithinAt
  have h1 : ∀ η ∈ Icc (-Z) Z, ‖d' η‖ ≤ εe + 2 * Z * εd := by
    intro η hη
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd' t (by rw [uIcc_of_le hη.1] at ht; exact ⟨ht.1, ht.2.trans hη.2⟩))
      ((hd''c.mono (by rw [uIcc_of_le hη.1]; exact Icc_subset_Icc le_rfl hη.2)).intervalIntegrable)
    have hint : ‖∫ t in (-Z)..η, d'' t‖ ≤ εd * |η - (-Z)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
        rw [uIoc_of_le hη.1] at ht; exact hb t ⟨ht.1.le, ht.2.trans hη.2⟩
    have hlen : |η - (-Z)| ≤ 2 * Z := by
      rw [abs_of_nonneg (by linarith [hη.1])]; linarith [hη.2]
    have hsub : d' η = d' (-Z) + ∫ t in (-Z)..η, d'' t := by linear_combination -hftc
    calc ‖d' η‖ ≤ ‖d' (-Z)‖ + ‖∫ t in (-Z)..η, d'' t‖ := by rw [hsub]; exact norm_add_le _ _
      _ ≤ εe + εd * (2 * Z) := add_le_add hinit (hint.trans (mul_le_mul_of_nonneg_left hlen hεd))
      _ = εe + 2 * Z * εd := by ring
  refine fun η hη => ⟨h1 η hη, ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by rw [uIcc_of_le hη.1] at ht; exact ⟨ht.1, ht.2.trans hη.2⟩))
    ((hd'c.mono (by rw [uIcc_of_le hη.1]; exact Icc_subset_Icc le_rfl hη.2)).intervalIntegrable)
  rw [← hftc]
  have hint : ‖∫ t in (-Z)..η, d' t‖ ≤ (εe + 2 * Z * εd) * |η - (-Z)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le hη.1] at ht; exact h1 t ⟨ht.1.le, ht.2.trans hη.2⟩
  have hlen : |η - (-Z)| ≤ 2 * Z := by
    rw [abs_of_nonneg (by linarith [hη.1])]; linarith [hη.2]
  calc ‖∫ t in (-Z)..η, d' t‖ ≤ (εe + 2 * Z * εd) * (2 * Z) :=
        hint.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
    _ = 2 * Z * εe + 4 * Z ^ 2 * εd := by ring

/-- `fundY1' η = innerQ η * innerTheta η` has derivative `innerQ η * (1 - innerTheta η) * fundY1 η`,
i.e., `ϑ''' = q (1 - ϑ) ϑ'`! -/
lemma hasDerivAt_fundY1' (η : ℝ) :
    HasDerivAt fundY1' (innerQ η * (1 - innerTheta η) * fundY1 η) η := by
  have hq : HasDerivAt innerQ (-(innerQ η * fundY1 η)) η := by
    have h := ((hasDerivAt_innerTheta η).neg.exp).div_const 2
    exact h.congr_deriv (by unfold innerQ fundY1; simp only [Pi.neg_apply]; ring)
  have hθ := hasDerivAt_innerTheta η
  have heq : fundY1' = fun t => innerQ t * innerTheta t := funext fun t => by
    unfold fundY1' innerQ; ring
  rw [heq]
  exact (hq.mul hθ).congr_deriv (by unfold fundY1; ring)

/-- **Wronskian identity on `[-Z, Z]`** (`prelowv4:inner`, paper lines 11829–11849):
if `u` solves `u'' - q (1 - ϑ) u = q ϑ d₀ + F` on `[-Z, Z]` (`Z > 0`), then
`[ϑ' u' - ϑ'' u]_{-Z}^Z = d₀ * ∫_{-Z}^Z ϑ' q ϑ + ∫_{-Z}^Z ϑ' F`. -/
theorem inner_wronskian_identity {Z : ℝ} {d₀ : ℂ} {u u' u'' F : ℝ → ℂ}
    (hZ : 0 < Z)
    (hu : ∀ η ∈ Icc (-Z) Z, HasDerivAt u (u' η) η)
    (hu' : ∀ η ∈ Icc (-Z) Z, HasDerivAt u' (u'' η) η)
    (hFc : ContinuousOn F (Icc (-Z) Z))
    (hode : ∀ η ∈ Icc (-Z) Z,
      u'' η - ((innerQ η * (1 - innerTheta η) : ℝ) : ℂ) * u η =
        ((innerQ η * innerTheta η : ℝ) : ℂ) * d₀ + F η) :
    ((fundY1 Z : ℂ) * u' Z - (fundY1' Z : ℂ) * u Z) -
      ((fundY1 (-Z) : ℂ) * u' (-Z) - (fundY1' (-Z) : ℂ) * u (-Z)) =
    d₀ * ((∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η : ℝ) : ℂ) +
      ∫ η in (-Z)..Z, (fundY1 η : ℂ) * F η := by
  have hW_d : ∀ η ∈ Icc (-Z) Z,
      HasDerivAt (fun t => (fundY1 t : ℂ) * u' t - (fundY1' t : ℂ) * u t)
        (d₀ * ((fundY1 η * innerQ η * innerTheta η : ℝ) : ℂ) + (fundY1 η : ℂ) * F η) η := by
    intro η hη
    have h1 := ((hasDerivAt_fundY1 η).ofReal_comp).mul (hu' η hη)
    have h2 := ((hasDerivAt_fundY1' η).ofReal_comp).mul (hu η hη)
    refine (h1.sub h2).congr_deriv ?_
    have ho := hode η hη
    have hu2 : u'' η = ((innerQ η * (1 - innerTheta η) : ℝ) : ℂ) * u η +
        ((innerQ η * innerTheta η : ℝ) : ℂ) * d₀ + F η := by linear_combination ho
    rw [hu2]; push_cast; ring
  have hcY1 : Continuous fundY1 := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_fundY1 t).continuousAt
  have hcθ : Continuous innerTheta := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_innerTheta t).continuousAt
  have hcQ : Continuous innerQ := (Real.continuous_exp.comp hcθ.neg).div_const 2
  have hi1 : IntervalIntegrable (fun η => d₀ * ((fundY1 η * innerQ η * innerTheta η : ℝ) : ℂ))
      volume (-Z) Z :=
    (continuous_const.mul (Complex.continuous_ofReal.comp ((hcY1.mul hcQ).mul hcθ))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun η => (fundY1 η : ℂ) * F η) volume (-Z) Z :=
    ((Complex.continuous_ofReal.comp hcY1).continuousOn.mul hFc).intervalIntegrable_of_Icc (by linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun η hη => hW_d η (by rwa [uIcc_of_le (by linarith)] at hη)) (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal] at hftc
  exact hftc.symm

/-- Lower bound on `thw = -fundY1` on `[0, ∞)`: `exp (-η / √2) / √(2 e) ≤ -fundY1 η`
and `-fundY1 η ≤ Cplus * exp (-η / √2)`. -/
lemma neg_fundY1_exp_bounds {η : ℝ} (hη : 0 ≤ η) :
    Real.exp (-(η / Real.sqrt 2)) / Real.sqrt (2 * Real.exp 1) ≤ -fundY1 η ∧
      -fundY1 η ≤ Cplus * Real.exp (-(η / Real.sqrt 2)) := by
  obtain ⟨hlo, hhi⟩ := innerTheta_bounds_pos hη
  have hθ0 := innerTheta_pos η
  have hθ1 := innerTheta_le_one hη
  have hF := innerF_ge_sq_div hθ0.le hθ1
  constructor
  · have heq : -fundY1 η = Real.sqrt (innerF (innerTheta η)) := by unfold fundY1; ring
    rw [heq]
    calc Real.exp (-(η / Real.sqrt 2)) / Real.sqrt (2 * Real.exp 1)
        ≤ innerTheta η / Real.sqrt (2 * Real.exp 1) :=
          div_le_div_of_nonneg_right hlo (Real.sqrt_nonneg _)
      _ = Real.sqrt (innerTheta η ^ 2 / (2 * Real.exp 1)) := by
          rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hθ0.le]
      _ ≤ Real.sqrt (innerF (innerTheta η)) := Real.sqrt_le_sqrt hF
  · have h1 := abs_fundY1_le η
    rw [abs_of_neg (fundY1_neg η)] at h1
    exact h1.trans hhi

/-- On `[-Z, 0]`, `thw 0 ≤ -fundY1 η ≤ 1` (since `(-fundY1)' = -fundY1' < 0`). -/
lemma neg_fundY1_cold_bounds {η : ℝ} (hη : η ≤ 0) :
    -fundY1 0 ≤ -fundY1 η ∧ -fundY1 η ≤ 1 := by
  refine ⟨?_, by linarith [(fundY1_bounds η).1]⟩
  have hftc : ∫ t in η..0, fundY1' t = fundY1 0 - fundY1 η :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_fundY1 t)
      ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_fundY1' t).continuousAt).intervalIntegrable _ _)
  have hnn : 0 ≤ ∫ t in η..0, fundY1' t :=
    intervalIntegral.integral_nonneg hη fun t _ => fundY1'_nonneg t
  linarith

/-- Cold decay of `fundY1' (-Z)`: for `Z ≥ 0`, `innerTheta (-Z) ≥ (-fundY1 0) * Z` and
`fundY1' (-Z) ≤ exp (-( (-fundY1 0) * Z / 2))`. -/
lemma fundY1'_cold_decay {Z : ℝ} (hZ : 0 ≤ Z) :
    fundY1' (-Z) ≤ Real.exp (-((-fundY1 0) * Z / 2)) := by
  have hθ_ge : (-fundY1 0) * Z ≤ innerTheta (-Z) := by
    have hftc : ∫ t in (-Z)..0, fundY1 t = innerTheta 0 - innerTheta (-Z) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_innerTheta t)
        ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_fundY1 t).continuousAt).intervalIntegrable _ _)
    have hmono : ∫ t in (-Z)..0, fundY1 t ≤ ∫ _ in (-Z)..0, fundY1 0 :=
      intervalIntegral.integral_mono_on (by linarith)
        ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_fundY1 t).continuousAt).intervalIntegrable _ _)
        intervalIntegrable_const fun t ht => by linarith [(neg_fundY1_cold_bounds ht.2).1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hθ0 := innerTheta_pos 0
    linarith
  have hθ_pos := innerTheta_pos (-Z)
  have hxe : innerTheta (-Z) ≤ 2 * Real.exp (innerTheta (-Z) / 2) := by
    have := Real.add_one_le_exp (innerTheta (-Z) / 2); linarith
  unfold fundY1'
  have hmul : Real.exp (-innerTheta (-Z)) * innerTheta (-Z) ≤
      2 * Real.exp (-(innerTheta (-Z) / 2)) := by
    calc Real.exp (-innerTheta (-Z)) * innerTheta (-Z)
        ≤ Real.exp (-innerTheta (-Z)) * (2 * Real.exp (innerTheta (-Z) / 2)) :=
          mul_le_mul_of_nonneg_left hxe (Real.exp_pos _).le
      _ = 2 * (Real.exp (-innerTheta (-Z)) * Real.exp (innerTheta (-Z) / 2)) := by ring
      _ = 2 * Real.exp (-(innerTheta (-Z) / 2)) := by rw [← Real.exp_add]; ring_nf
  calc innerTheta (-Z) * Real.exp (-innerTheta (-Z)) / 2
      = Real.exp (-innerTheta (-Z)) * innerTheta (-Z) / 2 := by ring
    _ ≤ Real.exp (-(innerTheta (-Z) / 2)) := by linarith
    _ ≤ Real.exp (-((-fundY1 0) * Z / 2)) := Real.exp_le_exp.mpr (by linarith)

/-- **Two-sided reduction of order** (`prelowv4:translation`, paper lines 11851–11889):
put `h = -fundY1 > 0`, `τ = u 0 / h 0`, `W η = u η - τ * h η`.
If `u'' - q (1 - ϑ) u = F_tot` on `[-Z, Z]` (`Z ≥ 1`) with `‖F_tot η‖ ≤ ε`,
`‖h (-Z) * u' (-Z) - (-fundY1' (-Z)) * u (-Z)‖ ≤ Jc`, and
`‖h Z * u' Z - (-fundY1' Z) * u Z‖ ≤ h Z * Mh`, then for ALL `η ∈ [-Z, Z]`:
`‖u η - τ * (h η : ℂ)‖ ≤ C_red * ((1 + Z) ^ 2 * ε + Z * Jc + Mh)`
with an explicit universal constant `C_red`! -/
theorem inner_reduction_of_order {Z ε Jc Mh : ℝ} {u u' u'' Ftot : ℝ → ℂ}
    (hZ : 1 ≤ Z) (hε : 0 ≤ ε) (hJc : 0 ≤ Jc) (hMh : 0 ≤ Mh)
    (hu : ∀ η ∈ Icc (-Z) Z, HasDerivAt u (u' η) η)
    (hu' : ∀ η ∈ Icc (-Z) Z, HasDerivAt u' (u'' η) η)
    (hFc : ContinuousOn Ftot (Icc (-Z) Z))
    (hode : ∀ η ∈ Icc (-Z) Z,
      u'' η - ((innerQ η * (1 - innerTheta η) : ℝ) : ℂ) * u η = Ftot η)
    (hFbd : ∀ η ∈ Icc (-Z) Z, ‖Ftot η‖ ≤ ε)
    (hcold : ‖((-fundY1 (-Z) : ℝ) : ℂ) * u' (-Z) - ((-fundY1' (-Z) : ℝ) : ℂ) * u (-Z)‖ ≤ Jc)
    (hhot : ‖((-fundY1 Z : ℝ) : ℂ) * u' Z - ((-fundY1' Z : ℝ) : ℂ) * u Z‖ ≤
      (-fundY1 Z) * Mh) :
    let h := fun η => -fundY1 η
    let τ : ℂ := u 0 / (h 0 : ℂ)
    let C_red : ℝ := max (1 / (h 0) ^ 2) (4 * Cplus ^ 2 * (2 * Real.exp 1) * Real.sqrt 2)
    ∀ η ∈ Icc (-Z) Z,
      ‖u η - τ * (h η : ℂ)‖ ≤ C_red * ((1 + Z) ^ 2 * ε + Z * Jc + Mh) := by
  intro h τ C_red
  set h' : ℝ → ℝ := fun η => -fundY1' η
  have hh_pos : ∀ η, 0 < h η := fun η => by simp only [h]; linarith [(fundY1_bounds η).2]
  have hh_d : ∀ η, HasDerivAt h (h' η) η := fun η => (hasDerivAt_fundY1 η).neg
  have hh'_d : ∀ η, HasDerivAt h' (innerQ η * (1 - innerTheta η) * h η) η := fun η => by
    refine (hasDerivAt_fundY1' η).neg.congr_deriv ?_; simp only [h]; ring
  set W : ℝ → ℂ := fun η => u η - τ * (h η : ℂ)
  set W' : ℝ → ℂ := fun η => u' η - τ * (h' η : ℂ)
  set J : ℝ → ℂ := fun η => (h η : ℂ) * u' η - (h' η : ℂ) * u η
  have hW0 : W 0 = 0 := by
    simp only [W, τ]
    have h0ne : (h 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hh_pos 0).ne'
    rw [div_mul_cancel₀ _ h0ne, sub_self]
  have hJW : ∀ η, J η = (h η : ℂ) * W' η - (h' η : ℂ) * W η := fun η => by
    simp only [J, W, W']; ring
  have hJd : ∀ η ∈ Icc (-Z) Z, HasDerivAt J ((h η : ℂ) * Ftot η) η := fun η hη => by
    have h1 := ((hh_d η).ofReal_comp).mul (hu' η hη)
    have h2 := ((hh'_d η).ofReal_comp).mul (hu η hη)
    refine (h1.sub h2).congr_deriv ?_
    have ho := hode η hη
    have hu2 : u'' η = ((innerQ η * (1 - innerTheta η) : ℝ) : ℂ) * u η + Ftot η := by
      linear_combination ho
    rw [hu2]; push_cast; ring
  have hWh_d : ∀ η ∈ Icc (-Z) Z, HasDerivAt (fun t => W t / (h t : ℂ)) (J η / ((h η : ℂ) ^ 2)) η := by
    intro η hη
    have hWd : HasDerivAt W (W' η) η := (hu η hη).sub (((hh_d η).ofReal_comp).const_mul τ)
    have hne : (h η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hh_pos η).ne'
    refine (hWd.div ((hh_d η).ofReal_comp) hne).congr_deriv ?_
    rw [hJW η]; ring
  have hc_h : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh_d t).continuousAt
  have hc_h' : Continuous h' := continuous_iff_continuousAt.mpr fun t => (hh'_d t).continuousAt
  have hc_u : ContinuousOn u (Icc (-Z) Z) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hc_u' : ContinuousOn u' (Icc (-Z) Z) := fun t ht => (hu' t ht).continuousAt.continuousWithinAt
  have hc_J : ContinuousOn J (Icc (-Z) Z) :=
    ((Complex.continuous_ofReal.comp hc_h).continuousOn.mul hc_u').sub
      ((Complex.continuous_ofReal.comp hc_h').continuousOn.mul hc_u)
  have hW_rep : ∀ η ∈ Icc (-Z) Z,
      W η = (h η : ℂ) * ∫ s in (0 : ℝ)..η, J s / ((h s : ℂ) ^ 2) := by
    intro η hη
    have h0I : (0 : ℝ) ∈ Icc (-Z) Z := ⟨by linarith, by linarith⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hWh_d t (uIcc_subset_Icc h0I hη ht))
      ((hc_J.mono (uIcc_subset_Icc h0I hη)).div
        ((Complex.continuous_ofReal.comp hc_h).pow 2).continuousOn
        (fun t _ => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hh_pos t).ne')) |>.intervalIntegrable)
    rw [hW0, zero_div, sub_zero] at hftc
    have hne : (h η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hh_pos η).ne'
    rw [hftc, mul_div_cancel₀ _ hne]
  have hC1 : 1 / (h 0) ^ 2 ≤ C_red := le_max_left _ _
  have hC2 : 4 * Cplus ^ 2 * (2 * Real.exp 1) * Real.sqrt 2 ≤ C_red := le_max_right _ _
  have hCred0 : 0 ≤ C_red := le_trans (by positivity) hC1
  intro η hη
  show ‖W η‖ ≤ _
  rcases le_or_gt η 0 with hη0 | hη0
  · -- Cold side `-Z ≤ η ≤ 0`: `h 0 ≤ h s ≤ 1`
    have hJb : ∀ s ∈ Icc (-Z) 0, ‖J s‖ ≤ Jc + Z * ε := by
      intro s hs
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hJd t (by rw [uIcc_of_le hs.1] at ht; exact ⟨ht.1, by linarith [ht.2, hs.2]⟩))
        (((Complex.continuous_ofReal.comp hc_h).continuousOn.mul hFc).mono
          (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl (by linarith [hs.2])) |>.intervalIntegrable)
      have heq : J s = J (-Z) + ∫ t in (-Z)..s, (h t : ℂ) * Ftot t := by linear_combination -hftc
      have hint : ‖∫ t in (-Z)..s, (h t : ℂ) * Ftot t‖ ≤ ε * |s - (-Z)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
          rw [uIoc_of_le hs.1] at ht
          have htI : t ∈ Icc (-Z) Z := ⟨ht.1.le, by linarith [ht.2, hs.2]⟩
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hh_pos t)]
          have ht1 : h t ≤ 1 := (neg_fundY1_cold_bounds (ht.2.trans hs.2)).2
          exact (mul_le_mul ht1 (hFbd t htI) (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
      have hlen : |s - (-Z)| ≤ Z := by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
      calc ‖J s‖ ≤ ‖J (-Z)‖ + ‖∫ t in (-Z)..s, (h t : ℂ) * Ftot t‖ := by rw [heq]; exact norm_add_le _ _
        _ ≤ Jc + ε * Z := add_le_add hcold (hint.trans (mul_le_mul_of_nonneg_left hlen hε))
        _ = Jc + Z * ε := by ring
    rw [hW_rep η hη, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hh_pos η)]
    have hhint : ‖∫ s in (0 : ℝ)..η, J s / ((h s : ℂ) ^ 2)‖ ≤
        ((Jc + Z * ε) / (h 0) ^ 2) * |η - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
        rw [uIoc_of_ge hη0] at hs
        have hsI : s ∈ Icc (-Z) 0 := ⟨by linarith [hη.1, hs.1], hs.2⟩
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hh_pos s)]
        exact div_le_div₀ (by positivity) (hJb s hsI) (pow_pos (hh_pos 0) 2)
          (pow_le_pow_left₀ (hh_pos 0).le (neg_fundY1_cold_bounds hsI.2).1 2)
    have hlen : |η - 0| ≤ Z := by rw [sub_zero, abs_of_nonpos hη0]; linarith [hη.1]
    have hη1 : h η ≤ 1 := (neg_fundY1_cold_bounds hη0).2
    have hbd : h η * ‖∫ s in (0 : ℝ)..η, J s / ((h s : ℂ) ^ 2)‖ ≤
        (1 / (h 0) ^ 2) * (Z * Jc + Z ^ 2 * ε) := by
      calc h η * ‖∫ s in (0 : ℝ)..η, J s / ((h s : ℂ) ^ 2)‖
          ≤ 1 * (((Jc + Z * ε) / (h 0) ^ 2) * Z) :=
            mul_le_mul hη1 (hhint.trans (mul_le_mul_of_nonneg_left hlen (by positivity)))
              (norm_nonneg _) zero_le_one
        _ = (1 / (h 0) ^ 2) * (Z * Jc + Z ^ 2 * ε) := by ring
    have hZ2 : Z ^ 2 * ε ≤ (1 + Z) ^ 2 * ε := by
      apply mul_le_mul_of_nonneg_right _ hε; nlinarith
    calc h η * ‖∫ s in (0 : ℝ)..η, J s / ((h s : ℂ) ^ 2)‖
        ≤ (1 / (h 0) ^ 2) * (Z * Jc + Z ^ 2 * ε) := hbd
      _ ≤ C_red * ((1 + Z) ^ 2 * ε + Z * Jc + Mh) :=
          mul_le_mul hC1 (by linarith) (by positivity) hCred0
  · -- Hot side `0 < η ≤ Z`: `e^{-s/√2}/√(2e) ≤ h s ≤ Cplus e^{-s/√2}`
    set s2 := Real.sqrt 2
    set c_lo := Real.sqrt (2 * Real.exp 1)
    have hs2 : 0 < s2 := Real.sqrt_pos.mpr two_pos
    have hclo : 0 < c_lo := Real.sqrt_pos.mpr (by positivity)
    have hCp := Cplus_pos
    -- Backward integration of `J' = h Ftot` from `Z` to `s ∈ [0, Z]`
    have hJb : ∀ s ∈ Icc (0 : ℝ) Z,
        ‖J s‖ ≤ h Z * Mh + Cplus * s2 * ε * Real.exp (-(s / s2)) := by
      intro s hs
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hJd t (by rw [uIcc_of_le hs.2] at ht; exact ⟨by linarith [hs.1, ht.1], ht.2⟩))
        (((Complex.continuous_ofReal.comp hc_h).continuousOn.mul hFc).mono
          (by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc (by linarith [hs.1]) le_rfl) |>.intervalIntegrable)
      have heq : J s = J Z - ∫ t in s..Z, (h t : ℂ) * Ftot t := by linear_combination hftc
      have hint : ‖∫ t in s..Z, (h t : ℂ) * Ftot t‖ ≤ Cplus * s2 * ε * Real.exp (-(s / s2)) := by
        have h1 : ‖∫ t in s..Z, (h t : ℂ) * Ftot t‖ ≤ ∫ t in s..Z, ‖(h t : ℂ) * Ftot t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs.2
        have h2 : ∫ t in s..Z, ‖(h t : ℂ) * Ftot t‖ ≤
            ∫ t in s..Z, Cplus * ε * Real.exp (-(t / s2)) := by
          refine intervalIntegral.integral_mono_on hs.2
            ((((Complex.continuous_ofReal.comp hc_h).continuousOn.mul hFc).mono
              (Icc_subset_Icc (by linarith [hs.1]) le_rfl)).norm.intervalIntegrable_of_Icc hs.2)
            ((continuous_const.mul (by fun_prop)).intervalIntegrable s Z) fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hh_pos t)]
          have ht0 : 0 ≤ t := hs.1.trans ht.1
          have hht := (neg_fundY1_exp_bounds ht0).2
          have hFt := hFbd t ⟨by linarith, ht.2⟩
          calc h t * ‖Ftot t‖ ≤ (Cplus * Real.exp (-(t / s2))) * ε :=
                mul_le_mul hht hFt (norm_nonneg _) (by positivity)
            _ = Cplus * ε * Real.exp (-(t / s2)) := by ring
        have heval : ∫ t in s..Z, Cplus * ε * Real.exp (-(t / s2)) =
            Cplus * s2 * ε * (Real.exp (-(s / s2)) - Real.exp (-(Z / s2))) := by
          have hd : ∀ t, HasDerivAt (fun x => -(Cplus * s2 * ε * Real.exp (-(x / s2))))
              (Cplus * ε * Real.exp (-(t / s2))) t := fun t => by
            have h1 := ((hasDerivAt_id t).div_const s2).neg.exp.const_mul (Cplus * s2 * ε) |>.neg
            refine h1.congr_deriv ?_; simp only [Pi.neg_apply, id]; field_simp [hs2.ne']
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
            ((continuous_const.mul (by fun_prop)).intervalIntegrable s Z)
          linarith
        have : 0 ≤ Cplus * s2 * ε * Real.exp (-(Z / s2)) := by positivity
        linarith
      calc ‖J s‖ ≤ ‖J Z‖ + ‖∫ t in s..Z, (h t : ℂ) * Ftot t‖ := by rw [heq]; exact norm_sub_le _ _
        _ ≤ h Z * Mh + Cplus * s2 * ε * Real.exp (-(s / s2)) := add_le_add hhot hint
    -- Now bound `‖W η‖ = h η * ‖∫_0^η J s / h s² ds‖`
    rw [hW_rep η hη, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hh_pos η)]
    have hI : ‖∫ s in (0 : ℝ)..η, J s / ((h s : ℂ) ^ 2)‖ ≤
        ∫ s in (0 : ℝ)..η, (h Z * Mh * c_lo ^ 2 * Real.exp (2 * s / s2) +
          Cplus * s2 * ε * c_lo ^ 2 * Real.exp (s / s2)) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hη0.le).trans ?_
      refine intervalIntegral.integral_mono_on hη0.le
        (((hc_J.mono (Icc_subset_Icc (by linarith) hη.2)).div
          ((Complex.continuous_ofReal.comp hc_h).pow 2).continuousOn
          (fun t _ => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hh_pos t).ne'))).norm.intervalIntegrable_of_Icc
          hη0.le)
        (((continuous_const.mul (by fun_prop)).add (continuous_const.mul (by fun_prop))).intervalIntegrable 0 η)
        fun s hs => ?_
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hh_pos s)]
      have hhs := (neg_fundY1_exp_bounds hs.1).1
      have hhs2 : (Real.exp (-(s / s2)) / c_lo) ^ 2 ≤ h s ^ 2 :=
        pow_le_pow_left₀ (by positivity) hhs 2
      have hdiv : ‖J s‖ / h s ^ 2 ≤
          (h Z * Mh + Cplus * s2 * ε * Real.exp (-(s / s2))) / (Real.exp (-(s / s2)) / c_lo) ^ 2 :=
        div_le_div₀ (add_nonneg (mul_nonneg (hh_pos Z).le hMh) (by positivity))
          (hJb s ⟨hs.1, hs.2.trans hη.2⟩) (by positivity) hhs2
      have he1 : Real.exp (-(s / s2)) * Real.exp (s / s2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have he2 : Real.exp (-(s / s2)) ^ 2 * Real.exp (2 * s / s2) = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, show -(s / s2) + -(s / s2) + 2 * s / s2 = 0 by ring,
          Real.exp_zero]
      have hsimp : (h Z * Mh + Cplus * s2 * ε * Real.exp (-(s / s2))) / (Real.exp (-(s / s2)) / c_lo) ^ 2 =
          h Z * Mh * c_lo ^ 2 * Real.exp (2 * s / s2) + Cplus * s2 * ε * c_lo ^ 2 * Real.exp (s / s2) := by
        rw [div_pow, div_div_eq_mul_div, add_mul, add_div]
        congr 1
        · rw [div_eq_iff (pow_ne_zero 2 (Real.exp_pos _).ne')]
          calc (h Z * Mh) * c_lo ^ 2 = h Z * Mh * c_lo ^ 2 * 1 := by ring
            _ = h Z * Mh * c_lo ^ 2 * (Real.exp (-(s / s2)) ^ 2 * Real.exp (2 * s / s2)) := by rw [he2]
            _ = h Z * Mh * c_lo ^ 2 * Real.exp (2 * s / s2) * Real.exp (-(s / s2)) ^ 2 := by ring
        · rw [div_eq_iff (pow_ne_zero 2 (Real.exp_pos _).ne')]
          calc Cplus * s2 * ε * Real.exp (-(s / s2)) * c_lo ^ 2
              = Cplus * s2 * ε * c_lo ^ 2 * Real.exp (-(s / s2)) * 1 := by ring
            _ = Cplus * s2 * ε * c_lo ^ 2 * Real.exp (-(s / s2)) *
                  (Real.exp (-(s / s2)) * Real.exp (s / s2)) := by rw [he1]
            _ = Cplus * s2 * ε * c_lo ^ 2 * Real.exp (s / s2) * Real.exp (-(s / s2)) ^ 2 := by ring
      linarith
    have heval1 : ∫ s in (0 : ℝ)..η, Real.exp (2 * s / s2) ≤ (s2 / 2) * Real.exp (2 * η / s2) := by
      have hd : ∀ t, HasDerivAt (fun x => (s2 / 2) * Real.exp (2 * x / s2)) (Real.exp (2 * t / s2)) t :=
        fun t => by
          have h := (((hasDerivAt_id t).const_mul 2).div_const s2).exp.const_mul (s2 / 2)
          refine h.congr_deriv ?_; simp only [id]; field_simp [hs2.ne']
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((by fun_prop : Continuous fun s => Real.exp (2 * s / s2)).intervalIntegrable 0 η)
      have : 0 ≤ (s2 / 2) * Real.exp (2 * 0 / s2) := by positivity
      linarith
    have heval2 : ∫ s in (0 : ℝ)..η, Real.exp (s / s2) ≤ s2 * Real.exp (η / s2) := by
      have hd : ∀ t, HasDerivAt (fun x => s2 * Real.exp (x / s2)) (Real.exp (t / s2)) t :=
        fun t => by
          have h := ((hasDerivAt_id t).div_const s2).exp.const_mul s2
          refine h.congr_deriv ?_; simp only [id]; field_simp [hs2.ne']
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((by fun_prop : Continuous fun s => Real.exp (s / s2)).intervalIntegrable 0 η)
      have : 0 ≤ s2 * Real.exp (0 / s2) := by positivity
      linarith
    have hIsum : ∫ s in (0 : ℝ)..η, (h Z * Mh * c_lo ^ 2 * Real.exp (2 * s / s2) +
          Cplus * s2 * ε * c_lo ^ 2 * Real.exp (s / s2)) ≤
        h Z * Mh * c_lo ^ 2 * ((s2 / 2) * Real.exp (2 * η / s2)) +
          Cplus * s2 * ε * c_lo ^ 2 * (s2 * Real.exp (η / s2)) := by
      have hi_e1 : IntervalIntegrable (fun s => h Z * Mh * c_lo ^ 2 * Real.exp (2 * s / s2)) volume 0 η :=
        (continuous_const.mul (by fun_prop : Continuous fun s => Real.exp (2 * s / s2))).intervalIntegrable 0 η
      have hi_e2 : IntervalIntegrable (fun s => Cplus * s2 * ε * c_lo ^ 2 * Real.exp (s / s2)) volume 0 η :=
        (continuous_const.mul (by fun_prop : Continuous fun s => Real.exp (s / s2))).intervalIntegrable 0 η
      rw [intervalIntegral.integral_add hi_e1 hi_e2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left heval1 (mul_nonneg (mul_nonneg (hh_pos Z).le hMh) (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left heval2 (by positivity))
    have hη_hi := (neg_fundY1_exp_bounds hη0.le).2
    have hZ_hi := (neg_fundY1_exp_bounds (by linarith : (0 : ℝ) ≤ Z)).2
    have hprod1 : Real.exp (-(η / s2)) * Real.exp (-(Z / s2)) * Real.exp (2 * η / s2) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by
        have : -(η / s2) + -(Z / s2) + 2 * η / s2 = (η - Z) / s2 := by ring
        rw [this]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [hη.2]) hs2.le)
    have hprod2 : Real.exp (-(η / s2)) * Real.exp (η / s2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hclo2 : c_lo ^ 2 = 2 * Real.exp 1 := Real.sq_sqrt (by positivity)
    have hs22 : s2 * s2 = 2 := Real.mul_self_sqrt two_pos.le
    have hterm1 : h η * (h Z * Mh * c_lo ^ 2 * ((s2 / 2) * Real.exp (2 * η / s2))) ≤
        Cplus ^ 2 * (2 * Real.exp 1) * (s2 / 2) * Mh := by
      have hnn1 : 0 ≤ h Z * Mh * c_lo ^ 2 * ((s2 / 2) * Real.exp (2 * η / s2)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (hh_pos Z).le hMh) (sq_nonneg _)) (by positivity)
      calc h η * (h Z * Mh * c_lo ^ 2 * ((s2 / 2) * Real.exp (2 * η / s2)))
          ≤ (Cplus * Real.exp (-(η / s2))) *
              ((Cplus * Real.exp (-(Z / s2))) * Mh * c_lo ^ 2 * ((s2 / 2) * Real.exp (2 * η / s2))) :=
            mul_le_mul hη_hi (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ_hi hMh) (sq_nonneg _))
              (by positivity)) hnn1 (by positivity)
        _ = Cplus ^ 2 * c_lo ^ 2 * (s2 / 2) * Mh *
              (Real.exp (-(η / s2)) * Real.exp (-(Z / s2)) * Real.exp (2 * η / s2)) := by ring
        _ ≤ Cplus ^ 2 * c_lo ^ 2 * (s2 / 2) * Mh * 1 :=
            mul_le_mul_of_nonneg_left hprod1 (by positivity)
        _ = Cplus ^ 2 * (2 * Real.exp 1) * (s2 / 2) * Mh := by rw [hclo2]; ring
    have hterm2 : h η * (Cplus * s2 * ε * c_lo ^ 2 * (s2 * Real.exp (η / s2))) ≤
        2 * Cplus ^ 2 * (2 * Real.exp 1) * ε := by
      calc h η * (Cplus * s2 * ε * c_lo ^ 2 * (s2 * Real.exp (η / s2)))
          ≤ (Cplus * Real.exp (-(η / s2))) * (Cplus * s2 * ε * c_lo ^ 2 * (s2 * Real.exp (η / s2))) := by
            gcongr
        _ = Cplus ^ 2 * (s2 * s2) * c_lo ^ 2 * ε * (Real.exp (-(η / s2)) * Real.exp (η / s2)) := by ring
        _ = 2 * Cplus ^ 2 * (2 * Real.exp 1) * ε := by rw [hprod2, hs22, hclo2]; ring
    have hs2_ge1 : 1 ≤ s2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    have hstep1 : h η * ‖∫ s in (0 : ℝ)..η, J s / ((h s : ℂ) ^ 2)‖ ≤
        Cplus ^ 2 * (2 * Real.exp 1) * (s2 / 2) * Mh + 2 * Cplus ^ 2 * (2 * Real.exp 1) * ε := by
      calc h η * ‖∫ s in (0 : ℝ)..η, J s / ((h s : ℂ) ^ 2)‖
          ≤ h η * (h Z * Mh * c_lo ^ 2 * ((s2 / 2) * Real.exp (2 * η / s2)) +
              Cplus * s2 * ε * c_lo ^ 2 * (s2 * Real.exp (η / s2))) :=
            mul_le_mul_of_nonneg_left (hI.trans hIsum) (hh_pos η).le
        _ = h η * (h Z * Mh * c_lo ^ 2 * ((s2 / 2) * Real.exp (2 * η / s2))) +
              h η * (Cplus * s2 * ε * c_lo ^ 2 * (s2 * Real.exp (η / s2))) := by ring
        _ ≤ Cplus ^ 2 * (2 * Real.exp 1) * (s2 / 2) * Mh + 2 * Cplus ^ 2 * (2 * Real.exp 1) * ε :=
            add_le_add hterm1 hterm2
    have hcoeff1 : Cplus ^ 2 * (2 * Real.exp 1) * (s2 / 2) ≤ C_red := by
      have : Cplus ^ 2 * (2 * Real.exp 1) * (s2 / 2) ≤ 4 * Cplus ^ 2 * (2 * Real.exp 1) * s2 := by
        have : 0 ≤ Cplus ^ 2 * (2 * Real.exp 1) * s2 := by positivity
        linarith
      exact this.trans hC2
    have hcoeff2 : 2 * Cplus ^ 2 * (2 * Real.exp 1) ≤ C_red := by
      have : 2 * Cplus ^ 2 * (2 * Real.exp 1) ≤ 4 * Cplus ^ 2 * (2 * Real.exp 1) * s2 := by
        have : 0 ≤ Cplus ^ 2 * (2 * Real.exp 1) := by positivity
        nlinarith
      exact this.trans hC2
    have h1Z2 : ε ≤ (1 + Z) ^ 2 * ε := le_mul_of_one_le_left hε (by nlinarith)
    have hZJc : 0 ≤ Z * Jc := by positivity
    calc h η * ‖∫ s in (0 : ℝ)..η, J s / ((h s : ℂ) ^ 2)‖
        ≤ C_red * Mh + C_red * ε :=
          hstep1.trans (add_le_add (mul_le_mul_of_nonneg_right hcoeff1 hMh)
            (mul_le_mul_of_nonneg_right hcoeff2 hε))
      _ ≤ C_red * ((1 + Z) ^ 2 * ε + Z * Jc + Mh) := by
          have : C_red * ε ≤ C_red * ((1 + Z) ^ 2 * ε) := mul_le_mul_of_nonneg_left h1Z2 hCred0
          have : 0 ≤ C_red * (Z * Jc) := by positivity
          linarith

end InnerEngine

end ThermoBlowup.BurnRows
