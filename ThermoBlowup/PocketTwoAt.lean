/-
Copyright (c) 2026. All rights reserved.

# Theorem `pocketv4:two` from the counts (abstract in `a`)

Given the Riesz ranks of the coupled operator `𝓛` on the weak discs `|z - z₀| < r|z₀|`,
`|z - z₀| < |z₀|/4` and on the pocket disc `|z| < 2aN₀/ℰ_a` (all one), the rank two of the central
disc `|z| < ρa` (Theorem `centralv4:two`, for a profile with the same `E`, `Ef`, `μ`), the scale
asymptotics and the geometry of the cluster, the central cluster consists of exactly two distinct
real, algebraically simple eigenvalues: `λ_s < 0` in the weak disc with
`|λ_s(1 - ν)P/a⁴ + 1| ≤ ε`, and `λ_amp` in the pocket disc, `|λ_amp| < 2aN₀/ℰ_a`
(`pocket_two_at`).
-/
import ThermoBlowup.PocketEigen
import ThermoBlowup.PocketAsymp

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

lemma injective_three {x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective (![x, y, z] : Fin 3 → ℂ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

lemma norm_eq_abs_re_of_im {z : ℂ} (h : z.im = 0) : ‖z‖ = |z.re| := by
  have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h])
  have := congrArg norm e
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  exact this.symm

lemma ofReal_re_of_im {z : ℂ} (h : z.im = 0) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext (by simp) (by simp [h])

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 1600000 in
/-- **Theorem `pocketv4:two` from the counts, abstract in `a`.** -/
theorem pocket_two_at (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν)
    {N₀ ρ ε r Ps : ℝ} (hN₀ : 4 ≤ N₀) (hρ0 : 0 < ρ) (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    {P P₁ : CoupledProfile} (hE : P.E = P₁.E) (hF : P.F = P₁.F) (hμ : P.μ = P₁.μ)
    {R R₁ : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0))) R)
    (hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0)
      (P.Rm hν0))))
    (hRo : IsOpen (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0))))
    (hRc : ∀ z, IsCompactOperator (R z))
    (s1 : sphere (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖) ⊆
      nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)))
    (k1 : Module.finrank ℂ (LinearMap.range (rieszP R (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖) :
      𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) = 1)
    (s2 : sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆
      nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)))
    (k2 : Module.finrank ℂ (LinearMap.range (rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) :
      𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) = 1)
    (s3 : sphere (0 : ℂ) (2 * a * N₀ / kumG (a / 2)) ⊆
      nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)))
    (k3 : Module.finrank ℂ (LinearMap.range (rieszP R 0 (2 * a * N₀ / kumG (a / 2)) :
      𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) = 1)
    (HR₁ : IsResolventOn (coupledLin ha hν1 hν2.le P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0))) R₁)
    (hR₁d : DifferentiableOn ℂ R₁ (nonEig (coupledLin ha hν1 hν2.le P₁.Vm P₁.Bm (P₁.Cm hν0)
      (P₁.Rm hν0))))
    (hR₁o : IsOpen (nonEig (coupledLin ha hν1 hν2.le P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0))))
    (hR₁c : ∀ z, IsCompactOperator (R₁ z))
    (s₀ : sphere (0 : ℂ) (ρ * a) ⊆
      nonEig (coupledLin ha hν1 hν2.le P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0)))
    (k₀ : Module.finrank ℂ (LinearMap.range (rieszP R₁ 0 (ρ * a) : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) = 2)
    (hasymp : ∀ lam : ℂ, dist lam (pocketZ0 a ν) < r * ‖pocketZ0 a ν‖ →
      ‖lam * (((1 - ν) * Ps / a ^ 4 : ℝ) : ℂ) + 1‖ ≤ ε)
    (hgeo : 5 / 4 * ‖pocketZ0 a ν‖ < ρ * a ∧ 2 * a * N₀ / kumG (a / 2) < ρ * a ∧
      2 * a * N₀ / kumG (a / 2) < 3 / 4 * ‖pocketZ0 a ν‖) :
    ∃ lamS lamA : ℝ,
      (∃ w : (ouDomain ha).prod (ouDomain ha), (w : 𝓗 × 𝓗) ≠ 0 ∧
        coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) w = (lamS : ℂ) • (w : 𝓗 × 𝓗)) ∧
      lamS < 0 ∧ |lamS * ((1 - ν) * Ps / a ^ 4) + 1| ≤ ε ∧
      dist (lamS : ℂ) (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖ ∧
      (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : 𝓗 × 𝓗) ≠ 0 →
        coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) w = μ • (w : 𝓗 × 𝓗) →
        dist μ (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖ → μ = lamS) ∧
      (∃ w : (ouDomain ha).prod (ouDomain ha), (w : 𝓗 × 𝓗) ≠ 0 ∧
        coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) w = (lamA : ℂ) • (w : 𝓗 × 𝓗)) ∧
      |lamA| < 2 * a * N₀ / kumG (a / 2) ∧
      (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : 𝓗 × 𝓗) ≠ 0 →
        coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) w = μ • (w : 𝓗 × 𝓗) →
        ‖μ‖ < 2 * a * N₀ / kumG (a / 2) → μ = lamA) ∧
      lamS ≠ lamA ∧ |lamS| < ρ * a ∧ |lamA| < ρ * a ∧
      (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : 𝓗 × 𝓗) ≠ 0 →
        coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) w = μ • (w : 𝓗 × 𝓗) →
        ‖μ‖ < ρ * a → μ = lamS ∨ μ = lamA) := by
  obtain ⟨g1, g2, g3⟩ := hgeo
  have hE0 : 0 < kumG (a / 2) := kumG_pos (by positivity)
  have hz₀pos : 0 < ‖pocketZ0 a ν‖ := by
    rw [norm_pocketZ0 ha hν2]
    have : 0 < 1 - ν := by linarith
    positivity
  have hz₀im : (pocketZ0 a ν).im = 0 := Complex.ofReal_im _
  have hρp : 0 < 2 * a * N₀ / kumG (a / 2) := by
    have : 0 < N₀ := by linarith
    positivity
  -- the weak eigenvalue
  obtain ⟨ls, hls_im, hls_d, ⟨ws, hws0, hws⟩, hls_u⟩ := coupled_rank_one_real ha hν1 hν2.le P.Vm
    P.Bm (P.Cm hν0) (P.Rm hν0) HR hRd hRo hRc hz₀im (by positivity) s2 k2
  obtain ⟨lr, -, hlr_d, ⟨wr, hwr0, hwr⟩, -⟩ := coupled_rank_one_real ha hν1 hν2.le P.Vm
    P.Bm (P.Cm hν0) (P.Rm hν0) HR hRd hRo hRc hz₀im (by positivity) s1 k1
  have hlr : lr = ls := hls_u wr lr hwr0 hwr
    (lt_of_lt_of_le hlr_d (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
  rw [hlr] at hlr_d
  -- the pocket eigenvalue
  obtain ⟨la, hla_im, hla_d, ⟨wa, hwa0, hwa⟩, hla_u⟩ := coupled_rank_one_real ha hν1 hν2.le P.Vm
    P.Bm (P.Cm hν0) (P.Rm hν0) HR hRd hRo hRc (c := 0) Complex.zero_im hρp s3 k3
  have hls_eq := ofReal_re_of_im hls_im
  have hla_eq := ofReal_re_of_im hla_im
  have hnls := norm_eq_abs_re_of_im hls_im
  have hnla := norm_eq_abs_re_of_im hla_im
  rw [dist_zero_right] at hla_d
  -- sizes
  have hls_lo : 3 / 4 * ‖pocketZ0 a ν‖ < ‖ls‖ := by
    have := norm_sub_norm_le (pocketZ0 a ν) ls
    rw [norm_sub_rev, ← dist_eq_norm] at this
    linarith
  have hls_hi : ‖ls‖ < 5 / 4 * ‖pocketZ0 a ν‖ := by
    have := norm_sub_norm_le ls (pocketZ0 a ν)
    rw [← dist_eq_norm] at this
    linarith
  have hlsla : ls ≠ la := by
    intro h; rw [h] at hls_lo; linarith
  -- the eigenvalues of `𝓛` for the central profile
  have htr : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) w = μ • (w : 𝓗 × 𝓗) →
      coupledLin ha hν1 hν2.le P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0) w = μ • (w : 𝓗 × 𝓗) := by
    intro w μ h
    show coupledOp ha hν1 hν2.le P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0) w = _
    rw [← coupledOp_profile_congr ha hν1 hν2.le hν0 hE hF hμ w]
    exact h
  refine ⟨ls.re, la.re, ⟨ws, hws0, by rw [hls_eq]; exact hws⟩, ?_, ?_, by rw [hls_eq]; exact hls_d,
    fun w μ h0 h1 h2 => by rw [hls_eq]; exact hls_u w μ h0 h1 h2,
    ⟨wa, hwa0, by rw [hla_eq]; exact hwa⟩, by rw [← hnla]; exact hla_d,
    fun w μ h0 h1 h2 => by rw [hla_eq]; exact hla_u w μ h0 h1 (by rwa [dist_zero_right]), ?_,
    by rw [← hnls]; linarith, by rw [← hnla]; linarith, ?_⟩
  · -- `λ_s < 0`
    have := re_neg_of_weak_disc ha hν2 hls_d
    exact this
  · -- the asymptotics
    have h := hasymp ls hlr_d
    rw [← hls_eq] at h
    have e : ((ls.re : ℝ) : ℂ) * (((1 - ν) * Ps / a ^ 4 : ℝ) : ℂ) + 1 =
        ((ls.re * ((1 - ν) * Ps / a ^ 4) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  · -- distinct
    intro h
    apply hlsla
    rw [← hls_eq, ← hla_eq, h]
  · -- the central cluster: a third eigenvalue would give rank three
    intro w μ hw0 hw hμ
    by_contra hne
    push_neg at hne
    obtain ⟨h1, h2⟩ := hne
    have hμs : ls ≠ μ := by intro h; apply h1; rw [← h, hls_eq]
    have hμa : la ≠ μ := by intro h; apply h2; rw [← h, hla_eq]
    have hρa : 0 < ρ * a := by positivity
    have hcount := eigen_count_le_finrank HR₁ hR₁o hR₁d hR₁c hρa s₀ ![ls, la, μ]
      (injective_three hlsla hμs hμa) ![ws, wa, w]
      (by intro i; fin_cases i; exacts [hws0, hwa0, hw0])
      (by intro i; fin_cases i; exacts [htr ws ls hws, htr wa la hwa, htr w μ hw])
      (by
        intro i; fin_cases i
        · show dist ls 0 < ρ * a
          rw [dist_zero_right]; linarith
        · show dist la 0 < ρ * a
          rw [dist_zero_right]; linarith
        · show dist μ 0 < ρ * a
          rw [dist_zero_right]; exact hμ)
    rw [k₀] at hcount
    norm_num at hcount

end ThermoBlowup
