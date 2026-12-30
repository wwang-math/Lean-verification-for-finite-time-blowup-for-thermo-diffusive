/-
Copyright (c) 2026. All rights reserved.

# The split local row on the low contour

The at-a-point form of the local rows of Lemma `burnlowv4:scalar` (equation `burnlowv4:local`)
for a multiplier split as `s = s₁ + s₂`: `s₁` vanishes below a source cut `x₁ > x_c = x(-Z)` and
satisfies `s₁² ≤ ΛE` above it, `s₂` is uniformly small. The cut half is handled by the native
local row (`low_local_row`) with the approximate cold Robin condition of `fuel_cold_robin_loc`;
the Robin mismatch is absorbed by applying the row at the cut point itself
(`le_two_of_le_add_mul`); the small half uses any global row bound `Crow`:
`|e^{-ax²/4}(Φ_z(s₁h + s₂h))(x(η))| ≤ 2e√(72C_trZ)√(Λ‖h‖²/(νP)) + C_row|s₂|_∞‖h‖`
for `η ∈ [-Z, Z]` (`low_split_row`).
-/
import ThermoBlowup.LowLocal2
import ThermoBlowup.KernelRows
import ThermoBlowup.PoincareX

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.GreenIdent

open SectorGreen SectorGreen.Robin SectorGreen.LowNative CutIdent

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `X ≤ A + BX` with `B ≤ 1/2` gives `X ≤ 2A`. -/
lemma le_two_of_le_add_mul {X A B : ℝ} (hX : 0 ≤ X) (hB : B ≤ 1 / 2) (h : X ≤ A + B * X) :
    X ≤ 2 * A := by nlinarith

/-- The `L²(m)` energy of a measurable representative: `∫_0^∞ m|H₀|² = ‖h‖²`. -/
lemma integral_ouW_rep (ha : 0 < a) (h : 𝓗) {H₀ : ℝ → ℂ} (hH₀ : (h : ℝ → ℂ) =ᵐ[ouMeasure a] H₀) :
    IntegrableOn (fun x => ouW a x * ‖H₀ x‖ ^ 2) (Ioi 0) ∧
      ∫ x in Ioi 0, ouW a x * ‖H₀ x‖ ^ 2 = ‖h‖ ^ 2 := by
  refine ⟨AgmonScalar.integrableOn_sq_of_memLp ha ((Lp.memLp h).ae_eq hH₀), ?_⟩
  rw [norm_sq_eq_integral_ouW h]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have h1 := (ouMeasure_ac a).ae_le hH₀
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp h1] with x hx hx0
  rw [hx hx0, mul_comm]

/-- **The split local row at a point of the low contour**: for `s₁` vanishing below `x₁ > x_c`
with `s₁² ≤ ΛE` above, `s₂` bounded by `s₂.K`, and every `η ∈ [-Z, Z]`,
`|e^{-ax²/4}(Φ_z(s₁h + s₂h))(x(η))| ≤ 2e√(72C_trZ)√(Λ‖h‖²/(νP)) + C_row·s₂.K‖h‖`, provided the
Robin mismatch constant is `≤ 1/2`. -/
theorem low_split_row (N : LowNative) (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hNa : N.a = a) (hNν : N.ν = ν) {Vm : Mult} {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = N.μ - E x)
    (hVc : Continuous Vm.f) (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ)
    (hzΦ : N.z ∈ nonEig (commonLin ha hν1 hν2 Vm))
    {Z : ℝ} (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P)
    (hq : ∀ η, -Z ≤ η → N.q η = E (N.xx η) / (ν * N.P ^ 2))
    {x₁ ε L δ : ℝ} (hx₁ : N.xx (-Z) < x₁) (hxc1 : N.xx (-Z) ≤ 1)
    (hEε : ∀ x ∈ Icc 0 (N.xx (-Z)), E x ≤ ε) (hL : ‖N.z - N.μ‖ ≤ L)
    (hH : freeH ν a (N.z - N.μ - a) (N.xx (-Z)) ≠ 0)
    (hA : ν⁻¹ * ε * N.xx (-Z) * Real.exp (2 * (1 + 2 * (a + L + ε))) *
      (1 + ‖freeH1 ν a (N.z - N.μ - a) (N.xx (-Z)) / freeH ν a (N.z - N.μ - a) (N.xx (-Z))‖) *
      Real.exp (a * N.xx (-Z) ^ 2 / (2 * ν)) ≤ 1 / 2)
    (hδ0 : 0 ≤ δ)
    (hδ : 2 * (ν⁻¹ * ε * N.xx (-Z) * Real.exp (2 * (1 + 2 * (a + L + ε))) *
      (1 + ‖freeH1 ν a (N.z - N.μ - a) (N.xx (-Z)) / freeH ν a (N.z - N.μ - a) (N.xx (-Z))‖) *
      Real.exp (a * N.xx (-Z) ^ 2 / (2 * ν))) *
      (1 + ‖freeH1 ν a (N.z - N.μ - a) (N.xx (-Z)) / freeH ν a (N.z - N.μ - a) (N.xx (-Z))‖) ≤ δ)
    (hB : 12 * Real.exp 1 * N.Ctr * Z * (‖N.θc‖ +
      (‖freeH1 ν a (N.z - N.μ - a) (N.xx (-Z)) / freeH ν a (N.z - N.μ - a) (N.xx (-Z))‖ + δ +
        a / ν) / N.P) ≤ 1 / 2)
    (s₁ s₂ : Mult) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hs₁0 : ∀ x, x < x₁ → s₁.f x = 0)
    (hs₁E : ∀ x, x₁ ≤ x → s₁.f x ^ 2 ≤ Λ * E x)
    {Crow : ℝ} (hCrow : 0 ≤ Crow)
    (hrow : ∀ g : 𝓗, ∀ η ∈ Icc (-Z) Z, ‖conjRep ha (Φ N.z g) (N.xx η)‖ ≤ Crow * ‖g‖)
    (h : 𝓗) {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    ‖conjRep ha (Φ N.z ((s₁.op : 𝓗 →L[ℂ] 𝓗) h + (s₂.op : 𝓗 →L[ℂ] 𝓗) h)) (N.xx η)‖ ≤
      2 * (Real.exp 1 * √(72 * N.Ctr * Z) * √(Λ * ‖h‖ ^ 2 / (ν * N.P))) +
        Crow * (s₂.K * ‖h‖) := by
  have hν0 : 0 < ν := by linarith
  have hxc2 := low_cut_xx_ge hc
  have hZ := hc.Z_pos
  set xc := N.xx (-Z) with hxcd
  set Hν := freeH1 ν a (N.z - N.μ - a) xc / freeH ν a (N.z - N.μ - a) xc with hHνd
  -- a measurable representative of `h`
  set H₀ : ℝ → ℂ := (Lp.aestronglyMeasurable h).mk _ with hH₀d
  have hH₀m : Measurable H₀ := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
  have hH₀ : (h : ℝ → ℂ) =ᵐ[ouMeasure a] H₀ := (Lp.aestronglyMeasurable h).ae_eq_mk
  obtain ⟨hHi, hHn⟩ := integral_ouW_rep ha h hH₀
  -- the cut half
  set g₁ : 𝓗 := (s₁.op : 𝓗 →L[ℂ] 𝓗) h with hg₁
  set g₂ : 𝓗 := (s₂.op : 𝓗 →L[ℂ] 𝓗) h with hg₂
  set u₁ : ouDomain ha := ⟨Φ N.z g₁, HΦ.mem _ hzΦ g₁⟩ with hu₁
  have heq₁ : N.z • (u₁ : 𝓗) - commonLin ha hν1 hν2 Vm u₁ = g₁ := HΦ.right _ hzΦ g₁
  set G₀ : ℝ → ℂ := fun x => (s₁.f x : ℂ) * H₀ x with hG₀d
  have hG : (g₁ : ℝ → ℂ) =ᵐ[ouMeasure a] G₀ := by
    filter_upwards [mulOp_ae s₁.f s₁.meas s₁.K0 s₁.bound h, hH₀] with x h1 h2
    have e : (g₁ : ℝ → ℂ) x = (mulOp s₁.f s₁.meas s₁.K0 s₁.bound h : 𝓗) x := rfl
    rw [e, h1, h2]
  have hG₀m : Measurable G₀ := (Complex.measurable_ofReal.comp s₁.meas).mul hH₀m
  have hG₀0 : ∀ x ∈ Ico 0 x₁, G₀ x = 0 := fun x hx => by
    simp only [hG₀d, hs₁0 x hx.2, Complex.ofReal_zero, zero_mul]
  have hrob0 := fuel_cold_robin_loc ha hν1 hν2 hVm hVc hEc u₁ heq₁ hG (by linarith) hxc1 hx₁
    hG₀0 (fun x _ => hE0 x) hEε hL hH hA
  have hrob : ‖ouRepD ha (u₁ : 𝓗) xc - Hν * ouRep ha (u₁ : 𝓗) xc‖ ≤
      δ * ‖ouRep ha (u₁ : 𝓗) xc‖ :=
    hrob0.trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  have hGH : ∀ x, xc ≤ x → ‖G₀ x‖ ^ 2 ≤ Λ * E x * ‖H₀ x‖ ^ 2 := by
    intro x _
    rcases lt_or_ge x x₁ with h1 | h1
    · simp only [hG₀d, hs₁0 x h1, Complex.ofReal_zero, zero_mul, norm_zero]
      have := hE0 x
      have : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [this]; positivity
    · simp only [hG₀d, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (hs₁E x h1) (sq_nonneg _)
  have hrowℓ : ∀ η ∈ Icc (-Z) Z, ‖conjRep ha (u₁ : 𝓗) (N.xx η)‖ ≤
      Real.exp 1 * √(72 * N.Ctr * Z) * √(Λ * ‖h‖ ^ 2 / (ν * N.P)) +
        12 * Real.exp 1 * N.Ctr * Z * (‖N.θc‖ + (‖Hν‖ + δ + a / ν) / N.P) *
          ‖conjRep ha (u₁ : 𝓗) xc‖ := fun η hη =>
    low_local_row N ha hν1 hν2 hNa hNν hVm hc haZ hq u₁ heq₁ hG hG₀m hδ0 hrob hΛ hGH hHi
      hHn.le hη
  -- the mismatch is absorbed at the cut point
  set A := Real.exp 1 * √(72 * N.Ctr * Z) * √(Λ * ‖h‖ ^ 2 / (ν * N.P)) with hAd
  have hA0 : 0 ≤ A := by positivity
  have hX := le_two_of_le_add_mul (norm_nonneg _) hB (hrowℓ (-Z) ⟨le_rfl, by linarith⟩)
  have h₁ : ‖conjRep ha (u₁ : 𝓗) (N.xx η)‖ ≤ 2 * A := by
    have := hrowℓ η hη
    have hB0 : 0 ≤ 12 * Real.exp 1 * N.Ctr * Z * (‖N.θc‖ + (‖Hν‖ + δ + a / ν) / N.P) := by
      have := N.Ctr_pos; have := N.hP; positivity
    nlinarith
  -- the small half
  have h₂ : ‖conjRep ha (Φ N.z g₂) (N.xx η)‖ ≤ Crow * (s₂.K * ‖h‖) := by
    refine (hrow g₂ η hη).trans (mul_le_mul_of_nonneg_left ?_ hCrow)
    exact ((s₂.op : 𝓗 →L[ℂ] 𝓗).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right s₂.norm_op_le (norm_nonneg _))
  -- assemble
  have hx0 : 0 ≤ N.xx η := by linarith [N.xx_mono hη.1]
  have hm₁ : (Φ N.z g₁ : 𝓗) ∈ formDomain ha := mem_formDomain_of_ouDomain ha u₁
  have hm₂ : (Φ N.z g₂ : 𝓗) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨Φ N.z g₂, HΦ.mem _ hzΦ g₂⟩
  have hm : (Φ N.z g₁ + Φ N.z g₂ : 𝓗) ∈ formDomain ha := by
    rw [← map_add]
    exact mem_formDomain_of_ouDomain ha ⟨Φ N.z (g₁ + g₂), HΦ.mem _ hzΦ _⟩
  rw [map_add, conjRep_add_of_mem ha hm₁ hm₂ hm hx0]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

end ThermoBlowup.GreenIdent
