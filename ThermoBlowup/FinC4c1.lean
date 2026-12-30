/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track C (File 4c1): Explicit-`Kc` Cold Gradient `(R3)` & Static `(N1)–(N5)` Profile Package

Provides:
1. `coldtrajv5_depth_family_even_explicit_Kc`: even-field specialization of
   `FinC3.coldtrajv5_depth_family_explicit_Kc` (`max 7 (2 * J + 8) ≤ Kc`).
2. `coldgradv5_physical_family_explicit_Kc`: explicit-`Kc` (`21 ≤ Kc`) version of
   `ColdGradFamilyTr.coldgradv5_physical_family_tr`, avoiding any existential `Kc₀`.
3. `coldgradv5_gradient_chart_explicit_Kc`: chart-level explicit-`Kc` (`21 ≤ Kc`) cold gradient
   theorem for `Dyn.ChartCtx` + `ChartGaugeH1'` (via `FinC2.extendH`), returning BOTH:
   - weighted scalar gradients `gwNu * |deriv rawZu| ≤ N μ P Δ`, `gw * |deriv rawZv| ≤ N Δ` (for `(N1)`),
   - dilation pointwise bounds `|dilOp rawZu| ≤ N μ P Δ / gwNu`, `|dilOp rawZv| ≤ N Δ (1 + x² / gw)` (for `(T9)`).
4. `strip_bound_of_y0FnNorm`: derives `|rawZu| + |rawZv| ≤ 4 Δ` on `stripSet P C.M` from `(TI2)`
   (`y0FnNorm ≤ 2 Δ`).
5. `static_N1_N2_N5_profile`: static profile bounds for `(N1)` (`d ≤ N P`, `E ≤ P^(-4)`),
   `(N2)` (`gw ≤ N / P`, `E ≤ N P^2`, `f ≤ N`), and `(N5)` (`xNorm a f ≤ N P`, `xNorm a (√E * f) ≤ N`).
6. `static_N3_profF_le_Fbar`: static reference fuel domination `profF ≤ Fbar` on `[bh, 2 Ξ]` for `(N3)`.
7. `static_N4_depth_obs`: compact-support proof of `(N4)` depth observation.
-/
import ThermoBlowup.FinC3
import ThermoBlowup.ColdGradFamily
import ThermoBlowup.DynColdStrip
import ThermoBlowup.FaFamily
import ThermoBlowup.DynV1

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn

/-! ### 1. Explicit-`Kc` even cold depth and cold gradient family theorems -/

set_option maxHeartbeats 3000000 in
/-- Even-field specialization of `coldtrajv5_depth_family_explicit_Kc` (`max 7 (2 * J + 8) ≤ Kc`). -/
theorem coldtrajv5_depth_family_even_explicit_Kc {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hνL : ν * L = 1) (hpL : pExp ρ < L) {Km Kp : ℝ} (hKm : 0 < Km) (hKmp : Km ≤ Kp)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (Dg : ℕ) {M₀ : ℝ → ℝ} {aM cM CM : ℝ} (hcM : 0 < cM) (DM : ℕ)
    (hM₀ : ∀ a : ℝ, aM ≤ a → cM ≤ M₀ a ∧ M₀ a ≤ CM * a ^ DM)
    {Cf : ℝ} (hCf : 0 ≤ Cf) {Cbd : ℝ} (hCbd : 0 ≤ Cbd) (Dbd : ℕ)
    {Cin : ℝ} (hCin : 0 ≤ Cin) (Din : ℕ) {J Kc : ℝ} (hJ : 0 < J)
    (hKc : max 7 (2 * J + 8) ≤ Kc) :
    ∃ Cdep : ℝ, 0 ≤ Cdep ∧ ∃ Ddep : ℕ, ∀ δ > 0, ∃ β₀ : ℝ,
      ∀ (s₀ s₁ : ℝ) (β Kf h b c e : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      ContinuousOn β (Icc s₀ s₁) → (∀ s ∈ Icc s₀ s₁, β₀ ≤ β s) →
      (∀ s ∈ Ioo s₀ s₁, HasDerivAt β (e s * β s) s) →
      (∀ s ∈ Icc s₀ s₁, Km ≤ Kf s ∧ Kf s ≤ Kp) →
      (∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ)) →
      (∀ s ∈ Icc s₀ s₁, |b s| + |h s| + |c s| ≤
        Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ s x, v s (-x) = v s x) → (∀ s x, u s (-x) = u s x) →
      ContinuousOn (Function.uncurry v)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧ q.2 ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → x < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => v σ x) s ∧ DifferentiableAt ℝ (v s) x ∧
        DifferentiableAt ℝ (deriv (v s)) x ∧
        deriv (fun σ => v σ x) s =
          deriv (deriv (v s)) x - (famA K K' ν (β s) + c s) * x * deriv (v s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * v s x +
            c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))) →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        0 ≤ refF K K' ν (β s) x + u s x ∧ refF K K' ν (β s) x + u s x ≤ Cf * β s) →
      (∀ s ∈ Icc s₀ s₁,
        |v s (coldZeta Kc (famA K K' ν (β s)))| ≤ Cbd * famA K K' ν (β s) ^ Dbd *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        |v s₀ x| ≤ Cin * famA K K' ν (β s₀) ^ Din *
          (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) *
          (1 + (refWmax K K' ν (β s₀) - refW K K' ν (β s₀) x))) →
      ∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        |v s x| ≤ Cdep * famA K K' ν (β s) ^ Ddep *
            (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) *
            (1 + (refWmax K K' ν (β s) - refW K K' ν (β s) x)) ∧
          |exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)| ≤ ThermoBlowup.refP K K' ν (β s) ^ (-J) ∧
          |refW K K' ν (β s) x - calW (β s) - 2 * h s + v s x| ≤
            δ * chartB ρ (β s) (Kf s) := by
  obtain ⟨Cdep, hC0, Ddep, hδ⟩ := coldtrajv5_depth_family_explicit_Kc hF hρ hν1 hν2 hνL hpL
    hKm hKmp hCg Dg hcM DM hM₀ hCf hCbd Dbd hCin Din hJ hKc
  refine ⟨Cdep, hC0, Ddep, fun δ hδ0 => ?_⟩
  obtain ⟨β₀, hall⟩ := hδ δ hδ0
  refine ⟨β₀, fun s₀ s₁ β Kf h b c e u v hβc hββ hβd hK he hg hve hue hvc hpde hfu hbd hinit s hs x hx0 hx => ?_⟩
  have hveabs : ∀ σ z, v σ |z| = v σ z := fun σ z => by
    rcases abs_cases z with ⟨h1, -⟩ | ⟨h1, -⟩ <;> [rw [h1]; rw [h1, hve]]
  have hueabs : ∀ σ z, u σ |z| = u σ z := fun σ z => by
    rcases abs_cases z with ⟨h1, -⟩ | ⟨h1, -⟩ <;> [rw [h1]; rw [h1, hue]]
  have hWabs : ∀ β₁ z, refW K K' ν β₁ |z| = refW K K' ν β₁ z := fun β₁ z => by
    rw [refW_eq_abs, refW_eq_abs, abs_abs]
  have hFabs : ∀ β₁ z, refF K K' ν β₁ |z| = refF K K' ν β₁ z := fun β₁ z => by
    rw [refF_eq_abs, refF_eq_abs, abs_abs]
  have hWneg : ∀ β₁ z, refW K K' ν β₁ (-z) = refW K K' ν β₁ z := fun β₁ z => by
    rw [refW_eq_abs, refW_eq_abs, abs_neg]
  have hFneg : ∀ β₁ z, refF K K' ν β₁ (-z) = refF K K' ν β₁ z := fun β₁ z => by
    rw [refF_eq_abs, refF_eq_abs, abs_neg]
  exact hall s₀ s₁ β Kf h b c e u v hβc hββ hβd hK he hg
    (by
      have hmap : ContinuousOn (fun q : ℝ × ℝ => ((q.1, |q.2|) : ℝ × ℝ))
          {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ coldZeta Kc (famA K K' ν (β q.1))} :=
        (continuous_fst.prodMk (continuous_abs.comp continuous_snd)).continuousOn
      exact (hvc.comp hmap (fun q hq => ⟨hq.1, abs_nonneg _, hq.2⟩)).congr
        fun q _ => (hveabs q.1 q.2).symm)
    (fun σ hσ z hza => by
      obtain ⟨hza1, hza2⟩ := abs_lt.mp hza
      rcases le_or_gt 0 z with h0 | h0
      · exact hpde σ hσ z h0 hza2
      · obtain ⟨d1, d2, d3, heq⟩ := hpde σ hσ (-z) (by linarith) (by linarith)
        obtain ⟨g1, g2, g3, g4⟩ := even_fun_derivs (hve σ) d2 d3
        rw [neg_neg] at g1 g2 g3 g4
        have et : (fun t => v t z) = fun t => v t (-z) := funext fun t => (hve t z).symm
        have e3 : (fun β' => refW K K' ν β' (-z)) = fun β' => refW K K' ν β' z :=
          funext fun β' => hWneg β' z
        have e4 : -z * refW' K K' ν (β σ) (-z) = z * refW' K K' ν (β σ) z := by
          show -z * oddExt (asmW' K K' (β σ) ν (mZero K K' (β σ) ν)) (-z) =
            z * oddExt (asmW' K K' (β σ) ν (mZero K K' (β σ) ν)) z
          rw [mul_oddExt, mul_oddExt, abs_neg]
        refine ⟨by rw [et]; exact d1, g1, g2, ?_⟩
        rw [et, g4, g3, heq, hWneg, hFneg, e3, e4, hve σ z, hue σ z]; ring)
    (fun σ hσ z hza => by
      have := hfu σ hσ |z| (abs_nonneg z) hza; rwa [hFabs, hueabs] at this)
    (fun σ hσ => ⟨hbd σ hσ, by rw [hve]; exact hbd σ hσ⟩)
    (fun z hza => by
      have := hinit |z| (abs_nonneg z) hza; rwa [hveabs, hWabs] at this)
    s hs x (by rw [abs_of_nonneg hx0]; exact hx)

set_option maxHeartbeats 3800000 in
/-- Explicit-`Kc` (`21 ≤ Kc`) version of `ColdGradFamilyTr.coldgradv5_physical_family_tr`. -/
theorem coldgradv5_physical_family_explicit_Kc {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hνL : ν * L = 1)
    (hpL : pExp ρ < L) {Km Kp : ℝ} (hKm : 0 < Km) (hKmp : Km ≤ Kp)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (Dg : ℕ)
    {M₀ : ℝ → ℝ} {aM cM CM : ℝ} (hcM : 0 < cM) (DM : ℕ)
    (hM₀ : ∀ a : ℝ, aM ≤ a → cM ≤ M₀ a ∧ M₀ a ≤ CM * a ^ DM)
    {Cf : ℝ} (hCf : 0 ≤ Cf) {Cbd : ℝ} (hCbd : 0 ≤ Cbd) (Dbd : ℕ)
    {Cin : ℝ} (hCin : 0 ≤ Cin) (Din : ℕ) {Cgi : ℝ} (hCgi : 0 ≤ Cgi) (Dgi : ℕ)
    {Kc : ℝ} (hKc : 21 ≤ Kc) {Ctr : ℝ} (hCtr : 0 ≤ Ctr) (Dtr : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∃ β₀ : ℝ,
      ∀ (s₀ s₁ : ℝ) (β Kf h b c e : ℝ → ℝ) (u v : ℝ → ℝ → ℝ), s₀ ≤ s₁ →
      ContinuousOn β (Icc s₀ s₁) → (∀ s ∈ Icc s₀ s₁, β₀ ≤ β s) →
      (∀ s ∈ Ioo s₀ s₁, HasDerivAt β (e s * β s) s) →
      (∀ s ∈ Icc s₀ s₁, Km ≤ Kf s ∧ Kf s ≤ Kp) →
      (∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ)) →
      (∀ s ∈ Icc s₀ s₁, |b s| + |h s| + |c s| ≤
        Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ s x, v s (-x) = v s x) → (∀ s x, u s (-x) = u s x) →
      ContinuousOn (Function.uncurry u)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧ q.2 ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      ContinuousOn (Function.uncurry v)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧ q.2 ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (u s) x ∧ DifferentiableAt ℝ (v s) x) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => u σ x) s ∧ DifferentiableAt ℝ (fun σ => v σ x) s) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 < x → x < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (deriv (u s)) x ∧
        deriv (fun σ => u σ x) s =
          ν * deriv (deriv (u s)) x - (famA K K' ν (β s) + c s) * x * deriv (u s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * u s x +
            e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → x < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => v σ x) s ∧ DifferentiableAt ℝ (v s) x ∧
        DifferentiableAt ℝ (deriv (v s)) x ∧
        deriv (fun σ => v σ x) s =
          deriv (deriv (v s)) x - (famA K K' ν (β s) + c s) * x * deriv (v s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * v s x +
            c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))) →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        0 ≤ refF K K' ν (β s) x + u s x ∧ refF K K' ν (β s) x + u s x ≤ Cf * β s) →
      (∀ s ∈ Icc s₀ s₁,
        |v s (coldZeta Kc (famA K K' ν (β s)))| ≤ Cbd * famA K K' ν (β s) ^ Dbd *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        |v s₀ x| ≤ Cin * famA K K' ν (β s₀) ^ Din *
          (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) *
          (1 + (refWmax K K' ν (β s₀) - refW K K' ν (β s₀) x))) →
      (∀ s ∈ Ioo s₀ s₁,
        |deriv (u s) (coldZeta Kc (famA K K' ν (β s)))| +
          |deriv (v s) (coldZeta Kc (famA K K' ν (β s)))| ≤
          Ctr * famA K K' ν (β s) ^ Dtr * Pstar (famA K K' ν (β s)) *
            (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        exp (-(famA K K' ν (β s₀) * x ^ 2 / (2 * ν))) * |deriv (u s₀) x| ≤
          Cgi * famA K K' ν (β s₀) ^ Dgi *
            (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) *
            (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) ∧
        exp (-(famA K K' ν (β s₀) * x ^ 2 / 2)) * |deriv (v s₀) x| ≤
          Cgi * famA K K' ν (β s₀) ^ Dgi * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) →
      ∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) * |deriv (u s) x| ≤
          C * famA K K' ν (β s) ^ D * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) *
            (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ∧
        exp (-(famA K K' ν (β s) * x ^ 2 / 2)) * |deriv (v s) x| ≤
          C * famA K K' ν (β s) ^ D * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL : L = 1 / ν := by field_simp; linarith only [hνL]
  have hL2 : L ≤ 2 := by rw [hL, div_le_iff₀ hν0]; linarith only [hν1]
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hCM : 0 < CM := by
    obtain ⟨h1, h2⟩ := hM₀ (max aM 1) (le_max_left _ _)
    have h4 : (0 : ℝ) < max aM 1 ^ DM := by positivity
    by_contra hcon; push Not at hcon; nlinarith
  have hKc_dep : max 7 (2 * (4 : ℝ) + 8) ≤ Kc := by
    rw [max_le_iff]; constructor <;> linarith only [hKc]
  obtain ⟨Cdep, _, Ddep, hδdep⟩ := coldtrajv5_depth_family_even_explicit_Kc hF hρ hν1 hν2 hνL hpL
    hKm hKmp hCg Dg hcM DM hM₀ hCf hCbd Dbd hCin Din (J := 4) (by norm_num) hKc_dep
  obtain ⟨CH, hCH, hfacts⟩ := cold_grad_facts hF
  have hKc0 : 0 ≤ Kc := by linarith only [hKc]
  obtain ⟨βdep, hdep⟩ := hδdep 1 one_pos
  obtain ⟨βF, hFs⟩ := hfacts Kc hKc
  set nmax : ℕ := Dg + DM + Dtr + Dgi + 4
  set Cδ : ℝ := (Cg * CM + 4 * Cg + 48 * exp 7 + 6 * Kc * Cg) + (3 * (nmax : ℝ) + 4) * Cg
  set Cu : ℝ := 8 * Cg * CH + 64 * Cg * CM + 1
  set Cv : ℝ := 4 * Cg * CM + 604 * Cg + 96 * exp 7 + 1
  set Ct : ℝ := 4 * Ctr * CM + 1
  set C0u : ℝ := 8 * Cgi * CM
  set C0v : ℝ := Cgi * CM
  have hCu0 : 0 < Cu := by positivity
  have hCv0 : 0 < Cv := by positivity
  have hCt0 : 0 < Ct := by positivity
  have hC0u0 : 0 ≤ C0u := by positivity
  have hC0v0 : 0 ≤ C0v := by positivity
  have E1 := eventually_poly_le_rpow (3808 * Cδ) (Dg + DM + 3 + 2) (sub_pos.mpr hp1)
  obtain ⟨βE, hβE⟩ := Filter.eventually_atTop.mp E1
  have hCfu0 : 0 ≤ (80 * Cu + 60 * Ct + exp 4 * C0u) / cM := by positivity
  have hCfv0 : 0 ≤ (24 * Cv + 36 * Ct + exp 4 * C0v) / cM := by positivity
  refine ⟨(80 * Cu + 60 * Ct + exp 4 * C0u) / cM + (24 * Cv + 36 * Ct + exp 4 * C0v) / cM,
    by positivity, nmax + 1, max (max βdep βF) (max βE (exp aM)), ?_⟩
  intro s₀ s₁ β Kf h b c e u v h01 hβc hββ hβd hK he hg hve hue huc hvc hD1 hD2 hueq hveq hfu hbd
    hinit htr hgi
  have hIoo : ∀ s, s ∈ Ioo s₀ s₁ → s ∈ Icc s₀ s₁ := fun s hs => ⟨hs.1.le, hs.2.le⟩
  have hs₀ : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr h01
  have hβ_dep : ∀ s ∈ Icc s₀ s₁, βdep ≤ β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hββ s hs)
  have hβ_F : ∀ s ∈ Icc s₀ s₁, βF ≤ β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hββ s hs)
  have hβ_E : ∀ s ∈ Icc s₀ s₁, βE ≤ β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hββ s hs)
  have hβ_M : ∀ s ∈ Icc s₀ s₁, exp aM ≤ β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hββ s hs)
  have hFS : ∀ s ∈ Icc s₀ s₁, ColdGradFacts K K' ν Kc CH (β s) := fun s hs =>
    hFs (β s) (hβ_F s hs) ν ⟨hν1, hν2.le⟩
  have ha1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ famA K K' ν (β s) := fun s hs => by linarith [(hFS s hs).cf.ha]
  have hβ1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ β s := fun s hs => (hFS s hs).cf.hβ.le
  have hR0 : ∀ s ∈ Icc s₀ s₁, 0 < β s ^ (1 - pExp ρ) := fun s hs =>
    Real.rpow_pos_of_pos (by linarith [hβ1 s hs]) _
  have hPb0 : ∀ s ∈ Icc s₀ s₁, 0 < Pstar (famA K K' ν (β s)) := fun s hs => by
    linarith [(hFS s hs).cf.hPb]
  have haM : ∀ s ∈ Icc s₀ s₁, aM ≤ famA K K' ν (β s) := fun s hs => by
    have h1 : aM ≤ log (β s) := by
      have := Real.log_le_log (exp_pos _) (hβ_M s hs); rwa [Real.log_exp] at this
    linarith [(hFS s hs).cf.hloga]
  have hM₀' : ∀ s ∈ Icc s₀ s₁, cM ≤ M₀ (famA K K' ν (β s)) ∧
      M₀ (famA K K' ν (β s)) ≤ CM * famA K K' ν (β s) ^ DM := fun s hs => hM₀ _ (haM s hs)
  have hsmall : ∀ s ∈ Icc s₀ s₁,
      3808 * Cδ * famA K K' ν (β s) ^ (Dg + DM + 3 + 2) * β s ^ (1 - pExp ρ) ≤ 1 := fun s hs => by
    have Fs := (hFS s hs).cf
    have h1 := hβE (β s) (hβ_E s hs) (famA K K' ν (β s)) (by linarith [ha1 s hs]) Fs.halog
    have hβ0 : 0 < β s := by linarith [hβ1 s hs]
    have h2 := mul_le_mul_of_nonneg_right h1 (hR0 s hs).le
    have h3 : β s ^ (pExp ρ - 1) * β s ^ (1 - pExp ρ) = 1 := by
      rw [← Real.rpow_add hβ0, show pExp ρ - 1 + (1 - pExp ρ) = 0 by ring, Real.rpow_zero]
    linarith
  obtain ⟨haSc, hζc, had, hζd, hgb, hslow, henv⟩ := cold_grad_chart_data (K := K) (K' := K')
    (Dg := Dg) (DM := DM) (M₀ := M₀) hρ hL hpL hKc hCg hCM.le rfl hβc hβd hFS hsmall
    (fun s hs => (hM₀' s hs).2) he hg
  have hκu : |(1 / 2 - 1 / (2 * ν))| ≤ 1 / 2 := by
    have h1 : 1 / (2 * ν) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : 0 < 1 / (2 * ν) := by positivity
    have h3 : 1 / 2 ≤ 1 / (2 * ν) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    rw [abs_le]; constructor <;> linarith
  have hNN : ∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
      |exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
          rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
            (v s x) - refF K K' ν (β s) x)| ≤ 16 / Pstar (famA K K' ν (β s)) ^ 4 := by
    intro s hs x hx0 hx
    have h1 := (hdep s₀ s₁ β Kf h b c e u v hβc hβ_dep hβd hK he hg hve hue hvc hveq hfu hbd
      hinit s hs x hx0 hx).2.1
    have Fs := (hFS s hs).cf
    obtain ⟨hP1, _⟩ := Fs.hP
    have hPb := hPb0 s hs
    have hrP0 : 0 < ThermoBlowup.refP K K' ν (β s) := by linarith
    refine h1.trans ?_
    rw [Real.rpow_neg hrP0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (Pstar (famA K K' ν (β s)) / 2) ^ 4 ≤ ThermoBlowup.refP K K' ν (β s) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hP1 4
    have e4 : (Pstar (famA K K' ν (β s)) / 2) ^ 4 = Pstar (famA K K' ν (β s)) ^ 4 / 16 := by ring
    rw [e4] at h3; linarith
  have htrace : ∀ s ∈ Icc s₀ s₁,
      Ctr * famA K K' ν (β s) ^ Dtr * Pstar (famA K K' ν (β s)) *
        (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ≤
        Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) *
          β s ^ (1 - pExp ρ) := by
    intro s hs
    have Fs := hFS s hs
    have ha := ha1 s hs
    have hR := hR0 s hs
    have hhalf : exp (1 / 2 * famA K K' ν (β s)) = exp (famA K K' ν (β s) / 2) := by congr 1; ring
    rw [hhalf]
    have h1 : Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ≤
        4 * famA K K' ν (β s) * exp (famA K K' ν (β s) / 2) *
          (CM * famA K K' ν (β s) ^ DM * β s ^ (1 - pExp ρ)) :=
      mul_le_mul Fs.hPb_hi (mul_le_mul_of_nonneg_right (hM₀' s hs).2 hR.le)
        (mul_nonneg (le_trans hcM.le (hM₀' s hs).1) hR.le) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Ctr * famA K K' ν (β s) ^ Dtr)
    have h5 : 0 ≤ famA K K' ν (β s) ^ (Dtr + DM + 1) * exp (famA K K' ν (β s) / 2) *
        β s ^ (1 - pExp ρ) := by positivity
    have h4 : 4 * Ctr * CM * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp (famA K K' ν (β s) / 2) *
        β s ^ (1 - pExp ρ) ≤
        Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp (famA K K' ν (β s) / 2) *
          β s ^ (1 - pExp ρ) := by dsimp only [Ct]; nlinarith
    have e3 : Ctr * famA K K' ν (β s) ^ Dtr * (4 * famA K K' ν (β s) * exp (famA K K' ν (β s) / 2) *
          (CM * famA K K' ν (β s) ^ DM * β s ^ (1 - pExp ρ))) =
        4 * Ctr * CM * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp (famA K K' ν (β s) / 2) *
          β s ^ (1 - pExp ρ) := by ring
    linarith [h2, e3, h4, show Ctr * famA K K' ν (β s) ^ Dtr * Pstar (famA K K' ν (β s)) *
        (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) =
      Ctr * famA K K' ν (β s) ^ Dtr *
        (Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) by ring]
  have hζ1 : ∀ s ∈ Icc s₀ s₁, 1 / 2 ≤ coldZeta Kc (famA K K' ν (β s)) := fun s hs => (hFS s hs).cf.hζ0
  have hζ2 : ∀ s ∈ Icc s₀ s₁, coldZeta Kc (famA K K' ν (β s)) ≤ 2 := fun s hs => by
    linarith [(hFS s hs).cf.hζ1]
  have ha2 : ∀ s ∈ Icc s₀ s₁, 2 ≤ famA K K' ν (β s) := fun s hs => by linarith [(hFS s hs).cf.ha]
  have hδa : ∀ s ∈ Ioo s₀ s₁, Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) ≤
      famA K K' ν (β s) / 4 := fun s hs => by
    have h1 := (hgb s (hIoo s hs)).2.2.2.1; have h2 := ha1 s (hIoo s hs); linarith
  have hslowA : ∀ s ∈ Ioo s₀ s₁,
      |famA K K' ν (β s) + c s - famA K K' ν (β s)| + |(e s + (1 + 2 * b s) * famMu K K' ν (β s))| +
        |deriv (fun σ => famA K K' ν (β σ)) s| +
        |deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s| ≤
        Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) := fun s hs => by
    rw [add_sub_cancel_left]; exact hslow s hs
  have hEnvPos : ∀ (C : ℝ) (n : ℕ) (κ : ℝ), 0 ≤ C → ∀ s ∈ Icc s₀ s₁,
      0 ≤ C * famA K K' ν (β s) ^ n * exp (κ * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) :=
    fun C n κ hC s hs => by have := hR0 s hs; have := ha1 s hs; positivity
  have hEnvPos' : ∀ (C : ℝ) (n : ℕ) (κ : ℝ), 0 < C → ∀ s ∈ Icc s₀ s₁,
      0 < C * famA K K' ν (β s) ^ n * exp (κ * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) :=
    fun C n κ hC s hs => by have := hR0 s hs; have := ha1 s hs; positivity
  obtain ⟨hHc, hHd⟩ := henv Ct (Dtr + DM + 1) (1 / 2) hCt0.le (by omega)
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
  have hEu := henv Cu (Dg + DM + 4) (1 / 2 - 1 / (2 * ν)) hCu0.le (by omega) hκu
  have hE0u := henv C0u (Dgi + DM + 4) (1 / 2 - 1 / (2 * ν)) hC0u0 (by omega) hκu
  have hEv := henv Cv (Dg + DM + 3) 0 hCv0.le (by omega) (by norm_num)
  have hE0v := henv C0v (Dgi + DM + 1) 0 hC0v0 (by omega) (by norm_num)
  have hzζ : ∀ s ∈ Ioo s₀ s₁,
      |deriv (u s) (coldZeta Kc (famA K K' ν (β s)))| ≤
        Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) *
          β s ^ (1 - pExp ρ) ∧
      |deriv (v s) (coldZeta Kc (famA K K' ν (β s)))| ≤
        Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) *
          β s ^ (1 - pExp ρ) := fun s hs => by
    have h1 := htr s hs; have h2 := htrace s (hIoo s hs)
    have h3 := abs_nonneg (deriv (u s) (coldZeta Kc (famA K K' ν (β s))))
    have h4 := abs_nonneg (deriv (v s) (coldZeta Kc (famA K K' ν (β s))))
    constructor <;> linarith
  have hGu : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (coldZeta Kc (famA K K' ν (β s))),
      exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) *
        |e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
          2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
          c s * (-(x * refF' K K' ν (β s) x)) -
          exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
            rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
              (v s x) - refF K K' ν (β s) x)| ≤
        Cu * famA K K' ν (β s) ^ (Dg + DM + 4) *
          exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := by
    intro s hs x hx
    have hs' := hIoo s hs; have Fs := hFS s hs'
    have hxa : |x| ≤ coldZeta Kc (famA K K' ν (β s)) := by rw [abs_of_pos hx.1]; exact hx.2.le
    obtain ⟨fd, hfd, hfb⟩ := Fs.hfdot x hxa; rw [hfd.deriv]
    obtain ⟨hf0, hf2⟩ := Fs.cf.hf x hxa
    have hgs := hg s hs'
    have hm1 : exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) ≤ 1 := by
      rw [exp_le_one_iff]
      have := ha1 s hs'
      have : 0 ≤ famA K K' ν (β s) * x ^ 2 / (2 * ν) := by positivity
      linarith
    have hh := cold_forcing_u (ν := ν) (Dg := Dg) (DM := DM) (CH := CH) (e := e s) (b := b s)
      (c := c s) (fd := fd) (xf' := x * refF' K K' ν (β s) x) hν1 (ha1 s hs')
      (hβ1 s hs') hp2 hCg hCM.le hCH Fs.cf.hmu Fs.hmu_hi Fs.hPb_hi Fs.cf.hexpP Fs.cf.hPβ
      (by linarith [Fs.cf.hPb]) (he s hs').1 (he s hs').2 (le_trans hcM.le (hM₀' s hs').1)
      (hM₀' s hs').2 (by linarith [abs_nonneg (h s), abs_nonneg (c s)])
      (by linarith [abs_nonneg (b s), abs_nonneg (h s)]) (exp_pos _).le hm1 hf0.le hf2 hfb
      (Fs.hDf x hxa) (hNN s hs' x hx.1.le hx.2.le)
    rw [exp_kappa_u]; exact hh
  have hGv : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (coldZeta Kc (famA K K' ν (β s))),
      exp (-(famA K K' ν (β s) * x ^ 2 / (2 * 1))) *
        |c s * (-(x * refW' K K' ν (β s) x) - 2) +
          (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
            (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
          e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
          L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
            rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
              (v s x) - refF K K' ν (β s) x))| ≤
        Cv * famA K K' ν (β s) ^ (Dg + DM + 3) * exp (0 * famA K K' ν (β s)) *
          β s ^ (1 - pExp ρ) := by
    intro s hs x hx
    have hs' := hIoo s hs; have Fs := hFS s hs'
    have hxa : |x| ≤ coldZeta Kc (famA K K' ν (β s)) := by rw [abs_of_pos hx.1]; exact hx.2.le
    have hx1 : |x| ≤ 1 := hxa.trans Fs.cf.hζ1.le
    obtain ⟨wd, hwd, hwb⟩ := Fs.cf.hwd x hx1; rw [hwd.deriv]
    have hgs := hg s hs'
    obtain ⟨hsh1, hsh2⟩ := Fs.cf.hshape x hx1
    have hwdiff : |refW K K' ν (β s) x - refWmax K K' ν (β s)| ≤ Pstar (famA K K' ν (β s)) + 10 := by
      rw [abs_le]; constructor <;> linarith [Fs.cf.hd0 x, Fs.cf.hdepth0 |x| ⟨abs_nonneg x, hx1⟩]
    have hsm := (cold_reaction_small (p := pExp ρ) hν1 (by linarith [ha1 s hs']) (hβ1 s hs') hp2
      Fs.cf.hexpP Fs.cf.hPβ (by linarith [Fs.cf.hPb])).2
    have hmuP : famMu K K' ν (β s) * Pstar (famA K K' ν (β s)) ≤
        16 * exp 7 * famA K K' ν (β s) ^ 3 * β s ^ (1 - L) := by rw [hL]; exact Fs.cf.hmuP
    have hh := cold_forcing_v (L := L) (Dg := Dg) (DM := DM) (x := x) (e := e s) (b := b s)
      (c := c s) (h := h s) (bwd := β s * wd) (xw' := x * refW' K K' ν (β s) x)
      (m := exp (-(famA K K' ν (β s) * x ^ 2 / 2))) (ha1 s hs') (hβ1 s hs') hpL.le hL0 hL2 hCg hCM.le
      Fs.cf.hmu hmuP Fs.cf.hPβa (by linarith [Fs.cf.hPb]) hsm (he s hs').1 (he s hs').2
      (hM₀' s hs').2 (by linarith [abs_nonneg (b s), abs_nonneg (h s)]) (hgb s hs').1 (hgb s hs').2.1
      rfl hx1 (Fs.cf.hw' x hxa) hwdiff Fs.cf.hW hwb (hNN s hs' x hx.1.le hx.2.le)
    rw [mul_one, zero_mul, exp_zero, mul_one]; exact hh
  have hS0u : famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi *
      (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) *
      (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) ≤
      C0u * famA K K' ν (β s₀) ^ (Dgi + DM + 4) *
        exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ) := by
    have Fs := hFS s₀ hs₀; have ha := ha1 s₀ hs₀; have hR := hR0 s₀ hs₀; have hPb := hPb0 s₀ hs₀
    rw [exp_kappa_u]
    have h1 := cold_muPb_le (ν := ν) ha hPb.le Fs.hmu_hi Fs.hPb_hi
    have h2 : M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ) ≤
        CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ) :=
      mul_le_mul_of_nonneg_right (hM₀' s₀ hs₀).2 hR.le
    have h3 := mul_le_mul h1 h2 (mul_nonneg (le_trans hcM.le (hM₀' s₀ hs₀).1) hR.le) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi))
    dsimp only [C0u]
    linarith [h4,
      show famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi *
          (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) *
          (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) =
        famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi) *
          (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀)) *
            (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) by ring,
      show famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi) *
          (8 * famA K K' ν (β s₀) ^ 3 *
            (exp (famA K K' ν (β s₀) / 2) * exp (-(famA K K' ν (β s₀) / (2 * ν)))) *
            (CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ))) =
        8 * Cgi * CM * famA K K' ν (β s₀) ^ (Dgi + DM + 4) *
          (exp (famA K K' ν (β s₀) / 2) * exp (-(famA K K' ν (β s₀) / (2 * ν)))) *
          β s₀ ^ (1 - pExp ρ) by ring]
  have hS0v : famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi *
      (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) ≤
      C0v * famA K K' ν (β s₀) ^ (Dgi + DM + 1) * exp (0 * famA K K' ν (β s₀)) *
        β s₀ ^ (1 - pExp ρ) := by
    have ha := ha1 s₀ hs₀; have hR := hR0 s₀ hs₀
    rw [zero_mul, exp_zero, mul_one]
    have h2 : M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ) ≤
        CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ) :=
      mul_le_mul_of_nonneg_right (hM₀' s₀ hs₀).2 hR.le
    have h4 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi))
    dsimp only [C0v]
    linarith [h4,
      show famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi *
          (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) =
        famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi) *
          (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) by ring,
      show famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi) *
          (CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ)) =
        Cgi * CM * famA K K' ν (β s₀) ^ (Dgi + DM + 1) * β s₀ ^ (1 - pExp ρ) by ring]
  have hU := Coupling.coldgrad_sup_absorbed (k := ν)
    (S₀ := Cgi * famA K K' ν (β s₀) ^ Dgi * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) *
      (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) hν0 h01
    (a := fun σ => famA K K' ν (β σ)) (a' := fun s => deriv (fun σ => famA K K' ν (β σ)) s)
    (ζ := fun σ => coldZeta Kc (famA K K' ν (β σ)))
    (ζ' := fun s => deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s)
    (A := fun s => famA K K' ν (β s) + c s)
    (ε := fun s => e s + (1 + 2 * b s) * famMu K K' ν (β s))
    (F := fun σ => Cu * famA K K' ν (β σ) ^ (Dg + DM + 4) *
      exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))
    (F' := fun s => deriv (fun σ => Cu * famA K K' ν (β σ) ^ (Dg + DM + 4) *
      exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s)
    (H := fun σ => Ct * famA K K' ν (β σ) ^ (Dtr + DM + 1) *
      exp ((1 / 2) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))
    (H' := fun s => deriv (fun σ => Ct * famA K K' ν (β σ) ^ (Dtr + DM + 1) *
      exp ((1 / 2) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s)
    (E₀ := fun σ => C0u * famA K K' ν (β σ) ^ (Dgi + DM + 4) *
      exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))
    (E₀' := fun s => deriv (fun σ => C0u * famA K K' ν (β σ) ^ (Dgi + DM + 4) *
      exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s)
    (δ := fun σ => Cδ * famA K K' ν (β σ) ^ (Dg + DM + 3) * β σ ^ (1 - pExp ρ))
    (z := u) (zs := fun s x => deriv (fun σ => u σ x) s) (zx := fun s x => deriv (u s) x)
    (zxx := fun s x => deriv (deriv (u s)) x)
    (G := fun s x => e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
      2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
      c s * (-(x * refF' K K' ν (β s) x)) -
      exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
        rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
          (v s x) - refF K K' ν (β s) x))
    haSc hζc hEu.1 hHc had hζd (fun s hs => (hEu.2 s hs).1) (fun s hs => (hHd s hs).1)
    (fun s hs => by linarith [(hFS s hs).cf.ha]) ha2 hζ1 hζ2
    (fun s hs => hEnvPos _ _ _ (by positivity) s hs) (fun s hs => hEnvPos' _ _ _ hCt0 s hs)
    (fun s hs => by have := (hgb s (hIoo s hs)).2.2.2.1; linarith)
    hslowA (fun s hs => (hEu.2 s hs).2) (fun s hs => (hHd s hs).2)
    (fun s hs => Coupling.small_of_decay hν0 (ha1 s (hIoo s hs)) (hgb s (hIoo s hs)).2.2.1
      ((hgb s (hIoo s hs)).2.2.2.2.trans (cold_small_const hν1)))
    huc (fun s hs x hx => ((hD2 s hs x hx.1 hx.2).1).hasDerivAt)
    (fun s hs x hx => ((hD1 s hs x hx.1 hx.2).1).hasDerivAt)
    (fun s hs x hx => ((hueq s hs x hx.1 hx.2).1).hasDerivAt)
    (fun s hs x hx => by rw [(hueq s hs x hx.1 hx.2).2]; ring)
    (fun s _ => deriv_even_zero (hue s))
    (fun s hs => (hzζ s hs).1) hGu (fun x hx => (hgi x hx.1 hx.2).1)
    hE0u.1 (fun s hs => (hE0u.2 s hs).1) (fun s hs => hEnvPos _ _ _ (by positivity) s hs)
    (fun s hs => (hE0u.2 s hs).2) hδa hS0u
  have hV := Coupling.coldgrad_sup_absorbed (k := 1)
    (S₀ := Cgi * famA K K' ν (β s₀) ^ Dgi * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))
    one_pos h01
    (a := fun σ => famA K K' ν (β σ)) (a' := fun s => deriv (fun σ => famA K K' ν (β σ)) s)
    (ζ := fun σ => coldZeta Kc (famA K K' ν (β σ)))
    (ζ' := fun s => deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s)
    (A := fun s => famA K K' ν (β s) + c s)
    (ε := fun s => e s + (1 + 2 * b s) * famMu K K' ν (β s))
    (F := fun σ => Cv * famA K K' ν (β σ) ^ (Dg + DM + 3) * exp (0 * famA K K' ν (β σ)) *
      β σ ^ (1 - pExp ρ))
    (F' := fun s => deriv (fun σ => Cv * famA K K' ν (β σ) ^ (Dg + DM + 3) *
      exp (0 * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s)
    (H := fun σ => Ct * famA K K' ν (β σ) ^ (Dtr + DM + 1) *
      exp ((1 / 2) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))
    (H' := fun s => deriv (fun σ => Ct * famA K K' ν (β σ) ^ (Dtr + DM + 1) *
      exp ((1 / 2) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s)
    (E₀ := fun σ => C0v * famA K K' ν (β σ) ^ (Dgi + DM + 1) * exp (0 * famA K K' ν (β σ)) *
      β σ ^ (1 - pExp ρ))
    (E₀' := fun s => deriv (fun σ => C0v * famA K K' ν (β σ) ^ (Dgi + DM + 1) *
      exp (0 * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s)
    (δ := fun σ => Cδ * famA K K' ν (β σ) ^ (Dg + DM + 3) * β σ ^ (1 - pExp ρ))
    (z := v) (zs := fun s x => deriv (fun σ => v σ x) s) (zx := fun s x => deriv (v s) x)
    (zxx := fun s x => deriv (deriv (v s)) x)
    (G := fun s x => c s * (-(x * refW' K K' ν (β s) x) - 2) +
      (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
        (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
      e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
      L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
        rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
          (v s x) - refF K K' ν (β s) x)))
    haSc hζc hEv.1 hHc had hζd (fun s hs => (hEv.2 s hs).1) (fun s hs => (hHd s hs).1)
    (fun s hs => by linarith [(hFS s hs).cf.ha]) ha2 hζ1 hζ2
    (fun s hs => hEnvPos _ _ _ (by positivity) s hs) (fun s hs => hEnvPos' _ _ _ hCt0 s hs)
    (fun s hs => by have := (hgb s (hIoo s hs)).2.2.2.1; linarith)
    hslowA (fun s hs => (hEv.2 s hs).2) (fun s hs => (hHd s hs).2)
    (fun s hs => Coupling.small_of_decay one_pos (ha1 s (hIoo s hs)) (hgb s (hIoo s hs)).2.2.1
      ((hgb s (hIoo s hs)).2.2.2.2.trans (cold_small_const (by norm_num))))
    hvc (fun s hs x hx => ((hD2 s hs x hx.1 hx.2).2).hasDerivAt)
    (fun s hs x hx => ((hD1 s hs x hx.1 hx.2).2).hasDerivAt)
    (fun s hs x hx => ((hveq s hs x hx.1.le hx.2).2.2.1).hasDerivAt)
    (fun s hs x hx => by rw [(hveq s hs x hx.1.le hx.2).2.2.2]; ring)
    (fun s _ => deriv_even_zero (hve s))
    (fun s hs => (hzζ s hs).2) hGv (fun x hx => by rw [mul_one]; exact (hgi x hx.1 hx.2).2)
    hE0v.1 (fun s hs => (hE0v.2 s hs).1) (fun s hs => hEnvPos _ _ _ (by positivity) s hs)
    (fun s hs => (hE0v.2 s hs).2) hδa hS0v
  intro s hs x hx0 hx
  have Fs := hFS s hs
  have hmζu := cold_zeta_weight (k := ν) (ζ := coldZeta Kc (famA K K' ν (β s))) hν1 hKc0
    (ha1 s hs) Fs.hbigK Fs.cf.hexpP Fs.cf.hlogP rfl
  have hmζv := cold_zeta_weight (k := 1) (ζ := coldZeta Kc (famA K K' ν (β s))) (by norm_num) hKc0
    (ha1 s hs) Fs.hbigK Fs.cf.hexpP Fs.cf.hlogP rfl
  have hfinu := cold_final_u (nmax := nmax) hν1 (ha1 s hs) (hR0 s hs) hCu0.le hCt0.le hC0u0
    (by omega) (by omega) (by omega) hcM (hM₀' s hs).1 Fs.hmu_lo Fs.cf.hexpP (exp_pos _).le
    hmζu (hU s hs x ⟨hx0, hx⟩)
  have hfinv := cold_final_v (nmax := nmax) (ha1 s hs) (hR0 s hs) hCv0.le hCt0.le hC0v0
    (by omega) (by omega) (by omega) hcM (hM₀' s hs).1 (exp_pos _).le hmζv (hV s hs x ⟨hx0, hx⟩)
  have hM0pos : 0 < M₀ (famA K K' ν (β s)) := lt_of_lt_of_le hcM (hM₀' s hs).1
  have hA0 : 0 < famA K K' ν (β s) := by linarith [ha1 s hs]
  have hRp := hR0 s hs; have hPbp := hPb0 s hs; have hμp := Fs.cf.hmu
  constructor
  · have hnn : 0 ≤ famA K K' ν (β s) ^ (nmax + 1) *
        (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) *
        (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
    have h2 := mul_nonneg hCfv0 hnn
    linarith [hfinu, h2, show ((80 * Cu + 60 * Ct + exp 4 * C0u) / cM +
          (24 * Cv + 36 * Ct + exp 4 * C0v) / cM) * famA K K' ν (β s) ^ (nmax + 1) *
          (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) =
        (80 * Cu + 60 * Ct + exp 4 * C0u) / cM * famA K K' ν (β s) ^ (nmax + 1) *
          (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) +
        (24 * Cv + 36 * Ct + exp 4 * C0v) / cM * (famA K K' ν (β s) ^ (nmax + 1) *
          (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) by ring]
  · rw [mul_one] at hfinv
    have hnn : 0 ≤ famA K K' ν (β s) ^ (nmax + 1) *
        (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
    have h2 := mul_nonneg hCfu0 hnn
    linarith [hfinv, h2, show ((80 * Cu + 60 * Ct + exp 4 * C0u) / cM +
          (24 * Cv + 36 * Ct + exp 4 * C0v) / cM) * famA K K' ν (β s) ^ (nmax + 1) *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) =
        (24 * Cv + 36 * Ct + exp 4 * C0v) / cM * famA K K' ν (β s) ^ (nmax + 1) *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) +
        (80 * Cu + 60 * Ct + exp 4 * C0u) / cM * (famA K K' ν (β s) ^ (nmax + 1) *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) by ring]

/-! ### 2. Chart-level explicit-`Kc` cold gradient theorem (`(R3)`) -/

set_option maxHeartbeats 3800000 in
/-- Chart-level explicit-`Kc` (`21 ≤ Kc`) cold gradient theorem (`(R3)`) for `Dyn.ChartCtx`
+ `ChartGaugeH1'` via `FinC2.extendH`. Returns BOTH the weighted scalar gradient bounds (for `(N1)`)
and the pointwise dilation bounds (for `(T9)`). -/
theorem coldgradv5_gradient_chart_explicit_Kc {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nbd Nin Ngi Ntr : PosPoly) {Cf Kc : ℝ} (hCf : 0 < Cf) (hKc : 21 ≤ Kc) :
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cf * y.β s) →
        (∀ s ∈ Icc s₀ s₁,
          |(y.state s).rawZv ν ρ T (cutPoint (-Kc) ((y.state s).P ν))| ≤
            Nbd.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ s ∈ Ioo s₀ s₁,
          |deriv ((y.state s).rawZu ν ρ F) (cutPoint (-Kc) ((y.state s).P ν))| +
            |deriv ((y.state s).rawZv ν ρ T) (cutPoint (-Kc) ((y.state s).P ν))| ≤
            Ntr.eval ((y.state s).a ν) * (y.state s).P ν *
              deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s₀).P ν)),
          DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x ∧
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |(y.state s₀).rawZv ν ρ T x| ≤
            Nin.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) *
              (1 + refDepth ν (y.β s₀) x) ∧
          gwNu ((y.state s₀).a ν) ν x * |deriv ((y.state s₀).rawZu ν ρ F) x| ≤
            Ngi.eval ((y.state s₀).a ν) * (y.state s₀).mu ν * (y.state s₀).P ν *
              deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) ∧
          gw ((y.state s₀).a ν) x * |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
            Ngi.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) →
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          let ys := y.state s
          let a := ys.a ν; let P := ys.P ν; let μ := ys.mu ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          gwNu a ν x * |deriv (ys.rawZu ν ρ F) x| ≤ N.eval a * μ * P * Δ ∧
          gw a x * |deriv (ys.rawZv ν ρ T) x| ≤ N.eval a * Δ ∧
          |dilOp (ys.rawZu ν ρ F) x| ≤ N.eval a * μ * P * Δ / gwNu a ν x ∧
          |dilOp (ys.rawZv ν ρ T) x| ≤ N.eval a * Δ * (1 + x ^ 2 / gw a x) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  set Cg := ∑ k ∈ Finset.range (Ng.deg + 1), Ng.coeff k
  set Cbd := ∑ k ∈ Finset.range (Nbd.deg + 1), Nbd.coeff k
  set Cin := ∑ k ∈ Finset.range (Nin.deg + 1), Nin.coeff k
  set Cgi := ∑ k ∈ Finset.range (Ngi.deg + 1), Ngi.coeff k
  set Ctr := ∑ k ∈ Finset.range (Ntr.deg + 1), Ntr.coeff k
  set CM := ∑ k ∈ Finset.range (M₀.deg + 1), M₀.coeff k
  have hM₀ : ∀ a : ℝ, 1 ≤ a → M₀.coeff 0 ≤ M₀.eval a ∧ M₀.eval a ≤ CM * a ^ M₀.deg :=
    fun a ha => ⟨M₀.eval_ge_const (by linarith only [ha]), DynCold.posPoly_eval_le M₀ ha⟩
  obtain ⟨C, hC0, D, β₀, hmain⟩ := coldgradv5_physical_family_explicit_Kc canonColdFamily hρ hν1 hν2
    (L := ν⁻¹) (mul_inv_cancel₀ hν0.ne') hp (Km := Kminus / 2) (Kp := Kplus) (by positivity)
    (by linarith only [hKm, hKmp]) (Cg := Cg) (DynCold.posPoly_sum_nonneg Ng) Ng.deg
    (M₀ := M₀.eval) (aM := 1) (cM := M₀.coeff 0) (CM := CM) M₀.pos_zero M₀.deg hM₀
    (Cf := Cf) hCf.le (Cbd := Cbd) (DynCold.posPoly_sum_nonneg Nbd) Nbd.deg
    (Cin := Cin) (DynCold.posPoly_sum_nonneg Nin) Nin.deg
    (Cgi := Cgi) (DynCold.posPoly_sum_nonneg Ngi) Ngi.deg hKc
    (Ctr := Ctr) (DynCold.posPoly_sum_nonneg Ntr) Ntr.deg
  obtain ⟨N, hN⟩ := DynCold.exists_posPoly_ge (2 * C + 1) (D + 1)
  obtain ⟨β₁, hβ₁1, hraw⟩ := DynCold.raw_equations_full hρ
  obtain ⟨β₂, hfacts⟩ := cold_facts canonColdFamily (Kc := Kc) (by linarith only [hKc])
  obtain ⟨βc, hβc1, hcont⟩ := DynCold.rawZ_continuousOn_strip hρ
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  set β₃ : ℝ := max (Real.exp 1) (8 * (ρ : ℝ) * Kplus)
  set βstar : ℝ := max (max β₀ β₁) (max (max β₂ β₃) (max βc βS))
  refine ⟨N, βstar, lt_of_lt_of_le hβ₁1 (le_trans (le_max_right _ _) (le_max_left _ _)),
    fun F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hfuel hbd htr hin => ?_⟩
  have hs01 : s₀ ≤ s₁ := hctx.s₀_lt_s₁.le
  let y' := extendH y s₀ s₁
  have hctx' : DynCold.ChartCtx ν ρ F₀ T₀ τmax F T y' s₀ s₁ := extendH_toDynCold hctx
  have hH : ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y' s₀ s₁ := extendH_chartGaugeH1 hctx hH1
  have hst : ∀ s ∈ Icc s₀ s₁, y'.state s = y.state s := fun _ hs => extendH_state_eq hs
  have hβeq : ∀ s, y'.β s = y.β s := fun _ => rfl
  have hβ₀pos : 0 < y'.β s₀ := by
    rw [hβeq]; have : (1 : ℝ) < βstar := lt_of_lt_of_le hβ₁1 (le_trans (le_max_right _ _) (le_max_left _ _)); linarith
  have hmono := DynCold.beta_mono hctx' hβ₀pos (fun s hs => (hH s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y'.β s := fun s hs => (show βstar ≤ y'.β s₀ from hβs₀).trans (hmono s hs)
  have hβ0' : ∀ s ∈ Icc s₀ s₁, β₀ ≤ y'.β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβge s hs)
  have hβ1' : ∀ s ∈ Icc s₀ s₁, β₁ ≤ y'.β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβge s hs)
  have hβ2' : ∀ s ∈ Icc s₀ s₁, β₂ ≤ y'.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) (hβge s hs)
  have hβ3' : ∀ s ∈ Icc s₀ s₁, β₃ ≤ y'.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) (hβge s hs)
  have hβc' : ∀ s ∈ Icc s₀ s₁, βc ≤ y'.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (hβge s hs)
  have hβS' : ∀ s ∈ Icc s₀ s₁, βS ≤ y'.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (hβge s hs)
  have hβpos : ∀ s ∈ Icc s₀ s₁, 0 < y'.β s := fun s hs => lt_of_lt_of_le hβ₀pos (hmono s hs)
  have hCF : ∀ s ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν Kc (y'.β s) :=
    fun s hs => hfacts (y'.β s) (hβ2' s hs) ν hνI
  have ha1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ refA ν (y'.β s) := fun s hs => by
    have : 50000 ≤ refA ν (y'.β s) := (hCF s hs).ha; linarith
  have hK0 : ∀ s ∈ Icc s₀ s₁, 0 < y'.K s := fun s hs => by linarith [(hH s hs).1]
  have hP0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ Pstar (famA canonK canonK' ν (y'.β s)) := fun s hs => by
    have := (hCF s hs).hPb; linarith
  have hμ0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ famMu canonK canonK' ν (y'.β s) := fun s hs => (hCF s hs).hmu.le
  have hΔ0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ M₀.eval (refA ν (y'.β s)) * (y'.β s) ^ (1 - pExp ρ) :=
    fun s hs => mul_nonneg (M₀.eval_nonneg (le_trans zero_le_one (ha1 s hs)))
      (Real.rpow_nonneg (hβpos s hs).le _)
  have hBW : ∀ s ∈ Icc s₀ s₁, 2 * calWdot (y'.β s) ≤ pExp ρ * chartB ρ (y'.β s) (y'.K s) := by
    intro s hs
    have he1 : Real.exp 1 ≤ y'.β s := le_trans (le_max_left _ _) (hβ3' s hs)
    have h8 : 8 * (ρ : ℝ) * Kplus ≤ y'.β s := le_trans (le_max_right _ _) (hβ3' s hs)
    have hlog : 1 ≤ Real.log (y'.β s) := by
      have := Real.log_le_log (Real.exp_pos 1) he1; rwa [Real.log_exp] at this
    have hWd : calWdot (y'.β s) ≤ 4 := by
      unfold calWdot; have : 2 / Real.log (y'.β s) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hx8 : 8 ≤ y'.β s / ((ρ : ℝ) * y'.K s) := by
      rw [le_div_iff₀ (mul_pos hρ0 (hK0 s hs))]
      have := mul_le_mul_of_nonneg_left (hH s hs).2.1 hρ0.le; linarith
    have hB8 : 8 ≤ chartB ρ (y'.β s) (y'.K s) :=
      hx8.trans (Real.self_le_rpow_of_one_le (by linarith) hp1.le)
    nlinarith
  have hdiffx : ∀ s ∈ Ioc s₀ s₁, ∀ x : ℝ,
      DifferentiableAt ℝ ((y'.state s).rawZu ν ρ F) x ∧
      DifferentiableAt ℝ ((y'.state s).rawZv ν ρ T) x := by
    intro s hs x
    have hsI : s ∈ Icc s₀ s₁ := ⟨hs.1.le, hs.2⟩
    have hτ : y'.τ s ∈ Ioo 0 τmax := ⟨DynCold.tau_pos hctx' s hs, (hctx'.τ_mem s hsI).2⟩
    have hSP := hS (y'.β s) (hβS' s hsI) ν hνI
    have hF2 : Differentiable ℝ (F (y'.τ s)) := (hctx'.sol.contDiffSpace_F _ hτ).differentiable (by norm_num)
    have hT2 : Differentiable ℝ (T (y'.τ s)) := (hctx'.sol.contDiffSpace_T _ hτ).differentiable (by norm_num)
    have hlin : DifferentiableAt ℝ (fun z : ℝ => (y'.state s).lam ρ * z) x := differentiableAt_id.const_mul _
    exact ⟨(((hF2 _).comp x hlin).const_mul _).sub (steady_even hSP hν0 x).1.differentiableAt,
      ((((hT2 _).comp x hlin).sub_const _).const_mul _).sub (steady_even hSP hν0 x).2.2.1.differentiableAt
        |>.add_const _⟩
  obtain ⟨hcu, hcv⟩ := hcont ν hνI hctx' hβc' hK0
  let vc : ℝ → ℝ → ℝ := fun s x => if s ∈ Icc s₀ s₁ then (y'.state s).rawZv ν ρ T x else 0
  let uc : ℝ → ℝ → ℝ := fun s x => if s ∈ Icc s₀ s₁ then (y'.state s).rawZu ν ρ F x else 0
  have hvc : ∀ s ∈ Icc s₀ s₁, ∀ x, vc s x = (y'.state s).rawZv ν ρ T x := fun s hs x => ite_eq_left hs
  have huc : ∀ s ∈ Icc s₀ s₁, ∀ x, uc s x = (y'.state s).rawZu ν ρ F x := fun s hs x => ite_eq_left hs
  have hvcf : ∀ s ∈ Icc s₀ s₁, vc s = (y'.state s).rawZv ν ρ T := fun s hs => funext (hvc s hs)
  have hucf : ∀ s ∈ Icc s₀ s₁, uc s = (y'.state s).rawZu ν ρ F := fun s hs => funext (huc s hs)
  have hzeta : ∀ s, coldZeta Kc (famA canonK canonK' ν (y'.β s)) = cutPoint (-Kc) ((y'.state s).P ν) :=
    fun s => (DynCold.cutPoint_eq_coldZeta Kc ν (y'.β s)).symm
  have hEu : ∀ s ∈ Ioo s₀ s₁, ∀ x : ℝ, (fun σ => uc σ x) =ᶠ[𝓝 s] fun σ => (y'.state σ).rawZu ν ρ F x :=
    fun s hs x => by filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ; exact huc σ (Ioo_subset_Icc_self hσ) x
  have hEv : ∀ s ∈ Ioo s₀ s₁, ∀ x : ℝ, (fun σ => vc σ x) =ᶠ[𝓝 s] fun σ => (y'.state σ).rawZv ν ρ T x :=
    fun s hs x => by filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ; exact hvc σ (Ioo_subset_Icc_self hσ) x
  have hsub : {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧
      q.2 ≤ coldZeta Kc (famA canonK canonK' ν (y'.β q.1))} ⊆
      {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ 2} := fun q hq =>
    ⟨hq.1, by rw [abs_of_nonneg hq.2.1]; linarith [(hCF q.1 hq.1).hζ1, hq.2.2]⟩
  have hres := hmain s₀ s₁ y'.β y'.K y'.h (fun s => (y'.state s).b) (y'.cVel ν)
    (fun s => (y'.state s).speedE ν ρ) uc vc hs01 hctx'.cont_β hβ0'
    (fun s hs => by
      have := hctx'.dβ s hs
      rwa [show (y'.state s).phiBeta ν ρ = (y'.state s).speedE ν ρ * y'.β s from mul_comm _ _] at this)
    (fun s hs => ⟨(hH s hs).1, (hH s hs).2.1⟩)
    (fun s hs => ⟨(hH s hs).2.2.1, (hH s hs).2.2.2.1.trans
      (mul_le_mul_of_nonneg_right (DynCold.posPoly_eval_le Ng (ha1 s hs))
        (Real.rpow_nonneg (hβpos s hs).le _))⟩)
    (fun s hs => (hH s hs).2.2.2.2.trans
      (mul_le_mul_of_nonneg_right (DynCold.posPoly_eval_le Ng (ha1 s hs)) (hΔ0 s hs)))
    (fun s x => by
      dsimp only [vc]; split_ifs with hs
      · show (y'.state s).q * (T (y'.τ s) ((y'.state s).lam ρ * -x) - (y'.state s).Theta ρ) -
            profW ν (y'.β s) (-x) + (y'.state s).Wh =
          (y'.state s).q * (T (y'.τ s) ((y'.state s).lam ρ * x) - (y'.state s).Theta ρ) -
            profW ν (y'.β s) x + (y'.state s).Wh
        rw [mul_neg, hctx'.even_T _ (hctx'.τ_mem s hs),
          show profW ν (y'.β s) (-x) = profW ν (y'.β s) x by unfold profW; rw [abs_neg]]
      · rfl)
    (fun s x => by
      dsimp only [uc]; split_ifs with hs
      · show (y'.state s).q * ν * F (y'.τ s) ((y'.state s).lam ρ * -x) - Dyn.profF ν (y'.β s) (-x) =
          (y'.state s).q * ν * F (y'.τ s) ((y'.state s).lam ρ * x) - Dyn.profF ν (y'.β s) x
        rw [mul_neg, hctx'.even_F _ (hctx'.τ_mem s hs),
          show Dyn.profF ν (y'.β s) (-x) = Dyn.profF ν (y'.β s) x by unfold Dyn.profF; rw [abs_neg]]
      · rfl)
    ((hcu.mono hsub).congr fun q hq => huc q.1 hq.1 q.2)
    ((hcv.mono hsub).congr fun q hq => hvc q.1 hq.1 q.2)
    (fun s hs x hx0 hxζ => by
      rw [hucf s hs, hvcf s hs]
      rcases eq_or_lt_of_le hs.1 with h0 | h
      · subst h0
        rw [hst s₀ hs]
        obtain ⟨d1, d2, -⟩ := hin x ⟨hx0, by rw [← hst s₀ hs, ← hzeta]; exact hxζ⟩
        exact ⟨d1, d2⟩
      · exact hdiffx s ⟨h, hs.2⟩ x)
    (fun s hs x _ _ => by
      have hsI := Ioo_subset_Icc_self hs
      obtain ⟨-, ⟨_, _, _, _, hus⟩, ⟨_, _, _, _, hvs⟩⟩ :=
        hraw ν hνI hctx' s hs (hβ1' s hsI) (hK0 s hsI) (DynCold.tau_pos hctx' s ⟨hs.1, hs.2.le⟩) (hBW s hsI) x
      exact ⟨(hus.congr_of_eventuallyEq (hEu s hs x)).differentiableAt,
        (hvs.congr_of_eventuallyEq (hEv s hs x)).differentiableAt⟩)
    (fun s hs x _ _ => by
      have hsI := Ioo_subset_Icc_self hs
      obtain ⟨-, ⟨ux, uxx, hux, huxx, hus⟩, -⟩ :=
        hraw ν hνI hctx' s hs (hβ1' s hsI) (hK0 s hsI) (DynCold.tau_pos hctx' s ⟨hs.1, hs.2.le⟩) (hBW s hsI) x
      have hus' := hus.congr_of_eventuallyEq (hEu s hs x)
      have hd1 : deriv (uc s) =ᶠ[𝓝 x] ux := by rw [hucf s hsI]; exact hux.mono fun z hz => hz.deriv
      have huxx' : HasDerivAt (deriv (uc s)) uxx x := huxx.congr_of_eventuallyEq hd1
      have hux0 : HasDerivAt (uc s) (ux x) x := by rw [hucf s hsI]; exact hux.self_of_nhds
      refine ⟨huxx'.differentiableAt, ?_⟩
      rw [hus'.deriv, huxx'.deriv, hux0.deriv, hvc s hsI x, huc s hsI x]
      have heps : (y'.state s).eps ν ρ =
          (y'.state s).speedE ν ρ + (1 + 2 * (y'.state s).b) * famMu canonK canonK' ν (y'.β s) := by
        show (y'.state s).speedE ν ρ + Real.exp (2 * y'.h s) * refMu ν (y'.β s) = _
        have : Real.exp (2 * y'.h s) = 1 + 2 * ((Real.exp (2 * y'.h s) - 1) / 2) := by ring
        rw [show (y'.state s).b = (Real.exp (2 * y'.h s) - 1) / 2 from rfl, ← this]; rfl
      rw [heps]; simp only [refA, refMu])
    (fun s hs x _ _ => by
      have hsI := Ioo_subset_Icc_self hs
      obtain ⟨-, -, ⟨vx, vxx, hvx, hvxx, hvs⟩⟩ :=
        hraw ν hνI hctx' s hs (hβ1' s hsI) (hK0 s hsI) (DynCold.tau_pos hctx' s ⟨hs.1, hs.2.le⟩) (hBW s hsI) x
      have hvs' := hvs.congr_of_eventuallyEq (hEv s hs x)
      have hd1 : deriv (vc s) =ᶠ[𝓝 x] vx := by rw [hvcf s hsI]; exact hvx.mono fun z hz => hz.deriv
      have hvxx' : HasDerivAt (deriv (vc s)) vxx x := hvxx.congr_of_eventuallyEq hd1
      have hvx0 : HasDerivAt (vc s) (vx x) x := by rw [hvcf s hsI]; exact hvx.self_of_nhds
      refine ⟨hvs'.differentiableAt, hvx0.differentiableAt, hvxx'.differentiableAt, ?_⟩
      rw [hvs'.deriv, hvxx'.deriv, hvx0.deriv, hvc s hsI x, huc s hsI x]
      have heps : (y'.state s).eps ν ρ =
          (y'.state s).speedE ν ρ + (1 + 2 * (y'.state s).b) * famMu canonK canonK' ν (y'.β s) := by
        show (y'.state s).speedE ν ρ + Real.exp (2 * y'.h s) * refMu ν (y'.β s) = _
        have : Real.exp (2 * y'.h s) = 1 + 2 * ((Real.exp (2 * y'.h s) - 1) / 2) := by ring
        rw [show (y'.state s).b = (Real.exp (2 * y'.h s) - 1) / 2 from rfl, ← this]; rfl
      rw [heps]; simp only [refA])
    (fun s hs x hx0 hxζ => by
      rw [huc s hs x, DynCold.fullFuel_eq, hst s hs]
      exact hfuel s hs x ⟨hx0, by rw [← hst s hs, ← hzeta]; exact hxζ⟩)
    (fun s hs => by
      rw [hvc s hs, hzeta, hst s hs]
      exact (hbd s hs).trans (mul_le_mul_of_nonneg_right (DynCold.posPoly_eval_le Nbd (ha1 s hs)) (hΔ0 s hs)))
    (fun x hx0 hxζ => by
      have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs01⟩
      rw [hvc s₀ hs0, hst s₀ hs0]
      have h := (hin x ⟨hx0, by rw [← hst s₀ hs0, ← hzeta]; exact hxζ⟩).2.2.1
      rw [DynCold.refDepth_eq] at h
      have hd0 := (hCF s₀ hs0).hd0 x
      rw [hβeq s₀] at hd0
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (DynCold.posPoly_eval_le Nin (ha1 s₀ hs0)) (hΔ0 s₀ hs0))
        (by linarith)))
    (fun s hs => by
      have hsI := Ioo_subset_Icc_self hs
      rw [hucf s hsI, hvcf s hsI, hzeta, hst s hsI]
      exact (htr s hs).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (DynCold.posPoly_eval_le Ntr (ha1 s hsI)) (hP0 s hsI)) (hΔ0 s hsI)))
    (fun x hx0 hxζ => by
      have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs01⟩
      rw [hucf s₀ hs0, hvcf s₀ hs0, hst s₀ hs0]
      obtain ⟨-, -, -, g1, g2⟩ := hin x ⟨hx0, by rw [← hst s₀ hs0, ← hzeta]; exact hxζ⟩
      have e1 : Real.exp (-(famA canonK canonK' ν (y'.β s₀) * x ^ 2 / (2 * ν))) = gwNu ((y.state s₀).a ν) ν x := by
        rw [hβeq s₀]; unfold gwNu; congr 1; show _ = -(famA canonK canonK' ν (y.β s₀) / ν * x ^ 2) / 2; field_simp
      have e2 : Real.exp (-(famA canonK canonK' ν (y'.β s₀) * x ^ 2 / 2)) = gw ((y.state s₀).a ν) x := by
        rw [hβeq s₀]; unfold gw; congr 1; show _ = -(famA canonK canonK' ν (y.β s₀) * x ^ 2) / 2; ring
      rw [e1, e2]
      refine ⟨g1.trans ?_, g2.trans (mul_le_mul_of_nonneg_right (DynCold.posPoly_eval_le Ngi (ha1 s₀ hs0)) (hΔ0 s₀ hs0))⟩
      have hnn := mul_nonneg (hμ0 s₀ hs0) (hP0 s₀ hs0)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (DynCold.posPoly_eval_le Ngi (ha1 s₀ hs0)) hnn) (hΔ0 s₀ hs0)
      refine le_trans (le_of_eq ?_) h2
      show Ngi.eval (refA ν (y.β s₀)) * refMu ν (y.β s₀) * Pstar (refA ν (y.β s₀)) *
          (M₀.eval (refA ν (y.β s₀)) * (y.β s₀) ^ (1 - pExp ρ)) =
        Ngi.eval (refA ν (y.β s₀)) * (famMu canonK canonK' ν (y.β s₀) * Pstar (famA canonK canonK' ν (y.β s₀))) *
          (M₀.eval (refA ν (y.β s₀)) * (y.β s₀) ^ (1 - pExp ρ))
      simp only [refA, refMu]; ring)
  intro s hs; dsimp only; intro x hx
  have hpt := hres s hs x hx.1 (by rw [hzeta, hst s hs]; exact hx.2)
  rw [hucf s hs, hvcf s hs, hst s hs] at hpt
  have ha1s : 1 ≤ famA canonK canonK' ν (y.β s) := ha1 s hs
  have ha0 : 0 ≤ famA canonK canonK' ν (y.β s) := by linarith
  have hNa := hN (famA canonK canonK' ν (y.β s)) ha0
  have hCa_le : C * famA canonK canonK' ν (y.β s) ^ D ≤ N.eval (famA canonK canonK' ν (y.β s)) := by
    have hpow : famA canonK canonK' ν (y.β s) ^ D ≤ famA canonK canonK' ν (y.β s) ^ (D + 1) :=
      pow_le_pow_right₀ ha1s (Nat.le_succ D)
    have h1 : C * famA canonK canonK' ν (y.β s) ^ D ≤
        (2 * C + 1) * famA canonK canonK' ν (y.β s) ^ (D + 1) := by
      have haD1 : 0 ≤ famA canonK canonK' ν (y.β s) ^ (D + 1) := by positivity
      have hC_a : 0 ≤ C * famA canonK canonK' ν (y.β s) ^ (D + 1) := mul_nonneg hC0 haD1
      have hle := mul_le_mul_of_nonneg_left hpow hC0
      linarith
    exact h1.trans hNa
  have h2Ca_le : 2 * famA canonK canonK' ν (y.β s) * (C * famA canonK canonK' ν (y.β s) ^ D) ≤
      N.eval (famA canonK canonK' ν (y.β s)) := by
    have h1 : 2 * famA canonK canonK' ν (y.β s) * (C * famA canonK canonK' ν (y.β s) ^ D) =
        2 * C * famA canonK canonK' ν (y.β s) ^ (D + 1) := by rw [pow_succ]; ring
    have : 0 ≤ famA canonK canonK' ν (y.β s) ^ (D + 1) := by positivity
    linarith [h1, hNa]
  have hΔs : 0 ≤ M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ) := hΔ0 s hs
  have hPs : 0 ≤ Pstar (famA canonK canonK' ν (y.β s)) := hP0 s hs
  have hμs : 0 ≤ famMu canonK canonK' ν (y.β s) := hμ0 s hs
  have eNu : ∀ z, Real.exp (-(famA canonK canonK' ν (y.β s) * z ^ 2 / (2 * ν))) =
      gwNu ((y.state s).a ν) ν z := fun z => by
    unfold gwNu; congr 1; show _ = -(famA canonK canonK' ν (y.β s) / ν * z ^ 2) / 2; field_simp
  have eG : ∀ z, Real.exp (-(famA canonK canonK' ν (y.β s) * z ^ 2 / 2)) =
      gw ((y.state s).a ν) z := fun z => by
    unfold gw; congr 1; show _ = -(famA canonK canonK' ν (y.β s) * z ^ 2) / 2; ring
  have hBu0 : 0 ≤ C * famA canonK canonK' ν (y.β s) ^ D *
      (famMu canonK canonK' ν (y.β s) * Pstar (famA canonK canonK' ν (y.β s))) *
      (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC0 (pow_nonneg ha0 D)) (mul_nonneg hμs hPs)) hΔs
  have hBv0 : 0 ≤ C * famA canonK canonK' ν (y.β s) ^ D *
      (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) :=
    mul_nonneg (mul_nonneg hC0 (pow_nonneg ha0 D)) hΔs
  have hCF_s : ColdFacts canonK canonK' ν Kc (y.β s) := hCF s hs
  obtain ⟨hpoint, -, -, -⟩ := cold_physical_conclusions (ν := ν)
    (a := famA canonK canonK' ν (y.β s))
    (ζ := coldZeta Kc (famA canonK canonK' ν (y.β s)))
    (Bu := C * famA canonK canonK' ν (y.β s) ^ D *
      (famMu canonK canonK' ν (y.β s) * Pstar (famA canonK canonK' ν (y.β s))) *
      (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)))
    (Bv := C * famA canonK canonK' ν (y.β s) ^ D *
      (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)))
    (ux := deriv ((y.state s).rawZu ν ρ F)) (vx := deriv ((y.state s).rawZv ν ρ T))
    hν1 hν2.le ha1s (by linarith [hCF_s.hζ0]) hCF_s.hζ1.le hBu0 hBv0
    (fun z hz0 hz => by
      have h1 := (hres s hs z hz0 hz).1; rwa [hucf s hs, hst s hs] at h1)
    (fun z hz0 hz => by
      have h1 := (hres s hs z hz0 hz).2; rwa [hvcf s hs, hst s hs] at h1)
  have hzeta_s : coldZeta Kc (famA canonK canonK' ν (y.β s)) = cutPoint (-Kc) ((y.state s).P ν) :=
    (DynCold.cutPoint_eq_coldZeta Kc ν (y.β s)).symm
  obtain ⟨hDu, hDv⟩ := hpoint x hx.1 (by rw [hzeta_s]; exact hx.2)
  have hBu_le : C * famA canonK canonK' ν (y.β s) ^ D *
      (famMu canonK canonK' ν (y.β s) * Pstar (famA canonK canonK' ν (y.β s))) *
      (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) ≤
      N.eval ((y.state s).a ν) * (y.state s).mu ν * (y.state s).P ν *
        deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCa_le (mul_nonneg hμs hPs)) hΔs
    refine h1.trans (le_of_eq ?_)
    show N.eval (refA ν (y.β s)) * (famMu canonK canonK' ν (y.β s) * Pstar (famA canonK canonK' ν (y.β s))) *
        (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) =
      N.eval (refA ν (y.β s)) * refMu ν (y.β s) * Pstar (refA ν (y.β s)) *
        (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ))
    simp only [refA, refMu]; ring
  have hBv_le : C * famA canonK canonK' ν (y.β s) ^ D *
      (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) ≤
      N.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
    mul_le_mul_of_nonneg_right hCa_le hΔs
  have h2aBv_le : 2 * famA canonK canonK' ν (y.β s) *
      (C * famA canonK canonK' ν (y.β s) ^ D * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ))) ≤
      N.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
    have h1 := mul_le_mul_of_nonneg_right h2Ca_le hΔs
    refine le_trans (le_of_eq ?_) h1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← eNu x]; exact hpt.1.trans hBu_le
  · rw [← eG x]; exact hpt.2.trans hBv_le
  · change |-(x * deriv ((y.state s).rawZu ν ρ F) x)| ≤ _
    rw [abs_neg, ← eNu x]
    exact hDu.trans (div_le_div_of_nonneg_right hBu_le (Real.exp_pos _).le)
  · change |-(x * deriv ((y.state s).rawZv ν ρ T) x)| ≤ _
    rw [abs_neg, ← eG x]
    exact hDv.trans (mul_le_mul_of_nonneg_right h2aBv_le (by positivity))

/-! ### 3. Strip bound from `(TI2)` (`y0FnNorm ≤ 2 Δ`) -/

/-- From `(TI2)` (`y0FnNorm ≤ 2 Δ`) and `stripSet P M ⊆ [0, Ξ)` with continuity of `rawZu, rawZv`
on `stripSet P M`, conclude `|rawZu x| + |rawZv x| ≤ 4 Δ` for all `x ∈ stripSet P M`. -/
lemma strip_bound_of_y0FnNorm {ν : ℝ} {ρ : ℕ} {R M Δ : ℝ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {ys : ChartState} (hχ : IsPhysCutoff R χ) (ha : 0 < ys.a ν) (hP : 0 < ys.P ν)
    (hlam : 0 < ys.lam ρ) (hxlo : 0 ≤ cutPoint (-M) (ys.P ν)) (hxhi : cutPoint M (ys.P ν) ≤ ys.Xi ρ R)
    (hcu : ContinuousOn (ys.rawZu ν ρ F) (Icc (cutPoint (-M) (ys.P ν)) (cutPoint M (ys.P ν))))
    (hcv : ContinuousOn (ys.rawZv ν ρ T) (Icc (cutPoint (-M) (ys.P ν)) (cutPoint M (ys.P ν))))
    (hy0 : y0FnNorm (ys.a ν) (ys.P ν) M (profEvalE ν ys.β)
      (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) ≤ 2 * Δ) :
    ∀ x ∈ stripSet (ys.P ν) M, |ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x| ≤ 4 * Δ := by
  have hstrip_eq : stripSet (ys.P ν) M = Icc (cutPoint (-M) (ys.P ν)) (cutPoint M (ys.P ν)) := by
    ext x; simp only [stripSet, Set.mem_ofPred_eq, mem_Icc, etaCoord, abs_le]
    constructor
    · rintro ⟨_, h1, h2⟩
      refine ⟨?_, ?_⟩
      · unfold cutPoint; rw [neg_mul]
        have h' : (-(M * Real.log (ys.P ν)) - innerC0) / ys.P ν ≤ x - 1 :=
          (div_le_iff₀ hP).mpr (by linarith only [h1, show (x - 1) * ys.P ν = ys.P ν * (x - 1) by ring])
        linarith only [h']
      · unfold cutPoint
        have h' : x - 1 ≤ (M * Real.log (ys.P ν) - innerC0) / ys.P ν :=
          (le_div_iff₀ hP).mpr (by linarith only [h2, show (x - 1) * ys.P ν = ys.P ν * (x - 1) by ring])
        linarith only [h']
    · rintro ⟨h1, h2⟩
      refine ⟨le_trans hxlo h1, ?_, ?_⟩
      · unfold cutPoint at h1; rw [neg_mul] at h1
        have h' : -(M * Real.log (ys.P ν)) - innerC0 ≤ (x - 1) * ys.P ν :=
          (div_le_iff₀ hP).mp (by linarith only [h1])
        linarith only [h', show (x - 1) * ys.P ν = ys.P ν * (x - 1) by ring]
      · unfold cutPoint at h2
        have h' : (x - 1) * ys.P ν ≤ M * Real.log (ys.P ν) - innerC0 :=
          (le_div_iff₀ hP).mp (by linarith only [h2])
        linarith only [h', show (x - 1) * ys.P ν = ys.P ν * (x - 1) by ring]
  have hχ1 : ∀ x ∈ stripSet (ys.P ν) M, χ (ys.lam ρ * x) = 1 := fun x hx => by
    have hxI := hstrip_eq ▸ hx
    have hx0 : 0 ≤ x := le_trans hxlo hxI.1
    have hxR : ys.lam ρ * x ≤ R := by
      have h1 : x ≤ R / ys.lam ρ := hxI.2.trans hxhi
      have h2 := (le_div_iff₀ hlam).mp h1
      linarith only [h2]
    exact hχ.2.2.2.1 _ (by rw [abs_of_nonneg (mul_nonneg hlam.le hx0)]; exact hxR)
  have hcutU : ∀ x ∈ stripSet (ys.P ν) M, ys.cutVu ν ρ χ F x = ys.rawZu ν ρ F x := fun x hx => by
    unfold ChartState.cutVu; rw [hχ1 x hx, one_mul]
  have hcutV : ∀ x ∈ stripSet (ys.P ν) M, ys.cutVv ν ρ χ T x = ys.rawZv ν ρ T x := fun x hx => by
    unfold ChartState.cutVv; rw [hχ1 x hx, one_mul]
  have hbdd : BddAbove ((fun x => max |ys.cutVu ν ρ χ F x| |ys.cutVv ν ρ χ T x|) ''
      stripSet (ys.P ν) M) := by
    rw [hstrip_eq]
    have hc : ContinuousOn (fun x => max |ys.cutVu ν ρ χ F x| |ys.cutVv ν ρ χ T x|)
        (Icc (cutPoint (-M) (ys.P ν)) (cutPoint M (ys.P ν))) :=
      (hcu.abs.sup hcv.abs).congr fun x hx => by
        rw [hcutU x (hstrip_eq.symm ▸ hx), hcutV x (hstrip_eq.symm ▸ hx)]
    exact (isCompact_Icc.image_of_continuousOn hc).bddAbove
  intro x hx
  have hmx : max |ys.cutVu ν ρ χ F x| |ys.cutVv ν ρ χ T x| ≤
      stripSupFn (ys.P ν) M (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) :=
    le_csSup hbdd ⟨x, hx, rfl⟩
  have hnn : 0 ≤ (ys.a ν) ^ (-(1 / 4 : ℝ)) *
      xNorm (ys.a ν) (fun t => √(profEvalE ν ys.β t) * ys.cutVu ν ρ χ F t) :=
    mul_nonneg (Real.rpow_nonneg ha.le _) (Real.sqrt_nonneg _)
  have hle : max |ys.rawZu ν ρ F x| |ys.rawZv ν ρ T x| ≤ 2 * Δ := by
    rw [← hcutU x hx, ← hcutV x hx]
    exact le_trans hmx (le_trans (le_add_of_nonneg_right hnn) hy0)
  linarith only [(le_max_left _ _).trans hle, (le_max_right _ _).trans hle]

/-! ### 4. Static `(N1)/(N2)/(N3)/(N4)/(N5)` profile lemmas -/

set_option maxHeartbeats 2000000 in
/-- Static profile bounds for `(N1)` (`d ≤ N P`, `E ≤ P^(-4)`), `(N2)` (`gw ≤ N / P`,
`E ≤ N P^2`, `f ≤ N`), and `(N5)` (`xNorm a f ≤ N P`, `xNorm a (√E * f) ≤ N`), requiring only
`21 ≤ Kc` and `1 ≤ Kh`. -/
theorem static_N1_N2_N5_profile {ν Kc Kh : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hKc : 21 ≤ Kc) (hKh : 1 ≤ Kh) :
    ∃ (Nn : PosPoly) (βstat : ℝ), 1 < βstat ∧
      ∀ β ≥ βstat,
        let a := refA ν β; let P := refP ν β
        let E := profEvalE ν β; let f := profF ν β
        let d := refDepth ν β
        let ζ := cutPoint (-Kc) P; let bh := cutPoint Kh P
        (0 ≤ ζ ∧ ζ < 1 ∧ 1 ≤ bh ∧ bh ≤ 2 ∧ 10 ^ 8 ≤ P ∧ 50000 ≤ a ∧
          |sSup (profW ν β '' Ici 0) - calW β| ≤ 14 ∧ ∀ x ≥ 0, 0 ≤ d x) ∧
        (∀ x ∈ Icc 0 ζ, d x ≤ Nn.eval a * P ∧ E x ≤ P ^ (-4 : ℝ)) ∧
        (∀ x ∈ Icc ζ bh, gw a x ≤ Nn.eval a / P ∧ E x ≤ Nn.eval a * P ^ 2 ∧ f x ≤ Nn.eval a) ∧
        (xNorm a f ≤ Nn.eval a * P ∧ xNorm a (fun x => √(E x) * f x) ≤ Nn.eval a) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨CH, _, hcg⟩ := cold_grad_facts canonColdFamily
  obtain ⟨βG_Kc, hG_Kc⟩ := hcg Kc hKc
  obtain ⟨βG_21, hG_21⟩ := hcg 21 le_rfl
  obtain ⟨βD, hβD1, hD⟩ := Dyn.V.refDepth_bounds
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βR, hR⟩ := rel_facts canonColdFamily
  obtain ⟨βC, hC⟩ := asm_cold_deriv canonColdFamily
  obtain ⟨βS, hβS1, hS⟩ := Dyn.V.ref_scale_bounds
  -- Constant `M4 = ∫_{Ioi 0} (1 + x)^4 * gw 1 x`
  have hM4_int : IntegrableOn (fun x => (1 + x) ^ 4 * gw 1 x) (Ioi 0) := integrableOn_poly4_gw
  set M4 : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x
  have hM4_nn : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  -- Choose `Nn` quadratic so it dominates `21`, `8 a`, `2`, `(18 Kc + 40) a`, `√M4 + 1`, and `O(a^2)`
  set C0 : ℝ := max (18 * Kc + 50) (max (√M4 + 10) (10 ^ 6))
  have hC0_pos : 0 < C0 := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 6)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  let Nn : PosPoly := PosPoly.oneAddPow C0 hC0_pos 2
  -- Threshold so `bh = cutPoint Kh P ≤ 2`, `1 ≤ bh`, `cutPoint (-Kc) P ≥ 1 - 1/(4a)`, `12 P exp(-P/25) ≤ 1`, etc.
  set βK : ℝ := Real.exp (max (4 * Kh + 10) (4 * Kc + 10))
  set βstat : ℝ := max (max (max βG_Kc βG_21) (max βD βZ)) (max (max βR βC) (max βS (max βK (Real.exp 20))))
  refine ⟨Nn, βstat, lt_of_lt_of_le (by linarith only [hβD1] : (1 : ℝ) < βD) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)),
    fun β hβ => ?_⟩
  dsimp only
  have hβG_Kc : βG_Kc ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβG_21 : βG_21 ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβD' : βD ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
  have hβZ' : βZ ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
  have hβR' : βR ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hβC' : βC ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hβS' : βS ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hβK' : βK ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβ
  have hβe20 : Real.exp 20 ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβ
  have hGK := hG_Kc β hβG_Kc ν hνI
  have hG21 := hG_21 β hβG_21 ν hνI
  have hDb := hD ν hνI β hβD'
  obtain ⟨hy, hy0⟩ := hZ β hβZ' ν hνI
  obtain ⟨F, _⟩ := hR β hβR' ν hνI _ hy hy0
  have hcd := hC β hβC' ν hνI _ hy hy0
  have hsc := hS ν hνI β hβS'
  set a := refA ν β
  set P := refP ν β
  have ha50 : 50000 ≤ a := hGK.cf.ha
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have ha0 : 0 < a := by linarith only [ha50]
  have hP8 : 10 ^ 8 ≤ P := hGK.cf.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hβpos : 0 < β := lt_of_lt_of_le (Real.exp_pos 20) hβe20
  have hlogβ20 : 20 ≤ Real.log β := by
    have := Real.log_le_log (Real.exp_pos 20) hβe20; rwa [Real.log_exp] at this
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith only [hP8])
  have hlogP_ge10 : 10 ≤ Real.log P := by
    have h1 : Real.exp 10 ≤ P := by
      have h10 : Real.exp 10 ≤ (3 : ℝ) ^ 10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 10
      have h310 : (3 : ℝ) ^ 10 ≤ 10 ^ 8 := by norm_num
      linarith only [h10, h310, hP8]
    have := Real.log_le_log (Real.exp_pos 10) h1; rwa [Real.log_exp] at this
  have hlogP_le : Real.log P ≤ 3 * a := by
    have h1 := Real.log_le_log hP0 hsc.2.2.2.2.1
    rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by norm_num) hβpos.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h3 : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith only [])
    linarith only [h1, h2, h3, hsc.1, hsc.2.1]
  have hlogβ_le_a : Real.log β ≤ a := hsc.2.1
  have hlogβ_le_logP : Real.log β ≤ Real.log P := Real.log_le_log hβpos hGK.cf.hPβ
  have hc0 := innerC0_bounds
  have hζ_eq : coldZeta Kc (famA canonK canonK' ν β) = cutPoint (-Kc) P :=
    (DynCold.cutPoint_eq_coldZeta Kc ν β).symm
  have hζ21_eq : coldZeta 21 (famA canonK canonK' ν β) = cutPoint (-21) P :=
    (DynCold.cutPoint_eq_coldZeta 21 ν β).symm
  have hζ0 : 0 ≤ cutPoint (-Kc) P := by rw [← hζ_eq]; linarith only [hGK.cf.hζ0]
  have hζ1 : cutPoint (-Kc) P < 1 := by rw [← hζ_eq]; exact hGK.cf.hζ1
  have hζ21_0 : 0 ≤ cutPoint (-21) P := by rw [← hζ21_eq]; linarith only [hG21.cf.hζ0]
  have hζ21_1 : cutPoint (-21) P < 1 := by rw [← hζ21_eq]; exact hG21.cf.hζ1
  have hbh1 : 1 ≤ cutPoint Kh P := by
    unfold cutPoint
    have : 0 ≤ (Kh * Real.log P - innerC0) / P :=
      div_nonneg (by nlinarith only [hKh, hlogP_ge10, hc0.2]) hP0.le
    linarith only [this]
  have hKh_logP_le : Kh * Real.log P ≤ P / 2 := by
    have hlogK : 4 * Kh + 10 ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos _) hβK'
      rw [Real.log_exp] at this; exact le_trans (le_max_left _ _) this
    have ha_ge : 4 * Kh + 10 ≤ a := hlogK.trans hlogβ_le_a
    have ha2_le_P : 3 * a ^ 2 ≤ P / 2 := by
      have h1 : (a / 2) ^ 3 / 6 ≤ Real.exp (a / 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a / 2) 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have hnn : 0 ≤ a / 2 := by positivity
        linarith only [hsum, hnn, sq_nonneg (a / 2)]
      have h3 : a ^ 3 / 48 ≤ P := by
        have h' : (a / 2) ^ 3 / 6 ≤ P := h1.trans hGK.cf.hexpP
        linarith only [h', show (a / 2) ^ 3 / 6 = a ^ 3 / 48 by ring]
      have h4 : 0 ≤ a ^ 2 * (a - 50000) := mul_nonneg (sq_nonneg a) (by linarith only [ha50])
      linarith only [h3, h4, show a ^ 2 * (a - 50000) = a ^ 3 - 50000 * a ^ 2 by ring, sq_nonneg a]
    nlinarith only [ha_ge, hlogP_le, ha2_le_P, hKh, ha0]
  have hbh2 : cutPoint Kh P ≤ 2 := by
    unfold cutPoint
    have : (Kh * Real.log P - innerC0) / P ≤ 1 :=
      (div_le_one hP0).mpr (by linarith only [hKh_logP_le, hc0.1, hP8])
    linarith only [this]
  -- Helper: `E x ≤ P ^ (-4 : ℝ)` on `[0, cutPoint (-K) P]` for any `K ≥ 21`
  have hE_cold_of : ∀ {K : ℝ} (hK : 21 ≤ K), ColdFacts canonK canonK' ν K β →
      ∀ x ∈ Icc 0 (cutPoint (-K) P), profEvalE ν β x ≤ P ^ (-4 : ℝ) := by
    intro K hK hcf x hx
    have hζK : coldZeta K (famA canonK canonK' ν β) = cutPoint (-K) P :=
      (DynCold.cutPoint_eq_coldZeta K ν β).symm
    have hx_abs : |x| = x := abs_of_nonneg hx.1
    have hxζ : |x| ≤ coldZeta K (famA canonK canonK' ν β) := by rw [hx_abs, hζK]; exact hx.2
    have hx1 : |x| ≤ 1 := hxζ.trans hcf.hζ1.le
    have hshape := (hcf.hshape x hx1).1
    have hanti : depth (famA canonK canonK' ν β) 1 (coldZeta K (famA canonK canonK' ν β)) ≤
        depth (famA canonK canonK' ν β) 1 x :=
      depth_one_anti ha0.le hx.1 (hζK ▸ hx.2)
    have hedge := hcf.hedge.1
    have hw_le : profW ν β x ≤ refWmax canonK canonK' ν β - (K * Real.log P + innerC0 - 14) := by
      have h1 : refW canonK canonK' ν β x = profW ν β x := rfl
      rw [hx_abs, h1] at hshape
      change K * Real.log P + innerC0 - 1 ≤ depth (famA canonK canonK' ν β) 1 (coldZeta K (famA canonK canonK' ν β)) at hedge
      linarith only [hshape, hanti, hedge]
    have hE1 : profEvalE ν β x ≤ 2 * Real.exp (14 - innerC0) * P ^ (2 - K) := by
      unfold profEvalE
      calc Real.exp (profW ν β x)
          ≤ Real.exp (refWmax canonK canonK' ν β - (K * Real.log P + innerC0 - 14)) := Real.exp_le_exp.mpr hw_le
        _ = Real.exp (refWmax canonK canonK' ν β) * Real.exp (14 - innerC0) * Real.exp (-(K * Real.log P)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ (2 * P ^ 2) * Real.exp (14 - innerC0) * Real.exp (-(K * Real.log P)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcf.hEmax (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = 2 * Real.exp (14 - innerC0) * (P ^ (2 : ℝ) * P ^ (-K)) := by
            have : Real.exp (-(K * Real.log P)) = P ^ (-K) := by rw [Real.rpow_def_of_pos hP0]; congr 1; ring
            rw [this, show P ^ (2 : ℝ) = P ^ 2 by norm_cast]; ring
        _ = 2 * Real.exp (14 - innerC0) * P ^ (2 - K) := by rw [← Real.rpow_add hP0, ← sub_eq_add_neg]
    have h2K : P ^ (2 - K) ≤ P ^ (-19 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hK])
    have hexp16 : 2 * Real.exp (14 - innerC0) ≤ P ^ (15 : ℝ) := by
      have h1 : Real.exp (14 - innerC0) ≤ Real.exp 16 := Real.exp_le_exp.mpr (by linarith only [hc0.1])
      have h2 : Real.exp 16 ≤ (3 : ℝ) ^ 16 := by
        rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 16
      have h3 : (10 ^ 8 : ℝ) ^ (15 : ℕ) ≤ P ^ (15 : ℕ) := pow_le_pow_left₀ (by positivity) hP8 15
      rw [show P ^ (15 : ℝ) = P ^ (15 : ℕ) by norm_cast]
      have h4 : 2 * (3 : ℝ) ^ 16 ≤ (10 ^ 8 : ℝ) ^ (15 : ℕ) := by norm_num
      linarith only [h1, h2, h3, h4]
    calc profEvalE ν β x ≤ 2 * Real.exp (14 - innerC0) * P ^ (-19 : ℝ) :=
          hE1.trans (mul_le_mul_of_nonneg_left h2K (by positivity))
      _ ≤ P ^ (15 : ℝ) * P ^ (-19 : ℝ) := mul_le_mul_of_nonneg_right hexp16 (Real.rpow_nonneg hP0.le _)
      _ = P ^ (-4 : ℝ) := by rw [← Real.rpow_add hP0]; norm_num
  -- Helper: `gw a x ≤ 8 * a / P` for `x ≥ cutPoint (-K) P` when `K * log P + 2 ≤ P / (8 * a)`
  have hgw_strip_of : ∀ {K : ℝ}, 0 ≤ K → K * Real.log P + 2 ≤ P / (8 * a) →
      ∀ x ≥ cutPoint (-K) P, gw a x ≤ 8 * a / P := by
    intro K hK hKP x hx
    have h1mx : 1 - x ≤ 1 / (8 * a) := by
      have hx' : 1 - (K * Real.log P + innerC0) / P ≤ x := by
        unfold cutPoint at hx; linarith only [hx, show (-K * Real.log P - innerC0) / P = -((K * Real.log P + innerC0) / P) by ring]
      have hdiv : (K * Real.log P + innerC0) / P ≤ 1 / (8 * a) := by
        rw [div_le_div_iff₀ hP0 (by positivity)]
        have hKP' := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * a)).mp hKP
        nlinarith only [hKP', hc0.2, ha0]
      linarith only [hx', hdiv]
    have hx2 : 1 - 1 / (4 * a) ≤ x ^ 2 := by
      have hlo : 1 - 1 / (8 * a) ≤ x := by linarith only [h1mx]
      have h1 : (1 - 1 / (8 * a)) ^ 2 ≤ x ^ 2 := by
        have hnn : 0 ≤ 1 - 1 / (8 * a) := by
          have : 1 / (8 * a) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [ha50]); linarith only [this]
        nlinarith only [hlo, hnn]
      have hsq : (1 - 1 / (8 * a)) ^ 2 = 1 - 1 / (4 * a) + (1 / (8 * a)) ^ 2 := by field_simp; ring
      nlinarith only [h1, hsq, sq_nonneg (1 / (8 * a))]
    have hexp_le : Real.exp (-(a * x ^ 2 / 2)) ≤ Real.exp (1 / 8) * Real.exp (-(a / 2)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hmul : a * (1 - 1 / (4 * a)) ≤ a * x ^ 2 := mul_le_mul_of_nonneg_left hx2 ha0.le
      have e : a * (1 - 1 / (4 * a)) = a - 1 / 4 := by field_simp [ha0.ne']
      linarith only [hmul, e]
    have hexp18 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
      calc Real.exp (1 / 8 : ℝ) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ 2 := exp_half_lt_two.le
    have hP_exp : Real.exp (-(a / 2)) ≤ 4 * a / P := by
      rw [le_div_iff₀ hP0]
      have hPb_hi : P ≤ 4 * a * Real.exp (a / 2) := hGK.hPb_hi
      have h1 := mul_le_mul_of_nonneg_left hPb_hi (Real.exp_pos (-(a / 2))).le
      have h2 : Real.exp (-(a / 2)) * (4 * a * Real.exp (a / 2)) = 4 * a := by
        rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have h3 : Real.exp (-(a / 2)) * P = P * Real.exp (-(a / 2)) := mul_comm _ _
      linarith only [h1, h2, h3]
    unfold gw
    calc Real.exp (-(a * x ^ 2) / 2)
        = Real.exp (-(a * x ^ 2 / 2)) := by congr 1; ring
      _ ≤ Real.exp (1 / 8) * Real.exp (-(a / 2)) := hexp_le
      _ ≤ 2 * (4 * a / P) := mul_le_mul hexp18 hP_exp (Real.exp_pos _).le (by norm_num)
      _ = 8 * a / P := by ring
  -- Helper: `K * log P + 2 ≤ P / (8 * a)` for `K = Kc` (and hence `K = 21`)
  have hKc_logP_le : Kc * Real.log P + 2 ≤ P / (8 * a) := by
    have hlogK : 4 * Kc + 10 ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos _) hβK'
      rw [Real.log_exp] at this; exact le_trans (le_max_right _ _) this
    have ha_ge : 4 * Kc + 10 ≤ a := hlogK.trans hlogβ_le_a
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * a)]
    -- `(Kc * 3 a + 2) * 8 a ≤ 24 a^3 ≤ P`
    have h1 : (a / 2) ^ 4 / 24 ≤ Real.exp (a / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a / 2) 5
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have hnn : 0 ≤ a / 2 := by positivity
      have h2' : 0 ≤ (a / 2) ^ 2 := pow_nonneg hnn 2
      have h3' : 0 ≤ (a / 2) ^ 3 := pow_nonneg hnn 3
      linarith only [hsum, hnn, h2', h3']
    have h2 : a ^ 4 / 384 ≤ P := by
      have h' : (a / 2) ^ 4 / 24 ≤ P := h1.trans hGK.cf.hexpP
      linarith only [h', show (a / 2) ^ 4 / 24 = a ^ 4 / 384 by ring]
    have h3 : (Kc * Real.log P + 2) * (8 * a) ≤ 8 * a * (3 * a ^ 2 + 2) := by
      have : Kc * Real.log P ≤ a * (3 * a) := mul_le_mul (by linarith only [ha_ge, hKc]) hlogP_le hlogP_pos.le ha0.le
      nlinarith only [this, ha0]
    have h4 : 8 * a * (3 * a ^ 2 + 2) ≤ a ^ 4 / 384 := by
      have h5 : 0 ≤ a ^ 3 * (a - 50000) := mul_nonneg (pow_nonneg ha0.le 3) (by linarith only [ha50])
      have h6 : a ≤ a ^ 3 := by
        have : 1 ≤ a ^ 2 := one_le_pow₀ ha1; nlinarith only [this, ha0]
      linarith only [h5, h6, show a ^ 3 * (a - 50000) = a ^ 4 - 50000 * a ^ 3 by ring,
        show 8 * a * (3 * a ^ 2 + 2) = 24 * a ^ 3 + 16 * a by ring, pow_nonneg ha0.le 3]
    linarith only [h3, h4, h2]
  -- Helper: `profF ν β x ≤ (18 * K + 20) * a` on `[cutPoint (-K) P, 2]` for `K ≥ 0` with `0 ≤ cutPoint (-K) P`
  have hf_strip_of : ∀ {K : ℝ}, 0 ≤ K → 0 ≤ cutPoint (-K) P →
      ∀ x ∈ Icc (cutPoint (-K) P) 2, profF ν β x ≤ (18 * K + 20) * a := by
    intro K hK hK0 x hx
    have hx0 : 0 ≤ x := le_trans hK0 hx.1
    have hf_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profF; rw [abs_of_nonneg hx0]
    rw [hf_eq]
    rcases le_or_gt x (aEll β (mZero canonK canonK' β ν)) with h1 | h1
    · -- MVT on `[x, aEll]` using `|asmF'| ≤ 6 * P`
      have hdiff : ∀ t ∈ Icc x (aEll β (mZero canonK canonK' β ν)),
          HasDerivWithinAt (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t)
            (Icc x (aEll β (mZero canonK canonK' β ν))) t := fun t ht =>
        (F.ode t (le_trans hx0 ht.1)).1.hasDerivWithinAt
      have hbd : ∀ t ∈ Icc x (aEll β (mZero canonK canonK' β ν)),
          ‖asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t‖ ≤ 6 * P := fun t ht => by
        rw [Real.norm_eq_abs]; exact (hcd t ⟨le_trans hx0 ht.1, ht.2⟩).1
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd (convex_Icc _ _)
        (right_mem_Icc.mpr h1) (left_mem_Icc.mpr h1)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h1)] at hmvt
      have hlen : aEll β (mZero canonK canonK' β ν) - x ≤ (K * Real.log P + innerC0) / P := by
        have hℓ1 : aEll β (mZero canonK canonK' β ν) ≤ 1 := F.hℓ1.le
        have hx' : 1 - (K * Real.log P + innerC0) / P ≤ x := by
          unfold cutPoint at hx
          linarith only [hx.1, show (-K * Real.log P - innerC0) / P = -((K * Real.log P + innerC0) / P) by ring]
        linarith only [hℓ1, hx']
      have hstep : 6 * P * (aEll β (mZero canonK canonK' β ν) - x) ≤ 6 * (K * Real.log P + innerC0) := by
        have := mul_le_mul_of_nonneg_left hlen (by positivity : (0 : ℝ) ≤ 6 * P)
        have e : 6 * P * ((K * Real.log P + innerC0) / P) = 6 * (K * Real.log P + innerC0) := by
          field_simp [hP0.ne']
        linarith only [this, e]
      have hfe : asmF canonK canonK' β ν (mZero canonK canonK' β ν) (aEll β (mZero canonK canonK' β ν)) ≤
          6 * Real.log β + 2 := F.edge_f_le
      have hsub := (abs_le.mp hmvt).2
      have hKl : K * Real.log P ≤ K * (3 * a) := mul_le_mul_of_nonneg_left hlogP_le hK
      linarith only [hsub, hstep, hfe, hKl, hlogβ_le_a, hc0.2, ha50]
    · rcases le_or_gt x (aR β (mZero canonK canonK' β ν)) with h2 | h2
      · have hm : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 6 * Real.log β + 2 := F.mid_f_le h1 h2
        nlinarith only [hm, hlogβ_le_a, hK, ha50]
      · have hh := F.hotf12 x ⟨h2, hx.2⟩
        have he1 : Real.exp (-(P * (x - aR β (mZero canonK canonK' β ν)) / 20)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith only [hP0, h2])
        have hA1 : hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 ≤ 1 := by
          have hβ2 : 2 ≤ β := by linarith only [Real.add_one_le_exp (20 : ℝ), hβe20]
          have hβ3 : (2 : ℝ) ^ 3 ≤ β ^ 3 := pow_le_pow_left₀ zero_le_two hβ2 3
          norm_num at hβ3
          exact F.hA.2.trans ((div_le_one (pow_pos hβpos 3)).mpr (by linarith only [hβ3]))
        have hle1 : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 1 :=
          hh.trans ((mul_le_of_le_one_right F.hA.1.le he1).trans hA1)
        nlinarith only [hle1, hK, ha50]
  -- Helper: `E x ≤ 2 * P ^ 2` for all `x ≥ 0`
  have hE_all : ∀ x ≥ 0, profEvalE ν β x ≤ 2 * P ^ 2 := fun x _ => by
    have h1 : profW ν β x ≤ refWmax canonK canonK' ν β := by
      have := hGK.cf.hd0 x; change 0 ≤ refWmax canonK canonK' ν β - profW ν β x at this; linarith only [this]
    exact (Real.exp_le_exp.mpr h1).trans hGK.cf.hEmax
  -- Lower bounds on `Nn.eval a = C0 * (1 + a)^2`
  have hNn_eval : Nn.eval a = C0 * (1 + a) ^ 2 := PosPoly.eval_oneAddPow C0 hC0_pos 2 a
  have hC0_1 : 18 * Kc + 50 ≤ C0 := le_max_left _ _
  have hC0_2 : √M4 + 10 ≤ C0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC0_3 : (10 ^ 6 : ℝ) ≤ C0 := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨⟨hζ0, hζ1, hbh1, hbh2, hP8, ha50, hDb.2.2.2.1, hDb.2.1⟩, ?_, ?_, ?_⟩
  · -- (N1) Cold: `d x ≤ Nn * P` and `E x ≤ P^(-4)`
    intro x hx
    refine ⟨?_, hE_cold_of hKc hGK.cf x hx⟩
    have hd : refDepth ν β x ≤ P + 20 := hDb.2.2.2.2.1 x ⟨hx.1, hx.2.trans hζ1.le⟩
    have hNn21 : 21 ≤ Nn.eval a := by rw [hNn_eval]; nlinarith only [hC0_3, ha50]
    nlinarith only [hd, hNn21, hP8]
  · -- (N2) Strip: `gw ≤ Nn / P`, `E ≤ Nn P^2`, `f ≤ Nn`
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hgw_strip_of (by linarith only [hKc]) hKc_logP_le x hx.1
      have h8a : 8 * a ≤ Nn.eval a := by rw [hNn_eval]; nlinarith only [hC0_3, ha50]
      exact h1.trans (div_le_div_of_nonneg_right h8a hP0.le)
    · have h1 := hE_all x (le_trans hζ0 hx.1)
      have h2 : 2 ≤ Nn.eval a := by rw [hNn_eval]; nlinarith only [hC0_3, ha50]
      nlinarith only [h1, h2, sq_nonneg P]
    · have h1 := hf_strip_of (by linarith only [hKc]) hζ0 x ⟨hx.1, hx.2.trans hbh2⟩
      have h2 : (18 * Kc + 20) * a ≤ Nn.eval a := by
        rw [hNn_eval]
        have h1a : a ≤ (1 + a) ^ 2 := by nlinarith only [ha50]
        exact mul_le_mul (by linarith only [hC0_1]) h1a ha0.le hC0_pos.le
      exact h1.trans h2
  · -- (N5): `xNorm a f ≤ Nn * P` and `xNorm a (√E * f) ≤ Nn`
    have hf_cont : ContinuousOn (profF ν β) (Ici 0) := fun x hx => by
      have heq : profF ν β =ᶠ[𝓝[Ici 0] x] asmF canonK canonK' β ν (mZero canonK canonK' β ν) := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        unfold profF; rw [abs_of_nonneg hz]
      exact ((F.ode x hx).1.continuousAt.continuousWithinAt).congr_of_eventuallyEq heq
        (by unfold profF; rw [abs_of_nonneg hx])
    have hw_cont : ContinuousOn (profW ν β) (Ici 0) := fun x hx => by
      have heq : profW ν β =ᶠ[𝓝[Ici 0] x] asmW canonK canonK' β ν (mZero canonK canonK' β ν) := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        unfold profW; rw [abs_of_nonneg hz]
      exact ((F.ode x hx).2.2.1.continuousAt.continuousWithinAt).congr_of_eventuallyEq heq
        (by unfold profW; rw [abs_of_nonneg hx])
    have hf_poly : ∀ x ≥ 0, 0 ≤ profF ν β x ∧ profF ν β x ≤ P * (1 + x) := fun x hx => by
      have hf_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
        unfold profF; rw [abs_of_nonneg hx]
      rw [hf_eq]
      refine ⟨(F.fpos x hx).le, ?_⟩
      rcases le_or_gt x (aEll β (mZero canonK canonK' β ν)) with h1 | h1
      · obtain ⟨hf_c, _, _, hc2, _⟩ := F.cold x ⟨hx, h1⟩
        rw [hf_c]
        have hνc : ν * (cPiece canonK canonK' β ν (mZero canonK canonK' β ν)).1 x ≤ 2 := by
          nlinarith only [hc2, hν2, F.cold x ⟨hx, h1⟩ |>.2.2.1]
        have h2β : 2 * β ≤ P := by
          have h' := (abs_le.mp F.hPβ).1
          change -(4 * β) ≤ P - β * a at h'; nlinarith only [h', hβpos, ha50]
        nlinarith only [hνc, hβpos, h2β, hP0, hx]
      · rcases le_or_gt x (aR β (mZero canonK canonK' β ν)) with h2 | h2
        · have hm := F.mid_f_le h1 h2
          have hPZ : 4 * cutZ β + 4 ≤ P := F.hPZ
          have hcz0 : 0 ≤ cutZ β := by unfold cutZ; linarith only [F.hlog]
          nlinarith only [hm, hPZ, hcz0, hP0, hx]
        · have hA1 : hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 ≤ 1 := by
            have hβ2 : 2 ≤ β := by linarith only [Real.add_one_le_exp (20 : ℝ), hβe20]
            have hβ3 : (2 : ℝ) ^ 3 ≤ β ^ 3 := pow_le_pow_left₀ zero_le_two hβ2 3
            norm_num at hβ3
            exact F.hA.2.trans ((div_le_one (pow_pos hβpos 3)).mpr (by linarith only [hβ3]))
          rcases le_or_gt x 2 with h3 | h3
          · have hh := F.hotf12 x ⟨h2, h3⟩
            have he1 : Real.exp (-(P * (x - aR β (mZero canonK canonK' β ν)) / 20)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith only [hP0, h2])
            have hle1 := hh.trans ((mul_le_of_le_one_right F.hA.1.le he1).trans hA1)
            nlinarith only [hle1, hP1, hx]
          · have hh := F.hotf2 x h3.le
            have he1 : Real.exp (-(P / 25)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hP0])
            have hxp : (x / 2) ^ (mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 / a) ≤ x / 2 := by
              have hμ1 : 0 < mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 := F.hμ.1
              have hμ2 : 4 * mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 ≤ a := F.hμ.2
              have hex : mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 / a ≤ 1 := by
                rw [div_le_one ha0]; linarith only [hμ1, hμ2]
              exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [h3]) hex).trans_eq (Real.rpow_one _)
            have hle : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ x / 2 :=
              hh.trans ((mul_le_mul (mul_le_mul hA1 he1 (Real.exp_pos _).le zero_le_one) hxp
                (Real.rpow_nonneg (by linarith only [h3]) _) (by norm_num)).trans_eq (by ring))
            nlinarith only [hle, hP1, hx]
    have hgw_le1 : ∀ x, gw a x ≤ gw 1 x := fun x => by
      unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [ha1, sq_nonneg x]
    constructor
    · -- `xNorm a f ≤ Nn * P`
      have hmeas : AEStronglyMeasurable (fun x => profF ν β x ^ 2 * gw a x) (volume.restrict (Ioi 0)) :=
        ((hf_cont.mono Ioi_subset_Ici_self).pow 2 |>.mul (continuous_gw a).continuousOn).aestronglyMeasurable
          measurableSet_Ioi
      have hpt : ∀ x ∈ Ioi (0 : ℝ), profF ν β x ^ 2 * gw a x ≤ P ^ 2 * ((1 + x) ^ 4 * gw 1 x) := fun x hx => by
        have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
        have h1 : profF ν β x ^ 2 ≤ (P * (1 + x)) ^ 2 :=
          pow_le_pow_left₀ (hf_poly x hx0).1 (hf_poly x hx0).2 2
        have h1x : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := by
          have : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith only [hx0]); nlinarith [sq_nonneg (1 + x)]
        calc profF ν β x ^ 2 * gw a x
            ≤ (P * (1 + x)) ^ 2 * gw 1 x := mul_le_mul h1 (hgw_le1 x) (gw_pos a x).le (by positivity)
          _ = P ^ 2 * (1 + x) ^ 2 * gw 1 x := by ring
          _ ≤ P ^ 2 * (1 + x) ^ 4 * gw 1 x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1x (sq_nonneg P)) (gw_pos 1 x).le
          _ = P ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by ring
      have hint : IntegrableOn (fun x => profF ν β x ^ 2 * gw a x) (Ioi 0) := by
        refine (hM4_int.const_mul (P ^ 2)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        exact hpt x hx
      have hint_le : ∫ x in Ioi (0 : ℝ), profF ν β x ^ 2 * gw a x ≤ P ^ 2 * M4 := by
        calc _ ≤ ∫ x in Ioi (0 : ℝ), P ^ 2 * ((1 + x) ^ 4 * gw 1 x) :=
              setIntegral_mono_on hint (hM4_int.const_mul _) measurableSet_Ioi hpt
          _ = P ^ 2 * M4 := integral_const_mul _ _
      have hsqrt : xNorm a (profF ν β) ≤ √M4 * P := by
        unfold xNorm
        calc √(∫ x in Ioi (0 : ℝ), profF ν β x ^ 2 * gw a x)
            ≤ √(P ^ 2 * M4) := Real.sqrt_le_sqrt hint_le
          _ = √(P ^ 2) * √M4 := Real.sqrt_mul (sq_nonneg P) M4
          _ = √M4 * P := by rw [Real.sqrt_sq hP0.le]; ring
      have hC_le : √M4 ≤ Nn.eval a := by
        rw [hNn_eval]
        have h1a : 1 ≤ (1 + a) ^ 2 := one_le_pow₀ (by linarith only [ha50])
        nlinarith only [hC0_2, hC0_pos, h1a]
      exact hsqrt.trans (mul_le_mul_of_nonneg_right hC_le hP0.le)
    · -- `xNorm a (√E * f) ≤ Nn`: split `Ioi 0` into `[0, ζ21], [ζ21, aR], [aR, 2], (2, ∞)`
      set g : ℝ → ℝ := fun x => (√(profEvalE ν β x) * profF ν β x) ^ 2 * gw a x
      have hg_eq : ∀ x, g x = profEvalE ν β x * profF ν β x ^ 2 * gw a x := fun x => by
        dsimp only [g]; rw [mul_pow, Real.sq_sqrt (show 0 ≤ profEvalE ν β x from (Real.exp_pos _).le)]
      have hg_nn : ∀ x, 0 ≤ g x := fun x => mul_nonneg (sq_nonneg _) (gw_pos a x).le
      have hg_cont : ContinuousOn g (Ici 0) :=
        ((((Real.continuous_exp.comp_continuousOn hw_cont).sqrt).mul hf_cont).pow 2).mul (continuous_gw a).continuousOn
      have h21_le_aR : cutPoint (-21) P ≤ aR β (mZero canonK canonK' β ν) :=
        le_trans hζ21_1.le F.hR1
      have haR_le_2 : aR β (mZero canonK canonK' β ν) ≤ 2 := F.hR2.le
      -- Piece 1: on `Ioc 0 (cutPoint (-21) P)`, `g x ≤ 4`
      have hg1 : ∀ x ∈ Ioc 0 (cutPoint (-21) P), g x ≤ 4 := fun x hx => by
        rw [hg_eq]
        have hE := hE_cold_of le_rfl hG21.cf x ⟨hx.1.le, hx.2⟩
        have hf : profF ν β x ≤ 2 * P := by
          have hxζ : |x| ≤ coldZeta 21 (famA canonK canonK' ν β) := by
            rw [abs_of_pos hx.1, hζ21_eq]; exact hx.2
          have h1 : profF ν β x ≤ 2 * β := (hG21.cf.hf x hxζ).2
          have hβP : β ≤ P := hG21.cf.hPβ
          linarith only [h1, hβP]
        have hf2 : profF ν β x ^ 2 ≤ 4 * P ^ 2 := by
          have := pow_le_pow_left₀ (hf_poly x hx.1.le).1 hf 2; linarith only [this, show (2 * P) ^ 2 = 4 * P ^ 2 by ring]
        have hgw1 : gw a x ≤ 1 := by unfold gw; exact Real.exp_le_one_iff.mpr (by nlinarith only [ha0, sq_nonneg x])
        have hP42 : P ^ (-4 : ℝ) * (4 * P ^ 2) ≤ 4 := by
          rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, show P ^ (-4 : ℝ) * (4 * P ^ (2 : ℝ)) = 4 * (P ^ (-4 : ℝ) * P ^ (2 : ℝ)) by ring,
            ← Real.rpow_add hP0, show (-4 : ℝ) + 2 = -2 by norm_num]
          have : P ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
          linarith only [this]
        calc profEvalE ν β x * profF ν β x ^ 2 * gw a x
            ≤ P ^ (-4 : ℝ) * (4 * P ^ 2) * 1 :=
              mul_le_mul (mul_le_mul hE hf2 (sq_nonneg _) (Real.rpow_nonneg hP0.le _)) hgw1
                (gw_pos a x).le (by positivity)
          _ ≤ 4 := by linarith only [hP42]
      -- Piece 2: on `Ioc (cutPoint (-21) P) aR`, `g x ≤ 2 * (400 * a)^2 * (8 a / P) * P^2`
      have h21_logP : 21 * Real.log P + 2 ≤ P / (8 * a) := by
        have : 21 * Real.log P ≤ Kc * Real.log P := mul_le_mul_of_nonneg_right hKc hlogP_pos.le
        linarith only [this, hKc_logP_le]
      have hg2 : ∀ x ∈ Ioc (cutPoint (-21) P) (aR β (mZero canonK canonK' β ν)),
          g x ≤ 16 * (400 * a) ^ 2 * a * P := fun x hx => by
        rw [hg_eq]
        have hx0 : 0 ≤ x := le_trans hζ21_0 hx.1.le
        have hE := hE_all x hx0
        have hf := hf_strip_of (by norm_num : (0 : ℝ) ≤ 21) hζ21_0 x ⟨hx.1.le, hx.2.trans haR_le_2⟩
        have hf400 : profF ν β x ≤ 400 * a := by linarith only [hf, ha0]
        have hf2 : profF ν β x ^ 2 ≤ (400 * a) ^ 2 :=
          pow_le_pow_left₀ (hf_poly x hx0).1 hf400 2
        have hgw := hgw_strip_of (by norm_num : (0 : ℝ) ≤ 21) h21_logP x hx.1.le
        calc profEvalE ν β x * profF ν β x ^ 2 * gw a x
            ≤ (2 * P ^ 2) * (400 * a) ^ 2 * (8 * a / P) :=
              mul_le_mul (mul_le_mul hE hf2 (sq_nonneg _) (by positivity)) hgw
                (gw_pos a x).le (by positivity)
          _ = 16 * (400 * a) ^ 2 * a * P := by field_simp [hP0.ne']; ring
      -- Piece 3: on `Ioc aR 2`, `g x ≤ 1`
      have hg3 : ∀ x ∈ Ioc (aR β (mZero canonK canonK' β ν)) 2, g x ≤ 1 := fun x hx => by
        rw [hg_eq]
        have hx1 : 1 ≤ x := le_trans F.hR1 hx.1.le
        have hE : profEvalE ν β x ≤ 6 * P ^ 2 := by
          have h1 : profEvalE ν β x ≤ 6 * P ^ 2 / x ^ 2 := by
            unfold profEvalE profW; rw [abs_of_nonneg (by linarith only [hx1])]; exact (F.hotE x hx.1.le).2
          exact h1.trans (div_le_self (by positivity) (one_le_pow₀ hx1))
        have hf : profF ν β x ≤ 6 / β ^ 3 := by
          have h1 : profF ν β x ≤ hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 *
              Real.exp (-(P * (x - aR β (mZero canonK canonK' β ν)) / 20)) := by
            unfold profF; rw [abs_of_nonneg (by linarith only [hx1])]; exact F.hotf12 x hx
          have he1 : Real.exp (-(P * (x - aR β (mZero canonK canonK' β ν)) / 20)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith only [hP0, hx.1])
          exact h1.trans ((mul_le_of_le_one_right F.hA.1.le he1).trans F.hA.2)
        have hgw1 : gw a x ≤ 1 := by unfold gw; exact Real.exp_le_one_iff.mpr (by nlinarith only [ha0, sq_nonneg x])
        have hP2β6 : (6 * P ^ 2) * (6 / β ^ 3) ^ 2 ≤ 1 := by
          have hPa : P ≤ 2 * β * a := hsc.2.2.2.2.1
          have ha_le_β : a ≤ β := by
            have h1 : a ≤ 4 * Real.log β := by linarith only [hsc.2.2.1, hlogβ20]
            have h2 : 4 * Real.log β ≤ β := by
              have h20 : Real.log (β / 20) ≤ β / 20 - 1 := Real.log_le_sub_one_of_pos (by positivity)
              have hl20 : Real.log 20 ≤ 4 := by
                have : (20 : ℝ) ≤ Real.exp 4 := by
                  have h1' : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
                  have h2' : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
                    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
                    exact pow_le_pow_left₀ (by norm_num) h1' 4
                  norm_num at h2'; linarith only [h2']
                calc Real.log 20 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
                  _ = 4 := Real.log_exp 4
              rw [Real.log_div hβpos.ne' (by norm_num)] at h20
              linarith only [h20, hl20, hlogβ20]
            linarith only [h1, h2]
          have hP2 : P ^ 2 ≤ 4 * β ^ 4 := by
            have h1 : P ≤ 2 * β ^ 2 := hPa.trans (by nlinarith only [ha_le_β, hβpos])
            have h2 := pow_le_pow_left₀ hP0.le h1 2
            linarith only [h2, show (2 * β ^ 2) ^ 2 = 4 * β ^ 4 by ring]
          have hβ100 : 1000 ≤ β ^ 2 := by
            have hβ30 : 35 ≤ β := by
              have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20) 3
              simp [Finset.sum_range_succ, Nat.factorial] at h1
              norm_num at h1; linarith only [h1, hβe20]
            nlinarith only [hβ30]
          have e : (6 * P ^ 2) * (6 / β ^ 3) ^ 2 = 216 * P ^ 2 / β ^ 6 := by ring
          rw [e, div_le_one (pow_pos hβpos 6)]
          have h1 : 216 * P ^ 2 ≤ 864 * β ^ 4 := by nlinarith only [hP2]
          have h2 : 864 * β ^ 4 ≤ β ^ 6 := by nlinarith only [hβ100, pow_pos hβpos 4]
          linarith only [h1, h2]
        have hf2 : profF ν β x ^ 2 ≤ (6 / β ^ 3) ^ 2 :=
          pow_le_pow_left₀ (hf_poly x (by linarith only [hx1])).1 hf 2
        calc profEvalE ν β x * profF ν β x ^ 2 * gw a x
            ≤ (6 * P ^ 2) * (6 / β ^ 3) ^ 2 * 1 :=
              mul_le_mul (mul_le_mul hE hf2 (sq_nonneg _) (by positivity)) hgw1
                (gw_pos a x).le (by positivity)
          _ ≤ 1 := by linarith only [hP2β6]
      -- Piece 4: on `Ioi 2`, `g x ≤ (1 + x)^4 * gw 1 x` (actually `g x ≤ gw 1 x`)
      have hg4 : ∀ x ∈ Ioi (2 : ℝ), g x ≤ (1 + x) ^ 4 * gw 1 x := fun x hx => by
        have hx2 : 2 ≤ x := (mem_Ioi.mp hx).le
        have hx0 : 0 ≤ x := by linarith only [hx2]
        have hxR : aR β (mZero canonK canonK' β ν) ≤ x := by linarith only [haR_le_2, hx2]
        have hE : profEvalE ν β x ≤ 6 * P ^ 2 / x ^ 2 := by
          unfold profEvalE profW; rw [abs_of_nonneg hx0]; exact (F.hotE x hxR).2
        have hsqrtE : √(profEvalE ν β x) ≤ 3 * P / x := by
          have h9 : 6 * P ^ 2 / x ^ 2 ≤ (3 * P / x) ^ 2 := by
            rw [div_pow, mul_pow]
            exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg P]) (sq_nonneg x)
          exact (Real.sqrt_le_sqrt (hE.trans h9)).trans_eq (Real.sqrt_sq (by positivity))
        have hf : profF ν β x ≤ 6 * Real.exp (-(P / 25)) * (x / 2) := by
          have h1 : profF ν β x ≤ hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 *
              Real.exp (-(P / 25)) * (x / 2) ^ (mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 / a) := by
            unfold profF; rw [abs_of_nonneg hx0]; exact F.hotf2 x hx2
          have hA6 : hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 ≤ 6 :=
            F.hA.2.trans (div_le_self (by norm_num) (one_le_pow₀ (by linarith only [Real.add_one_le_exp (20 : ℝ), hβe20])))
          have hexp_le : (x / 2) ^ (mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 / a) ≤ x / 2 := by
            have hμ1 : 0 < mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 := F.hμ.1
            have hμ2 : 4 * mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 ≤ a := F.hμ.2
            have hrat : mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 / a ≤ 1 := by
              rw [div_le_one ha0]; linarith only [hμ1, hμ2]
            exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx2]) hrat).trans_eq (Real.rpow_one _)
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hA6 (Real.exp_pos _).le) hexp_le
            (Real.rpow_nonneg (by linarith only [hx2]) _) (by positivity))
        have hprod : √(profEvalE ν β x) * profF ν β x ≤ 1 := by
          have h1 : √(profEvalE ν β x) * profF ν β x ≤ 9 * P * Real.exp (-(P / 25)) := by
            calc √(profEvalE ν β x) * profF ν β x
                ≤ (3 * P / x) * (6 * Real.exp (-(P / 25)) * (x / 2)) :=
                  mul_le_mul hsqrtE hf (hf_poly x hx0).1 (by positivity)
              _ = 9 * P * Real.exp (-(P / 25)) := by field_simp [show x ≠ 0 by linarith only [hx2]]; ring
          have h2 : 9 * P * Real.exp (-(P / 25)) ≤ 1 := by
            have hex : (P / 25) ^ 2 / 2 ≤ Real.exp (P / 25) := by
              have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ P / 25) 3
              simp [Finset.sum_range_succ, Nat.factorial] at hsum
              have : 0 ≤ P / 25 := by positivity
              linarith only [hsum, this]
            have h3 : 9 * P ≤ Real.exp (P / 25) := by nlinarith only [hex, hP8]
            have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(P / 25))).le
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h4; exact h4
          exact h1.trans h2
        have hsq1 : (√(profEvalE ν β x) * profF ν β x) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (hf_poly x hx0).1) hprod 2
          simpa using this
        have h1x4 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith only [hx2])
        calc g x = (√(profEvalE ν β x) * profF ν β x) ^ 2 * gw a x := rfl
          _ ≤ 1 * gw 1 x := mul_le_mul hsq1 (hgw_le1 x) (gw_pos a x).le zero_le_one
          _ ≤ (1 + x) ^ 4 * gw 1 x := mul_le_mul_of_nonneg_right h1x4 (gw_pos 1 x).le
      -- Combine the 4 integrals on `Ioi 0 = Ioc 0 ζ21 ∪ Ioc ζ21 aR ∪ Ioc aR 2 ∪ Ioi 2`
      have hI1_int : IntegrableOn g (Ioc 0 (cutPoint (-21) P)) :=
        ((hg_cont.mono (t := Icc 0 (cutPoint (-21) P)) (fun x hx => hx.1)).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hI2_int : IntegrableOn g (Ioc (cutPoint (-21) P) (aR β (mZero canonK canonK' β ν))) :=
        ((hg_cont.mono (t := Icc (cutPoint (-21) P) (aR β (mZero canonK canonK' β ν)))
          (fun x hx => le_trans hζ21_0 hx.1)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hI3_int : IntegrableOn g (Ioc (aR β (mZero canonK canonK' β ν)) 2) :=
        ((hg_cont.mono (t := Icc (aR β (mZero canonK canonK' β ν)) 2)
          (fun x hx => by show (0 : ℝ) ≤ x; linarith only [F.hR1, hx.1])).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hI4_int : IntegrableOn g (Ioi 2) := by
        have hm4 : AEStronglyMeasurable g (volume.restrict (Ioi 2)) :=
          (hg_cont.mono (t := Ioi 2) (fun x hx => by show (0 : ℝ) ≤ x; linarith only [mem_Ioi.mp hx])).aestronglyMeasurable
            measurableSet_Ioi
        refine (hM4_int.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))).mono' hm4 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (hg_nn x)]; exact hg4 x hx
      have hU12 : Ioc 0 (cutPoint (-21) P) ∪ Ioc (cutPoint (-21) P) (aR β (mZero canonK canonK' β ν)) =
          Ioc 0 (aR β (mZero canonK canonK' β ν)) := Ioc_union_Ioc_eq_Ioc hζ21_0 h21_le_aR
      have hU123 : Ioc 0 (aR β (mZero canonK canonK' β ν)) ∪ Ioc (aR β (mZero canonK canonK' β ν)) 2 =
          Ioc 0 2 := Ioc_union_Ioc_eq_Ioc (by linarith only [F.hR1]) haR_le_2
      have hUall : Ioc (0 : ℝ) 2 ∪ Ioi 2 = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
      have hI12_int : IntegrableOn g (Ioc 0 (aR β (mZero canonK canonK' β ν))) :=
        hU12 ▸ hI1_int.union hI2_int
      have hI123_int : IntegrableOn g (Ioc 0 2) := hU123 ▸ hI12_int.union hI3_int
      have hIall : ∫ x in Ioi (0 : ℝ), g x =
          (∫ x in Ioc 0 (cutPoint (-21) P), g x) +
          (∫ x in Ioc (cutPoint (-21) P) (aR β (mZero canonK canonK' β ν)), g x) +
          (∫ x in Ioc (aR β (mZero canonK canonK' β ν)) 2, g x) +
          (∫ x in Ioi 2, g x) := by
        rw [← hUall, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI123_int hI4_int,
          ← hU123, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hI12_int hI3_int,
          ← hU12, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hI1_int hI2_int]
      -- Bound each piece
      have hb1 : ∫ x in Ioc 0 (cutPoint (-21) P), g x ≤ 4 := by
        have hle := setIntegral_mono_on hI1_int (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc hg1
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith only [hζ21_0]),
          sub_zero, smul_eq_mul] at hle
        nlinarith only [hle, hζ21_1]
      have hb2 : ∫ x in Ioc (cutPoint (-21) P) (aR β (mZero canonK canonK' β ν)), g x ≤
          16 * (400 * a) ^ 2 * a * (100 * a) := by
        have hle := setIntegral_mono_on hI2_int (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc hg2
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr h21_le_aR), smul_eq_mul] at hle
        have hlen : aR β (mZero canonK canonK' β ν) - cutPoint (-21) P ≤ 100 * a / P := by
          have haR_eq : aR β (mZero canonK canonK' β ν) = 1 + (cutZ β - innerC0) / P := by
            have hηR : innerC0 + P * (aR β (mZero canonK canonK' β ν) - 1) = cutZ β := F.hηR
            field_simp [hP0.ne']; linarith only [hηR]
          rw [haR_eq]; unfold cutPoint
          have hsub : 1 + (cutZ β - innerC0) / P - (1 + (-21 * Real.log P - innerC0) / P) =
              (6 * Real.log β + 21 * Real.log P) / P := by unfold cutZ; ring
          rw [hsub]
          exact div_le_div_of_nonneg_right (by linarith only [hlogβ_le_a, hlogP_le, ha50]) hP0.le
        have hmul := mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ 16 * (400 * a) ^ 2 * a * P)
        have heq : 100 * a / P * (16 * (400 * a) ^ 2 * a * P) = 16 * (400 * a) ^ 2 * a * (100 * a) := by
          field_simp [hP0.ne']
        linarith only [hle, hmul, heq]
      have hb3 : ∫ x in Ioc (aR β (mZero canonK canonK' β ν)) 2, g x ≤ 2 := by
        have hle := setIntegral_mono_on hI3_int (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc hg3
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr haR_le_2), smul_eq_mul, mul_one] at hle
        linarith only [hle, F.hR1]
      have hb4 : ∫ x in Ioi 2, g x ≤ M4 := by
        have h1 : ∫ x in Ioi (2 : ℝ), g x ≤ ∫ x in Ioi (2 : ℝ), (1 + x) ^ 4 * gw 1 x :=
          setIntegral_mono_on hI4_int (hM4_int.mono_set (Ioi_subset_Ioi (by norm_num))) measurableSet_Ioi hg4
        have h2 : ∫ x in Ioi (2 : ℝ), (1 + x) ^ 4 * gw 1 x ≤ M4 :=
          setIntegral_mono_set hM4_int (Eventually.of_forall fun x => by
            by_cases hx : 0 ≤ x
            · exact mul_nonneg (pow_nonneg (by linarith only [hx]) 4) (gw_pos 1 x).le
            · exact mul_nonneg (Even.pow_nonneg (by decide : Even 4) _) (gw_pos 1 x).le)
            (Eventually.of_forall (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2)))
        exact h1.trans h2
      have htot : ∫ x in Ioi (0 : ℝ), g x ≤ (Nn.eval a) ^ 2 := by
        rw [hIall, hNn_eval]
        have hM4_le : M4 ≤ (√M4 + 10) ^ 2 := by
          have : √M4 ^ 2 = M4 := Real.sq_sqrt hM4_nn
          nlinarith only [this, Real.sqrt_nonneg M4]
        have hM4_C0 : M4 ≤ C0 ^ 2 := hM4_le.trans (pow_le_pow_left₀ (by positivity) hC0_2 2)
        have ha4 : a ^ 4 ≤ (1 + a) ^ 4 := pow_le_pow_left₀ ha0.le (by linarith only []) 4
        have hC0_sq : (10 ^ 12 : ℝ) ≤ C0 ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hC0_3 2; norm_num at this ⊢; exact this
        have hmain_le : 4 + 16 * (400 * a) ^ 2 * a * (100 * a) + 2 + M4 ≤
            C0 ^ 2 * (1 + a) ^ 4 := by
          have h1 : 16 * (400 * a) ^ 2 * a * (100 * a) = 256 * 10 ^ 6 * a ^ 4 := by ring
          have ha14 : 2 ≤ (1 + a) ^ 4 := by
            have : (2 : ℝ) ^ 4 ≤ (1 + a) ^ 4 := pow_le_pow_left₀ zero_le_two (by linarith only [ha50]) 4
            norm_num at this; linarith only [this]
          have h2 : 4 + 256 * 10 ^ 6 * a ^ 4 + 2 ≤ (10 ^ 12 / 2) * (1 + a) ^ 4 := by
            nlinarith only [ha4, ha14]
          have h3 : (10 ^ 12 / 2) * (1 + a) ^ 4 + M4 ≤ C0 ^ 2 * (1 + a) ^ 4 := by
            nlinarith only [hC0_sq, hM4_C0, ha14]
          linarith only [h1, h2, h3]
        have heq : (C0 * (1 + a) ^ 2) ^ 2 = C0 ^ 2 * (1 + a) ^ 4 := by ring
        linarith only [hb1, hb2, hb3, hb4, hmain_le, heq]
      unfold xNorm
      exact (Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq (Nn.eval_nonneg ha0.le))

/-- Static `(N3)` reference fuel bound `profF ν y.β x ≤ Fbar` on `[cutPoint Kh P, 2 * y.Xi ρ R]`
from `HotFuelInitialWide.hot_fuel_initial_family_wide`. -/
theorem static_N3_profF_le_Fbar {ν : ℝ} {ρ : ℕ} {Jf Cstar R cδ Kh : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hJf : 0 ≤ Jf) (hCs : 0 < Cstar)
    (hR : 0 < R) (hcδ : 0 < cδ) (hKh : 20 * (Jf + 2 * pExp ρ + 4) + 7 ≤ Kh) :
    ∃ (B₁ β₀ : ℝ), 1 < β₀ ∧
      ∀ (y : ChartState) (δ : ℝ),
        β₀ ≤ y.β → B₁ ≤ y.B ρ → |y.h| ≤ 1 → cδ * y.β ^ (1 - pExp ρ) ≤ δ →
        ∀ x ∈ Icc (cutPoint Kh (y.P ν)) (2 * y.Xi ρ R),
          profF ν y.β x ≤
            Cstar * y.a ν * δ ^ 2 * (y.P ν) ^ (-Jf) *
              (profEvalE ν y.β x * Real.exp (lawQB ρ (y.B ρ) (y.yh ν x)))⁻¹ *
              √(cutPoint Kh (y.P ν) / x) := by
  have hρR : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hKh' : 20 * (Jf + 2 * ((ρ : ℝ) / ((ρ : ℝ) - 1)) + (0 : ℕ) + 1 + 3) + 7 ≤ Kh := by
    have : pExp ρ = (ρ : ℝ) / ((ρ : ℝ) - 1) := rfl
    push_cast; linarith only [hKh, this]
  obtain ⟨B₁, β₀, hwide⟩ := hot_fuel_initial_family_wide canonColdFamily 0 hρR hJf hCs
    (by positivity : 0 < 2 * R) zero_le_one hcδ hKh'
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βR, hR⟩ := rel_facts canonColdFamily
  refine ⟨B₁, max (max β₀ βZ) (max βR 2),
    lt_of_lt_of_le one_lt_two (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun y δ hβ hB hh hδ x hx => ?_⟩
  have hβ0 : β₀ ≤ y.β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβZ : βZ ≤ y.β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβR : βR ≤ y.β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hw := hwide y.β hβ0 ν ⟨hν1, hν2.le⟩
  obtain ⟨hy, hy0⟩ := hZ y.β hβZ ν ⟨hν1, hν2.le⟩
  obtain ⟨F, _⟩ := hR y.β hβR ν ⟨hν1, hν2.le⟩ _ hy hy0
  have hlam_eq : y.lam ρ = Real.exp ((calW y.β + 2 * y.h - y.B ρ) / 2) := by
    show Real.exp ((calW y.β - y.B ρ) / 2 + y.h) = _; congr 1; ring
  have hbh_eq : hfiCut canonK canonK' Kh y.β ν = cutPoint Kh (y.P ν) := rfl
  have hx_mem : x ∈ Icc (hfiCut canonK canonK' Kh y.β ν)
      (2 * R / Real.exp ((calW y.β + 2 * y.h - y.B ρ) / 2)) := by
    rw [hbh_eq, ← hlam_eq, show 2 * R / y.lam ρ = 2 * y.Xi ρ R by show _ = 2 * (R / y.lam ρ); ring]
    exact hx
  have hbh1 : 1 ≤ cutPoint Kh (y.P ν) := hbh_eq ▸ hw.1.1
  have hx0 : 0 < x := by linarith only [hbh1, hx.1]
  have hmain := hw.2 (y.B ρ) hB y.h (abs_le.mp hh) δ hδ (profF ν y.β) (fun t ht => by
    have ht0 : 0 ≤ t := by linarith only [hw.1.1, ht.1]
    have hteq : profF ν y.β t = asmF canonK canonK' y.β ν (mZero canonK canonK' y.β ν) t := by
      unfold profF; rw [abs_of_nonneg ht0]
    rw [pow_zero, one_mul, one_mul, hteq]
    exact ⟨(F.fpos t ht0).le, le_rfl⟩) x hx_mem
  have hbar_eq : hfiBar canonK canonK' (ρ : ℝ) (y.B ρ) (calW y.β + 2 * y.h) Cstar Jf δ Kh y.β ν x =
      Cstar * y.a ν * δ ^ 2 * (y.P ν) ^ (-Jf) *
        (profEvalE ν y.β x * Real.exp (lawQB ρ (y.B ρ) (y.yh ν x)))⁻¹ *
        √(cutPoint Kh (y.P ν) / x) := by
    unfold hfiBar hfiE0 hfQ
    have hw_eq : asmW canonK canonK' y.β ν (mZero canonK canonK' y.β ν) x = profW ν y.β x := by
      unfold profW; rw [abs_of_pos hx0]
    rw [hw_eq, Real.rpow_natCast, div_eq_mul_inv]; rfl
  rwa [hbar_eq] at hmain

/-! ### 5. Static `(N4)` depth observation on compact cutoff support -/

/-- Compact-support proof of `(N4)` depth observation at any `y : ChartState` where `profW ν y.β`
is continuous, `0 < y.lam ρ`, `0 < y.P ν`, and `χ` is a physical cutoff at radius `C.R`. -/
lemma static_N4_depth_obs {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {M₀ Nδ : PosPoly} {y : ChartState} (hχ : IsPhysCutoff C.R χ)
    (hWc : Continuous (profW ν y.β)) (hlam : 0 < y.lam ρ) (hP : 0 < y.P ν) :
    let a := y.a ν; let P := y.P ν; let B := y.B ρ
    let Δ := deltaScale M₀ ρ a y.β; let δ := Nδ.eval a * Δ
    let wf := sSup (profW ν y.β '' Ici 0); let d := fun x => wf - profW ν y.β x
    let E := profEvalE ν y.β
    ∀ (j : ℕ) (c : ℝ), 0 ≤ c → ∀ H' : ℝ, 0 ≤ H' → ∃ NH : PosPoly,
      ∀ x ≥ 0, χ (y.lam ρ * x) ≠ 0 →
        √(E x) * Real.exp (lawQB ρ B (y.yh ν x)) * (1 + d x) ^ j * Real.exp (c * δ * d x) ≤
          NH.eval a * √(E x) + P ^ (-H') := by
  dsimp only
  intro j c _ H' _
  set U : ℝ := 2 * y.Xi ρ C.R
  have hU0 : 0 ≤ U := by
    have : 0 < y.Xi ρ C.R := div_pos C.hR_pos hlam; linarith only [this]
  set wf : ℝ := sSup (profW ν y.β '' Ici 0)
  let g : ℝ → ℝ := fun x =>
    Real.exp (lawQB ρ (y.B ρ) (y.yh ν x)) * (1 + (wf - profW ν y.β x)) ^ j *
      Real.exp (c * (Nδ.eval (y.a ν) * deltaScale M₀ ρ (y.a ν) y.β) * (wf - profW ν y.β x))
  have hgc : Continuous g := by
    have hyhc : Continuous (y.yh ν) := hWc.sub continuous_const
    have hlawc : Continuous (fun x => lawQB ρ (y.B ρ) (y.yh ν x)) := by
      unfold lawQB
      exact (continuous_const.mul ((((continuous_const.add (hyhc.div_const _)).pow ρ).sub continuous_const))).sub hyhc
    exact (((Real.continuous_exp.comp hlawc).mul ((continuous_const.add (continuous_const.sub hWc)).pow j)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hWc))))
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hU0) hgc.continuousOn
  refine ⟨PosPoly.const (max 1 (g xm)) (lt_of_lt_of_le one_pos (le_max_left _ _)), fun x hx hχne => ?_⟩
  have hxU : x ≤ U := by
    by_contra hgt; push Not at hgt
    have h2R : 2 * C.R ≤ y.lam ρ * x := by
      have h1 : 2 * C.R / y.lam ρ < x := by
        simpa only [U, ChartState.Xi, mul_div_assoc] using hgt
      have h2 := ((div_lt_iff₀ hlam).mp h1).le
      linarith only [h2]
    have hzero := hχ.2.2.2.2 (y.lam ρ * x) (by rw [abs_of_nonneg (mul_nonneg hlam.le hx)]; exact h2R)
    exact hχne hzero
  have hg_le : g x ≤ max 1 (g xm) := (hxm ⟨hx, hxU⟩).trans (le_max_right _ _)
  have hsqE_nn : 0 ≤ √(profEvalE ν y.β x) := Real.sqrt_nonneg _
  have h1 : √(profEvalE ν y.β x) * g x ≤ max 1 (g xm) * √(profEvalE ν y.β x) := by
    rw [mul_comm (max 1 (g xm))]; exact mul_le_mul_of_nonneg_left hg_le hsqE_nn
  have h2 : 0 ≤ (y.P ν) ^ (-H') := Real.rpow_nonneg hP.le _
  rw [PosPoly.eval_const]
  linarith only [h1, h2, show √(profEvalE ν y.β x) * Real.exp (lawQB ρ (y.B ρ) (y.yh ν x)) *
      (1 + (wf - profW ν y.β x)) ^ j *
      Real.exp (c * (Nδ.eval (y.a ν) * deltaScale M₀ ρ (y.a ν) y.β) * (wf - profW ν y.β x)) =
    √(profEvalE ν y.β x) * g x by dsimp only [g]; ring]

end ThermoBlowup.Dyn.Final.C
