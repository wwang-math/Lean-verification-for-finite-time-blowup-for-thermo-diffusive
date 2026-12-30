/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Corollary `coldgradv5:physical` along the chart of the physical solution

The chart-level form of Corollary `coldgradv5:physical` ("the actual cold raw forcing and
gradients"): for an even nonnegative classical solution `(F, T)` and a chart trajectory of it
(`DynCold.ChartCtx`) satisfying the gauge `(H1)`, under the hypotheses of the cold depth theorem
(fuel cap, boundary and initial values of `v = rawZv`), the derivative trace
`|u_x(s, ζ(s))| + |v_x(s, ζ(s))| ≤ N(a)P_bΔ` supplied by the strip and the initial weighted
gradient bounds, the dilations `Du = −x u_x`, `Dv = −x v_x` of the raw perturbations satisfy on
the whole moving cold interval `[0, ζ(s)]`, uniformly in its time length,

* `|Du| ≤ N(a)μP_bΔ/m_ν`, `|Dv| ≤ N(a)Δ(1 + x²/m₁)`  (`(coldgradv5:physicalpoint)`),
* `‖D(u, v)‖_{L²(m₁)} ≤ N(a)√P_b Δ`, `∫ m_ν|Du| ≤ N(a)μP_bΔ`, `‖Du‖_{L²(m_ν)} ≤ N(a)√μ P_bΔ`
  (`(coldgradv5:physicalmass)`)

(`coldgradv5_physical_chart`).  It is `coldgradv5_physical_family_full` (`ColdGradFamily.lean`)
applied to the raw perturbations, with the raw equations `raw_equations_full` and the joint
continuity `rawZ_continuousOn_strip`.
-/
import ThermoBlowup.DynColdStrip

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-- A set integral over `[0, b]` as an interval integral. -/
lemma setIntegral_Icc_eq_interval {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, f x = g x) :
    ∫ x in Icc 0 b, f x = ∫ x in (0 : ℝ)..b, g x := by
  have hfg : f = g := funext h
  subst hfg
  rw [intervalIntegral.integral_of_le hb, MeasureTheory.integral_Icc_eq_integral_Ioc]

set_option maxHeartbeats 6400000 in
/-- **Corollary `coldgradv5:physical` for the chart of the physical solution.** Let `(F, T)` be an
even nonnegative classical solution and `y` a chart trajectory of it on `[s₀, s₁]` (`ChartCtx`)
which satisfies the gauge `(H1)`.  Assume the hypotheses of the cold depth theorem (the fuel cap
`0 ≤ f + u ≤ C_fβ` on the cold region, `|v(s, ζ(s))| ≤ N_bd(a)Δ`,
`|v(s₀, x)| ≤ N_in(a₀)Δ₀(1 + d(s₀, x))`), the derivative trace
`|u_x(s, ζ(s))| + |v_x(s, ζ(s))| ≤ N_tr(a)P_bΔ` at interior times, and that the initial raw
perturbations are differentiable on the cold interval with `m_ν|u_x(s₀)| ≤ N_gi(a₀)μ₀P₀Δ₀`,
`m₁|v_x(s₀)| ≤ N_gi(a₀)Δ₀`.  Then for every sufficiently large cold cut `K_c` there is a
polynomial `N` such that, once `β(s₀)` is large, for all `s ∈ [s₀, s₁]` the dilations
`Du = −x u_x`, `Dv = −x v_x` satisfy the pointwise bounds `(coldgradv5:physicalpoint)` on
`[0, ζ(s)]` and the three integral bounds `(coldgradv5:physicalmass)`. -/
theorem coldgradv5_physical_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nbd Nin Ntr Ngi : PosPoly) {Cf : ℝ} (hCf : 0 < Cf) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cf * y.β s) →
        (∀ s ∈ Icc s₀ s₁,
          |(y.state s).rawZv ν ρ T (cutPoint (-Kc) ((y.state s).P ν))| ≤ Nbd.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ s ∈ Ioo s₀ s₁,
          |deriv ((y.state s).rawZu ν ρ F) (cutPoint (-Kc) ((y.state s).P ν))| +
            |deriv ((y.state s).rawZv ν ρ T) (cutPoint (-Kc) ((y.state s).P ν))| ≤
            Ntr.eval ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s₀).P ν)),
          DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x ∧
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |(y.state s₀).rawZv ν ρ T x| ≤
            Nin.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) * (1 + refDepth ν (y.β s₀) x) ∧
          gwNu ((y.state s₀).a ν) ν x * |deriv ((y.state s₀).rawZu ν ρ F) x| ≤
            Ngi.eval ((y.state s₀).a ν) * (y.state s₀).mu ν * (y.state s₀).P ν * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) ∧
          gw ((y.state s₀).a ν) x * |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
            Ngi.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) →
        ∀ s ∈ Icc s₀ s₁,
          (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
            |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| ≤
              N.eval ((y.state s).a ν) * (y.state s).mu ν * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) / gwNu ((y.state s).a ν) ν x ∧
            |Dyn.dilOp ((y.state s).rawZv ν ρ T) x| ≤
              N.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (1 + x ^ 2 / gw ((y.state s).a ν) x)) ∧
          √(∫ x in Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
              (Dyn.dilOp ((y.state s).rawZu ν ρ F) x ^ 2 + Dyn.dilOp ((y.state s).rawZv ν ρ T) x ^ 2) *
                gw ((y.state s).a ν) x) ≤
            N.eval ((y.state s).a ν) * √((y.state s).P ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ∧
          (∫ x in Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
              gwNu ((y.state s).a ν) ν x * |Dyn.dilOp ((y.state s).rawZu ν ρ F) x|) ≤
            N.eval ((y.state s).a ν) * (y.state s).mu ν * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ∧
          √(∫ x in Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
              Dyn.dilOp ((y.state s).rawZu ν ρ F) x ^ 2 * gwNu ((y.state s).a ν) ν x) ≤
            N.eval ((y.state s).a ν) * √((y.state s).mu ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  set Cg := ∑ k ∈ Finset.range (Ng.deg + 1), Ng.coeff k with hCg
  set Cbd := ∑ k ∈ Finset.range (Nbd.deg + 1), Nbd.coeff k with hCbd
  set Cin := ∑ k ∈ Finset.range (Nin.deg + 1), Nin.coeff k with hCin
  set Ctr := ∑ k ∈ Finset.range (Ntr.deg + 1), Ntr.coeff k with hCtr
  set Cgi := ∑ k ∈ Finset.range (Ngi.deg + 1), Ngi.coeff k with hCgi
  set CM := ∑ k ∈ Finset.range (M₀.deg + 1), M₀.coeff k with hCM
  have hM₀ : ∀ a : ℝ, 1 ≤ a → M₀.coeff 0 ≤ M₀.eval a ∧ M₀.eval a ≤ CM * a ^ M₀.deg :=
    fun a ha => ⟨M₀.eval_ge_const (by linarith), posPoly_eval_le M₀ ha⟩
  obtain ⟨Kc₀, hK⟩ := coldgradv5_physical_family_full canonColdFamily hρ hν1 hν2
    (L := ν⁻¹) (mul_inv_cancel₀ hν0.ne') hp (Km := Kminus / 2) (Kp := Kplus) (by positivity)
    (by linarith) (Cg := Cg) (posPoly_sum_nonneg Ng) Ng.deg (M₀ := M₀.eval) (aM := 1)
    (cM := M₀.coeff 0) (CM := CM) M₀.pos_zero M₀.deg hM₀ (Cf := Cf) hCf.le (Cbd := Cbd)
    (posPoly_sum_nonneg Nbd) Nbd.deg (Cin := Cin) (posPoly_sum_nonneg Nin) Nin.deg
    (Ctr := Ctr) (posPoly_sum_nonneg Ntr) Ntr.deg (Cgi := Cgi) (posPoly_sum_nonneg Ngi) Ngi.deg
  refine ⟨max Kc₀ 7, fun Kc hKc => ?_⟩
  obtain ⟨C, hC0, D, β₀, hmain⟩ := hK Kc (le_trans (le_max_left _ _) hKc)
  obtain ⟨N, hN⟩ := exists_posPoly_ge C D
  obtain ⟨β₁, hβ₁1, hraw⟩ := raw_equations_full hρ
  obtain ⟨β₂, hfacts⟩ := cold_facts canonColdFamily (Kc := Kc) (le_trans (le_max_right _ _) hKc)
  obtain ⟨βc, hβc1, hcont⟩ := rawZ_continuousOn_strip hρ
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  set β₃ := max (Real.exp 1) (8 * (ρ : ℝ) * Kplus) with hβ₃
  refine ⟨N, max (max β₀ β₁) (max (max β₂ β₃) (max βc βS)), ?_, ?_⟩
  · exact lt_of_lt_of_le hβ₁1 (le_trans (le_max_right _ _) (le_max_left _ _))
  intro F₀ T₀ F T τmax y s₀ s₁ hs01 hβs₀ hctx hH1 hfuel hbd htr hin
  -- the gauge, unpacked
  have hH : ∀ s ∈ Icc s₀ s₁,
      Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧ 0 ≤ (y.state s).speedE ν ρ ∧
      (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) ∧
      |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) :=
    fun s hs => hH1 s hs
  have hβ₀pos : 0 < y.β s₀ := by
    have : (1 : ℝ) < max (max β₀ β₁) (max (max β₂ β₃) (max βc βS)) :=
      lt_of_lt_of_le hβ₁1 (le_trans (le_max_right _ _) (le_max_left _ _))
    linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, max (max β₀ β₁) (max (max β₂ β₃) (max βc βS)) ≤ y.β s :=
    fun s hs => hβs₀.trans (hmono s hs)
  have hβ0' : ∀ s ∈ Icc s₀ s₁, β₀ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβge s hs)
  have hβ1' : ∀ s ∈ Icc s₀ s₁, β₁ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβge s hs)
  have hβ2' : ∀ s ∈ Icc s₀ s₁, β₂ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
      (hβge s hs)
  have hβ3' : ∀ s ∈ Icc s₀ s₁, β₃ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
      (hβge s hs)
  have hβc' : ∀ s ∈ Icc s₀ s₁, βc ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (hβge s hs)
  have hβS' : ∀ s ∈ Icc s₀ s₁, βS ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (hβge s hs)
  have hβpos : ∀ s ∈ Icc s₀ s₁, 0 < y.β s := fun s hs => lt_of_lt_of_le hβ₀pos (hmono s hs)
  have hCF : ∀ s ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν Kc (y.β s) :=
    fun s hs => hfacts (y.β s) (hβ2' s hs) ν hνI
  have ha1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ refA ν (y.β s) := fun s hs => by
    have := (hCF s hs).ha
    show 1 ≤ famA canonK canonK' ν (y.β s)
    linarith
  have hK0 : ∀ s ∈ Icc s₀ s₁, 0 < y.K s := fun s hs => by
    have := (hH s hs).1
    linarith
  have hP0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ Pstar (famA canonK canonK' ν (y.β s)) := fun s hs => by
    have := (hCF s hs).hPb
    linarith
  have hμ0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ famMu canonK canonK' ν (y.β s) :=
    fun s hs => (hCF s hs).hmu.le
  have hΔ0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ) :=
    fun s hs => mul_nonneg (M₀.eval_nonneg (le_trans zero_le_one (ha1 s hs)))
      (Real.rpow_nonneg (hβpos s hs).le _)
  -- `2𝒲̇ ≤ pB`
  have hBW : ∀ s ∈ Icc s₀ s₁, 2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s) := by
    intro s hs
    have h3 := hβ3' s hs
    have he1 : Real.exp 1 ≤ y.β s := le_trans (le_max_left _ _) h3
    have h8 : 8 * (ρ : ℝ) * Kplus ≤ y.β s := le_trans (le_max_right _ _) h3
    have hβpos' : 0 < y.β s := lt_of_lt_of_le (Real.exp_pos 1) he1
    have hlog : 1 ≤ Real.log (y.β s) := by
      have := Real.log_le_log (Real.exp_pos 1) he1
      rwa [Real.log_exp] at this
    have hWd : calWdot (y.β s) ≤ 4 := by
      unfold calWdot
      have : 2 / Real.log (y.β s) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hKs := hK0 s hs
    have hKp := (hH s hs).2.1
    have hρKpos : 0 < (ρ : ℝ) * y.K s := mul_pos hρ0 hKs
    have hρK8 : 8 * ((ρ : ℝ) * y.K s) ≤ y.β s := by
      have := mul_le_mul_of_nonneg_left hKp hρ0.le
      linarith
    have hx8 : 8 ≤ y.β s / ((ρ : ℝ) * y.K s) := by
      rw [le_div_iff₀ hρKpos]; exact hρK8
    have hBge : y.β s / ((ρ : ℝ) * y.K s) ≤ chartB ρ (y.β s) (y.K s) := by
      unfold chartB
      exact Real.self_le_rpow_of_one_le (by linarith) hp1.le
    have hB8 : 8 ≤ chartB ρ (y.β s) (y.K s) := hx8.trans hBge
    nlinarith
  -- spatial differentiability at positive physical times
  have hdiffx : ∀ s ∈ Ioc s₀ s₁, ∀ x : ℝ,
      DifferentiableAt ℝ ((y.state s).rawZu ν ρ F) x ∧
      DifferentiableAt ℝ ((y.state s).rawZv ν ρ T) x := by
    intro s hs x
    have hsI : s ∈ Icc s₀ s₁ := ⟨hs.1.le, hs.2⟩
    have hτ0 : 0 < y.τ s := tau_pos hctx s hs
    have hτ : y.τ s ∈ Ioo 0 τmax := ⟨hτ0, (hctx.τ_mem s hsI).2⟩
    have hSP := hS (y.β s) (hβS' s hsI) ν hνI
    have hF2 : Differentiable ℝ (F (y.τ s)) :=
      (hctx.sol.contDiffSpace_F _ hτ).differentiable (by norm_num)
    have hT2 : Differentiable ℝ (T (y.τ s)) :=
      (hctx.sol.contDiffSpace_T _ hτ).differentiable (by norm_num)
    have hlin : DifferentiableAt ℝ (fun z : ℝ => (y.state s).lam ρ * z) x :=
      differentiableAt_id.const_mul _
    constructor
    · have h1 : DifferentiableAt ℝ
          (fun z => (y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * z)) x :=
        ((hF2 _).comp x hlin).const_mul _
      have h2 : DifferentiableAt ℝ (fun z => Dyn.profF ν (y.β s) z) x :=
        (steady_even hSP hν0 x).1.differentiableAt
      exact h1.sub h2
    · have h1 : DifferentiableAt ℝ
          (fun z => (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * z) - (y.state s).Theta ρ))
          x := (((hT2 _).comp x hlin).sub_const _).const_mul _
      have h2 : DifferentiableAt ℝ (fun z => profW ν (y.β s) z) x :=
        (steady_even hSP hν0 x).2.2.1.differentiableAt
      exact (h1.sub h2).add_const _
  obtain ⟨hcu, hcv⟩ := hcont ν hνI hctx hβc' hK0
  -- the clamped fields
  let vc : ℝ → ℝ → ℝ := fun s x => if s ∈ Icc s₀ s₁ then (y.state s).rawZv ν ρ T x else 0
  let uc : ℝ → ℝ → ℝ := fun s x => if s ∈ Icc s₀ s₁ then (y.state s).rawZu ν ρ F x else 0
  have hvc : ∀ s ∈ Icc s₀ s₁, ∀ x, vc s x = (y.state s).rawZv ν ρ T x :=
    fun s hs x => ite_eq_left hs
  have huc : ∀ s ∈ Icc s₀ s₁, ∀ x, uc s x = (y.state s).rawZu ν ρ F x :=
    fun s hs x => ite_eq_left hs
  have hvcf : ∀ s ∈ Icc s₀ s₁, vc s = (y.state s).rawZv ν ρ T := fun s hs => funext (hvc s hs)
  have hucf : ∀ s ∈ Icc s₀ s₁, uc s = (y.state s).rawZu ν ρ F := fun s hs => funext (huc s hs)
  have hzeta : ∀ s, coldZeta Kc (famA canonK canonK' ν (y.β s)) =
      cutPoint (-Kc) ((y.state s).P ν) := fun s => (cutPoint_eq_coldZeta Kc ν (y.β s)).symm
  have hζ1 : ∀ s ∈ Icc s₀ s₁, coldZeta Kc (famA canonK canonK' ν (y.β s)) < 1 :=
    fun s hs => (hCF s hs).hζ1
  have hζ0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ coldZeta Kc (famA canonK canonK' ν (y.β s)) := fun s hs => by
    have := (hCF s hs).hζ0
    linarith
  have hEu : ∀ s ∈ Ioo s₀ s₁, ∀ x : ℝ,
      (fun σ => uc σ x) =ᶠ[𝓝 s] fun σ => (y.state σ).rawZu ν ρ F x := by
    intro s hs x
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ
    exact huc σ (Ioo_subset_Icc_self hσ) x
  have hEv : ∀ s ∈ Ioo s₀ s₁, ∀ x : ℝ,
      (fun σ => vc σ x) =ᶠ[𝓝 s] fun σ => (y.state σ).rawZv ν ρ T x := by
    intro s hs x
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ
    exact hvc σ (Ioo_subset_Icc_self hσ) x
  have hsub : {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧
      q.2 ≤ coldZeta Kc (famA canonK canonK' ν (y.β q.1))} ⊆
      {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ 2} := fun q hq => ⟨hq.1, by
    rw [abs_of_nonneg hq.2.1]
    have := hζ1 q.1 hq.1
    linarith [hq.2.2]⟩
  have hcu' : ContinuousOn (Function.uncurry uc) {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧
      q.2 ≤ coldZeta Kc (famA canonK canonK' ν (y.β q.1))} :=
    (hcu.mono hsub).congr fun q hq => huc q.1 hq.1 q.2
  have hcv' : ContinuousOn (Function.uncurry vc) {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧
      q.2 ≤ coldZeta Kc (famA canonK canonK' ν (y.β q.1))} :=
    (hcv.mono hsub).congr fun q hq => hvc q.1 hq.1 q.2
  have hres := hmain s₀ s₁ y.β y.K y.h (fun s => (y.state s).b) (y.cVel ν)
    (fun s => (y.state s).speedE ν ρ) uc vc hs01 hctx.cont_β hβ0'
    (fun s hs => by
      have := hctx.dβ s hs
      rwa [show (y.state s).phiBeta ν ρ = (y.state s).speedE ν ρ * y.β s from mul_comm _ _]
        at this)
    (fun s hs => ⟨(hH s hs).1, (hH s hs).2.1⟩)
    (fun s hs => by
      refine ⟨(hH s hs).2.2.1, (hH s hs).2.2.2.1.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (posPoly_eval_le Ng (ha1 s hs))
        (Real.rpow_nonneg (hβpos s hs).le _))
    (fun s hs => by
      refine (hH s hs).2.2.2.2.trans ?_
      exact mul_le_mul_of_nonneg_right (posPoly_eval_le Ng (ha1 s hs)) (hΔ0 s hs))
    (fun s x => by
      show (if s ∈ Icc s₀ s₁ then (y.state s).rawZv ν ρ T (-x) else 0) =
        if s ∈ Icc s₀ s₁ then (y.state s).rawZv ν ρ T x else 0
      split_ifs with hs
      · show (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * -x) - (y.state s).Theta ρ) -
            profW ν (y.β s) (-x) + (y.state s).Wh =
          (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ) -
            profW ν (y.β s) x + (y.state s).Wh
        rw [mul_neg, hctx.even_T _ (hctx.τ_mem s hs)]
        have : profW ν (y.β s) (-x) = profW ν (y.β s) x := by
          show asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) |(-x)| = _
          rw [abs_neg]; rfl
        rw [this]
      · rfl)
    (fun s x => by
      show (if s ∈ Icc s₀ s₁ then (y.state s).rawZu ν ρ F (-x) else 0) =
        if s ∈ Icc s₀ s₁ then (y.state s).rawZu ν ρ F x else 0
      split_ifs with hs
      · show (y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * -x) - Dyn.profF ν (y.β s) (-x) =
          (y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * x) - Dyn.profF ν (y.β s) x
        rw [mul_neg, hctx.even_F _ (hctx.τ_mem s hs)]
        have : Dyn.profF ν (y.β s) (-x) = Dyn.profF ν (y.β s) x := by
          show asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) |(-x)| = _
          rw [abs_neg]; rfl
        rw [this]
      · rfl)
    hcu' hcv'
    (fun s hs x hx0 hxζ => by
      rw [hucf s hs, hvcf s hs]
      rcases eq_or_lt_of_le hs.1 with h | h
      · subst h
        obtain ⟨d1, d2, -⟩ := hin x ⟨hx0, by rw [← hzeta]; exact hxζ⟩
        exact ⟨d1, d2⟩
      · exact hdiffx s ⟨h, hs.2⟩ x)
    (fun s hs x hx0 hxζ => by
      have hsI : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
      have hτ0 : 0 < y.τ s := tau_pos hctx s ⟨hs.1, hs.2.le⟩
      obtain ⟨-, ⟨ux, uxx, hux, huxx, hus⟩, ⟨vx, vxx, hvx, hvxx, hvs⟩⟩ :=
        hraw ν hνI hctx s hs (hβ1' s hsI) (hK0 s hsI) hτ0 (hBW s hsI) x
      exact ⟨(hus.congr_of_eventuallyEq (hEu s hs x)).differentiableAt,
        (hvs.congr_of_eventuallyEq (hEv s hs x)).differentiableAt⟩)
    (fun s hs x hx0 hxζ => by
      have hsI : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
      have hτ0 : 0 < y.τ s := tau_pos hctx s ⟨hs.1, hs.2.le⟩
      obtain ⟨-, ⟨ux, uxx, hux, huxx, hus⟩, -⟩ := hraw ν hνI hctx s hs (hβ1' s hsI) (hK0 s hsI)
        hτ0 (hBW s hsI) x
      have hus' := hus.congr_of_eventuallyEq (hEu s hs x)
      have hd1 : deriv (uc s) =ᶠ[𝓝 x] ux := by
        rw [hucf s hsI]
        exact hux.mono fun z hz => hz.deriv
      have huxx' : HasDerivAt (deriv (uc s)) uxx x := huxx.congr_of_eventuallyEq hd1
      have hux0 : HasDerivAt (uc s) (ux x) x := by
        rw [hucf s hsI]; exact hux.self_of_nhds
      refine ⟨huxx'.differentiableAt, ?_⟩
      rw [hus'.deriv, huxx'.deriv, hux0.deriv, hvc s hsI x, huc s hsI x]
      have hA : Real.exp (2 * y.h s) = 1 + 2 * (y.state s).b := by
        show Real.exp (2 * y.h s) = 1 + 2 * ((Real.exp (2 * y.h s) - 1) / 2)
        ring
      have heps : (y.state s).eps ν ρ =
          (y.state s).speedE ν ρ + (1 + 2 * (y.state s).b) * famMu canonK canonK' ν (y.β s) := by
        show (y.state s).speedE ν ρ + Real.exp (2 * y.h s) * refMu ν (y.β s) = _
        rw [hA]; rfl
      rw [heps]
      simp only [refA, refMu])
    (fun s hs x hx0 hxζ => by
      have hsI : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
      have hτ0 : 0 < y.τ s := tau_pos hctx s ⟨hs.1, hs.2.le⟩
      obtain ⟨-, -, ⟨vx, vxx, hvx, hvxx, hvs⟩⟩ := hraw ν hνI hctx s hs (hβ1' s hsI) (hK0 s hsI)
        hτ0 (hBW s hsI) x
      have hvs' := hvs.congr_of_eventuallyEq (hEv s hs x)
      have hd1 : deriv (vc s) =ᶠ[𝓝 x] vx := by
        rw [hvcf s hsI]
        exact hvx.mono fun z hz => hz.deriv
      have hvxx' : HasDerivAt (deriv (vc s)) vxx x := hvxx.congr_of_eventuallyEq hd1
      have hvx0 : HasDerivAt (vc s) (vx x) x := by
        rw [hvcf s hsI]; exact hvx.self_of_nhds
      refine ⟨hvs'.differentiableAt, hvx0.differentiableAt, hvxx'.differentiableAt, ?_⟩
      rw [hvs'.deriv, hvxx'.deriv, hvx0.deriv, hvc s hsI x, huc s hsI x]
      have hA : Real.exp (2 * y.h s) = 1 + 2 * (y.state s).b := by
        show Real.exp (2 * y.h s) = 1 + 2 * ((Real.exp (2 * y.h s) - 1) / 2)
        ring
      have heps : (y.state s).eps ν ρ =
          (y.state s).speedE ν ρ + (1 + 2 * (y.state s).b) * famMu canonK canonK' ν (y.β s) := by
        show (y.state s).speedE ν ρ + Real.exp (2 * y.h s) * refMu ν (y.β s) = _
        rw [hA]; rfl
      rw [heps]
      simp only [refA])
    (fun s hs x hx0 hxζ => by
      rw [huc s hs x]
      have := hfuel s hs x ⟨hx0, by rw [← hzeta]; exact hxζ⟩
      rw [fullFuel_eq]
      exact this)
    (fun s hs => by
      rw [hvc s hs, hzeta]
      refine (hbd s hs).trans ?_
      exact mul_le_mul_of_nonneg_right (posPoly_eval_le Nbd (ha1 s hs)) (hΔ0 s hs))
    (fun x hx0 hxζ => by
      have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs01⟩
      rw [hvc s₀ hs0]
      have h := (hin x ⟨hx0, by rw [← hzeta]; exact hxζ⟩).2.2.1
      rw [refDepth_eq] at h
      refine h.trans ?_
      have hd0 := (hCF s₀ hs0).hd0 x
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (posPoly_eval_le Nin (ha1 s₀ hs0)) (hΔ0 s₀ hs0))
        (by linarith))
    (fun s hs => by
      have hsI : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
      rw [hucf s hsI, hvcf s hsI, hzeta]
      refine (htr s hs).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (posPoly_eval_le Ntr (ha1 s hsI)) (hP0 s hsI)) (hΔ0 s hsI))
    (fun x hx0 hxζ => by
      have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs01⟩
      rw [hucf s₀ hs0, hvcf s₀ hs0]
      obtain ⟨-, -, -, g1, g2⟩ := hin x ⟨hx0, by rw [← hzeta]; exact hxζ⟩
      have e1 : Real.exp (-(famA canonK canonK' ν (y.β s₀) * x ^ 2 / (2 * ν)))
          = gwNu ((y.state s₀).a ν) ν x := by
        unfold gwNu
        congr 1
        show _ = -(famA canonK canonK' ν (y.β s₀) / ν * x ^ 2) / 2
        field_simp
      have e2 : Real.exp (-(famA canonK canonK' ν (y.β s₀) * x ^ 2 / 2))
          = gw ((y.state s₀).a ν) x := by
        unfold gw
        congr 1
        show _ = -(famA canonK canonK' ν (y.β s₀) * x ^ 2) / 2
        ring
      rw [e1, e2]
      constructor
      · refine g1.trans ?_
        have h1 := posPoly_eval_le Ngi (ha1 s₀ hs0)
        have hnn : 0 ≤ famMu canonK canonK' ν (y.β s₀) * Pstar (famA canonK canonK' ν (y.β s₀)) :=
          mul_nonneg (hμ0 s₀ hs0) (hP0 s₀ hs0)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hnn) (hΔ0 s₀ hs0)
        refine le_trans (le_of_eq ?_) h2
        show Ngi.eval (refA ν (y.β s₀)) * refMu ν (y.β s₀) * Pstar (refA ν (y.β s₀))
            * (M₀.eval (refA ν (y.β s₀)) * (y.β s₀) ^ (1 - pExp ρ))
          = Ngi.eval (refA ν (y.β s₀))
            * (famMu canonK canonK' ν (y.β s₀) * Pstar (famA canonK canonK' ν (y.β s₀)))
            * (M₀.eval (refA ν (y.β s₀)) * (y.β s₀) ^ (1 - pExp ρ))
        simp only [refA, refMu]
        ring
      · refine g2.trans ?_
        exact mul_le_mul_of_nonneg_right (posPoly_eval_le Ngi (ha1 s₀ hs0)) (hΔ0 s₀ hs0))
  -- conclusions
  intro s hs
  obtain ⟨hpt, hL2, hL1, hL2ν⟩ := hres s hs
  rw [hucf s hs, hvcf s hs] at hpt
  simp only [hucf s hs, hvcf s hs] at hL2 hL1 hL2ν
  have ha0 : (0 : ℝ) ≤ famA canonK canonK' ν (y.β s) := le_trans zero_le_one (ha1 s hs)
  have hNa := hN _ ha0
  have hΔs := hΔ0 s hs
  have hPs := hP0 s hs
  have hμs := hμ0 s hs
  have eNu : ∀ x : ℝ, Real.exp (-(famA canonK canonK' ν (y.β s) * x ^ 2 / (2 * ν)))
      = gwNu ((y.state s).a ν) ν x := by
    intro x
    unfold gwNu
    congr 1
    show _ = -(famA canonK canonK' ν (y.β s) / ν * x ^ 2) / 2
    field_simp
  have eG : ∀ x : ℝ, Real.exp (-(famA canonK canonK' ν (y.β s) * x ^ 2 / 2))
      = gw ((y.state s).a ν) x := by
    intro x
    unfold gw
    congr 1
    show _ = -(famA canonK canonK' ν (y.β s) * x ^ 2) / 2
    ring
  have hζs0 : 0 ≤ cutPoint (-Kc) ((y.state s).P ν) := by rw [← hzeta]; exact hζ0 s hs
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := hpt x hx.1 (by rw [hzeta]; exact hx.2)
    rw [eNu] at p1
    rw [eG] at p2
    constructor
    · show |-(x * deriv ((y.state s).rawZu ν ρ F) x)| ≤ _
      rw [abs_neg]
      refine p1.trans ?_
      apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
      have hnn : 0 ≤ famMu canonK canonK' ν (y.β s) * Pstar (famA canonK canonK' ν (y.β s)) :=
        mul_nonneg hμs hPs
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNa hnn) hΔs
      refine le_trans h2 (le_of_eq ?_)
      show N.eval (famA canonK canonK' ν (y.β s))
            * (famMu canonK canonK' ν (y.β s) * Pstar (famA canonK canonK' ν (y.β s)))
            * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ))
          = N.eval (refA ν (y.β s)) * refMu ν (y.β s) * Pstar (refA ν (y.β s))
            * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ))
      simp only [refA, refMu]
      ring
    · show |-(x * deriv ((y.state s).rawZv ν ρ T) x)| ≤ _
      rw [abs_neg]
      refine p2.trans ?_
      have hpos : 0 ≤ 1 + x ^ 2 / gw ((y.state s).a ν) x := by
        have := gw_pos ((y.state s).a ν) x
        positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNa hΔs) hpos
  · have hint : ∫ x in Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          (Dyn.dilOp ((y.state s).rawZu ν ρ F) x ^ 2 + Dyn.dilOp ((y.state s).rawZv ν ρ T) x ^ 2) *
            gw ((y.state s).a ν) x
        = ∫ x in (0 : ℝ)..cutPoint (-Kc) ((y.state s).P ν),
          ((x * deriv ((y.state s).rawZu ν ρ F) x) ^ 2
            + (x * deriv ((y.state s).rawZv ν ρ T) x) ^ 2)
            * Real.exp (-(famA canonK canonK' ν (y.β s) * x ^ 2 / 2)) :=
      setIntegral_Icc_eq_interval hζs0 (fun x => by
        rw [eG]
        show ((-(x * deriv ((y.state s).rawZu ν ρ F) x)) ^ 2
          + (-(x * deriv ((y.state s).rawZv ν ρ T) x)) ^ 2) * _ = _
        rw [neg_sq, neg_sq])
    rw [hint, ← hzeta]
    refine hL2.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNa (Real.sqrt_nonneg _)) hΔs
  · have hint : ∫ x in Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          gwNu ((y.state s).a ν) ν x * |Dyn.dilOp ((y.state s).rawZu ν ρ F) x|
        = ∫ x in (0 : ℝ)..cutPoint (-Kc) ((y.state s).P ν),
          Real.exp (-(famA canonK canonK' ν (y.β s) * x ^ 2 / (2 * ν)))
            * |x * deriv ((y.state s).rawZu ν ρ F) x| :=
      setIntegral_Icc_eq_interval hζs0 (fun x => by
        rw [eNu]
        show _ * |-(x * deriv ((y.state s).rawZu ν ρ F) x)| = _
        rw [abs_neg])
    rw [hint, ← hzeta]
    refine hL1.trans ?_
    have hnn : 0 ≤ famMu canonK canonK' ν (y.β s) * Pstar (famA canonK canonK' ν (y.β s)) :=
      mul_nonneg hμs hPs
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNa hnn) hΔs
    refine le_trans h2 (le_of_eq ?_)
    show N.eval (famA canonK canonK' ν (y.β s))
          * (famMu canonK canonK' ν (y.β s) * Pstar (famA canonK canonK' ν (y.β s)))
          * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ))
        = N.eval (refA ν (y.β s)) * refMu ν (y.β s) * Pstar (refA ν (y.β s))
          * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ))
    simp only [refA, refMu]
    ring
  · have hint : ∫ x in Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          Dyn.dilOp ((y.state s).rawZu ν ρ F) x ^ 2 * gwNu ((y.state s).a ν) ν x
        = ∫ x in (0 : ℝ)..cutPoint (-Kc) ((y.state s).P ν),
          (x * deriv ((y.state s).rawZu ν ρ F) x) ^ 2
            * Real.exp (-(famA canonK canonK' ν (y.β s) * x ^ 2 / (2 * ν))) :=
      setIntegral_Icc_eq_interval hζs0 (fun x => by
        rw [eNu]
        show (-(x * deriv ((y.state s).rawZu ν ρ F) x)) ^ 2 * _ = _
        rw [neg_sq])
    rw [hint, ← hzeta]
    refine hL2ν.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNa (Real.sqrt_nonneg _)) hPs) hΔs

end ThermoBlowup.DynCold
