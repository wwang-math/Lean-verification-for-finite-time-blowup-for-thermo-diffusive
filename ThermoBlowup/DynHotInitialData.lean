/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Proposition `hottempv5:initialdata` (nonnegative compact initial data for the comparisons)

For a fixed even smooth physical cutoff `χ` (`χ = 1` on `|X| ≤ R`, `χ = 0` on `|X| ≥ 2R`) and a
large initial parameter, the base data

  `F₀(X) = (L/q₀)χ(X)f₀(|X|/λ₀)`,  `T₀(X) = χ(X){Θ₀ + y_{h,0}(|X|/λ₀)/q₀}`

of the constructed family are smooth, compactly supported, even and nonnegative, with
`F₀ ≤ C` and `T₀ ≤ CΘ₀`; they satisfy the initial comparisons of the hot temperature argument
(the flattened upper barrier on `X ≥ λ₀b_h`, the lower chart inequality
`v₀ ≥ −C₋δ₀(x/b_h)^{1/2}` on `[b_h, 4Ξ₀]`, the far condition on `X ≥ 4R`), and their raw
perturbations and first spatial derivatives vanish on `0 ≤ x < Ξ₀ = R/λ₀`
(`hottempv5_initialdata_holds`: the statement of the dynamic statement layer).  Moreover
`Ξ₀ ≥ 2` (`base_Xi_large`), so the cold interval and every logarithmic strip lie in the region
where the perturbations vanish, and the full scaled fuel is `𝓕₀ = χ(λ₀x)f₀ ≤ f₀`
(`base_fullFuel`), so `0 ≤ 𝓕₀ ≤ f₀` (`base_fuel_dominated`): the base fuel is reference-dominated
with `N_in = 1`.  Consequently the initial exterior fuel domination `𝓕₀ ≤ F̄` on `[b_h, R_e/λ₀]`
holds (`base_exterior_fuel`, through Corollary `hotfuelv5:initial`), and the base fuel lies
below the left barrier of the absorbing strip, `𝓕₀ ≤ C_Fβ₀e^{−σd_L}` (`base_strip_fuel`, through
the proved reference bound of Corollary `hotstripv5:referenceinitial`), i.e. `A₀ = 0`.

Ingredients: smoothness of the reference profile (`refProfile_contDiff`), the reference scalar
range `y_h ≥ −B` through `6Ξ₀` (`coldtrajv5_scalarcut_holds`), the fuel bound on the support
(`global_profile_bounds`, `far_fuel_bound`: `f ≤ Ce^{−cP}(x/2)^{μ/a}` with `(μ/a)B → 0`, which
uses `p < 1/ν`), and `e^{B/4} ≫ B` (`growth_core`).
-/
import ThermoBlowup.DynHotReserve
import ThermoBlowup.DynScalarCut
import ThermoBlowup.SteadySmooth
import ThermoBlowup.HotFuelInitialFamily
import ThermoBlowup.AssemblyHot
import ThermoBlowup.HotStripComparison

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-! ### The reference fuel far in the hot region -/

set_option maxHeartbeats 1600000 in
/-- **The reference fuel on the far hot region**: for `x ≥ 2` with `log x ≤ C_x β^p`, `p < 1/ν`,
the fuel of the constructed family is `≤ 1` for all large `β`
(`f ≤ Ce^{−cP}(x/2)^{μ/a}` and `(μ/a)β^p → 0`). -/
lemma far_fuel_bound {ρ : ℕ} {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hp : pExp ρ < ν⁻¹) (Cx : ℝ) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ x : ℝ, 2 ≤ x → Real.log x ≤ Cx * β ^ pExp ρ →
      refF canonK canonK' ν β x ≤ 1 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βs, hβs, hsm⟩ := poly_rpow_small (16 * Real.exp 7 * Cx) 2 (κ := ν⁻¹ - pExp ρ) (η := 1)
    (by linarith) one_pos
  refine ⟨max (max βZ βA) (max (max βC βs) 3), fun β hβ x hx2 hlog => ?_⟩
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβC : βC ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hβs' : βs ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hβ3 : 3 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have hβ0 : 0 < β := by linarith
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hνI
  have FA := hA β hβA ν hνI _ hy hy0
  have cf := hC β hβC ν hνI
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = famA canonK canonK' ν β := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = famMu canonK canonK' ν β := ⟨_, rfl⟩
  have ha50 : 50000 ≤ a := by rw [ha]; exact cf.ha
  have ha0 : 0 < a := by linarith
  have hμ0 : 0 < μ := by rw [hμ]; exact cf.hmu
  have hx0 : 0 < x := by linarith
  have hrF : refF canonK canonK' ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    rw [refF_eq_abs, abs_of_nonneg hx0.le]
  have h2 := FA.hotf2 x hx2
  rw [← hrF] at h2
  have h2' : refF canonK canonK' ν β x
      ≤ hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1
        * Real.exp (-(Pstar a / 25)) * (x / 2) ^ (μ / a) := by
    rw [ha, hμ]; exact h2
  obtain ⟨hA0, hA1⟩ := FA.hA
  -- `μ ≤ 16e⁷a³β^{−1/ν}`
  have hmuP : μ * Pstar a ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν) := by
    rw [hμ, ha]; exact cf.hmuP
  have hPβ : β ≤ Pstar a := by rw [ha]; exact cf.hPβ
  have hμβ : μ ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (-ν⁻¹) := by
    have h3 : μ * β ≤ μ * Pstar a := mul_le_mul_of_nonneg_left hPβ hμ0.le
    have h4 : β ^ (1 - 1 / ν) = β ^ (-ν⁻¹) * β := by
      rw [← Real.rpow_add_one hβ0.ne']
      congr 1
      rw [one_div]; ring
    rw [h4] at hmuP
    have h5 : μ * β ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (-ν⁻¹) * β := by linarith
    exact le_of_mul_le_mul_right h5 hβ0
  -- the exponent
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have ht0 : 0 ≤ μ / a := (div_pos hμ0 ha0).le
  have hβp0 : 0 < β ^ pExp ρ := Real.rpow_pos_of_pos hβ0 _
  have hexp1 : μ / a * Real.log x ≤ 1 := by
    have h6 := hsm β hβs' a ha0.le (by rw [ha]; exact cf.halog)
    have h7 : μ / a ≤ 16 * Real.exp 7 * a ^ 2 * β ^ (-ν⁻¹) := by
      rw [div_le_iff₀ ha0]
      have e : 16 * Real.exp 7 * a ^ 2 * β ^ (-ν⁻¹) * a = 16 * Real.exp 7 * a ^ 3 * β ^ (-ν⁻¹) := by
        ring
      rw [e]; exact hμβ
    have h8 : μ / a * Real.log x ≤ 16 * Real.exp 7 * a ^ 2 * β ^ (-ν⁻¹) * (Cx * β ^ pExp ρ) :=
      mul_le_mul h7 hlog hlogx (by positivity)
    have e9 : 16 * Real.exp 7 * a ^ 2 * β ^ (-ν⁻¹) * (Cx * β ^ pExp ρ)
        = 16 * Real.exp 7 * Cx * a ^ 2 * β ^ (-(ν⁻¹ - pExp ρ)) := by
      have e10 : β ^ (-ν⁻¹) * β ^ pExp ρ = β ^ (-(ν⁻¹ - pExp ρ)) := by
        rw [← Real.rpow_add hβ0]; congr 1; ring
      calc 16 * Real.exp 7 * a ^ 2 * β ^ (-ν⁻¹) * (Cx * β ^ pExp ρ)
          = 16 * Real.exp 7 * Cx * a ^ 2 * (β ^ (-ν⁻¹) * β ^ pExp ρ) := by ring
        _ = _ := by rw [e10]
    linarith
  have hpow : (x / 2) ^ (μ / a) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have h6 : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by positivity) (by linarith)
    have h7 : Real.log (x / 2) * (μ / a) ≤ Real.log x * (μ / a) :=
      mul_le_mul_of_nonneg_right h6 ht0
    linarith
  have hE1 : Real.exp (-(Pstar a / 25)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ Pstar a / 25 := by
      have := cf.hPb
      rw [← ha] at this
      positivity
    linarith
  have he3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hpow0 : 0 ≤ (x / 2) ^ (μ / a) := Real.rpow_nonneg (by positivity) _
  have hβ3' : (27 : ℝ) ≤ β ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hβ3 3
    norm_num at this
    exact this
  have hA6 : hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 ≤ 6 / 27 := by
    refine hA1.trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hβ3'
  have h10 : hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1
      * Real.exp (-(Pstar a / 25)) * (x / 2) ^ (μ / a) ≤ 6 / 27 * 1 * 3 :=
    mul_le_mul (mul_le_mul hA6 hE1 (Real.exp_pos _).le (by norm_num)) (hpow.trans he3) hpow0
      (by norm_num)
  linarith

/-! ### The flattening -/

/-- A hot flattening satisfies `4R ≤ ℓ(X) ≤ 6R` for `X ≥ 4R`. -/
lemma hotFlattening_range {R : ℝ} (hR : 0 < R) {ell : ℝ → ℝ} (hell : IsHotFlattening R ell)
    {X : ℝ} (hX : 4 * R ≤ X) : 4 * R ≤ ell X ∧ ell X ≤ 6 * R := by
  obtain ⟨hsm, hid, hconst, hder, -⟩ := hell
  have hdiff : Differentiable ℝ ell := hsm.differentiable (by simp)
  have hmono : MonotoneOn ell (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    intro x hx
    rw [interior_Ici] at hx
    exact (hder x (le_of_lt hx)).1
  have h4 : ell (4 * R) = 4 * R := hid _ ⟨by positivity, le_rfl⟩
  have h8 : ell (8 * R) = 6 * R := hconst _ le_rfl
  have hX0 : (0 : ℝ) ≤ X := by linarith
  constructor
  · rw [← h4]
    exact hmono (show (4 * R) ∈ Ici (0 : ℝ) from by simp; positivity) hX0 hX
  · rcases le_total X (8 * R) with h | h
    · rw [← h8]
      exact hmono hX0 (show (8 * R) ∈ Ici (0 : ℝ) from by simp; positivity) h
    · rw [hconst X h]

/-! ### The base data: algebra -/

/-- The reference fuel profile is even. -/
lemma profF_abs (ν β z : ℝ) : Dyn.profF ν β |z| = Dyn.profF ν β z := by
  show asmF canonK canonK' β ν (mZero canonK canonK' β ν) |(|z|)| = _
  rw [abs_abs]; rfl

/-- The reference thermal profile is even. -/
lemma profW_abs (ν β z : ℝ) : profW ν β |z| = profW ν β z := by
  show asmW canonK canonK' β ν (mZero canonK canonK' β ν) |(|z|)| = _
  rw [abs_abs]; rfl

/-- The raw fuel perturbation of the base datum: `u₀ = (χ(λ₀x) − 1)f₀`. -/
lemma base_rawZu {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {β₀ K₀ h₀ : ℝ} (hν : ν ≠ 0)
    (hq : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q ≠ 0) (x : ℝ) :
    (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZu ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X) x
      = (χ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x) - 1) * Dyn.profF ν β₀ x := by
  have hlam : 0 < (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ := Real.exp_pos _
  have hev : Dyn.profF ν β₀ (|(⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) = Dyn.profF ν β₀ x := by
    rw [abs_mul, abs_of_pos hlam, mul_div_cancel_left₀ _ hlam.ne', profF_abs]
  show (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q * ν * ((ν⁻¹ / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) * χ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x)
      * Dyn.profF ν β₀ (|(⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ)) - Dyn.profF ν β₀ x = _
  rw [hev]
  field_simp

/-- The raw temperature perturbation of the base datum: `v₀ = (χ(λ₀x) − 1)(q₀Θ₀ + y_h)`. -/
lemma base_rawZv {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {β₀ K₀ h₀ : ℝ}
    (hq : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q ≠ 0) (x : ℝ) :
    (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZv ν ρ (fun _ X => baseT0Fn ν ρ χ β₀ K₀ h₀ X) x
      = (χ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x) - 1) * ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x) := by
  have hlam : 0 < (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ := Real.exp_pos _
  have hev : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν (|(⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) = (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x := by
    rw [abs_mul, abs_of_pos hlam, mul_div_cancel_left₀ _ hlam.ne']
    show profW ν β₀ |x| - (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Wh = profW ν β₀ x - (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Wh
    rw [profW_abs]
  show (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q * (χ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x) * ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ
      + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν (|(⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) - (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ)
      - profW ν β₀ x + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Wh = _
  rw [hev, show (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x = profW ν β₀ x - (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Wh from rfl]
  field_simp
  ring

/-- **The raw perturbations of the base data and their first derivatives vanish on
`0 ≤ x < Ξ₀ = R/λ₀`** (where the cutoff equals one). -/
lemma base_raw_vanish {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {β₀ K₀ h₀ R : ℝ} (hν : ν ≠ 0)
    (hq : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q ≠ 0) (hχ1 : ∀ X, |X| ≤ R → χ X = 1) {x : ℝ}
    (hx : x ∈ Ico 0 ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R)) :
    (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZu ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X) x = 0 ∧
    (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZv ν ρ (fun _ X => baseT0Fn ν ρ χ β₀ K₀ h₀ X) x = 0 ∧
    deriv ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZu ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X)) x = 0 ∧
    deriv ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZv ν ρ (fun _ X => baseT0Fn ν ρ χ β₀ K₀ h₀ X)) x = 0 := by
  have hlam : 0 < (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ := Real.exp_pos _
  have hxR : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x < R := by
    have h1 : x < R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ := hx.2
    rw [lt_div_iff₀ hlam] at h1
    linarith
  have hnear : ∀ᶠ z in 𝓝 x, χ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * z) = 1 := by
    have hopen : IsOpen {z : ℝ | |(⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * z| < R} :=
      isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const
    have hmem : x ∈ {z : ℝ | |(⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * z| < R} := by
      show |(⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x| < R
      rw [abs_of_nonneg (mul_nonneg hlam.le hx.1)]
      exact hxR
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact hχ1 _ (le_of_lt hz)
  have hu : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZu ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hnear] with z hz
    rw [base_rawZu hν hq, hz]; ring
  have hv : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZv ν ρ (fun _ X => baseT0Fn ν ρ χ β₀ K₀ h₀ X) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hnear] with z hz
    rw [base_rawZv hq, hz]; ring
  refine ⟨hu.self_of_nhds, hv.self_of_nhds, ?_, ?_⟩
  · rw [hu.deriv_eq]; simp
  · rw [hv.deriv_eq]; simp

/-- **The base data are admissible** (smooth, compactly supported, even, nonnegative), given the
smoothness and positivity of the reference profile and the reference scalar range `y_h ≥ −B`
on the support. -/
lemma base_admissible {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {β₀ K₀ h₀ R : ℝ} (hν : 0 < ν)
    (hR : 0 < R) (hχ : IsPhysCutoff R χ) (hq : 0 < (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q)
    (hsmF : ContDiff ℝ ∞ (Dyn.profF ν β₀)) (hsmW : ContDiff ℝ ∞ (profW ν β₀))
    (hposF : ∀ z, 0 < Dyn.profF ν β₀ z)
    (hbr : ∀ x ∈ Icc 0 (2 * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R), 0 ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) :
    IsAdmissibleDatum (baseF0 ν ρ χ β₀ K₀ h₀) ∧ IsAdmissibleDatum (baseT0Fn ν ρ χ β₀ K₀ h₀) := by
  obtain ⟨hχs, hχe, hχ01, hχ1, hχ0⟩ := hχ
  have hlam : 0 < (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ := Real.exp_pos _
  have hFeq : baseF0 ν ρ χ β₀ K₀ h₀ = fun X => (ν⁻¹ / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) * χ X
      * Dyn.profF ν β₀ (X / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) := by
    funext X
    show (ν⁻¹ / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) * χ X * Dyn.profF ν β₀ (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) = _
    have : |X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ = |X / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ| := by rw [abs_div, abs_of_pos hlam]
    rw [this, profF_abs]
  have hTeq : baseT0Fn ν ρ χ β₀ K₀ h₀ = fun X => χ X * ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ
      + (profW ν β₀ (X / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) - (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Wh) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) := by
    funext X
    show χ X * ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (profW ν β₀ (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) - (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Wh) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) = _
    have : |X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ = |X / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ| := by rw [abs_div, abs_of_pos hlam]
    rw [this, profW_abs]
  have hsupp : ∀ (g : ℝ → ℝ), (∀ X, χ X = 0 → g X = 0) → HasCompactSupport g := by
    intro g hg
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun X hX => ?_
    apply hg
    apply hχ0
    by_contra hneg
    push Not at hneg
    exact hX ⟨by linarith [(abs_lt.mp hneg).1], by linarith [(abs_lt.mp hneg).2]⟩
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hFeq]
      exact (contDiff_const.mul hχs).mul (hsmF.comp (contDiff_id.div_const _))
    · exact hsupp _ fun X h0 => by
        show (ν⁻¹ / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) * χ X * Dyn.profF ν β₀ (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) = 0
        rw [h0]; ring
    · intro X
      show (ν⁻¹ / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) * χ (-X) * Dyn.profF ν β₀ (|-X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ)
        = (ν⁻¹ / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) * χ X * Dyn.profF ν β₀ (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ)
      rw [hχe, abs_neg]
    · intro X
      show 0 ≤ (ν⁻¹ / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) * χ X * Dyn.profF ν β₀ (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ)
      have h1 := (hχ01 X).1
      have h2 := (hposF (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ)).le
      have h3 : 0 ≤ ν⁻¹ / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q := by positivity
      positivity
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hTeq]
      exact hχs.mul (contDiff_const.add
        (((hsmW.comp (contDiff_id.div_const _)).sub contDiff_const).div_const _))
    · exact hsupp _ fun X h0 => by
        show χ X * ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) = 0
        rw [h0]; ring
    · intro X
      show χ (-X) * ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν (|-X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q)
        = χ X * ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q)
      rw [hχe, abs_neg]
    · intro X
      show 0 ≤ χ X * ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q)
      rcases le_or_gt (2 * R) |X| with h | h
      · rw [hχ0 X h]; simp
      · apply mul_nonneg (hχ01 X).1
        apply hbr
        refine ⟨by positivity, ?_⟩
        show |X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ ≤ 2 * (R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ)
        rw [div_le_iff₀ hlam]
        have e : 2 * (R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ = 2 * R := by field_simp
        linarith

/-! ### The growth of `e^{B/4}` against polynomial factors -/

/-- `2ρB ≤ δ√(Ξ/2)` once `B` is large, when `δ ≥ c/β`, `Ξ ≥ (R/3)e^{B/2}/β²` and `β ≤ C₁B`. -/
lemma growth_core {ρr B β δ Xi R cδ C₁ : ℝ} (hρ : 0 < ρr) (hB : 0 < B) (hβ : 1 ≤ β) (hR : 0 < R)
    (hcδ : 0 < cδ) (hδ : cδ / β ≤ δ)
    (hXi : R / 3 * Real.exp (B / 2) / β ^ 2 ≤ Xi) (hβB : β ≤ C₁ * B)
    (hBbig : 15482880 * ρr ^ 2 * C₁ ^ 4 / (cδ ^ 2 * R) ≤ B) :
    2 * ρr * B ≤ δ * √(Xi / 2) := by
  have hβ0 : 0 < β := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hexp : (B / 2) ^ 7 / 5040 ≤ Real.exp (B / 2) := by
    have h := Real.pow_div_factorial_le_exp (x := B / 2) (by positivity) 7
    have e : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
    rwa [e] at h
  have hXi0 : 0 ≤ Xi / 2 := by
    have : 0 ≤ R / 3 * Real.exp (B / 2) / β ^ 2 := by positivity
    linarith
  have key : (2 * ρr * B / δ) ^ 2 ≤ Xi / 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h1 : cδ ^ 2 / β ^ 2 ≤ δ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hδ 2
      rwa [div_pow] at this
    have h2 : R / 6 * ((B / 2) ^ 7 / 5040) / β ^ 2 ≤ Xi / 2 := by
      have h3 : R / 6 * ((B / 2) ^ 7 / 5040) / β ^ 2 ≤ R / 6 * Real.exp (B / 2) / β ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      have e : R / 6 * Real.exp (B / 2) / β ^ 2 = (R / 3 * Real.exp (B / 2) / β ^ 2) / 2 := by
        ring
      linarith
    have h3 : R / 6 * ((B / 2) ^ 7 / 5040) / β ^ 2 * (cδ ^ 2 / β ^ 2) ≤ Xi / 2 * δ ^ 2 :=
      mul_le_mul h2 h1 (by positivity) hXi0
    have h4 : β ^ 4 ≤ (C₁ * B) ^ 4 := pow_le_pow_left₀ hβ0.le hβB 4
    have h5 : (2 * ρr * B) ^ 2 ≤ R / 6 * ((B / 2) ^ 7 / 5040) / β ^ 2 * (cδ ^ 2 / β ^ 2) := by
      have e : R / 6 * ((B / 2) ^ 7 / 5040) / β ^ 2 * (cδ ^ 2 / β ^ 2)
          = R * cδ ^ 2 * B ^ 7 / (3870720 * β ^ 4) := by
        field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      have h6 : 15482880 * ρr ^ 2 * C₁ ^ 4 ≤ B * (cδ ^ 2 * R) := by
        rwa [div_le_iff₀ (by positivity)] at hBbig
      have h7 : (2 * ρr * B) ^ 2 * (3870720 * β ^ 4)
          ≤ (2 * ρr * B) ^ 2 * (3870720 * (C₁ * B) ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by norm_num)) (sq_nonneg _)
      have h8 : (2 * ρr * B) ^ 2 * (3870720 * (C₁ * B) ^ 4)
          = 15482880 * ρr ^ 2 * C₁ ^ 4 * B ^ 6 := by ring
      have h9 : 15482880 * ρr ^ 2 * C₁ ^ 4 * B ^ 6 ≤ B * (cδ ^ 2 * R) * B ^ 6 :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
      have h10 : B * (cδ ^ 2 * R) * B ^ 6 = R * cδ ^ 2 * B ^ 7 := by ring
      linarith
    linarith
  have h11 : 2 * ρr * B / δ ≤ √(Xi / 2) := (Real.le_sqrt (by positivity) hXi0).mpr key
  rw [div_le_iff₀ hδ0] at h11
  linarith

/-! ### Proposition `hottempv5:initialdata` -/

set_option maxHeartbeats 12800000 in
/-- **Proposition `hottempv5:initialdata` for the constructed family** (nonnegative compact
initial data for the comparisons): the statement `hottempv5_initialdata_statement` of the
dynamic statement layer holds.  For a fixed even smooth physical cutoff `χ` (`χ = 1` on
`|X| ≤ R`, `χ = 0` on `|X| ≥ 2R`), every sufficiently large `β₀`, `K₀ ∈ [K₋, K₊]` and
`|h₀| ≤ N_h(a₀)Δ₀`, the base data `F₀ = (L/q₀)χ f₀(|X|/λ₀)`, `T₀ = χ(Θ₀ + y_{h,0}(|X|/λ₀)/q₀)`
are smooth, compactly supported, even and nonnegative, `F₀ ≤ C`, `T₀ ≤ CΘ₀`, `T₀` lies below the
flattened upper barrier on `X ≥ λ₀b_h` (and below `(1/2)(1 − 1/ρ)Θ₀` on `X ≥ 4R`), the raw
temperature perturbation satisfies the lower chart inequality `v₀ ≥ −C₋δ₀(x/b_h)^{1/2}` on
`[b_h, 4Ξ₀]`, and the raw perturbations and their first derivatives vanish on `0 ≤ x < Ξ₀`. -/
theorem hottempv5_initialdata_holds {ν : ℝ} {ρ : ℕ} {Kminus Kplus R : ℝ} {χ : ℝ → ℝ} :
    hottempv5_initialdata_statement ν ρ Kminus Kplus R χ := by
  intro hν1 hν2 hρ hp hKm hKmp hR hχ M₀ Nh Nδ Kh Cminus hKh hCm
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hp0 : 0 < pExp ρ := by linarith
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  obtain ⟨hχs, hχe, hχ01, hχ1, hχ0⟩ := id hχ
  -- constants of the chart scale
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = (1 / ((ρ : ℝ) * Kminus)) ^ pExp ρ := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; exact Real.rpow_pos_of_pos (by positivity) _
  have hc₂0 : 0 < c₂ := by rw [hc₂]; exact Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨Cx, hCx⟩ : ∃ Cx : ℝ, Cx = |Real.log (2 * R)| + 1 + c₂ := ⟨_, rfl⟩
  obtain ⟨cδ, hcδ⟩ : ∃ cδ : ℝ, cδ = Nδ.coeff 0 * M₀.coeff 0 := ⟨_, rfl⟩
  have hcδ0 : 0 < cδ := by rw [hcδ]; exact mul_pos Nδ.pos_zero M₀.pos_zero
  -- thresholds
  obtain ⟨βsm, hsm⟩ := refProfile_contDiff canonColdFamily
  obtain ⟨βsc, hβsc1, hsc⟩ := coldtrajv5_scalarcut_holds hν1 hν2 hρ hp hKm hKmp M₀ Nh R 6 hR
    (by norm_num)
  obtain ⟨CG, hCG, βG, hG⟩ := global_profile_bounds canonColdFamily
  obtain ⟨βC, hfacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βff, hff⟩ := far_fuel_bound (ρ := ρ) hν1 hν2.le hp Cx
  obtain ⟨β6, hβ6, h6⟩ := posPoly_prod_small Nh M₀ 0 1 zero_le_one (κ := pExp ρ - 1) (η := 1)
    (by linarith) one_pos
  obtain ⟨β7, hβ7, h7⟩ := poly_rpow_small 14 0 (κ := pExp ρ) (η := c₁) hp0 hc₁0
  obtain ⟨β9, h9⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (CG + 3) 1 (one_pos : (0 : ℝ) < 1))
  obtain ⟨β10, h10⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((6 + 2 * |Real.log (R / 2)|) / c₁) 1 hp0)
  obtain ⟨β11, h11⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (Kh + 2) 1 (one_pos : (0 : ℝ) < 1))
  obtain ⟨β12, hβ12⟩ : ∃ β12 : ℝ,
      β12 = 15482880 * (ρ : ℝ) ^ 2 * (1 / c₁) ^ 4 / (cδ ^ 2 * R) / c₁ := ⟨_, rfl⟩
  refine ⟨max (6 * Kplus) 2, max βsm (max βsc (max βG (max βC (max βff (max β6 (max β7 (max β9 (max β10 (max β11 (max β12 (3))))))))))), by positivity, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
  intro ell hell β₀ K₀ h₀ hβ hK1 hK2 hh
  have hb0 : βsm ≤ β₀ := le_trans (le_max_left _ _) hβ
  have hb1 : βsc ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hb2 : βG ≤ β₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hb3 : βC ≤ β₀ := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hb4 : βff ≤ β₀ := le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hb5 : β6 ≤ β₀ := le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hb6 : β7 ≤ β₀ := le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hb7 : β9 ≤ β₀ := le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hb8 : β10 ≤ β₀ := le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hb9 : β11 ≤ β₀ := le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hb10 : β12 ≤ β₀ := le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hb11 : 3 ≤ β₀ := le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hβ
    -- the reference facts
  have cf := hfacts β₀ hb3 ν hνI
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = famA canonK canonK' ν β₀ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Pstar (famA canonK canonK' ν β₀) := ⟨_, rfl⟩
  have hrefA : refA ν β₀ = a := by rw [ha]; rfl
  have ha50 : 50000 ≤ a := by rw [ha]; exact cf.ha
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hβ1 : 1 < β₀ := cf.hβ
  have hβ0 : 0 < β₀ := by linarith
  have hP8 : 10 ^ 8 ≤ P := by rw [hP]; exact cf.hPb
  have hP0 : 0 < P := by linarith
  have hPβ : β₀ ≤ P := by rw [hP]; exact cf.hPβ
  have halog : a ≤ 3 * Real.log β₀ := by rw [ha]; exact cf.halog
  have hloga : Real.log β₀ ≤ a := by rw [ha]; exact cf.hloga
  have hlogP : Real.log P ≤ a := by rw [hP, ha]; exact cf.hlogP
  have hlogβ : (10 : ℝ) ^ 6 ≤ Real.log β₀ := cf.hlogβ
  have hW := cf.hW
  have hK0 : 0 < K₀ := by linarith
  have hΔdef : deltaScale M₀ ρ a β₀ = M₀.eval a * β₀ ^ (1 - pExp ρ) := rfl
  have hR0 : 0 < β₀ ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
  have hΔ0 : 0 ≤ deltaScale M₀ ρ a β₀ := by
    rw [hΔdef]; exact mul_nonneg (M₀.eval_nonneg ha0) hR0.le
  rw [hrefA] at hh
  have hh1 : |h₀| ≤ 1 := by
    refine hh.trans ?_
    have := h6 β₀ hb5 a ha1 halog
    rw [hΔdef, show (1 - pExp ρ) = -(pExp ρ - 1) by ring]
    have e : Nh.eval a * M₀.eval a * (1 * a ^ 0) * β₀ ^ (-(pExp ρ - 1))
        = Nh.eval a * (M₀.eval a * β₀ ^ (-(pExp ρ - 1))) := by ring
    rw [← e]; exact this
  -- the chart scalars
  obtain ⟨hΘ0, hqΘ', hΘB⟩ := theta_facts hρ hβ0 hK0
  have hq0 : 0 < (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q := div_pos hβ0 hK0
  have hlam0 : 0 < (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ := Real.exp_pos _
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = chartB ρ β₀ K₀ := ⟨_, rfl⟩
  have hqΘ : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ = ρ * B := by
    show β₀ / K₀ * (β₀ / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1)) = _
    rw [hBdef, hqΘ', ← hΘB, mul_assoc, Real.rpow_sub_one hΘ0.ne']
    field_simp
  have hΘpos : 0 < (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ := hΘ0
  have hβp0 : 0 < β₀ ^ pExp ρ := Real.rpow_pos_of_pos hβ0 _
  have hβp1 : β₀ ≤ β₀ ^ pExp ρ := Real.self_le_rpow_of_one_le hβ1.le hp1.le
  have hBlow : c₁ * β₀ ^ pExp ρ ≤ B := by
    rw [hBdef, hc₁, ← Real.mul_rpow (by positivity) hβ0.le]
    unfold chartB
    apply Real.rpow_le_rpow (by positivity) _ hp0.le
    rw [one_div, inv_mul_eq_div]
    apply div_le_div_of_nonneg_left hβ0.le (by positivity)
    exact mul_le_mul_of_nonneg_left hK2 hρ0.le
  have hBup : B ≤ c₂ * β₀ ^ pExp ρ := by
    rw [hBdef, hc₂, ← Real.mul_rpow (by positivity) hβ0.le]
    unfold chartB
    apply Real.rpow_le_rpow (by positivity) _ hp0.le
    rw [one_div, inv_mul_eq_div]
    apply div_le_div_of_nonneg_left hβ0.le (by positivity)
    exact mul_le_mul_of_nonneg_left hK1 hρ0.le
  have hB14 : 14 ≤ B := by
    have h := h7 β₀ hb6 a ha0 halog
    rw [pow_zero, mul_one, Real.rpow_neg hβ0.le, ← div_eq_mul_inv, div_le_iff₀ hβp0] at h
    linarith
  have hB0 : 0 < B := by linarith
  -- the reference scalar
  have hyh7 : ∀ z : ℝ, (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν z ≤ 7 := by
    intro z
    have h1 := cf.hd0 z
    have h2 := (abs_le.mp hW).2
    have h3 := (abs_le.mp hh1).1
    show refW canonK canonK' ν β₀ z - (calW β₀ + 2 * h₀) ≤ 7
    linarith
  have hscal : ∀ x ∈ Icc 0 (6 * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R), -B ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x := by
    intro x hx
    have := hsc (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState) hb1 hK1 hK2 (by
      show |h₀| ≤ Nh.eval (refA ν β₀) * deltaScale M₀ ρ (refA ν β₀) β₀
      rw [hrefA]; exact hh) x hx
    rw [hBdef]; exact this
  have hBq : B / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q = (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ / ρ := by
    rw [div_eq_div_iff hq0.ne' hρ0.ne']
    linarith
  have hbr : ∀ x ∈ Icc 0 (6 * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R), 0 ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q := by
    intro x hx
    have h1 := hscal x hx
    have h2 : -B / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q := div_le_div_of_nonneg_right h1 hq0.le
    have h3 : -B / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q = -((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ / ρ) := by rw [neg_div, hBq]
    have h4 : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ / ρ ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ := div_le_self hΘpos.le (by linarith)
    linarith
  have hXi0 : 0 ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R := div_nonneg hR.le hlam0.le
  have hposF : ∀ z, 0 < Dyn.profF ν β₀ z := by
    intro z
    have := (hG β₀ hb2 ν hνI |z| (abs_nonneg z)).1
    rw [← profF_abs]; exact this
  have hsmF : ContDiff ℝ ∞ (Dyn.profF ν β₀) := (hsm β₀ hb0 ν hνI).1
  have hsmW : ContDiff ℝ ∞ (profW ν β₀) := (hsm β₀ hb0 ν hνI).2.2.1
  -- `calW`
  have hll : 0 ≤ Real.log (Real.log β₀) := Real.log_nonneg (by linarith)
  have hll2 : Real.log (Real.log β₀) ≤ Real.log β₀ :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcalW0 : 0 ≤ calW β₀ := by unfold calW; linarith
  have hcalW4 : calW β₀ ≤ 4 * a := by unfold calW; linarith
  -- `λ₀ ≤ R/2`
  have hlamR : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ ≤ R / 2 := by
    have h := h10 β₀ hb8 a ha0 halog
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc₁0] at h
    have h1 : (4 * a + 2 + 2 * |Real.log (R / 2)|) ≤ (6 + 2 * |Real.log (R / 2)|) * a := by
      have := mul_nonneg (abs_nonneg (Real.log (R / 2))) (by linarith : (0 : ℝ) ≤ a - 1)
      linarith
    have h2 : (calW β₀ - B) / 2 + h₀ ≤ Real.log (R / 2) := by
      have h3 := (abs_le.mp hh1).2
      have h4 := neg_abs_le (Real.log (R / 2))
      linarith
    have h5 := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (by positivity)] at h5
    show Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h₀) ≤ R / 2
    rw [← hBdef]
    exact h5
  have hXi2 : 2 ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R := by
    show 2 ≤ R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ
    rw [le_div_iff₀ hlam0]
    linarith
  -- the hot cut
  have hc0 := innerC0_bounds
  have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  obtain ⟨bh, hbh⟩ : ∃ bh : ℝ, bh = cutPoint Kh P := ⟨_, rfl⟩
  have hbh0 : 0 < bh := by
    rw [hbh]; unfold cutPoint
    have h1 : -1 ≤ (Kh * Real.log P - innerC0) / P := by
      rw [le_div_iff₀ hP0]
      have : 0 ≤ Kh * Real.log P := mul_nonneg hKh.le hlogP0
      linarith
    have : (-1 : ℝ) < (Kh * Real.log P - innerC0) / P := by
      rw [lt_div_iff₀ hP0]
      have : 0 ≤ Kh * Real.log P := mul_nonneg hKh.le hlogP0
      linarith
    linarith
  have hbh2 : bh ≤ 2 := by
    rw [hbh]; unfold cutPoint
    have h := h11 β₀ hb9 a ha0 halog
    rw [pow_one, Real.rpow_one] at h
    have h1 : (Kh * Real.log P - innerC0) / P ≤ 1 := by
      rw [div_le_one hP0]
      have h2 : Kh * Real.log P ≤ Kh * a := mul_le_mul_of_nonneg_left hlogP hKh.le
      linarith
    linarith
  -- the envelope `δ₀`
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : ℝ, δ₀ = Nδ.eval a * deltaScale M₀ ρ a β₀ := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ₀ := by rw [hδ₀]; exact mul_nonneg (Nδ.eval_nonneg ha0) hΔ0
  have hδlow : cδ / β₀ ≤ δ₀ := by
    rw [hδ₀, hΔdef, hcδ]
    have h1 : β₀ ^ (-1 : ℝ) ≤ β₀ ^ (1 - pExp ρ) :=
      Real.rpow_le_rpow_of_exponent_le hβ1.le (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 := Nδ.eval_ge_const ha0
    have h3 := M₀.eval_ge_const ha0
    have h4 : Nδ.coeff 0 * M₀.coeff 0 ≤ Nδ.eval a * M₀.eval a :=
      mul_le_mul h2 h3 M₀.pos_zero.le (Nδ.eval_nonneg ha0)
    have h5 : Nδ.coeff 0 * M₀.coeff 0 * β₀⁻¹ ≤ Nδ.eval a * M₀.eval a * β₀ ^ (1 - pExp ρ) :=
      mul_le_mul h4 h1 (by positivity) (mul_nonneg (Nδ.eval_nonneg ha0) (M₀.eval_nonneg ha0))
    rw [div_eq_mul_inv]
    linarith
  -- the growth
  have hgrow : 2 * (ρ : ℝ) * B ≤ δ₀ * √((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R / 2) := by
    refine growth_core (C₁ := 1 / c₁) hρ0 hB0 hβ1.le hR hcδ0 hδlow ?_ ?_ ?_
    · -- `Ξ ≥ (R/3)e^{B/2}/β²`
      show R / 3 * Real.exp (B / 2) / β₀ ^ 2 ≤ R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ
      rw [div_le_div_iff₀ (by positivity) hlam0]
      have hlam : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ = Real.exp ((calW β₀ - B) / 2 + h₀) := by rw [hBdef]; rfl
      have h1 : Real.exp (B / 2) * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ = Real.exp (calW β₀ / 2 + h₀) := by
        rw [hlam, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (calW β₀ / 2 + h₀) ≤ 3 * β₀ ^ 2 := by
        have h3 : calW β₀ / 2 + h₀ ≤ 2 * Real.log β₀ + 1 := by
          have := (abs_le.mp hh1).2
          unfold calW; linarith
        have h4 := Real.exp_le_exp.mpr h3
        have e2 : Real.exp (2 * Real.log β₀ + 1) = β₀ * β₀ * Real.exp 1 := by
          rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hβ0]
        rw [e2] at h4
        have h5 : Real.exp 1 ≤ 3 := by
          have := Real.exp_one_lt_d9; linarith
        have h6 : β₀ * β₀ * Real.exp 1 ≤ β₀ * β₀ * 3 :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        have e3 : 3 * β₀ ^ 2 = β₀ * β₀ * 3 := by ring
        linarith
      have e : R / 3 * Real.exp (B / 2) * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ = R / 3 * (Real.exp (B / 2) * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) := by
        ring
      rw [e, h1]
      have h7 : R / 3 * Real.exp (calW β₀ / 2 + h₀) ≤ R / 3 * (3 * β₀ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · -- `β ≤ B/c₁`
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₁0]
      have := mul_le_mul_of_nonneg_left hβp1 hc₁0.le
      linarith
    · have h1 : β12 * c₁ ≤ β₀ * c₁ := mul_le_mul_of_nonneg_right hb10 hc₁0.le
      have h2 : β12 * c₁ = 15482880 * (ρ : ℝ) ^ 2 * (1 / c₁) ^ 4 / (cδ ^ 2 * R) := by
        rw [hβ12]; field_simp
      have h3 := mul_le_mul_of_nonneg_left hβp1 hc₁0.le
      linarith
  -- the base data
  have hadm := base_admissible (ν := ν) (ρ := ρ) (χ := χ) (β₀ := β₀) (K₀ := K₀) (h₀ := h₀) hν0 hR
    hχ hq0 hsmF hsmW hposF (fun x hx => hbr x ⟨hx.1, by linarith [hx.2]⟩)
  -- the conclusions
  show IsAdmissibleDatum (baseF0 ν ρ χ β₀ K₀ h₀) ∧ IsAdmissibleDatum (baseT0Fn ν ρ χ β₀ K₀ h₀) ∧
    (∀ X : ℝ, baseF0 ν ρ χ β₀ K₀ h₀ X ≤ max (6 * Kplus) 2 ∧
      baseT0Fn ν ρ χ β₀ K₀ h₀ X ≤ max (6 * Kplus) 2 * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ) ∧
    (∀ X ≥ 4 * R, baseT0Fn ν ρ χ β₀ K₀ h₀ X ≤ (1 / 2) * (1 - 1 / (ρ : ℝ)) * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ) ∧
    (∀ X ≥ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * cutPoint Kh ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).P ν),
      baseT0Fn ν ρ χ β₀ K₀ h₀ X ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν (ell X / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ)
        + Nδ.eval ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).a ν) * deltaScale M₀ ρ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).a ν) β₀
          * (2 - √(cutPoint Kh ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).P ν) / (ell X / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ)))) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) ∧
    (∀ x ∈ Icc (cutPoint Kh ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).P ν)) (4 * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R),
      -(Cminus * (Nδ.eval ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).a ν) * deltaScale M₀ ρ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).a ν) β₀)
          * √(x / cutPoint Kh ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).P ν)))
        ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZv ν ρ (fun _ X => baseT0Fn ν ρ χ β₀ K₀ h₀ X) x) ∧
    (∀ x ∈ Ico 0 ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R),
      (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZu ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X) x = 0 ∧
      (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZv ν ρ (fun _ X => baseT0Fn ν ρ χ β₀ K₀ h₀ X) x = 0 ∧
      deriv ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZu ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X)) x = 0 ∧
      deriv ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).rawZv ν ρ (fun _ X => baseT0Fn ν ρ χ β₀ K₀ h₀ X)) x = 0)
  have hsa : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).a ν = a := by rw [ha]; rfl
  have hsP : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).P ν = P := by rw [hP]; rfl
  rw [hsa, hsP, ← hbh, ← hδ₀]
  have hTeq : ∀ X, baseT0Fn ν ρ χ β₀ K₀ h₀ X = χ X * ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) :=
    fun X => rfl
  have hT0zero : ∀ X, 2 * R ≤ |X| → baseT0Fn ν ρ χ β₀ K₀ h₀ X = 0 := by
    intro X hX
    rw [hTeq, hχ0 X hX]; ring
  refine ⟨hadm.1, hadm.2, fun X => ⟨?_, ?_⟩, fun X hX => ?_, fun X hX => ?_, fun x hx => ?_,
    fun x hx => base_raw_vanish hν0.ne' hq0.ne' hχ1 hx⟩
  · -- the fuel cap
    refine le_trans ?_ (le_max_left _ _)
    show (ν⁻¹ / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) * χ X * Dyn.profF ν β₀ (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) ≤ 6 * Kplus
    rcases le_or_gt (2 * R) |X| with hX | hX
    · rw [hχ0 X hX]; simp; positivity
    · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = |X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ := ⟨_, rfl⟩
      rw [← hx]
      have hx0 : 0 ≤ x := by rw [hx]; positivity
      have hf3 : Dyn.profF ν β₀ x ≤ 3 * β₀ := by
        rcases le_or_gt x 2 with h2 | h2
        · have h3 := (hG β₀ hb2 ν hνI x hx0).2.1
          have h4 := h9 β₀ hb7 a ha0 halog
          rw [pow_one, Real.rpow_one] at h4
          have h5 : refF canonK canonK' ν β₀ x ≤ 2 * β₀ + CG * a + (1 + x) := by
            rw [ha]; exact h3
          have h6 : CG * a + 3 ≤ (CG + 3) * a := by linarith
          show refF canonK canonK' ν β₀ x ≤ 3 * β₀
          linarith
        · have hxlam : x * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ < 2 * R := by
            rw [hx, div_mul_cancel₀ _ hlam0.ne']; exact hX
          have hlogx : Real.log x ≤ Cx * β₀ ^ pExp ρ := by
            have hx' : x < 2 * R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ := by rwa [lt_div_iff₀ hlam0]
            have h3 : Real.log x ≤ Real.log (2 * R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) :=
              Real.log_le_log (by linarith) hx'.le
            rw [Real.log_div (by positivity) hlam0.ne'] at h3
            have hlam : Real.log ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) = (calW β₀ - B) / 2 + h₀ := by
              rw [hBdef]; exact Real.log_exp _
            rw [hlam] at h3
            have h4 := (abs_le.mp hh1).1
            have h5 := le_abs_self (Real.log (2 * R))
            have h6 : (1 : ℝ) ≤ β₀ ^ pExp ρ := hβ1.le.trans hβp1
            have h7 : 0 ≤ |Real.log (2 * R)| + 1 := by positivity
            have h8 : |Real.log (2 * R)| + 1 ≤ (|Real.log (2 * R)| + 1) * β₀ ^ pExp ρ :=
              le_mul_of_one_le_right h7 h6
            rw [hCx]
            have h9 := mul_pos hc₂0 hβp0
            linarith
          have := hff β₀ hb4 x h2.le hlogx
          show refF canonK canonK' ν β₀ x ≤ 3 * β₀
          linarith
      have hχX := hχ01 X
      have hqe : ν⁻¹ / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q = K₀ / (ν * β₀) := by
        show ν⁻¹ / (β₀ / K₀) = _
        field_simp
      rw [hqe]
      have h7 : K₀ / (ν * β₀) * χ X * Dyn.profF ν β₀ x ≤ K₀ / (ν * β₀) * 1 * (3 * β₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hχX.2 (by positivity)) hf3 (hposF x).le
          (by positivity)
      have h8 : K₀ / (ν * β₀) * 1 * (3 * β₀) = 3 * K₀ / ν := by field_simp
      have h9' : 3 * K₀ / ν ≤ 6 * Kplus := by
        rw [div_le_iff₀ hν0]
        have := mul_le_mul_of_nonneg_left hν1 hKp.le
        linarith
      linarith
  · -- the temperature cap
    have h2 : (2 : ℝ) * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ ≤ max (6 * Kplus) 2 * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hΘpos.le
    refine le_trans ?_ h2
    rw [hTeq]
    have h3 : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q ≤ 2 * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ := by
      have h4 := hyh7 (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ)
      have h5 : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ := by
        rw [div_le_iff₀ hq0]
        have : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q = ρ * B := by rw [mul_comm]; exact hqΘ
        have h14 := mul_le_mul hρ2 hB14 (by norm_num) hρ0.le
        linarith
      linarith
    obtain ⟨hχ0', hχ1'⟩ := hχ01 X
    rcases le_or_gt 0 ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν (|X| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) with hb | hb
    · have := mul_le_mul_of_nonneg_right hχ1' hb
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hχ0' hb.le
      linarith
  · -- the far initial condition
    rw [hT0zero X (by rw [abs_of_nonneg (by linarith)]; linarith)]
    have h1 : (1 : ℝ) / ρ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hρ2
    have : 0 ≤ (1 / 2 : ℝ) * (1 - 1 / (ρ : ℝ)) := by
      apply mul_nonneg (by norm_num); linarith
    exact mul_nonneg this hΘpos.le
  · -- the flattened upper barrier
    have hX0 : 0 ≤ X := le_trans (mul_nonneg hlam0.le hbh0.le) hX
    rcases le_or_gt X (4 * R) with h4 | h4
    · have hell' : ell X = X := hell.2.1 X ⟨hX0, h4⟩
      rw [hell']
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ := ⟨_, rfl⟩
      have hxb : bh ≤ x := by
        rw [hx, le_div_iff₀ hlam0]; linarith
      have hx0 : 0 < x := lt_of_lt_of_le hbh0 hxb
      have hxΞ : x ≤ 6 * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R := by
        rw [hx]
        show X / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ ≤ 6 * (R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ)
        rw [div_le_iff₀ hlam0]
        have e : 6 * (R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ = 6 * R := by field_simp
        linarith
      rw [hTeq, abs_of_nonneg hX0, ← hx]
      have hBk := hbr x ⟨hx0.le, hxΞ⟩
      obtain ⟨hχ0', hχ1'⟩ := hχ01 X
      have h1 : χ X * ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q)
          ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q := by
        have := mul_le_mul_of_nonneg_right hχ1' hBk
        linarith
      have hsq : √(bh / x) ≤ 1 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        rw [div_le_iff₀ hx0]; linarith
      have h2 : 0 ≤ δ₀ * (2 - √(bh / x)) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q := by
        apply div_nonneg (mul_nonneg hδ0 (by linarith)) hq0.le
      have e : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x + δ₀ * (2 - √(bh / x))) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q
          = (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q + δ₀ * (2 - √(bh / x)) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q := by ring
      rw [e]
      linarith
    · rw [hT0zero X (by rw [abs_of_nonneg hX0]; linarith)]
      obtain ⟨hl4, hl6⟩ := hotFlattening_range hR hell h4.le
      obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ell X / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ := ⟨_, rfl⟩
      rw [← hz]
      have hz4 : 4 * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R ≤ z := by
        rw [hz]
        show 4 * (R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) ≤ ell X / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ
        rw [le_div_iff₀ hlam0]
        have e : 4 * (R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ = 4 * R := by field_simp
        linarith
      have hz6 : z ≤ 6 * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R := by
        rw [hz]
        show ell X / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ ≤ 6 * (R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ)
        rw [div_le_iff₀ hlam0]
        have e : 6 * (R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) * (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ = 6 * R := by field_simp
        linarith
      have hz0 : 0 < z := by linarith
      have hBk := hbr z ⟨hz0.le, hz6⟩
      have hsq : √(bh / z) ≤ 1 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        rw [div_le_iff₀ hz0]; linarith
      have h2 : 0 ≤ δ₀ * (2 - √(bh / z)) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q := by
        apply div_nonneg (mul_nonneg hδ0 (by linarith)) hq0.le
      have e : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν z + δ₀ * (2 - √(bh / z))) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q
          = (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Theta ρ + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν z / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q + δ₀ * (2 - √(bh / z)) / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q := by ring
      rw [e]
      linarith
  · -- the lower chart inequality
    rw [base_rawZv hq0.ne', hqΘ]
    have hx0 : 0 ≤ x := le_trans hbh0.le hx.1
    have hS0 : 0 ≤ ρ * B + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x := by
      have h1 := hscal x ⟨hx0, by linarith [hx.2]⟩
      have h2 : B ≤ ρ * B := le_mul_of_one_le_left hB0.le (by linarith)
      linarith
    have hS1 : ρ * B + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x ≤ 2 * (ρ : ℝ) * B := by
      have h1 := hyh7 x
      have h2 : (14 : ℝ) ≤ ρ * B := by
        have := mul_le_mul hρ2 hB14 (by norm_num) hρ0.le
        linarith
      linarith
    obtain ⟨hχ0', hχ1'⟩ := hχ01 ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x)
    have hsqrt0 : 0 ≤ √(x / bh) := Real.sqrt_nonneg _
    have hRHS0 : 0 ≤ Cminus * δ₀ * √(x / bh) := by positivity
    rcases le_or_gt ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x) R with hin | hout
    · have h1 : χ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x) = 1 :=
        hχ1 _ (by rw [abs_of_nonneg (mul_nonneg hlam0.le hx0)]; exact hin)
      rw [h1]
      linarith
    · have hxΞ : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R ≤ x := by
        show R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ ≤ x
        rw [div_le_iff₀ hlam0]; linarith
      have h1 : -(ρ * B + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x) ≤ (χ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x) - 1) * (ρ * B + (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).yh ν x) := by
        have h2 : -1 ≤ χ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x) - 1 := by linarith
        have := mul_le_mul_of_nonneg_right h2 hS0
        linarith
      have h3 : √((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R / 2) ≤ √(x / bh) := by
        apply Real.sqrt_le_sqrt
        rw [div_le_div_iff₀ (by norm_num) hbh0]
        have := mul_le_mul_of_nonneg_left hbh2 hXi0
        linarith
      have h4 : δ₀ * √((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R / 2) ≤ Cminus * δ₀ * √(x / bh) := by
        have h5 : δ₀ * √((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R / 2) ≤ δ₀ * √(x / bh) := mul_le_mul_of_nonneg_left h3 hδ0
        have h6 : 1 * (δ₀ * √(x / bh)) ≤ Cminus * (δ₀ * √(x / bh)) :=
          mul_le_mul_of_nonneg_right hCm (by positivity)
        linarith
      linarith

/-! ### The fuel of the base data and the size of the physical radius -/

/-- The full scaled fuel of the base datum is the cut reference fuel: `𝓕₀ = χ(λ₀x)f₀`; in
particular `0 ≤ 𝓕₀ ≤ f₀` (so every barrier above the reference fuel dominates it). -/
lemma base_fullFuel {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {β₀ K₀ h₀ : ℝ} (hν : ν ≠ 0)
    (hq : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q ≠ 0) (x : ℝ) :
    (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).fullFuel ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X) x
      = χ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x) * Dyn.profF ν β₀ x := by
  have hlam : 0 < (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ := Real.exp_pos _
  have hev : Dyn.profF ν β₀ (|(⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ) = Dyn.profF ν β₀ x := by
    rw [abs_mul, abs_of_pos hlam, mul_div_cancel_left₀ _ hlam.ne', profF_abs]
  show (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q * ν * ((ν⁻¹ / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q) * χ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x)
      * Dyn.profF ν β₀ (|(⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x| / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ)) = _
  rw [hev]
  field_simp

set_option maxHeartbeats 1600000 in
/-- **At large initial parameters the physical radius is far in the rescaled variable**:
`Ξ₀ = R/λ₀ ≥ 2`.  Hence the cold interval and every logarithmic strip (which lie in `[0, 2)`)
are inside the region `0 ≤ x < Ξ₀` on which the raw perturbations of the base data and their
derivatives vanish. -/
theorem base_Xi_large {ν : ℝ} {ρ : ℕ} {Kminus Kplus R : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (hR : 0 < R) (M₀ Nh : PosPoly) :
    ∃ βstar : ℝ, 1 < βstar ∧ ∀ β₀ K₀ h₀ : ℝ, βstar ≤ β₀ → Kminus ≤ K₀ → K₀ ≤ Kplus →
      |h₀| ≤ Nh.eval (refA ν β₀) * deltaScale M₀ ρ (refA ν β₀) β₀ →
      2 ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ R := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hp0 : 0 < pExp ρ := by linarith
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; exact Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨βC, hfacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β6, hβ6, h6⟩ := posPoly_prod_small Nh M₀ 0 1 zero_le_one (κ := pExp ρ - 1) (η := 1)
    (by linarith) one_pos
  obtain ⟨β10, h10⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((6 + 2 * |Real.log (R / 2)|) / c₁) 1 hp0)
  refine ⟨max (max βC β6) (max β10 3), lt_of_lt_of_le (by norm_num)
    (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro β₀ K₀ h₀ hβ hK1 hK2 hh
  have hbC : βC ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hb6 : β6 ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hb10 : β10 ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have cf := hfacts β₀ hbC ν hνI
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = famA canonK canonK' ν β₀ := ⟨_, rfl⟩
  have hrefA : refA ν β₀ = a := by rw [ha]; rfl
  have ha50 : 50000 ≤ a := by rw [ha]; exact cf.ha
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hβ1 : 1 < β₀ := cf.hβ
  have hβ0 : 0 < β₀ := by linarith
  have halog : a ≤ 3 * Real.log β₀ := by rw [ha]; exact cf.halog
  have hloga : Real.log β₀ ≤ a := by rw [ha]; exact cf.hloga
  have hlogβ : (10 : ℝ) ^ 6 ≤ Real.log β₀ := cf.hlogβ
  have hK0 : 0 < K₀ := by linarith
  have hΔdef : deltaScale M₀ ρ a β₀ = M₀.eval a * β₀ ^ (1 - pExp ρ) := rfl
  rw [hrefA] at hh
  have hh1 : |h₀| ≤ 1 := by
    refine hh.trans ?_
    have := h6 β₀ hb6 a ha1 halog
    rw [hΔdef, show (1 - pExp ρ) = -(pExp ρ - 1) by ring]
    have e : Nh.eval a * M₀.eval a * (1 * a ^ 0) * β₀ ^ (-(pExp ρ - 1))
        = Nh.eval a * (M₀.eval a * β₀ ^ (-(pExp ρ - 1))) := by ring
    rw [← e]; exact this
  have hlam0 : 0 < (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ := Real.exp_pos _
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = chartB ρ β₀ K₀ := ⟨_, rfl⟩
  have hBlow : c₁ * β₀ ^ pExp ρ ≤ B := by
    rw [hBdef, hc₁, ← Real.mul_rpow (by positivity) hβ0.le]
    unfold chartB
    apply Real.rpow_le_rpow (by positivity) _ hp0.le
    rw [one_div, inv_mul_eq_div]
    apply div_le_div_of_nonneg_left hβ0.le (by positivity)
    exact mul_le_mul_of_nonneg_left hK2 hρ0.le
  have hll2 : Real.log (Real.log β₀) ≤ Real.log β₀ :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcalW4 : calW β₀ ≤ 4 * a := by unfold calW; linarith
  have hlamR : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ ≤ R / 2 := by
    have h := h10 β₀ hb10 a ha0 halog
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc₁0] at h
    have h1 : (4 * a + 2 + 2 * |Real.log (R / 2)|) ≤ (6 + 2 * |Real.log (R / 2)|) * a := by
      have := mul_nonneg (abs_nonneg (Real.log (R / 2))) (by linarith : (0 : ℝ) ≤ a - 1)
      linarith
    have h2 : (calW β₀ - B) / 2 + h₀ ≤ Real.log (R / 2) := by
      have h3 := (abs_le.mp hh1).2
      have h4 := neg_abs_le (Real.log (R / 2))
      linarith
    have h5 := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (by positivity)] at h5
    show Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h₀) ≤ R / 2
    rw [← hBdef]
    exact h5
  show 2 ≤ R / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ
  rw [le_div_iff₀ hlam0]
  linarith

/-! ### The fuel comparisons for the base data -/

/-- **The base fuel is reference-dominated** with `N_in = 1`: `0 ≤ 𝓕₀ ≤ f₀` everywhere.  This is
the hypothesis of Corollaries `hotstripv5:referenceinitial` and `hotfuelv5:initial`. -/
theorem base_fuel_dominated {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    ∃ βstar : ℝ, 1 < βstar ∧ ∀ (ρ : ℕ) (χ : ℝ → ℝ), (∀ X, 0 ≤ χ X ∧ χ X ≤ 1) →
      ∀ β₀ K₀ h₀ : ℝ, βstar ≤ β₀ → 0 < K₀ → ∀ x : ℝ,
      0 ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).fullFuel ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X) x ∧
        (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).fullFuel ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X) x ≤ Dyn.profF ν β₀ x := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨CG, -, βG, hG⟩ := global_profile_bounds canonColdFamily
  refine ⟨max βG 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro ρ χ hχ β₀ K₀ h₀ hβ hK0 x
  have hbG : βG ≤ β₀ := le_trans (le_max_left _ _) hβ
  have hβ0 : 0 < β₀ := by linarith [le_trans (le_max_right βG 2) hβ]
  have hq : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).q ≠ 0 := (div_pos hβ0 hK0).ne'
  have hpos : 0 < Dyn.profF ν β₀ x := by
    have := (hG β₀ hbG ν hνI |x| (abs_nonneg x)).1
    rw [← profF_abs]; exact this
  rw [base_fullFuel (ne_of_gt (by linarith)) hq x]
  obtain ⟨h0, h1⟩ := hχ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ * x)
  exact ⟨mul_nonneg h0 hpos.le, by nlinarith⟩

set_option maxHeartbeats 1600000 in
/-- **The initial exterior fuel domination for the base data** (equation
`hotfuelv5:initialdata`, through Corollary `hotfuelv5:initial` with `N_in = 1`): for every order
`J ≥ 0`, barrier constant `C_* > 0`, exterior radius `R_e > 0` and `c_δ > 0` there is a hot cut
`K_h` such that at large initial parameters, whenever `δ₀ ≥ c_δβ₀^{1−p}`,
`𝓕₀ ≤ F̄ = C_*a₀δ₀²P₀^{−J}E₀^{−1}(b_h/x)^{1/2}` on `[b_h, R_e/λ₀]`. -/
theorem base_exterior_fuel {ν : ℝ} {ρ : ℕ} {Kminus Kplus J Cs Re cδ : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (hJ : 0 ≤ J)
    (hCs : 0 < Cs) (hRe : 0 < Re) (hcδ : 0 < cδ) (M₀ Nh : PosPoly) :
    ∃ Kh βstar : ℝ, 1 < βstar ∧ ∀ χ : ℝ → ℝ, (∀ X, 0 ≤ χ X ∧ χ X ≤ 1) →
      ∀ β₀ K₀ h₀ δ₀ : ℝ, βstar ≤ β₀ → Kminus ≤ K₀ → K₀ ≤ Kplus →
      |h₀| ≤ Nh.eval (refA ν β₀) * deltaScale M₀ ρ (refA ν β₀) β₀ →
      cδ * β₀ ^ (1 - pExp ρ) ≤ δ₀ →
      ∀ x ∈ Icc (hfiCut canonK canonK' Kh β₀ ν) (Re / (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ),
        (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).fullFuel ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X) x ≤
          hfiBar canonK canonK' ρ ((⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).B ρ) (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Wh Cs J δ₀ Kh β₀ ν x := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hp0 : 0 < pExp ρ := by linarith
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; exact Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨Kh, B₁, βH, hH⟩ := hot_fuel_initial_family canonColdFamily (ρ := (ρ : ℝ)) (J := J)
    (Cs := Cs) (Re := Re) (Cin := 1) (cδ := cδ) 0 hρ2 hJ hCs hRe zero_le_one hcδ
  obtain ⟨βD, hβD, hD⟩ := base_fuel_dominated hν1 hν2
  obtain ⟨β6, hβ6, h6⟩ := posPoly_prod_small Nh M₀ 0 1 zero_le_one (κ := pExp ρ - 1) (η := 1)
    (by linarith) one_pos
  obtain ⟨βC, hfacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨Kh, max (max βH βD) (max (max β6 βC) (max (B₁ / c₁) 2)),
    lt_of_lt_of_le (by norm_num)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))), ?_⟩
  intro χ hχ β₀ K₀ h₀ δ₀ hβ hK1 hK2 hh hδ x hx
  have hbH : βH ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hbD : βD ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hb6 : β6 ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hbC : βC ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hbB : B₁ / c₁ ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hb2 : 2 ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have cf := hfacts β₀ hbC ν hνI
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = famA canonK canonK' ν β₀ := ⟨_, rfl⟩
  have hrefA : refA ν β₀ = a := by rw [ha]; rfl
  have ha50 : 50000 ≤ a := by rw [ha]; exact cf.ha
  have ha1 : 1 ≤ a := by linarith
  have halog : a ≤ 3 * Real.log β₀ := by rw [ha]; exact cf.halog
  have hβ0 : 0 < β₀ := by linarith
  have hK0 : 0 < K₀ := by linarith
  have hΔdef : deltaScale M₀ ρ a β₀ = M₀.eval a * β₀ ^ (1 - pExp ρ) := rfl
  rw [hrefA] at hh
  have hh1 : |h₀| ≤ 1 := by
    refine hh.trans ?_
    have := h6 β₀ hb6 a ha1 halog
    rw [hΔdef, show (1 - pExp ρ) = -(pExp ρ - 1) by ring]
    have e : Nh.eval a * M₀.eval a * (1 * a ^ 0) * β₀ ^ (-(pExp ρ - 1))
        = Nh.eval a * (M₀.eval a * β₀ ^ (-(pExp ρ - 1))) := by ring
    rw [← e]; exact this
  obtain ⟨hcut, hmain⟩ := hH β₀ hbH ν hνI
  have hB1 : B₁ ≤ chartB ρ β₀ K₀ := by
    have hBlow : c₁ * β₀ ^ pExp ρ ≤ chartB ρ β₀ K₀ := by
      rw [hc₁, ← Real.mul_rpow (by positivity) hβ0.le]
      unfold chartB
      apply Real.rpow_le_rpow (by positivity) _ hp0.le
      rw [one_div, inv_mul_eq_div]
      apply div_le_div_of_nonneg_left hβ0.le (by positivity)
      exact mul_le_mul_of_nonneg_left hK2 hρ0.le
    have h1 : β₀ ≤ β₀ ^ pExp ρ := Real.self_le_rpow_of_one_le (by linarith) hp1.le
    have h2 : B₁ ≤ c₁ * β₀ := by rw [div_le_iff₀ hc₁0] at hbB; linarith
    have h3 : c₁ * β₀ ≤ c₁ * β₀ ^ pExp ρ := mul_le_mul_of_nonneg_left h1 hc₁0.le
    linarith
  have hlam : (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).lam ρ
      = Real.exp ((calW β₀ + 2 * h₀ - chartB ρ β₀ K₀) / 2) := by
    show Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h₀) = _
    congr 1; ring
  have hx' : x ∈ Icc (hfiCut canonK canonK' Kh β₀ ν)
      (Re / Real.exp ((calW β₀ + 2 * h₀ - chartB ρ β₀ K₀) / 2)) := by rw [← hlam]; exact hx
  have hδ' : δ₀ ≥ cδ * β₀ ^ (1 - (ρ : ℝ) / ((ρ : ℝ) - 1)) := hδ
  refine hmain (chartB ρ β₀ K₀) hB1 h₀ (abs_le.mp hh1) δ₀ hδ'
    (fun z => (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).fullFuel ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X) z) ?_ x hx'
  intro z hz
  have hz1 : 1 ≤ z := hcut.1.trans hz.1
  obtain ⟨h0, h1⟩ := hD ρ χ hχ β₀ K₀ h₀ hbD hK0 z
  refine ⟨h0, ?_⟩
  have e : Dyn.profF ν β₀ z = asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) z := by
    show asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) |z| = _
    rw [abs_of_nonneg (by linarith)]
  rw [e] at h1
  have e2 : (1 : ℝ) * famA canonK canonK' ν β₀ ^ (0 : ℕ)
      * asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) z
      = asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) z := by rw [pow_zero, one_mul, one_mul]
  exact le_of_le_of_eq h1 e2.symm

set_option maxHeartbeats 1600000 in
/-- **The initial absorbing-strip comparison for the base data** (`A₀ = 0`, through Corollary
`hotstripv5:referenceinitial` with `N_in = 1`): for strip cuts `0 < k_L`, `k_R`, a fuel cap
constant `C_F > 0` and `σ ≤ c_* = 1/100`, at large initial parameters the base fuel lies
below the left strip barrier, `𝓕₀(x) ≤ C_Fβ₀e^{−σd_L(x)}`, `d_L = P₀(x − 1) + c₀ − k_L log P₀`,
on the whole initial strip `x_{k_L} ≤ x ≤ x_{k_R}`; hence `𝓕₀ ≤ 𝓑(s₀, ·)` there. -/
theorem base_strip_fuel {ν kL kR CF σ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hkL : 0 < kL) (hCF : 0 < CF) (hσ : σ ≤ 1 / 100) :
    ∃ βstar : ℝ, 1 < βstar ∧ ∀ (ρ : ℕ) (χ : ℝ → ℝ), (∀ X, 0 ≤ χ X ∧ χ X ≤ 1) →
      ∀ β₀ K₀ h₀ : ℝ, βstar ≤ β₀ → 0 < K₀ →
      ∀ x : ℝ, stripCut kL innerC0 (Pstar (refA ν β₀)) ≤ x →
        x ≤ stripCut kR innerC0 (Pstar (refA ν β₀)) →
        (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).fullFuel ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X) x ≤
          CF * β₀ * Real.exp (-(σ * (Pstar (refA ν β₀) * (x - 1) + innerC0
            - kL * Real.log (Pstar (refA ν β₀))))) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨βD, hβD, hD⟩ := base_fuel_dominated hν1 hν2
  obtain ⟨βA, hA⟩ := assembled_reference_bound canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βC, hfacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  have hc := innerC0_bounds
  refine ⟨max (max βD βA) (max (max βZ βC) (max (Real.exp (24 / kL))
      (max ((2 * |kR| + 2) ^ 2) (max (46 / CF) 2)))),
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))), ?_⟩
  intro ρ χ hχ β₀ K₀ h₀ hβ hK0 x hxL hxR
  have hbD : βD ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hbA : βA ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hbZ : βZ ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hbC : βC ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hbe : Real.exp (24 / kL) ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hbR : (2 * |kR| + 2) ^ 2 ≤ β₀ :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) hβ
  have hbF : 46 / CF ≤ β₀ :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hb2 : 2 ≤ β₀ :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hβ
  have cf := hfacts β₀ hbC ν hνI
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Pstar (famA canonK canonK' ν β₀) := ⟨_, rfl⟩
  have hPref : Pstar (refA ν β₀) = P := by rw [hP]; rfl
  have hPβ : β₀ ≤ P := by rw [hP]; exact cf.hPβ
  have hβ0 : 0 < β₀ := by linarith
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  rw [hPref] at hxL hxR ⊢
  -- `k_L log P − c₀ ≥ 23`
  have hlogP : 24 / kL ≤ Real.log P := by
    have h1 : Real.exp (24 / kL) ≤ P := hbe.trans hPβ
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hkLlog : 24 ≤ kL * Real.log P := by
    rw [div_le_iff₀ hkL] at hlogP; linarith
  -- `k_R log P − c₀ ≤ P`
  have hsq : 2 * |kR| + 2 ≤ √P := by
    apply Real.le_sqrt_of_sq_le
    exact hbR.trans hPβ
  have hsq1 : 1 ≤ √P := by linarith [abs_nonneg kR]
  have hsqP : √P * √P = P := Real.mul_self_sqrt hP0.le
  have hlog2 : Real.log P ≤ 2 * √P := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hP0)
    have h2 : Real.log P = 2 * Real.log (√P) := by
      rw [Real.log_sqrt hP0.le]; ring
    linarith
  have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hkRlog : kR * Real.log P ≤ |kR| * (2 * √P) :=
    (mul_le_mul_of_nonneg_right (le_abs_self kR) hlogP0).trans
      (mul_le_mul_of_nonneg_left hlog2 (abs_nonneg kR))
  have hkRP : kR * Real.log P - innerC0 ≤ P := by
    have h1 : (2 * |kR| + 2) * √P ≤ √P * √P := mul_le_mul_of_nonneg_right hsq (by linarith)
    rw [hsqP] at h1
    nlinarith [hc.1, hc.2, abs_nonneg kR]
  -- the strip inequalities
  have hL : kL * Real.log P - innerC0 ≤ P * (x - 1) := by
    unfold stripCut at hxL
    have h1 : (kL * Real.log P - innerC0) / P ≤ x - 1 := by linarith
    rw [div_le_iff₀ hP0] at h1; linarith
  have hR2 : x ≤ 2 := by
    unfold stripCut at hxR
    have h1 : (kR * Real.log P - innerC0) / P ≤ 1 := by rw [div_le_one hP0]; exact hkRP
    linarith
  have h22 : 22 ≤ P * (x - 1) := by linarith [hc.2]
  have hx1 : 1 ≤ x := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hP0 (by linarith : x - 1 < 0)
    linarith
  -- the reference bound
  obtain ⟨hy, hy0⟩ := hZ β₀ hbZ ν hνI
  obtain ⟨-, hb⟩ := hA β₀ hbA ν hνI _ hy hy0
  have hfamA : (mZero canonK canonK' β₀ ν).2.2.2.1 = famA canonK canonK' ν β₀ := rfl
  rw [hfamA, ← hP] at hb
  have hf := hb x h22 hR2
  obtain ⟨-, h1⟩ := hD ρ χ hχ β₀ K₀ h₀ hbD hK0 x
  have e : Dyn.profF ν β₀ x = asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
    show asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) |x| = _
    rw [abs_of_nonneg (by linarith)]
  rw [e] at h1
  -- exponent comparison
  have hd0 : 0 ≤ P * (x - 1) + innerC0 - kL * Real.log P := by linarith
  have hexp : Real.exp (-(1 / 100 * (P * (x - 1))))
      ≤ Real.exp (-(σ * (P * (x - 1) + innerC0 - kL * Real.log P))) := by
    apply Real.exp_le_exp.mpr
    have h2 : σ * (P * (x - 1) + innerC0 - kL * Real.log P)
        ≤ 1 / 100 * (P * (x - 1) + innerC0 - kL * Real.log P) :=
      mul_le_mul_of_nonneg_right hσ hd0
    linarith [hc.2]
  have h46 : 46 ≤ CF * β₀ := by rw [div_le_iff₀ hCF] at hbF; linarith
  have hE0 : 0 < Real.exp (-(σ * (P * (x - 1) + innerC0 - kL * Real.log P))) := Real.exp_pos _
  calc (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).fullFuel ν ρ (fun _ X => baseF0 ν ρ χ β₀ K₀ h₀ X) x
      ≤ 46 * Real.exp (-(1 / 100 * (P * (x - 1)))) := h1.trans hf
    _ ≤ 46 * Real.exp (-(σ * (P * (x - 1) + innerC0 - kL * Real.log P))) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ ≤ CF * β₀ * Real.exp (-(σ * (P * (x - 1) + innerC0 - kL * Real.log P))) :=
        mul_le_mul_of_nonneg_right h46 hE0.le

end ThermoBlowup.DynCold
