/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Theorem `rawprepv5:theorem`: cutoff and potential lemmas

Auxiliary results for the chart form of Theorem `rawprepv5:theorem`:

* `posPoly_scale_le`, `posPoly_mul_le`: positive polynomials dominate scalings and products;
* `physCutoff_deriv_bounded`, `dilOp_cut_eq`, `dilOp_cut_inner`, `dilOp_cut_outer`,
  `dilOp_cut_le`: the dilation `D = −x∂_x` of the cut-off field `χ(λx)Z(x)`
  (`D U^χ = χ DU + (Dχ)U`, `|Dχ| ≤ C`);
* `lawQB_nonneg`, `potential_core`, `hot_potential_chart`: along the chart, on the hot region
  `[b_h, R_e/λ]`, a raw temperature perturbation `v ≤ 2` has potential
  `E₀ e^{v + Q_B(y_h + v) − Q_B(y_h)} ≤ C_p P²` (the potential hypothesis of the hot fuel gradient
  theorem), `Q_B(y_h) ≥ 0` and `x ≥ 1`.
-/
import ThermoBlowup.DynHotFuelGrad
import ThermoBlowup.DynColdPhysical

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-! ### Positive polynomials: products and scalings -/

/-- `C a^k p(a) ≤ N(a)` on `a ≥ 1` for a suitable positive polynomial `N`. -/
lemma posPoly_scale_le (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (p : PosPoly) :
    ∃ N : PosPoly, ∀ a : ℝ, 1 ≤ a → C * a ^ k * p.eval a ≤ N.eval a := by
  obtain ⟨N, hN⟩ := posPoly_dominate C hC k p (PosPoly.const 1 one_pos)
  refine ⟨N, fun a ha => ?_⟩
  have h := hN a ha
  rwa [PosPoly.eval_const, mul_one] at h

/-- The product of two positive polynomials is dominated by a positive polynomial on `a ≥ 1`. -/
lemma posPoly_mul_le (p q : PosPoly) :
    ∃ N : PosPoly, ∀ a : ℝ, 1 ≤ a → p.eval a * q.eval a ≤ N.eval a := by
  obtain ⟨N, hN⟩ := posPoly_scale_le (∑ k ∈ Finset.range (p.deg + 1), p.coeff k)
    (posPoly_sum_nonneg p) p.deg q
  refine ⟨N, fun a ha => ?_⟩
  have h1 := posPoly_eval_le p ha
  have h2 := hN a ha
  exact le_trans (mul_le_mul_of_nonneg_right h1 (q.eval_nonneg (by linarith))) h2

/-! ### The physical cutoff -/

/-- The derivative of a physical cutoff is bounded. -/
lemma physCutoff_deriv_bounded {R : ℝ} {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ X, |deriv χ X| ≤ S := by
  obtain ⟨hsm, -, -, -, hzero⟩ := hχ
  have hc : Continuous (deriv χ) := hsm.continuous_deriv (by simp)
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := -(2 * |R| + 1)) (b := 2 * |R| + 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max S 0, le_max_right _ _, fun X => ?_⟩
  by_cases hX : |X| ≤ 2 * |R| + 1
  · have := hS X (abs_le.mp hX)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · -- `χ` vanishes near `X`
    rw [not_le] at hX
    have hev : χ =ᶠ[𝓝 X] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {Y : ℝ | 2 * |R| + 1 < |Y|} :=
        isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hX] with Y hY
      apply hzero
      have : R ≤ |R| := le_abs_self R
      have hY' : 2 * |R| + 1 < |Y| := hY
      linarith
    rw [hev.deriv_eq]
    simp

/-- The dilation of a cut-off field: `D(χ(λ·)Z) = χ(λx)DZ − xλχ′(λx)Z`. -/
lemma dilOp_cut_eq {χ Z : ℝ → ℝ} {lam x : ℝ} (hχ : Differentiable ℝ χ)
    (hZ : DifferentiableAt ℝ Z x) :
    Dyn.dilOp (fun z => χ (lam * z) * Z z) x =
      χ (lam * x) * Dyn.dilOp Z x - x * lam * deriv χ (lam * x) * Z x := by
  have h1 : HasDerivAt (fun z : ℝ => lam * z) lam x := by
    simpa using (hasDerivAt_id x).const_mul lam
  have h2 : HasDerivAt (fun z => χ (lam * z)) (deriv χ (lam * x) * lam) x :=
    HasDerivAt.comp (h₂ := χ) x (hχ (lam * x)).hasDerivAt h1
  have h3 : HasDerivAt (fun z => χ (lam * z) * Z z)
      (deriv χ (lam * x) * lam * Z x + χ (lam * x) * deriv Z x) x := h2.mul hZ.hasDerivAt
  unfold Dyn.dilOp
  rw [h3.deriv]
  ring

/-- Inside the plateau of the cutoff the dilation of the cut-off field is the dilation of the
field. -/
lemma dilOp_cut_inner {R : ℝ} {χ Z : ℝ → ℝ} {lam x : ℝ} (hχ : IsPhysCutoff R χ)
    (hx : |lam * x| < R) :
    Dyn.dilOp (fun z => χ (lam * z) * Z z) x = Dyn.dilOp Z x := by
  obtain ⟨-, -, -, hone, -⟩ := hχ
  have hev : (fun z => χ (lam * z) * Z z) =ᶠ[𝓝 x] Z := by
    have hopen : IsOpen {z : ℝ | |lam * z| < R} :=
      isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const
    filter_upwards [hopen.mem_nhds hx] with z hz
    rw [hone (lam * z) (le_of_lt hz), one_mul]
  unfold Dyn.dilOp
  rw [hev.deriv_eq]

/-- Beyond the support of the cutoff the dilation of the cut-off field vanishes. -/
lemma dilOp_cut_outer {R : ℝ} {χ Z : ℝ → ℝ} {lam x : ℝ} (hχ : IsPhysCutoff R χ)
    (hx : 2 * R < |lam * x|) :
    Dyn.dilOp (fun z => χ (lam * z) * Z z) x = 0 := by
  obtain ⟨-, -, -, -, hzero⟩ := hχ
  have hev : (fun z => χ (lam * z) * Z z) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {z : ℝ | 2 * R < |lam * z|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_const.mul continuous_id))
    filter_upwards [hopen.mem_nhds hx] with z hz
    rw [hzero (lam * z) (le_of_lt hz), zero_mul]
  unfold Dyn.dilOp
  rw [hev.deriv_eq]
  simp

/-- The pointwise bound for the dilation of a cut-off field on the support of the cutoff:
`|D(χ(λ·)Z)| ≤ |DZ| + 2RS|Z|` for `0 ≤ λx ≤ 2R`, `|χ′| ≤ S`. -/
lemma dilOp_cut_le {R S : ℝ} {χ Z : ℝ → ℝ} {lam x : ℝ} (hχ : IsPhysCutoff R χ)
    (hS : ∀ X, |deriv χ X| ≤ S) (hZ : DifferentiableAt ℝ Z x) (hx0 : 0 ≤ lam * x)
    (hx : lam * x ≤ 2 * R) :
    |Dyn.dilOp (fun z => χ (lam * z) * Z z) x| ≤ |Dyn.dilOp Z x| + 2 * R * S * |Z x| := by
  have hχd : Differentiable ℝ χ := hχ.1.differentiable (by simp)
  obtain ⟨h0, h1⟩ := hχ.2.2.1 (lam * x)
  rw [dilOp_cut_eq hχd hZ]
  have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hS 0)
  have hR0 : 0 ≤ 2 * R := le_trans hx0 hx
  have t1 : |χ (lam * x) * Dyn.dilOp Z x| ≤ |Dyn.dilOp Z x| := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  have t2 : |x * lam * deriv χ (lam * x) * Z x| ≤ 2 * R * S * |Z x| := by
    rw [abs_mul, abs_mul]
    have e : |x * lam| = lam * x := by rw [mul_comm, abs_of_nonneg hx0]
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hx (hS _) (abs_nonneg _) hR0) (abs_nonneg _)
  calc |χ (lam * x) * Dyn.dilOp Z x - x * lam * deriv χ (lam * x) * Z x|
      ≤ |χ (lam * x) * Dyn.dilOp Z x| + |x * lam * deriv χ (lam * x) * Z x| := abs_sub _ _
    _ ≤ |Dyn.dilOp Z x| + 2 * R * S * |Z x| := add_le_add t1 t2

/-! ### The absorption potential in the hot region -/

/-- `Q_B(z) ≥ 0` when `1 + z/(ρB) ≥ 0` (Bernoulli). -/
lemma lawQB_nonneg {ρ : ℕ} {B z : ℝ} (hB : 0 < B) (hρ : 1 ≤ ρ)
    (hz : 0 ≤ 1 + z / ((ρ : ℝ) * B)) : 0 ≤ lawQB ρ B z := by
  unfold lawQB
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have h1 := one_add_mul_le_pow (a := z / ((ρ : ℝ) * B)) (by linarith) ρ
  have e : (ρ : ℝ) * (z / ((ρ : ℝ) * B)) = z / B := by field_simp
  rw [e] at h1
  have h2 : z / B ≤ (1 + z / ((ρ : ℝ) * B)) ^ ρ - 1 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hB.le
  have e2 : B * (z / B) = z := by field_simp
  rw [e2] at h3
  linarith

/-- The exponent of the absorption potential: for `−B ≤ y_h ≤ C₀`, `C₀ + 2 ≤ B`, `v ≤ 2` and
`1 + (y_h + v)/(ρB) ≥ 0`, `v + Q_B(y_h + v) ≤ 2(C₀ + 2) − y_h`. -/
lemma potential_core {ρ : ℕ} {B Y V C₀ : ℝ} (hρ : 1 ≤ ρ) (hB : 0 < B) (hYlo : -B ≤ Y)
    (hYhi : Y ≤ C₀) (hC : C₀ + 2 ≤ B) (hC0 : 0 ≤ C₀) (hV : V ≤ 2)
    (hH : 0 ≤ 1 + (Y + V) / ((ρ : ℝ) * B)) :
    V + lawQB ρ B (Y + V) ≤ 2 * (C₀ + 2) - Y := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hρB : 0 < (ρ : ℝ) * B := mul_pos hρ0 hB
  have e0 : V + lawQB ρ B (Y + V) = B * ((1 + (Y + V) / ((ρ : ℝ) * B)) ^ ρ - 1) - Y := by
    unfold lawQB; ring
  rw [e0]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (Y + 2) / ((ρ : ℝ) * B) := ⟨_, rfl⟩
  have hle : 1 + (Y + V) / ((ρ : ℝ) * B) ≤ 1 + t := by
    rw [ht]
    have := div_le_div_of_nonneg_right (by linarith : Y + V ≤ Y + 2) hρB.le
    linarith
  have h1 : (1 + (Y + V) / ((ρ : ℝ) * B)) ^ ρ ≤ (1 + t) ^ ρ := pow_le_pow_left₀ hH hle ρ
  have h2 : (1 + t) ^ ρ ≤ Real.exp t ^ ρ :=
    pow_le_pow_left₀ (le_trans hH hle) (by linarith [Real.add_one_le_exp t]) ρ
  have h3 : Real.exp t ^ ρ = Real.exp ((Y + 2) / B) := by
    rw [← Real.exp_nat_mul, ht]
    congr 1
    field_simp
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (Y + 2) / B := ⟨_, rfl⟩
  rw [← hs] at h3
  have habs : |Y + 2| ≤ B := by
    rw [abs_le]; constructor <;> linarith
  have hs1 : |s| ≤ 1 := by
    rw [hs, abs_div, abs_of_pos hB, div_le_one hB]; exact habs
  have h4 := Real.abs_exp_sub_one_sub_id_le hs1
  have h5 : Real.exp s - 1 ≤ s + s ^ 2 := by linarith [(abs_le.mp h4).2]
  have h6 : B * (Real.exp s - 1) ≤ B * (s + s ^ 2) := mul_le_mul_of_nonneg_left h5 hB.le
  have e7 : B * (s + s ^ 2) = (Y + 2) + (Y + 2) ^ 2 / B := by
    rw [hs]; field_simp
  have h8 : (Y + 2) ^ 2 / B ≤ |Y + 2| := by
    rw [div_le_iff₀ hB, ← sq_abs]
    nlinarith [abs_nonneg (Y + 2)]
  have h9 : (Y + 2) + |Y + 2| ≤ 2 * (C₀ + 2) := by
    rcases abs_cases (Y + 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have h10 : B * ((1 + (Y + V) / ((ρ : ℝ) * B)) ^ ρ - 1) ≤ B * (Real.exp s - 1) := by
    apply mul_le_mul_of_nonneg_left _ hB.le
    linarith
  linarith


set_option maxHeartbeats 3200000 in
/-- **The potential bound `(hotfuelgradv5:potential)` from the hot upper comparison.** Along a
chart trajectory satisfying the gauge `(H1)` with `β(s₀)` large, on the hot region
`b_h ≤ x ≤ R_e/λ` (`K_h ≥ 86`): if `v ≤ 2` at the point, then `Q_B(y_h) ≥ 0` and
`𝒜 = Ee^{v + Q_B(y_h + v)} ≤ C_pP_b²` with a fixed constant `C_p`: physical nonnegativity and the
scalar range give `G(v) ≤ C`, and `Ee^{−y_h} = e^{𝒲_h} ≤ e³P_b²`. -/
theorem hot_potential_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng : PosPoly) {Re Kh : ℝ} (hRe : 0 < Re) (hKh : 86 ≤ Kh) :
    ∃ (Cp βstar : ℝ), 0 ≤ Cp ∧ 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          (y.state s).rawZv ν ρ T x ≤ 2 →
          0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x) ∧
          1 ≤ x ∧
          profEvalE ν (y.β s) x * Real.exp ((y.state s).rawZv ν ρ T x +
              lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) ≤
            Cp * (y.state s).P ν ^ 2 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hρ1 : 1 ≤ ρ := le_trans (by norm_num) hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hKh0 : 0 < Kh := by linarith
  obtain ⟨βF, C₀, hC₀, hforce⟩ := hot_forcing_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨βC, hCFacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βB, hβB1, hBB⟩ := chartB_ge_seven hρ hKp
  obtain ⟨β5, hβ5, h5⟩ := posPoly_prod_small Ng M₀ 0 1 (by norm_num)
    (κ := pExp ρ - 1) (η := 1) (by linarith) (by norm_num)
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = |βC| + |βZ| + |βA| + |βB| + |β5| + |βF| + |Real.exp 1| + |8 * (ρ : ℝ) * Kplus| + |Real.exp (C₀ + |Real.log Re| + 1)| + |C₀ + 4| + 5 := ⟨_, rfl⟩
  have hs_C : βC ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βC), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_Z : βZ ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βZ), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_A : βA ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βA), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_B : βB ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βB), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_5 : β5 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β5), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_force : βF ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βF), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_E : Real.exp 1 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp 1), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_8K : 8 * (ρ : ℝ) * Kplus ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (8 * (ρ : ℝ) * Kplus), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_W : Real.exp (C₀ + |Real.log Re| + 1) ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_C0 : C₀ + 4 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (C₀ + 4), abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  have hs_five : (5 : ℝ) ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βC), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (βF), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (C₀ + 4)]
  refine ⟨Real.exp (2 * C₀ + 7), βstar, (Real.exp_pos _).le, by linarith, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 s hs x hx hV
  have hH : ∀ s ∈ Icc s₀ s₁,
      Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧ 0 ≤ (y.state s).speedE ν ρ ∧
      (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) ∧
      |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) :=
    fun s hs => hH1 s hs
  have hβ₀pos : 0 < y.β s₀ := by linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH s hs).2.2.1)
  have hβt : βstar ≤ y.β s := hβs₀.trans (hmono s hs)
  obtain ⟨hK1, hK2, he0, he1, hbhc⟩ := hH s hs
  have Fc := hCFacts (y.β s) (hs_C.trans hβt) ν hνI
  have ha50 : (50000 : ℝ) ≤ refA ν (y.β s) := Fc.ha
  have ha1 : (1 : ℝ) ≤ refA ν (y.β s) := by linarith
  have halog : refA ν (y.β s) ≤ 3 * Real.log (y.β s) := Fc.halog
  have hβ5 : (5 : ℝ) ≤ y.β s := hs_five.trans hβt
  have hβ0 : 0 < y.β s := by linarith
  have hK0 : 0 < y.K s := by linarith
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β s) := Fc.hPb
  have hP0 : 0 < Dyn.refP ν (y.β s) := by
    have : (0 : ℝ) < 10 ^ 8 := by norm_num
    linarith
  have hPβ : y.β s ≤ Dyn.refP ν (y.β s) := Fc.hPβ
  have hlogP0 : 0 ≤ Real.log (Dyn.refP ν (y.β s)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith)
  have hlog6 : (10 : ℝ) ^ 6 ≤ Real.log (y.β s) := Fc.hlogβ
  have hlog1 : 1 ≤ Real.log (y.β s) := by
    have : (1 : ℝ) ≤ 10 ^ 6 := by norm_num
    linarith
  have hσ1 : Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) ≤
      1 := by
    have h := h5 (y.β s) (hs_5.trans hβt) _ ha1 halog
    have hexp : (y.β s) ^ (1 - pExp ρ) = (y.β s) ^ (-(pExp ρ - 1)) := by congr 1; ring
    rw [pow_zero] at h
    rw [hexp]; linarith
  have hh1 : |y.h s| ≤ 1 := by
    linarith [abs_nonneg (y.state s).b, abs_nonneg (y.cVel ν s)]
  obtain ⟨hhl, hhu⟩ := abs_le.mp hh1
  have hB7 : 7 * y.β s * Real.log (y.β s) ≤ chartB ρ (y.β s) (y.K s) :=
    hBB (y.β s) (hs_B.trans hβt) (y.K s) hK0 hK2
  have hβB : y.β s ≤ chartB ρ (y.β s) (y.K s) := by
    have h2 : y.β s ≤ y.β s * Real.log (y.β s) := le_mul_of_one_le_right hβ0.le hlog1
    linarith
  have hB0 : 0 < chartB ρ (y.β s) (y.K s) := by linarith
  have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  -- the cut lies beyond the cut of the forcing lemma
  obtain ⟨hy, hy0⟩ := hZ (y.β s) (hs_Z.trans hβt) ν hνI
  have Fa := hA (y.β s) (hs_A.trans hβt) ν hνI _ hy hy0
  have hηR : innerC0 + Dyn.refP ν (y.β s) * (aR (y.β s) (mZero canonK canonK' (y.β s) ν) - 1) =
      cutZ (y.β s) := Fa.hηR
  have haR : aR (y.β s) (mZero canonK canonK' (y.β s) ν) =
      1 + (cutZ (y.β s) - innerC0) / Dyn.refP ν (y.β s) := by
    have : Dyn.refP ν (y.β s) * (aR (y.β s) (mZero canonK canonK' (y.β s) ν) - 1) =
        cutZ (y.β s) - innerC0 := by linarith
    field_simp
    linarith
  have hcut80 : aR (y.β s) (mZero canonK canonK' (y.β s) ν) +
      80 * Real.log (Dyn.refP ν (y.β s)) / Dyn.refP ν (y.β s) ≤
      cutPoint Kh (Dyn.refP ν (y.β s)) := by
    rw [haR]
    show _ ≤ 1 + (Kh * Real.log (Dyn.refP ν (y.β s)) - innerC0) / Dyn.refP ν (y.β s)
    have hcutZ : cutZ (y.β s) = 6 * Real.log (y.β s) := rfl
    rw [hcutZ]
    have hlogβP : Real.log (y.β s) ≤ Real.log (Dyn.refP ν (y.β s)) := Real.log_le_log hβ0 hPβ
    have h1 : 86 * Real.log (Dyn.refP ν (y.β s)) ≤ Kh * Real.log (Dyn.refP ν (y.β s)) :=
      mul_le_mul_of_nonneg_right hKh hlogP0
    have h2 : 6 * Real.log (y.β s) - innerC0 + 80 * Real.log (Dyn.refP ν (y.β s)) ≤
        Kh * Real.log (Dyn.refP ν (y.β s)) - innerC0 := by linarith
    have e : 1 + (6 * Real.log (y.β s) - innerC0) / Dyn.refP ν (y.β s) +
        80 * Real.log (Dyn.refP ν (y.β s)) / Dyn.refP ν (y.β s) =
        1 + (6 * Real.log (y.β s) - innerC0 + 80 * Real.log (Dyn.refP ν (y.β s))) /
          Dyn.refP ν (y.β s) := by ring
    rw [e]
    have := div_le_div_of_nonneg_right h2 hP0.le
    linarith
  have hx1 : cutPoint Kh (Dyn.refP ν (y.β s)) ≤ x := hx.1
  have hx2 : x ≤ Re / (y.state s).lam ρ := hx.2
  have hR1 : 1 ≤ aR (y.β s) (mZero canonK canonK' (y.β s) ν) := Fa.hR1
  have hx80 : x ≥ aR (y.β s) (mZero canonK canonK' (y.β s) ν) +
      20 * ((1 : ℝ) + 3) * Real.log (Dyn.refP ν (y.β s)) / Dyn.refP ν (y.β s) := by
    have e : 20 * ((1 : ℝ) + 3) * Real.log (Dyn.refP ν (y.β s)) / Dyn.refP ν (y.β s) =
        80 * Real.log (Dyn.refP ν (y.β s)) / Dyn.refP ν (y.β s) := by ring
    rw [e]
    exact le_trans hcut80 hx1
  have hx1' : 1 ≤ x := by
    have : 0 ≤ 80 * Real.log (Dyn.refP ν (y.β s)) / Dyn.refP ν (y.β s) :=
      div_nonneg (mul_nonneg (by norm_num) hlogP0) hP0.le
    linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨⟨hyh, -, -, -, -⟩, -, -, -⟩ := hforce (y.β s) (hs_force.trans hβt) ν hνI
    (y.h s) 0 0 0 hh1 le_rfl le_rfl x hx80
  -- the shifted profile
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = (y.state s).yh ν x := ⟨_, rfl⟩
  have hYasm : Y = asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x -
      calW (y.β s) - 2 * y.h s := by
    rw [hYdef]
    show asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) |x| -
      (calW (y.β s) + 2 * y.h s) = _
    rw [abs_of_pos hx0]; ring
  have hY : |Y + 2 * Real.log x| ≤ C₀ := by rw [hYasm]; exact hyh
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1'
  have hYhi : Y ≤ C₀ := by linarith [(abs_le.mp hY).2]
  have hYlo : -(chartB ρ (y.β s) (y.K s)) ≤ Y := by
    have hyl : -C₀ - 2 * Real.log x ≤ Y := by linarith [(abs_le.mp hY).1]
    have hlogx : Real.log x ≤ Real.log Re -
        ((calW (y.β s) - chartB ρ (y.β s) (y.K s)) / 2 + y.h s) := by
      have h1 := Real.log_le_log hx0 hx2
      have h2 : Real.log (Re / (y.state s).lam ρ) = Real.log Re -
          Real.log ((y.state s).lam ρ) := Real.log_div hRe.ne' hlam0.ne'
      have h3 : Real.log ((y.state s).lam ρ) =
          (calW (y.β s) - chartB ρ (y.β s) (y.K s)) / 2 + y.h s := Real.log_exp _
      linarith
    have hWlow : 2 * Real.log (y.β s) ≤ calW (y.β s) := by
      unfold calW
      linarith [Real.log_nonneg hlog1]
    have hlogβ : C₀ + |Real.log Re| + 1 ≤ Real.log (y.β s) := by
      have := Real.log_le_log (Real.exp_pos _) (hs_W.trans hβt)
      rwa [Real.log_exp] at this
    have := le_abs_self (Real.log Re)
    linarith
  have hCB : C₀ + 2 ≤ chartB ρ (y.β s) (y.K s) := by
    have := hs_C0.trans hβt
    linarith
  -- physical nonnegativity
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (y.state s).rawZv ν ρ T x := ⟨_, rfl⟩
  have hV' : V ≤ 2 := by rw [hVdef]; exact hV
  obtain ⟨hΘ0, hqΘ', hΘB⟩ := theta_facts hρ hβ0 hK0
  have hq0 : 0 < (y.state s).q := div_pos hβ0 hK0
  have hqΘ : (y.state s).q * (y.state s).Theta ρ = ρ * chartB ρ (y.β s) (y.K s) := by
    show y.β s / y.K s * (y.β s / ((ρ : ℝ) * y.K s)) ^ (1 / ((ρ : ℝ) - 1)) = _
    rw [hqΘ', ← hΘB, mul_assoc, Real.rpow_sub_one hΘ0.ne']
    field_simp
  have hYV : Y + V = (y.state s).q *
      (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ) := by
    rw [hYdef, hVdef]
    show (profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s)) +
      ((y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ) -
        profW ν (y.β s) x + (calW (y.β s) + 2 * y.h s)) = _
    ring
  have hT0 : 0 ≤ T (y.τ s) ((y.state s).lam ρ * x) := hctx.nonneg_T _ (hctx.τ_mem s hs) _
  have hρB : 0 < (ρ : ℝ) * chartB ρ (y.β s) (y.K s) := mul_pos hρ0 hB0
  have hHv : 0 ≤ 1 + (Y + V) / ((ρ : ℝ) * chartB ρ (y.β s) (y.K s)) := by
    rw [hYV]
    have e1 : 1 + (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) -
          (y.state s).Theta ρ) / ((ρ : ℝ) * chartB ρ (y.β s) (y.K s)) =
        (y.state s).q * T (y.τ s) ((y.state s).lam ρ * x) /
          ((ρ : ℝ) * chartB ρ (y.β s) (y.K s)) := by
      rw [mul_sub, hqΘ]
      field_simp
      ring
    rw [e1]
    exact div_nonneg (mul_nonneg hq0.le hT0) hρB.le
  have hcore := potential_core hρ1 hB0 hYlo hYhi hCB hC₀ hV' hHv
  have hQ0 : 0 ≤ lawQB ρ (chartB ρ (y.β s) (y.K s)) Y := by
    apply lawQB_nonneg hB0 hρ1
    have h1 : -(1 : ℝ) ≤ Y / ((ρ : ℝ) * chartB ρ (y.β s) (y.K s)) := by
      rw [le_div_iff₀ hρB]
      have : (1 : ℝ) * chartB ρ (y.β s) (y.K s) ≤ (ρ : ℝ) * chartB ρ (y.β s) (y.K s) :=
        mul_le_mul_of_nonneg_right (by linarith) hB0.le
      linarith
    linarith
  -- the anchor
  have hanc : |2 * Real.log (Dyn.refP ν (y.β s)) - calW (y.β s) - 2 * Real.log 2| ≤ 1 :=
    anchor_scale Fa
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hWh : calW (y.β s) + 2 * y.h s ≤ 2 * Real.log (Dyn.refP ν (y.β s)) + 3 := by
    linarith [(abs_le.mp hanc).1]
  have hE : profEvalE ν (y.β s) x = Real.exp (Y + (calW (y.β s) + 2 * y.h s)) := by
    rw [hYdef]
    show Real.exp (profW ν (y.β s) x) = Real.exp (profW ν (y.β s) x -
      (calW (y.β s) + 2 * y.h s) + (calW (y.β s) + 2 * y.h s))
    congr 1; ring
  refine ⟨by rw [← hYdef]; exact hQ0, hx1', ?_⟩
  rw [← hVdef, ← hYdef, hE, ← Real.exp_add]
  have hexp : Y + (calW (y.β s) + 2 * y.h s) +
      (V + lawQB ρ (chartB ρ (y.β s) (y.K s)) (Y + V)) ≤
      2 * Real.log (Dyn.refP ν (y.β s)) + (2 * C₀ + 7) := by linarith
  refine (Real.exp_le_exp.mpr hexp).trans (le_of_eq ?_)
  rw [Real.exp_add, show 2 * Real.log (Dyn.refP ν (y.β s)) =
    Real.log (Dyn.refP ν (y.β s)) + Real.log (Dyn.refP ν (y.β s)) by ring, Real.exp_add,
    Real.exp_log hP0]
  show _ = Real.exp (2 * C₀ + 7) * Dyn.refP ν (y.β s) ^ 2
  ring

end ThermoBlowup.DynCold
