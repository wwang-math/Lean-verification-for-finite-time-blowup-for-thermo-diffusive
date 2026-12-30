/-
Copyright (c) 2026. All rights reserved.

# Track EVIIA (Part 6): `#25 fimiv7:allpairinterface` and `#31 fimiv7:pair`

Delivers:
- **#25 Corollary `fimiv7:allpairinterface`** (`fimiv7_allpairinterface_of`): proves
  `fimiv7_allpairinterface_statement' PF ρ C χ` from `Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C`
  (already proved and audited in `DynVI_5.lean`), with **ZERO new `Need.*`** predicates.
  Includes:
  - unconditional logarithmic derivative bound for ALL `ρ : ℕ`,
  - majorant comparison `Δ² + B⁻¹ ≤ 𝒜 ≤ (2 K_+ / K_-)^p (Δ² + B⁻¹)`,
  - full 3-region burning-density `X`-norm and pointwise envelope bounds (`M = 2, m = 1`) from
    `RegionalHypH2` + `ChartCtx` + `ChartGaugeH1'` + `ThermalShape.thermal_shapes`,
    transferred to `s = s₀` via continuity and dominated convergence,
  - explicit `C^∞` `a`-parametrized slow-path majorant `allpairAfnA` comparable to `𝒜` up to `O(a)`,
  - exact identification of `R10.burnSource` with the explicit burning vector of `DynVI_5`,
  - exact algebraic split `(fimiv7:nonlinearsplit)`.
- **#31 Lemma `fimiv7:pair`** (`fimiv7_pair_statement''`, `fimiv7_pair_of`): proves the repaired
  statement adding `ContinuousOn y.k (Icc s₀ S)` (eliminating the Vitali non-measurable `y.k`
  counterexample to `IntegrableOn` in `fimiv7_pair_statement'`), chaining
  `filteredprepv6_columns_statement'`, `fimiv7_pinderivative_proved`, `chart_speed_two_sided_of_gauge`,
  `gamma_exp_moment`, and `Need.mode_classical_C1` (already declared in `DynVIIA2.lean`), with
  **ZERO new `Need.*`** predicates.
-/
import ThermoBlowup.DynVIIA5
import ThermoBlowup.DynVI_5
import ThermoBlowup.ThermalShape
import ThermoBlowup.GramCompatibility
import ThermoBlowup.PairImpulse
import ThermoBlowup.BoundChains
import ThermoBlowup.FimiDensity
import ThermoBlowup.DynStmt7

open Real Set Filter Topology MeasureTheory
open scoped ContDiff BoundedContinuousFunction

namespace ThermoBlowup.Dyn.VIIA

/-! ### 1. Elementary helpers: `lawQB`, log-derivative, slow-path majorant, and measurability -/

/-- Positive polynomial `1 + a`, dominating `max 1 a` on `[0, ∞)`. -/
private def posOneAdd : PosPoly := PosPoly.linear 1 1 one_pos zero_le_one

private lemma eval_posOneAdd (a : ℝ) : posOneAdd.eval a = 1 + a := by
  simp [posOneAdd, PosPoly.eval_linear]

/-- `R10.toLpOU` respects a.e. equality under `ouMeasure a`. -/
private lemma toLpOU_congr_ae {a : ℝ} {f g : ℝ → ℂ} (h : f =ᵐ[ouMeasure a] g) :
    R10.toLpOU a f = R10.toLpOU a g := by
  unfold R10.toLpOU
  by_cases hf : MemLp f 2 (ouMeasure a)
  · have hg : MemLp g 2 (ouMeasure a) := hf.ae_eq h
    simp only [hf, hg, ↓reduceDIte]
    exact Lp.ext (hf.coeFn_toLp.trans (h.trans hg.coeFn_toLp.symm))
  · have hg : ¬ MemLp g 2 (ouMeasure a) := fun h' => hf (h'.ae_eq h.symm)
    simp only [hf, hg, ↓reduceDIte]

/-- Elementary quadratic upper bound for `lawQB ρ B z` when `1 ≤ ρ`, `0 < B`, and `|z| ≤ ρ * B`. -/
lemma lawQB_le_sq_of_ge_one {ρ : ℕ} (hρ : 1 ≤ ρ) {B z : ℝ} (hB : 0 < B) (hz : |z| ≤ ρ * B) :
    lawQB ρ B z ≤ 2 ^ ρ * z ^ 2 / B := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  set t := z / (ρ * B)
  have ht : |t| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ρ * B), div_le_one (by positivity)]
    exact hz
  have hgeom : ∀ k : ℕ, (1 + t) ^ k - 1 = t * ∑ j ∈ Finset.range k, (1 + t) ^ j := fun k => by
    rw [← geom_sum_mul (1 + t) k]; ring
  have e : (1 + t) ^ ρ - 1 - ρ * t = t * ∑ k ∈ Finset.range ρ, ((1 + t) ^ k - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, hgeom ρ]
    ring
  have e2 : (1 + t) ^ ρ - 1 - ρ * t =
      t ^ 2 * ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (1 + t) ^ j := by
    rw [e]; simp_rw [hgeom]; rw [← Finset.mul_sum]; ring
  have hpos : 0 ≤ 1 + t := by linarith only [neg_abs_le t, ht]
  have hle2 : 1 + t ≤ 2 := by linarith only [le_abs_self t, ht]
  have hsum : ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (1 + t) ^ j ≤ (ρ : ℝ) ^ 2 * 2 ^ ρ := by
    calc ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (1 + t) ^ j
        ≤ ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (2 : ℝ) ^ ρ := by
          refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => ?_
          simp only [Finset.mem_range] at hk hj
          exact (pow_le_pow_left₀ hpos hle2 j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = ∑ k ∈ Finset.range ρ, (k : ℝ) * 2 ^ ρ := by simp [Finset.sum_const, Finset.card_range]
      _ ≤ ∑ k ∈ Finset.range ρ, (ρ : ℝ) * 2 ^ ρ := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_range] at hk
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) (by positivity)
      _ = (ρ : ℝ) ^ 2 * 2 ^ ρ := by simp [Finset.sum_const, Finset.card_range]; ring
  have h1 : (1 + t) ^ ρ - 1 - ρ * t ≤ (ρ : ℝ) ^ 2 * 2 ^ ρ * t ^ 2 := by
    rw [e2]
    calc t ^ 2 * ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (1 + t) ^ j
        ≤ t ^ 2 * ((ρ : ℝ) ^ 2 * 2 ^ ρ) := mul_le_mul_of_nonneg_left hsum (sq_nonneg t)
      _ = (ρ : ℝ) ^ 2 * 2 ^ ρ * t ^ 2 := by ring
  have hBt : B * (ρ * t) = z := by unfold t; field_simp
  calc lawQB ρ B z = B * ((1 + t) ^ ρ - 1 - ρ * t) := by unfold lawQB t; linear_combination hBt
    _ ≤ B * ((ρ : ℝ) ^ 2 * 2 ^ ρ * t ^ 2) := mul_le_mul_of_nonneg_left h1 hB.le
    _ = 2 ^ ρ * z ^ 2 / B := by unfold t; field_simp

/-- Elementary exponential damping bound: for `d ≥ 0`, `(1 + d)^2 * exp(-d / 16) ≤ 5000`. -/
private lemma one_add_sq_mul_exp_neg_div_16 {d : ℝ} (hd : 0 ≤ d) :
    (1 + d) ^ 2 * Real.exp (-(d / 16)) ≤ 5000 := by
  have hex : 1 + d / 32 ≤ Real.exp (d / 32) := by linarith only [Real.add_one_le_exp (d / 32)]
  have h1d : 1 + d ≤ 32 * (1 + d / 32) := by linarith only [hd]
  have hsq : (1 + d) ^ 2 ≤ (32 * Real.exp (d / 32)) ^ 2 := by
    have hle : 1 + d ≤ 32 * Real.exp (d / 32) := h1d.trans (mul_le_mul_of_nonneg_left hex (by norm_num))
    exact pow_le_pow_left₀ (by linarith only [hd]) hle 2
  have hex2 : (32 * Real.exp (d / 32)) ^ 2 * Real.exp (-(d / 16)) = 1024 := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    have h0 : (2 : ℕ) * (d / 32) + -(d / 16) = 0 := by push_cast; ring
    rw [h0, Real.exp_zero, mul_one]; norm_num
  calc (1 + d) ^ 2 * Real.exp (-(d / 16))
      ≤ (32 * Real.exp (d / 32)) ^ 2 * Real.exp (-(d / 16)) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = 1024 := hex2
    _ ≤ 5000 := by norm_num

/-- Unconditional logarithmic-derivative bound for the majorant
`Afn β' = M₀(refA ν β')^2 * β'^{2 - 2p} + (ρ K_+)^p * β'^{-p}` valid for EVERY `ρ : ℕ`. -/
private lemma allpair_logderiv_any_rho {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (ρ : ℕ)
    (C : CutsData) (M₀ : PosPoly) :
    ∃ (Clog β₀ : ℝ), 1 < β₀ ∧
      ∀ β ≥ β₀,
        let Afn := fun β' => M₀.eval (refA ν β') ^ 2 * β' ^ (2 - 2 * pExp ρ) +
          ((ρ : ℝ) * C.Kplus) ^ pExp ρ * β' ^ (-pExp ρ)
        |deriv Afn β / (Afn β * deriv (refA ν) β)| ≤ Clog := by
  obtain ⟨βS, hβS, hS⟩ := Dyn.V.ref_scale_bounds
  refine ⟨2 * (M₀.deg : ℝ) + |2 - 2 * pExp ρ| + |pExp ρ|, βS, by linarith only [hβS], fun β hβ => ?_⟩
  have hsc := hS ν hν β hβ
  have ha5 : 50000 ≤ refA ν β := hsc.1
  have ha_pos : 0 < refA ν β := by linarith only [ha5]
  have ha1 : 1 ≤ refA ν β := by linarith only [ha5]
  have hβ_pos : 0 < β := by linarith only [hβS, hβ]
  have hdA : HasDerivAt (refA ν) (deriv (refA ν) β) β := hsc.2.2.2.2.2.2.2.2.1
  have hβa'_lo : 19 / 10 ≤ β * deriv (refA ν) β := hsc.2.2.2.2.2.2.2.2.2.1
  have ha'_pos : 0 < deriv (refA ν) β := by
    have : (0 : ℝ) < β * deriv (refA ν) β := by linarith only [hβa'_lo]
    exact pos_of_mul_pos_right this hβ_pos.le
  set a := refA ν β
  set a' := deriv (refA ν) β
  set p := pExp ρ
  set c2 : ℝ := ((ρ : ℝ) * C.Kplus) ^ p
  have hc2_pos : 0 < c2 := by
    dsimp only [c2, p]
    by_cases hρ : 2 ≤ ρ
    · have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
      have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
      exact Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
    · have hp0 : pExp ρ = 0 := by
        unfold pExp
        have hcases : ρ = 0 ∨ ρ = 1 := by omega
        rcases hcases with rfl | rfl <;> norm_num
      rw [hp0, Real.rpow_zero]; norm_num
  have hM0_pos : 0 < M₀.eval a := M₀.eval_pos ha_pos.le
  have hA1_pos : 0 < M₀.eval a ^ 2 * β ^ (2 - 2 * p) :=
    mul_pos (sq_pos_of_pos hM0_pos) (Real.rpow_pos_of_pos hβ_pos _)
  have hA2_pos : 0 < c2 * β ^ (-p) :=
    mul_pos hc2_pos (Real.rpow_pos_of_pos hβ_pos _)
  have hdM : HasDerivAt (fun β' => M₀.eval (refA ν β')) (M₀.derivEval a * a') β := by
    change HasDerivAt (M₀.eval ∘ refA ν) (M₀.derivEval a * a') β
    exact (M₀.hasDerivAt_eval a).comp β hdA
  have hdM2 : HasDerivAt (fun β' => M₀.eval (refA ν β') ^ 2) (2 * M₀.eval a * (M₀.derivEval a * a')) β := by
    have h := hdM.fun_pow 2
    refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hdP1 : HasDerivAt (fun β' => β' ^ (2 - 2 * p)) ((2 - 2 * p) * β ^ (2 - 2 * p - 1)) β := by
    simpa using (hasDerivAt_id β).rpow_const (p := 2 - 2 * p) (Or.inl hβ_pos.ne')
  have hdP2 : HasDerivAt (fun β' => c2 * β' ^ (-p)) (c2 * ((-p) * β ^ (-p - 1))) β := by
    have h := (hasDerivAt_id β).rpow_const (p := -p) (Or.inl hβ_pos.ne')
    exact (h.const_mul c2).congr_deriv (by simp)
  have hdAfn : HasDerivAt (fun β' => M₀.eval (refA ν β') ^ 2 * β' ^ (2 - 2 * p) + c2 * β' ^ (-p))
      ((2 * M₀.eval a * (M₀.derivEval a * a')) * β ^ (2 - 2 * p) +
        M₀.eval a ^ 2 * ((2 - 2 * p) * β ^ (2 - 2 * p - 1)) +
        c2 * ((-p) * β ^ (-p - 1))) β :=
    (hdM2.mul hdP1).add hdP2
  dsimp only
  rw [show (fun β' => M₀.eval (refA ν β') ^ 2 * β' ^ (2 - 2 * pExp ρ) +
      ((ρ : ℝ) * C.Kplus) ^ pExp ρ * β' ^ (-pExp ρ)) =
      (fun β' => M₀.eval (refA ν β') ^ 2 * β' ^ (2 - 2 * p) + c2 * β' ^ (-p)) from rfl,
    hdAfn.deriv]
  set A1 := M₀.eval a ^ 2 * β ^ (2 - 2 * p)
  set A2 := c2 * β ^ (-p)
  set X := 2 * (M₀.derivEval a / M₀.eval a) + (2 - 2 * p) / (β * a')
  set Y := (-p) / (β * a')
  have hβp1 : β ^ (2 - 2 * p - 1) = β ^ (2 - 2 * p) / β := Real.rpow_sub_one hβ_pos.ne' (2 - 2 * p)
  have hβp2 : β ^ (-p - 1) = β ^ (-p) / β := Real.rpow_sub_one hβ_pos.ne' (-p)
  have hquot :
      ((2 * M₀.eval a * (M₀.derivEval a * a')) * β ^ (2 - 2 * p) +
        M₀.eval a ^ 2 * ((2 - 2 * p) * β ^ (2 - 2 * p - 1)) +
        c2 * ((-p) * β ^ (-p - 1))) / ((A1 + A2) * a') =
      (A1 * X + A2 * Y) / (A1 + A2) := by
    rw [hβp1, hβp2]
    dsimp only [A1, A2, X, Y]
    have hA_ne : M₀.eval a ^ 2 * β ^ (2 - 2 * p) + c2 * β ^ (-p) ≠ 0 := (add_pos hA1_pos hA2_pos).ne'
    field_simp [hA_ne, hM0_pos.ne', hβ_pos.ne', ha'_pos.ne']
  rw [show M₀.eval (refA ν β) ^ 2 * β ^ (2 - 2 * p) + c2 * β ^ (-p) = A1 + A2 from rfl, hquot]
  have hinv_le : (β * a')⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; exact Or.inr (by linarith only [hβa'_lo])
  have hMd_nn : 0 ≤ M₀.derivEval a / M₀.eval a := div_nonneg (M₀.derivEval_nonneg ha_pos.le) hM0_pos.le
  have hMd_le : M₀.derivEval a / M₀.eval a ≤ M₀.deg :=
    (M₀.derivEval_div_eval_le ha_pos).trans (div_le_self (Nat.cast_nonneg _) ha1)
  have hX : |X| ≤ 2 * (M₀.deg : ℝ) + |2 - 2 * p| + |p| := by
    dsimp only [X]
    calc |2 * (M₀.derivEval a / M₀.eval a) + (2 - 2 * p) / (β * a')|
        ≤ |2 * (M₀.derivEval a / M₀.eval a)| + |(2 - 2 * p) / (β * a')| := abs_add_le _ _
      _ = 2 * (M₀.derivEval a / M₀.eval a) + |2 - 2 * p| * (β * a')⁻¹ := by
          rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg hMd_nn, abs_div,
            abs_of_pos (mul_pos hβ_pos ha'_pos), div_eq_mul_inv |2 - 2 * p|]
      _ ≤ 2 * (M₀.deg : ℝ) + |2 - 2 * p| * 1 := by gcongr
      _ ≤ 2 * (M₀.deg : ℝ) + |2 - 2 * p| + |p| := by linarith only [abs_nonneg p]
  have hY : |Y| ≤ 2 * (M₀.deg : ℝ) + |2 - 2 * p| + |p| := by
    dsimp only [Y]
    calc |(-p) / (β * a')| = |p| * (β * a')⁻¹ := by
          rw [abs_div, abs_neg, abs_of_pos (mul_pos hβ_pos ha'_pos), div_eq_mul_inv]
      _ ≤ |p| * 1 := mul_le_mul_of_nonneg_left hinv_le (abs_nonneg p)
      _ ≤ 2 * (M₀.deg : ℝ) + |2 - 2 * p| + |p| := by
          have h1 : (0 : ℝ) ≤ 2 * (M₀.deg : ℝ) := by positivity
          have h2 : (0 : ℝ) ≤ |2 - 2 * p| := abs_nonneg _
          linarith only [h1, h2]
  exact logderiv_sum_bound hA1_pos hA2_pos hX hY

/-- Explicit `C^∞` `a`-parametrized majorant comparable to
`A_β = M₀(a)^2 * β^{2-2p} + (ρ K_+)^p * β^{-p}` up to `exp(7) * a` for `2 ≤ ρ`. -/
private noncomputable def allpairAfnA (ρ : ℕ) (C : CutsData) (M₀ : PosPoly) (a : ℝ) : ℝ :=
  M₀.eval a ^ 2 * Real.exp ((1 - pExp ρ) * a) +
    ((ρ : ℝ) * C.Kplus) ^ pExp ρ * Real.exp (-(pExp ρ / 2) * a)

/-- `allpairAfnA` is `C¹` on `[1, ∞)`, strictly positive, and has bounded logarithmic derivative. -/
private lemma allpairAfnA_regular {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData) (M₀ : PosPoly) :
    ContDiffOn ℝ 1 (allpairAfnA ρ C M₀) (Ici 1) ∧
    ∀ a ≥ (1 : ℝ),
      0 < allpairAfnA ρ C M₀ a ∧
      |derivWithin (allpairAfnA ρ C M₀) (Ici 1) a / allpairAfnA ρ C M₀ a| ≤
        2 * (M₀.deg : ℝ) + 2 * pExp ρ := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hp_pos : 0 < pExp ρ := lt_trans zero_lt_one hp1
  set p := pExp ρ
  set c2 : ℝ := ((ρ : ℝ) * C.Kplus) ^ p
  have hc2_pos : 0 < c2 := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  have hcd : ContDiff ℝ 1 (allpairAfnA ρ C M₀) := by
    unfold allpairAfnA
    refine ContDiff.add ?_ ?_
    · exact ((M₀.contDiff_eval.of_le (by simp)).pow 2).mul
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  refine ⟨hcd.contDiffOn, fun a ha => ?_⟩
  have ha_pos : 0 < a := by linarith only [ha]
  have hM0_pos : 0 < M₀.eval a := M₀.eval_pos ha_pos.le
  have hA1_pos : 0 < M₀.eval a ^ 2 * Real.exp ((1 - p) * a) :=
    mul_pos (sq_pos_of_pos hM0_pos) (Real.exp_pos _)
  have hA2_pos : 0 < c2 * Real.exp (-(p / 2) * a) :=
    mul_pos hc2_pos (Real.exp_pos _)
  have hd1 : HasDerivAt (fun x => M₀.eval x ^ 2 * Real.exp ((1 - p) * x))
      ((2 * M₀.eval a * M₀.derivEval a) * Real.exp ((1 - p) * a) +
        M₀.eval a ^ 2 * (Real.exp ((1 - p) * a) * (1 - p))) a := by
    have hm2 : HasDerivAt (fun x => M₀.eval x ^ 2) (2 * M₀.eval a * M₀.derivEval a) a := by
      have h := (M₀.hasDerivAt_eval a).fun_pow 2
      refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have he1 : HasDerivAt (fun x => Real.exp ((1 - p) * x)) (Real.exp ((1 - p) * a) * (1 - p)) a := by
      simpa [mul_one] using ((hasDerivAt_id a).const_mul (1 - p)).exp
    exact hm2.mul he1
  have hd2 : HasDerivAt (fun x => c2 * Real.exp (-(p / 2) * x))
      (c2 * (Real.exp (-(p / 2) * a) * (-(p / 2)))) a := by
    have he2 : HasDerivAt (fun x => Real.exp (-(p / 2) * x)) (Real.exp (-(p / 2) * a) * (-(p / 2))) a := by
      simpa [mul_one] using ((hasDerivAt_id a).const_mul (-(p / 2))).exp
    exact he2.const_mul c2
  have hd : HasDerivAt (allpairAfnA ρ C M₀)
      ((2 * M₀.eval a * M₀.derivEval a) * Real.exp ((1 - p) * a) +
        M₀.eval a ^ 2 * (Real.exp ((1 - p) * a) * (1 - p)) +
        c2 * (Real.exp (-(p / 2) * a) * (-(p / 2)))) a := hd1.add hd2
  refine ⟨add_pos hA1_pos hA2_pos, ?_⟩
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (1 : ℝ) a ha)]
  set A1 := M₀.eval a ^ 2 * Real.exp ((1 - p) * a)
  set A2 := c2 * Real.exp (-(p / 2) * a)
  set X := 2 * (M₀.derivEval a / M₀.eval a) + (1 - p)
  set Y := -(p / 2)
  have hrew : ((2 * M₀.eval a * M₀.derivEval a) * Real.exp ((1 - p) * a) +
        M₀.eval a ^ 2 * (Real.exp ((1 - p) * a) * (1 - p)) +
        c2 * (Real.exp (-(p / 2) * a) * (-(p / 2)))) / allpairAfnA ρ C M₀ a =
      (A1 * X + A2 * Y) / (A1 + A2) := by
    change _ / (A1 + A2) = _
    congr 1; dsimp only [A1, A2, X, Y]
    field_simp [hM0_pos.ne']
  rw [hrew]
  have hMd_nn : 0 ≤ M₀.derivEval a / M₀.eval a := div_nonneg (M₀.derivEval_nonneg ha_pos.le) hM0_pos.le
  have hMd_le : M₀.derivEval a / M₀.eval a ≤ M₀.deg :=
    (M₀.derivEval_div_eval_le ha_pos).trans (div_le_self (Nat.cast_nonneg _) ha)
  have h1mp : |1 - p| ≤ 2 * p := by
    rw [abs_of_neg (by linarith only [hp1])]; linarith only [hp1]
  have hX : |X| ≤ 2 * (M₀.deg : ℝ) + 2 * p := by
    dsimp only [X]
    calc |2 * (M₀.derivEval a / M₀.eval a) + (1 - p)|
        ≤ |2 * (M₀.derivEval a / M₀.eval a)| + |1 - p| := abs_add_le _ _
      _ = 2 * (M₀.derivEval a / M₀.eval a) + |1 - p| := by
          rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg hMd_nn]
      _ ≤ 2 * (M₀.deg : ℝ) + 2 * p := by linarith only [hMd_le, h1mp]
  have hY : |Y| ≤ 2 * (M₀.deg : ℝ) + 2 * p := by
    dsimp only [Y]
    rw [abs_neg, abs_of_pos (half_pos hp_pos)]
    have h1 : (0 : ℝ) ≤ 2 * (M₀.deg : ℝ) := by positivity
    linarith only [h1, hp_pos]
  exact logderiv_sum_bound hA1_pos hA2_pos hX hY

/-- Two-sided comparability between `allpairAfnA ρ C M₀ (refA ν β)` and
`A_β = M₀(refA ν β)^2 * β^{2-2p} + (ρ K_+)^p * β^{-p}` for `2 ≤ ρ` and large `β`. -/
private lemma allpairAfnA_comparable {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (C : CutsData) (M₀ : PosPoly) :
    ∃ β₀ : ℝ, 4 < β₀ ∧ ∀ β ≥ β₀,
      let a := refA ν β
      let Aβ := M₀.eval a ^ 2 * β ^ (2 - 2 * pExp ρ) +
        ((ρ : ℝ) * C.Kplus) ^ pExp ρ * β ^ (-pExp ρ)
      Aβ ≤ Real.exp 7 * a * allpairAfnA ρ C M₀ a ∧
      allpairAfnA ρ C M₀ a ≤ Real.exp 7 * a * Aβ := by
  obtain ⟨βA, hA⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βS, hβS, hS⟩ := Dyn.V.ref_scale_bounds
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hp2 : pExp ρ ≤ 2 := by
    unfold pExp
    have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  refine ⟨max (max βA βS) (Real.exp 4),
    lt_of_lt_of_le hβS (le_trans (le_max_right _ _) (le_max_left _ _)), fun β hβ => ?_⟩
  have hβA : βA ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβS' : βS ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβe : Real.exp 4 ≤ β := le_trans (le_max_right _ _) hβ
  have hsc := hS ν hν β hβS'
  have ha5 : 50000 ≤ refA ν β := hsc.1
  have hlog_le_a : Real.log β ≤ refA ν β := hsc.2.1
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlog4 : 4 ≤ Real.log β := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos _) hβe
  have hlog_pos : 0 < Real.log β := by linarith only [hlog4]
  have ha_pos : 0 < refA ν β := by linarith only [ha5]
  have ha1 : 1 ≤ refA ν β := by linarith only [ha5]
  have haβ : |refA ν β - 2 * Real.log β| ≤ Real.log (Real.log β) + 7 :=
    ((hA ν hν).2.2.2.2.2.2.2 β hβA).2.2.2.2.2.2.2.2.2.1
  have hll_le : Real.log (Real.log β) ≤ Real.log (refA ν β) :=
    Real.log_le_log hlog_pos hlog_le_a
  have habs_a : |refA ν β - 2 * Real.log β| ≤ Real.log (refA ν β) + 7 := by linarith only [haβ, hll_le]
  have hlo_a : 2 * Real.log β - Real.log (refA ν β) - 7 ≤ refA ν β := by
    linarith only [(abs_le.mp habs_a).1]
  have hhi_a : refA ν β ≤ 2 * Real.log β + Real.log (refA ν β) + 7 := by
    linarith only [(abs_le.mp habs_a).2]
  set a := refA ν β
  set p := pExp ρ
  have hexp_ratio : ∀ r : ℝ, 0 ≤ r → r ≤ 2 →
      β ^ (-r) ≤ Real.exp 7 * a * Real.exp (-(r / 2) * a) ∧
      Real.exp (-(r / 2) * a) ≤ Real.exp 7 * a * β ^ (-r) := by
    intro r hr0 hr2
    have hlog_a_nn : 0 ≤ Real.log a := Real.log_nonneg ha1
    have hβr : β ^ (-r) = Real.exp (-r * Real.log β) := by
      rw [Real.rpow_def_of_pos hβ_pos]; congr 1; ring
    have ha_exp : Real.exp (Real.log a) = a := Real.exp_log ha_pos
    have h1 : -r * Real.log β ≤ -(r / 2) * a + 7 + Real.log a := by
      have hsub : -r * Real.log β - (-(r / 2) * a) = (r / 2) * (a - 2 * Real.log β) := by ring
      have hbd : (r / 2) * (a - 2 * Real.log β) ≤ 1 * (Real.log a + 7) := by
        calc (r / 2) * (a - 2 * Real.log β)
            ≤ (r / 2) * (Real.log a + 7) :=
              mul_le_mul_of_nonneg_left (by linarith only [hhi_a]) (by positivity)
          _ ≤ 1 * (Real.log a + 7) :=
              mul_le_mul_of_nonneg_right (by linarith only [hr2]) (by linarith only [hlog_a_nn])
      linarith only [hsub, hbd]
    have h2 : -(r / 2) * a ≤ -r * Real.log β + 7 + Real.log a := by
      have hsub : -(r / 2) * a - (-r * Real.log β) = (r / 2) * (2 * Real.log β - a) := by ring
      have hbd : (r / 2) * (2 * Real.log β - a) ≤ 1 * (Real.log a + 7) := by
        calc (r / 2) * (2 * Real.log β - a)
            ≤ (r / 2) * (Real.log a + 7) :=
              mul_le_mul_of_nonneg_left (by linarith only [hlo_a]) (by positivity)
          _ ≤ 1 * (Real.log a + 7) :=
              mul_le_mul_of_nonneg_right (by linarith only [hr2]) (by linarith only [hlog_a_nn])
      linarith only [hsub, hbd]
    refine ⟨?_, ?_⟩
    · rw [hβr]
      calc Real.exp (-r * Real.log β)
          ≤ Real.exp (-(r / 2) * a + 7 + Real.log a) := Real.exp_le_exp.mpr h1
        _ = Real.exp 7 * a * Real.exp (-(r / 2) * a) := by
            rw [Real.exp_add, Real.exp_add, ha_exp]; ring
    · rw [hβr]
      calc Real.exp (-(r / 2) * a)
          ≤ Real.exp (-r * Real.log β + 7 + Real.log a) := Real.exp_le_exp.mpr h2
        _ = Real.exp 7 * a * Real.exp (-r * Real.log β) := by
            rw [Real.exp_add, Real.exp_add, ha_exp]; ring
  have hr1 := hexp_ratio (2 * p - 2) (by linarith only [hp1]) (by linarith only [hp2])
  have hr2 := hexp_ratio p (by linarith only [hp1]) hp2
  have heq1a : -(2 * p - 2) = 2 - 2 * p := by ring
  have heq1b : -((2 * p - 2) / 2) * a = (1 - p) * a := by ring
  rw [heq1a, heq1b] at hr1
  have hc1_nn : 0 ≤ M₀.eval a ^ 2 := sq_nonneg _
  have hc2_nn : 0 ≤ ((ρ : ℝ) * C.Kplus) ^ p := Real.rpow_nonneg (mul_pos hρ0 hKp0).le _
  dsimp only
  unfold allpairAfnA
  constructor
  · have t1 := mul_le_mul_of_nonneg_left hr1.1 hc1_nn
    have t2 := mul_le_mul_of_nonneg_left hr2.1 hc2_nn
    linarith only [t1, t2]
  · have t1 := mul_le_mul_of_nonneg_left hr1.2 hc1_nn
    have t2 := mul_le_mul_of_nonneg_left hr2.2 hc2_nn
    linarith only [t1, t2]

/-- Joint continuity of `(t, x) ↦ profF ν (β t) x` and `(t, x) ↦ profW ν (β t) x` on
`Icc s₀ S ×ˢ Icc 0 X`, from `ProfileC1.assemblev3_theorem`. -/
private lemma profF_profW_joint_continuousOn {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ βAs : ℝ, ∀ {s₀ S : ℝ} {β : ℝ → ℝ},
      ContinuousOn β (Icc s₀ S) → (∀ t ∈ Icc s₀ S, βAs ≤ β t) →
      ∀ X ≥ (0 : ℝ),
        ContinuousOn (fun p : ℝ × ℝ => profF ν (β p.1) p.2) (Icc s₀ S ×ˢ Icc 0 X) ∧
        ContinuousOn (fun p : ℝ × ℝ => profW ν (β p.1) p.2) (Icc s₀ S ×ˢ Icc 0 X) := by
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  refine ⟨βAs, fun {s₀ S β} hβ_cont hβ_ge X hX => ?_⟩
  have hAs_all := hAs ν hν
  have hbcf_joint : ∀ (G : ℝ → (Icc (0 : ℝ) X →ᵇ ℝ)),
      ContinuousOn G (Ici βAs) →
      ContinuousOn (fun p : ℝ × ℝ => if hx : p.2 ∈ Icc 0 X then G p.1 ⟨p.2, hx⟩ else 0) (Ici βAs ×ˢ Icc 0 X) := by
    intro G hG p hp
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hG₁⟩ := Metric.continuousWithinAt_iff.mp (hG p.1 hp.1) (ε / 2) (by linarith only [hε])
    obtain ⟨δ₂, hδ₂, hGp₂⟩ := Metric.continuousWithinAt_iff.mp
      ((G p.1).continuous.continuousWithinAt (s := univ) (x := ⟨p.2, hp.2⟩)) (ε / 2) (by linarith only [hε])
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hd => ?_⟩
    simp only [hp.2, hq.2, ↓reduceDIte]
    have hd1 : dist q.1 p.1 < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (min_le_left _ _))
    have hd2 : dist (⟨q.2, hq.2⟩ : Icc (0 : ℝ) X) ⟨p.2, hp.2⟩ < δ₂ :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_right _ _))
    have h1 : dist (G q.1 ⟨q.2, hq.2⟩) (G p.1 ⟨q.2, hq.2⟩) < ε / 2 :=
      lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist _) (hG₁ hq.1 hd1)
    have h2 : dist (G p.1 ⟨q.2, hq.2⟩) (G p.1 ⟨p.2, hp.2⟩) < ε / 2 := hGp₂ (mem_univ _) hd2
    calc dist (G q.1 ⟨q.2, hq.2⟩) (G p.1 ⟨p.2, hp.2⟩)
        ≤ dist (G q.1 ⟨q.2, hq.2⟩) (G p.1 ⟨q.2, hq.2⟩) + dist (G p.1 ⟨q.2, hq.2⟩) (G p.1 ⟨p.2, hp.2⟩) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hF_jcont : ContinuousOn (fun p : ℝ × ℝ => profF ν p.1 p.2) (Ici βAs ×ˢ Icc 0 X) := by
    have hC := hbcf_joint (ProfileC1.refFBcfIcc canonK canonK' ν X) (hAs_all.2.2.2.2.2.1 X hX).1.continuousOn
    refine hC.congr fun p hp => ?_
    simp only [hp.2, ↓reduceDIte, ProfileC1.refFBcfIcc]
    have hsm_p := (hAs_all.2.2.2.2.2.2.2 p.1 hp.1).2.2.2.2.2.2.1.1.continuousOn.mono
      (Icc_subset_Ici_self : Icc (0 : ℝ) X ⊆ Ici 0)
    simp only [hsm_p, ↓reduceDIte]; exact Dyn.V.profF_eq_pc1 hp.2.1
  have hW_jcont : ContinuousOn (fun p : ℝ × ℝ => profW ν p.1 p.2) (Ici βAs ×ˢ Icc 0 X) := by
    have hC := hbcf_joint (ProfileC1.refWBcfIcc canonK canonK' ν X) (hAs_all.2.2.2.2.2.1 X hX).2.continuousOn
    refine hC.congr fun p hp => ?_
    simp only [hp.2, ↓reduceDIte, ProfileC1.refWBcfIcc]
    have hsm_p := (hAs_all.2.2.2.2.2.2.2 p.1 hp.1).2.2.2.2.2.2.1.2.continuousOn.mono
      (Icc_subset_Ici_self : Icc (0 : ℝ) X ⊆ Ici 0)
    simp only [hsm_p, ↓reduceDIte]; exact Dyn.V.profW_eq_pc1 hp.2.1
  have hmap : ContinuousOn (fun p : ℝ × ℝ => (β p.1, p.2)) (Icc s₀ S ×ˢ Icc 0 X) :=
    (hβ_cont.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).continuousOn
      (fun p (hp : p ∈ Icc s₀ S ×ˢ Icc 0 X) => hp.1)).prodMk
      (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)).continuousOn
  have hcomp : ∀ (G : ℝ → ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Ici βAs ×ˢ Icc 0 X) →
      ContinuousOn (fun p : ℝ × ℝ => G (β p.1) p.2) (Icc s₀ S ×ˢ Icc 0 X) :=
    fun G hG => hG.comp hmap fun p hp => ⟨hβ_ge p.1 hp.1, hp.2⟩
  exact ⟨hcomp (profF ν) hF_jcont, hcomp (profW ν) hW_jcont⟩

/-- Joint continuity on `Icc s₀ S ×ˢ Icc 0 X` and global measurability of the truncated burning
density `(t, x) ↦ if t ∈ Icc s₀ S ∧ 0 ≤ x then burnDensity ν ρ χ F T (y.state t) x else 0`. -/
private lemma burnDensity_joint_cont_and_measurable {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ βAs : ℝ, ∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ}
      {y : ChartTraj} {s₀ S : ℝ},
      2 ≤ ρ → IsPhysCutoff R χ →
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
      (∀ t ∈ Icc s₀ S, βAs ≤ y.β t) →
      (∀ X ≥ (0 : ℝ), ContinuousOn (fun p : ℝ × ℝ => burnDensity ν ρ χ F T (y.state p.1) p.2)
        (Icc s₀ S ×ˢ Icc 0 X)) ∧
      Measurable (Function.uncurry fun t x =>
        if t ∈ Icc s₀ S ∧ 0 ≤ x then burnDensity ν ρ χ F T (y.state t) x else 0) := by
  obtain ⟨βAs, hFW⟩ := profF_profW_joint_continuousOn hν
  refine ⟨βAs, fun {ρ R χ F₀ T₀ F T τmax y s₀ S} hρ hχ hctx hβAs => ?_⟩
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hcβ : ContinuousOn y.β (Icc s₀ S) := hctx.cont_β
  have hcK : ContinuousOn y.K (Icc s₀ S) := hctx.cont_K
  have hch : ContinuousOn y.h (Icc s₀ S) := hctx.cont_h
  have hcτ : ContinuousOn y.τ (Icc s₀ S) := hctx.cont_τ
  have hc_calW : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ S) := by
    unfold calW
    have hlogβ : ContinuousOn (fun t => Real.log (y.β t)) (Icc s₀ S) :=
      hcβ.log fun t ht => (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne'
    have hll : ContinuousOn (fun t => Real.log (Real.log (y.β t))) (Icc s₀ S) :=
      hlogβ.log fun t ht => (Real.log_pos (hctx.β_gt_one t ht)).ne'
    exact (continuousOn_const.mul hlogβ).add (continuousOn_const.mul hll)
  have hc_q : ContinuousOn (fun t => (y.state t).q) (Icc s₀ S) := by
    unfold ChartState.q ChartTraj.state
    exact hcβ.div hcK fun t ht => (hctx.K_pos t ht).ne'
  have hc_B : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ S) := by
    unfold ChartState.B chartB ChartTraj.state
    refine ContinuousOn.rpow_const (hcβ.div (continuousOn_const.mul hcK) fun t ht =>
      (mul_pos hρ0 (hctx.K_pos t ht)).ne') fun t ht => Or.inl ?_
    exact (div_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht)) (mul_pos hρ0 (hctx.K_pos t ht))).ne'
  have hc_Theta : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ S) := by
    unfold ChartState.Theta ChartTraj.state
    refine ContinuousOn.rpow_const (hcβ.div (continuousOn_const.mul hcK) fun t ht =>
      (mul_pos hρ0 (hctx.K_pos t ht)).ne') fun t ht => Or.inl ?_
    exact (div_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht)) (mul_pos hρ0 (hctx.K_pos t ht))).ne'
  have hc_lam : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ S) := by
    unfold ChartState.lam ChartTraj.state
    exact Real.continuous_exp.comp_continuousOn (((hc_calW.sub hc_B).div_const 2).add hch)
  have hc_Wh : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ S) := by
    unfold ChartState.Wh ChartTraj.state
    exact hc_calW.add (continuousOn_const.mul hch)
  have hjcont : ∀ X ≥ (0 : ℝ),
      ContinuousOn (fun p : ℝ × ℝ => burnDensity ν ρ χ F T (y.state p.1) p.2) (Icc s₀ S ×ˢ Icc 0 X) := by
    intro X hX
    set Sset : Set (ℝ × ℝ) := Icc s₀ S ×ˢ Icc 0 X
    have hfst : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc s₀ S) →
        ContinuousOn (fun p : ℝ × ℝ => g p.1) Sset := fun hg =>
      hg.comp continuous_fst.continuousOn fun _ hp => hp.1
    obtain ⟨hcF_p, hcW_p⟩ := hFW hcβ hβAs X hX
    have hcE_p : ContinuousOn (fun p : ℝ × ℝ => profEvalE ν (y.β p.1) p.2) Sset :=
      Real.continuous_exp.comp_continuousOn hcW_p
    have hlamx : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).lam ρ * p.2) Sset :=
      (hfst hc_lam).mul continuous_snd.continuousOn
    have hmapFT : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) Sset :=
      (hfst hcτ).prodMk hlamx
    have hcF_sol : ContinuousOn (fun p : ℝ × ℝ => F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) Sset :=
      hctx.sol.cont_F.comp hmapFT fun p hp => ⟨hctx.τ_mem p.1 hp.1, trivial⟩
    have hcT_sol : ContinuousOn (fun p : ℝ × ℝ => T (y.τ p.1) ((y.state p.1).lam ρ * p.2)) Sset :=
      hctx.sol.cont_T.comp hmapFT fun p hp => ⟨hctx.τ_mem p.1 hp.1, trivial⟩
    have hcu : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).rawZu ν ρ F p.2) Sset := by
      unfold ChartState.rawZu
      exact (((hfst hc_q).mul continuousOn_const).mul hcF_sol).sub hcF_p
    have hcv : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).rawZv ν ρ T p.2) Sset := by
      unfold ChartState.rawZv
      exact (((hfst hc_q).mul (hcT_sol.sub (hfst hc_Theta))).sub hcW_p).add (hfst hc_Wh)
    have hcyh : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).yh ν p.2) Sset := by
      unfold ChartState.yh
      exact hcW_p.sub (hfst hc_Wh)
    have hcQ : ContinuousOn (fun p : ℝ × ℝ =>
        lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + (y.state p.1).rawZv ν ρ T p.2)) Sset := by
      unfold lawQB
      have hdiv : ContinuousOn (fun p : ℝ × ℝ =>
          ((y.state p.1).yh ν p.2 + (y.state p.1).rawZv ν ρ T p.2) / ((ρ : ℝ) * (y.state p.1).B ρ)) Sset := by
        refine (hcyh.add hcv).div (continuousOn_const.mul (hfst hc_B)) fun p hp => ?_
        have hBpos : 0 < (y.state p.1).B ρ := by
          unfold ChartState.B chartB ChartTraj.state
          exact Real.rpow_pos_of_pos (div_pos (lt_trans zero_lt_one (hctx.β_gt_one p.1 hp.1))
            (mul_pos hρ0 (hctx.K_pos p.1 hp.1))) _
        exact (mul_pos hρ0 hBpos).ne'
      exact ((hfst hc_B).mul (((continuousOn_const.add hdiv).pow ρ).sub continuousOn_const)).sub
        (hcyh.add hcv)
    have hcχ : ContinuousOn (fun p : ℝ × ℝ => χ ((y.state p.1).lam ρ * p.2)) Sset :=
      hχ.1.continuous.comp_continuousOn hlamx
    unfold burnDensity
    exact (hcχ.mul (Real.continuous_sqrt.comp_continuousOn hcE_p)).mul
      ((((((hcF_p.add hcu).mul (Real.continuous_exp.comp_continuousOn (hcv.add hcQ))).sub
        hcF_p).sub hcu).sub (hcF_p.mul hcv)))
  refine ⟨hjcont, ?_⟩
  let fn : ℕ → ℝ × ℝ → ℝ := fun n =>
    (Icc s₀ S ×ˢ Icc (0 : ℝ) (n + 1 : ℝ)).piecewise
      (fun p : ℝ × ℝ => burnDensity ν ρ χ F T (y.state p.1) p.2) (fun _ => 0)
  have hfn_m : ∀ n : ℕ, Measurable (fn n) := fun n =>
    (hjcont (n + 1 : ℝ) (by positivity)).measurable_piecewise continuousOn_const
      (measurableSet_Icc.prod measurableSet_Icc)
  refine measurable_of_tendsto_metrizable hfn_m (tendsto_pi_nhds.mpr fun p => ?_)
  by_cases hp : p.1 ∈ Icc s₀ S ∧ 0 ≤ p.2
  · obtain ⟨N, hN⟩ := exists_nat_gt p.2
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hmem : p ∈ Icc s₀ S ×ˢ Icc (0 : ℝ) (n + 1 : ℝ) :=
      ⟨hp.1, hp.2, by have hN' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith only [hN, hN']⟩
    simp only [fn, Function.uncurry, Set.piecewise, hmem, hp, and_self, ↓reduceIte]
  · refine tendsto_const_nhds.congr fun n => ?_
    have hnot : p ∉ Icc s₀ S ×ˢ Icc (0 : ℝ) (n + 1 : ℝ) := fun h => hp ⟨h.1, h.2.1⟩
    simp only [fn, Function.uncurry, Set.piecewise, hnot, hp, ↓reduceIte]

/-- Exact identification of `R10.burnSource` applied to `√(E_t / E_s) * h_t` with the explicit
burning vector `(-√E_t h_t, ν⁻¹ √E_t h_t)` of `DynVI_5`, whenever `h_t` is measurable and
compactly supported on `[0, B_x]` with bounded values on `[0, B_x]`. -/
private lemma burnSource_eq_explicit_of_compact_supp {ν βs βt as : ℝ} {D : ProfileCoupledData ν βs as}
    {ht : ℝ → ℝ} {Bx Mh Et_hi Es_lo : ℝ}
    (hMh : 0 ≤ Mh) (hEt_hi : 0 ≤ Et_hi) (hEs_lo : 0 < Es_lo)
    (hht_m : Measurable ht)
    (hht_supp : ∀ x > Bx, ht x = 0)
    (hht_bd : ∀ x ∈ Icc 0 Bx, |ht x| ≤ Mh)
    (hEt_m : Measurable (profEvalE ν βt))
    (hEs_m : Measurable (profEvalE ν βs))
    (hEt_bd : ∀ x ∈ Icc 0 Bx, profEvalE ν βt x ≤ Et_hi)
    (hEs_bd : ∀ x ∈ Icc 0 Bx, Es_lo ≤ profEvalE ν βs x) :
    R10.burnSource ν D.prof
      (R10.toLpOU as (fun x => (√(profEvalE ν βt x / profEvalE ν βs x) * ht x : ℂ))) =
    (R10.toLpOU as (fun x => (-(√(profEvalE ν βt x) * ht x) : ℂ)),
     R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν βt x) * ht x : ℂ))) := by
  have ha_pos : 0 < as := D.ha
  set f_in : ℝ → ℝ := fun x => √(profEvalE ν βt x / profEvalE ν βs x) * ht x
  set f_u : ℝ → ℝ := fun x => -(√(profEvalE ν βt x) * ht x)
  set f_v : ℝ → ℝ := fun x => ν⁻¹ * √(profEvalE ν βt x) * ht x
  have hfin_m : Measurable f_in := ((hEt_m.div hEs_m).sqrt).mul hht_m
  have hfu_m : Measurable f_u := (hEt_m.sqrt.mul hht_m).neg
  have hfv_m : Measurable f_v := (measurable_const.mul hEt_m.sqrt).mul hht_m
  have hfin_mem : MemLp (fun x => (f_in x : ℂ)) 2 (ouMeasure as) := by
    refine memLp_ouMeasure_of_poly_bound (M := √(Et_hi / Es_lo) * Mh) ha_pos 0 hfin_m fun x hx => ?_
    rw [pow_zero, mul_one]
    by_cases hle : x ≤ Bx
    · dsimp only [f_in]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hrat : profEvalE ν βt x / profEvalE ν βs x ≤ Et_hi / Es_lo :=
        div_le_div₀ hEt_hi (hEt_bd x ⟨hx, hle⟩) hEs_lo (hEs_bd x ⟨hx, hle⟩)
      exact mul_le_mul (Real.sqrt_le_sqrt hrat) (hht_bd x ⟨hx, hle⟩) (abs_nonneg _) (Real.sqrt_nonneg _)
    · dsimp only [f_in]; rw [hht_supp x (lt_of_not_ge hle), mul_zero, abs_zero]; positivity
  have hfu_mem : MemLp (fun x => (f_u x : ℂ)) 2 (ouMeasure as) := by
    refine memLp_ouMeasure_of_poly_bound (M := √Et_hi * Mh) ha_pos 0 hfu_m fun x hx => ?_
    rw [pow_zero, mul_one]
    by_cases hle : x ≤ Bx
    · dsimp only [f_u]; rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (Real.sqrt_le_sqrt (hEt_bd x ⟨hx, hle⟩)) (hht_bd x ⟨hx, hle⟩)
        (abs_nonneg _) (Real.sqrt_nonneg _)
    · dsimp only [f_u]; rw [hht_supp x (lt_of_not_ge hle), mul_zero, neg_zero, abs_zero]; positivity
  have hfv_mem : MemLp (fun x => (f_v x : ℂ)) 2 (ouMeasure as) := by
    refine memLp_ouMeasure_of_poly_bound (M := |ν⁻¹| * √Et_hi * Mh) ha_pos 0 hfv_m fun x hx => ?_
    rw [pow_zero, mul_one]
    by_cases hle : x ≤ Bx
    · dsimp only [f_v]; rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : √(profEvalE ν βt x) * |ht x| ≤ √Et_hi * Mh :=
        mul_le_mul (Real.sqrt_le_sqrt (hEt_bd x ⟨hx, hle⟩)) (hht_bd x ⟨hx, hle⟩)
          (abs_nonneg _) (Real.sqrt_nonneg _)
      calc |ν⁻¹| * √(profEvalE ν βt x) * |ht x|
          = |ν⁻¹| * (√(profEvalE ν βt x) * |ht x|) := by ring
        _ ≤ |ν⁻¹| * (√Et_hi * Mh) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |ν⁻¹| * √Et_hi * Mh := by ring
    · dsimp only [f_v]; rw [hht_supp x (lt_of_not_ge hle), mul_zero, abs_zero]; positivity
  have hfin_eq_c : (fun x => (√(profEvalE ν βt x / profEvalE ν βs x) * ht x : ℂ)) =
      fun x => (f_in x : ℂ) := funext fun x => by dsimp only [f_in]; push_cast; rfl
  have hfu_eq_c : (fun x => (-(√(profEvalE ν βt x) * ht x) : ℂ)) =
      fun x => (f_u x : ℂ) := funext fun x => by dsimp only [f_u]; push_cast; rfl
  have hfv_eq_c : (fun x => (ν⁻¹ * √(profEvalE ν βt x) * ht x : ℂ)) =
      fun x => (f_v x : ℂ) := funext fun x => by dsimp only [f_v]; push_cast; rfl
  rw [hfin_eq_c, hfu_eq_c, hfv_eq_c]
  set hin : HSpace as := R10.toLpOU as (fun x => (f_in x : ℂ))
  have hin_ae : (hin : ℝ → ℂ) =ᵐ[ouMeasure as] fun x => (f_in x : ℂ) := by
    dsimp only [hin]; rw [R10.toLpOU_eq_of_memLp hfin_mem]; exact hfin_mem.coeFn_toLp
  have hpos_ae : ∀ᵐ x ∂(ouMeasure as), (0 : ℝ) < x :=
    (withDensity_absolutelyContinuous (volume.restrict (Ioi (0 : ℝ))) _).ae_le
      (ae_restrict_mem (μ := volume) measurableSet_Ioi)
  have hSE_eq : ∀ᵐ x ∂(ouMeasure as), ((D.prof.SE.op hin : HSpace as) : ℝ → ℂ) x =
      ((√(profEvalE ν βt x) * ht x : ℝ) : ℂ) := by
    filter_upwards [D.prof.SE.op_ae hin, hin_ae, hpos_ae] with x hSE h1 hx0
    rw [hSE, h1]
    have hSEf : D.prof.SE.f x = √(profEvalE ν βs x) := by
      change √(D.prof.E x) = √(profEvalE ν βs x)
      rw [D.hE_eq, ← profEvalE_eq_profE hx0.le]
    rw [hSEf]
    dsimp only [f_in]
    have hEt_nn : 0 ≤ profEvalE ν βt x := (Real.exp_pos _).le
    have hEs_pos : 0 < √(profEvalE ν βs x) := Real.sqrt_pos.mpr (Real.exp_pos _)
    have hreal : √(profEvalE ν βs x) * (√(profEvalE ν βt x / profEvalE ν βs x) * ht x) =
        √(profEvalE ν βt x) * ht x := by
      rw [Real.sqrt_div hEt_nn]; field_simp [hEs_pos.ne']
    have hC := congrArg Complex.ofReal hreal
    simpa only [Complex.ofReal_mul] using hC
  refine Prod.ext ?_ ?_
  · rw [R10.burnSource_fst]
    refine Lp.ext ?_
    have hfu_ae : (R10.toLpOU as (fun x => (f_u x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as] fun x => (f_u x : ℂ) := by
      rw [R10.toLpOU_eq_of_memLp hfu_mem]; exact hfu_mem.coeFn_toLp
    filter_upwards [Lp.coeFn_neg (D.prof.SE.op hin), hSE_eq, hfu_ae] with x hneg hSE hfu
    rw [hneg, Pi.neg_apply, hSE, hfu]; dsimp only [f_u]; push_cast; ring
  · rw [R10.burnSource_snd]
    refine Lp.ext ?_
    have hfv_ae : (R10.toLpOU as (fun x => (f_v x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as] fun x => (f_v x : ℂ) := by
      rw [R10.toLpOU_eq_of_memLp hfv_mem]; exact hfv_mem.coeFn_toLp
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (D.prof.SE.op hin), hSE_eq, hfv_ae] with x hsm hSE hfv
    rw [hsm, Pi.smul_apply, smul_eq_mul, hSE, hfv]; dsimp only [f_v]; push_cast; ring

/-! ### 2. Three-region burning density bounds (`M = 2, m = 1`) from `RegionalHypH2` + `ChartCtx` -/

/-- Upper bound on the profile peak `wf = sSup (profW ν β '' Ici 0)` and on `d(x) = wf - profW ν β x`
on `[ζ, b_h]`, together with `0 ≤ d(x)` everywhere on `[0, ∞)`, from `ThermalShape.thermal_shapes`. -/
private lemma profile_depth_and_peak_bounds {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (C : CutsData) :
    ∃ β₀ : ℝ, 4 < β₀ ∧ ∀ β ≥ β₀,
      let a := refA ν β
      let P := refP ν β
      let wf := sSup (profW ν β '' Ici 0)
      let d := fun x => wf - profW ν β x
      let ζ := cutPoint (-C.Kc) P
      let bh := cutPoint C.Kh P
      1 / 2 ≤ ζ ∧ ζ < 1 ∧ 1 < bh ∧ bh ≤ 2 ∧
      (∀ x ≥ 0, profEvalE ν β x ≤ 10 ^ 4 * P ^ 2) ∧
      (∀ x ≥ 1, P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ profEvalE ν β x) ∧
      (∀ x ≥ 0, 0 ≤ d x ∧ profEvalE ν β x ≤ 10 ^ 4 * P ^ 2 * Real.exp (-d x)) ∧
      (∀ x ∈ Icc ζ bh, d x ≤ (3 * C.Kc + 25 + |innerC0|) * a) ∧
      bh - ζ ≤ 3 * (C.Kh + C.Kc) * a / P := by
  obtain ⟨βT, hT⟩ := thermal_shapes canonColdFamily
  obtain ⟨βS, hβS, hS⟩ := Dyn.V.ref_scale_bounds
  have hKh_pos : 0 < C.Kh := lt_trans (by linarith only [C.hKf]) C.hKh
  have hKc_pos : 0 < C.Kc := C.hKc
  have hlogP_lim : Tendsto (fun β : ℝ => Real.log (refP ν β) / refP ν β) atTop (𝓝 0) := by
    have hP_top : Tendsto (refP ν) atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_ge_atTop βS |>.mono fun β hβ => (hS ν hν β hβ).2.2.2.2.2.1)
        tendsto_id
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.congr
        fun x => by simp only [Real.rpow_one]
    exact h1.comp hP_top
  set cK : ℝ := max C.Kc C.Kh + 1
  have hcK_pos : 0 < cK := by dsimp only [cK]; positivity
  have hsmall_ev := hlogP_lim.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / (4 * cK) by positivity))
  rw [eventually_atTop] at hsmall_ev
  obtain ⟨βL, hβL⟩ := hsmall_ev
  have hminK_pos : 0 < min C.Kc C.Kh := lt_min hKc_pos hKh_pos
  set β_c0 := Real.exp ((|innerC0| + 1) / min C.Kc C.Kh) + 4 * (|innerC0| + 1) + 4
  refine ⟨max (max βT βS) (max βL β_c0),
    lt_of_lt_of_le hβS (le_trans (le_max_right _ _) (le_max_left _ _)), fun β hβ => ?_⟩
  have hβT' : βT ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβS' : βS ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβL' : βL ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβc0' : β_c0 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have hsc := hS ν hν β hβS'
  obtain ⟨_, hcold, hhot⟩ := hT β hβT' ν hν
  set a := refA ν β
  set P := refP ν β
  have ha_ge : 50000 ≤ a := hsc.1
  have ha_pos : 0 < a := by linarith only [ha_ge]
  have hβ_le_P : β ≤ P := hsc.2.2.2.2.2.1
  have hβ_pos : 0 < β := by linarith only [hβS, hβS']
  have hP_pos : 0 < P := by linarith only [hβ_pos, hβ_le_P]
  have hlogP_le : Real.log P ≤ 3 * a := by
    have hW := (abs_le.mp hsc.2.2.2.2.2.2.2.1).2
    have hlogβ_pos : 0 < Real.log β := Real.log_pos (by linarith only [hβS, hβS'])
    have hll : Real.log (Real.log β) ≤ Real.log β :=
      (Real.log_le_sub_one_of_pos hlogβ_pos).trans (by linarith only [])
    have hcalW : calW β ≤ 4 * Real.log β := by unfold calW; linarith only [hll]
    have hlogβ_a : Real.log β ≤ a := hsc.2.1
    linarith only [hW, hcalW, hlogβ_a, ha_ge]
  have hlogP_big : (|innerC0| + 1) / min C.Kc C.Kh ≤ Real.log P := by
    have hexp_le : Real.exp ((|innerC0| + 1) / min C.Kc C.Kh) ≤ P := by
      have h1 : Real.exp ((|innerC0| + 1) / min C.Kc C.Kh) ≤ β_c0 := by
        dsimp only [β_c0]; linarith only [abs_nonneg innerC0]
      linarith only [h1, hβc0', hβ_le_P]
    rw [← Real.log_exp ((|innerC0| + 1) / min C.Kc C.Kh)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hlogP_pos : 0 < Real.log P := lt_of_lt_of_le (by positivity) hlogP_big
  have hsmall : Real.log P / P ≤ 1 / (4 * cK) := hβL β hβL'
  have hc0_P : |innerC0| / P ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hP_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : 4 * (|innerC0| + 1) ≤ β_c0 := by
      dsimp only [β_c0]; linarith only [Real.exp_pos ((|innerC0| + 1) / min C.Kc C.Kh)]
    linarith only [h1, hβc0', hβ_le_P]
  have hKc_log : |innerC0| + 1 ≤ C.Kc * Real.log P := by
    have h1 := (div_le_iff₀ hminK_pos).mp hlogP_big
    have h2 : min C.Kc C.Kh * Real.log P ≤ C.Kc * Real.log P :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hlogP_pos.le
    linarith only [h1, h2]
  have hKh_log : |innerC0| + 1 ≤ C.Kh * Real.log P := by
    have h1 := (div_le_iff₀ hminK_pos).mp hlogP_big
    have h2 : min C.Kc C.Kh * Real.log P ≤ C.Kh * Real.log P :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hlogP_pos.le
    linarith only [h1, h2]
  have hKc_div : C.Kc * Real.log P / P ≤ 1 / 4 := by
    calc C.Kc * Real.log P / P = C.Kc * (Real.log P / P) := by ring
      _ ≤ cK * (1 / (4 * cK)) := by
          refine mul_le_mul ?_ hsmall (div_nonneg hlogP_pos.le hP_pos.le) hcK_pos.le
          dsimp only [cK]; linarith only [le_max_left C.Kc C.Kh]
      _ = 1 / 4 := by field_simp [hcK_pos.ne']
  have hKh_div : C.Kh * Real.log P / P ≤ 1 / 4 := by
    calc C.Kh * Real.log P / P = C.Kh * (Real.log P / P) := by ring
      _ ≤ cK * (1 / (4 * cK)) := by
          refine mul_le_mul ?_ hsmall (div_nonneg hlogP_pos.le hP_pos.le) hcK_pos.le
          dsimp only [cK]; linarith only [le_max_right C.Kc C.Kh]
      _ = 1 / 4 := by field_simp [hcK_pos.ne']
  set ζ := cutPoint (-C.Kc) P
  set bh := cutPoint C.Kh P
  have hζ_lo : 1 / 2 ≤ ζ := by
    unfold ζ cutPoint
    have h1 : -(C.Kc * Real.log P / P) - |innerC0| / P ≤ (-C.Kc * Real.log P - innerC0) / P := by
      rw [sub_div, neg_mul, neg_div]
      have : -(innerC0 / P) ≥ -(|innerC0| / P) :=
        neg_le_neg (div_le_div_of_nonneg_right (le_abs_self innerC0) hP_pos.le)
      linarith only [this]
    linarith only [h1, hKc_div, hc0_P]
  have hζ_lt1 : ζ < 1 := by
    unfold ζ cutPoint
    have hnum : -C.Kc * Real.log P - innerC0 < 0 := by linarith only [hKc_log, neg_abs_le innerC0]
    have hdiv : (-C.Kc * Real.log P - innerC0) / P < 0 := div_neg_of_neg_of_pos hnum hP_pos
    linarith only [hdiv]
  have hbh_gt1 : 1 < bh := by
    unfold bh cutPoint
    have hnum : 0 < C.Kh * Real.log P - innerC0 := by linarith only [hKh_log, le_abs_self innerC0]
    have hdiv : 0 < (C.Kh * Real.log P - innerC0) / P := div_pos hnum hP_pos
    linarith only [hdiv]
  have hbh_hi : bh ≤ 2 := by
    unfold bh cutPoint
    have h1 : (C.Kh * Real.log P - innerC0) / P ≤ C.Kh * Real.log P / P + |innerC0| / P := by
      rw [sub_div]
      have : -(innerC0 / P) ≤ |innerC0| / P := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (neg_le_abs innerC0) hP_pos.le
      linarith only [this]
    linarith only [h1, hKh_div, hc0_P]
  have hE_eq : ∀ x ≥ (0 : ℝ), profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) :=
    fun x hx => by unfold profEvalE profW; rw [abs_of_nonneg hx]
  have hE_hi : ∀ x ≥ (0 : ℝ), profEvalE ν β x ≤ 10 ^ 4 * P ^ 2 := by
    intro x hx
    rw [hE_eq x hx]
    rcases le_or_gt x 1 with hx1 | hx1
    · have h1 := (hcold x ⟨hx, hx1⟩).2
      have hd_nn : 0 ≤ depth a 1 x := by
        rw [depth_one_eq_integral]
        exact intervalIntegral.integral_nonneg hx1 fun t ht => by
          rw [thermalV_eq_Wd]; exact Wd_nonneg ha_pos.le (hx.trans ht.1)
      have hexp : Real.exp (-depth a 1 x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hd_nn])
      calc Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)
          ≤ 10 ^ 4 * P ^ 2 * Real.exp (-depth a 1 x) := h1
        _ ≤ 10 ^ 4 * P ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 10 ^ 4 * P ^ 2 := mul_one _
    · have h1 := (hhot x hx1.le).2
      have hsq : (1 : ℝ) ≤ (1 + x) ^ 2 := by nlinarith only [hx1]
      calc Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)
          ≤ 24 * P ^ 2 / (1 + x) ^ 2 := h1
        _ ≤ 24 * P ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hsq
        _ ≤ 10 ^ 4 * P ^ 2 := by nlinarith only [sq_nonneg P]
  have hE_hot_lo : ∀ x ≥ (1 : ℝ), P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ profEvalE ν β x := by
    intro x hx; rw [hE_eq x (by linarith only [hx])]; exact (hhot x hx).1
  set wf := sSup (profW ν β '' Ici 0)
  have hbdd : BddAbove (profW ν β '' Ici 0) := by
    refine ⟨Real.log (10 ^ 4 * P ^ 2), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hE_hi x hx
  have hwf_le : wf ≤ Real.log (10 ^ 4 * P ^ 2) :=
    csSup_le (Set.Nonempty.image _ ⟨0, (le_rfl : (0 : ℝ) ≤ 0)⟩) fun _ ⟨x, hx, hEq⟩ => by
      rw [← hEq, Real.le_log_iff_exp_le (by positivity)]; exact hE_hi x hx
  have hexp_wf_le : Real.exp wf ≤ 10 ^ 4 * P ^ 2 :=
    (Real.exp_le_exp.mpr hwf_le).trans (le_of_eq (Real.exp_log (by positivity)))
  have hd_basic : ∀ x ≥ (0 : ℝ), 0 ≤ wf - profW ν β x ∧
      profEvalE ν β x ≤ 10 ^ 4 * P ^ 2 * Real.exp (-(wf - profW ν β x)) := by
    intro x hx
    have hle : profW ν β x ≤ wf := le_csSup hbdd ⟨x, hx, rfl⟩
    refine ⟨by linarith only [hle], ?_⟩
    have heq : profEvalE ν β x = Real.exp wf * Real.exp (-(wf - profW ν β x)) := by
      unfold profEvalE; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hexp_wf_le (Real.exp_pos _).le
  have hd_strip : ∀ x ∈ Icc ζ bh, wf - profW ν β x ≤ (3 * C.Kc + 25 + |innerC0|) * a := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hζ_lo, hx.1]
    rcases le_or_gt x 1 with hx1 | hx1
    · have hlow := (hcold x ⟨hx0, hx1⟩).1
      rw [← hE_eq x hx0] at hlow
      have hlog_lo : Real.log (P ^ 2 * Real.exp (-depth a 1 x) / 10 ^ 4) ≤ profW ν β x := by
        rw [Real.log_le_iff_le_exp (by positivity)]; exact hlow
      have hlog_expand : Real.log (P ^ 2 * Real.exp (-depth a 1 x) / 10 ^ 4) =
          Real.log (P ^ 2) - depth a 1 x - Real.log (10 ^ 4) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
      have hwf_exp : Real.log (10 ^ 4 * P ^ 2) = Real.log (10 ^ 4) + Real.log (P ^ 2) :=
        Real.log_mul (by positivity) (by positivity)
      have hd_upper : depth a 1 x ≤ P * (1 - x) := by
        have h := depth_le_of_le_one ha_pos.le hx0 hx1 le_rfl
        rwa [Wd_one ha_pos] at h
      have h1mx : P * (1 - x) ≤ C.Kc * Real.log P + |innerC0| := by
        have hx_ge : ζ ≤ x := hx.1
        have h1 : 1 - x ≤ 1 - ζ := by linarith only [hx_ge]
        have h2 : P * (1 - ζ) = C.Kc * Real.log P + innerC0 := by
          unfold ζ cutPoint; field_simp [hP_pos.ne']; ring
        have h3 : P * (1 - x) ≤ P * (1 - ζ) := mul_le_mul_of_nonneg_left h1 hP_pos.le
        linarith only [h3, h2, le_abs_self innerC0]
      have hlog10 : Real.log (10 ^ 4 : ℝ) ≤ 10 := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have he3 : (27 : ℝ) / 10 ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
        have hpow : ((27 : ℝ) / 10) ^ 10 ≤ Real.exp 10 := by
          have h1 : ((27 : ℝ) / 10) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) he3 10
          rwa [Real.exp_one_pow, Nat.cast_ofNat] at h1
        norm_num at hpow ⊢; linarith only [hpow]
      have ha1 : 1 ≤ a := by linarith only [ha_ge]
      have hstep : wf - profW ν β x ≤ 20 + C.Kc * (3 * a) + |innerC0| := by
        have hwf_le' : wf ≤ Real.log (10 ^ 4 : ℝ) + Real.log (P ^ 2) := by
          rw [← hwf_exp]; exact hwf_le
        have hlog_lo' : Real.log (P ^ 2) - depth a 1 x - Real.log (10 ^ 4 : ℝ) ≤ profW ν β x := by
          rw [← hlog_expand]; exact hlog_lo
        have hKc3 : C.Kc * Real.log P ≤ C.Kc * (3 * a) := mul_le_mul_of_nonneg_left hlogP_le hKc_pos.le
        linarith only [hwf_le', hlog_lo', hd_upper, h1mx, hlog10, hKc3]
      have hrest : 20 + |innerC0| ≤ (25 + |innerC0|) * a := by nlinarith only [ha1, abs_nonneg innerC0]
      linarith only [hstep, hrest]
    · have hlow := hE_hot_lo x hx1.le
      have h1x : 1 + x ≤ 3 := by linarith only [hx.2, hbh_hi]
      have hlow9 : P ^ 2 / (9 * 10 ^ 4) ≤ profEvalE ν β x := by
        have h1 : (1 + x) ^ 2 ≤ 9 := by nlinarith only [h1x, hx0]
        calc P ^ 2 / (9 * 10 ^ 4)
            ≤ P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) :=
              div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) (by nlinarith only [h1])
          _ ≤ profEvalE ν β x := hlow
      have hlog_lo : Real.log (P ^ 2 / (9 * 10 ^ 4)) ≤ profW ν β x := by
        rw [Real.log_le_iff_le_exp (by positivity)]; exact hlow9
      have hlog_sub : Real.log (10 ^ 4 * P ^ 2) - Real.log (P ^ 2 / (9 * 10 ^ 4)) =
          Real.log (9 * 10 ^ 8 : ℝ) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp [hP_pos.ne']
      have hlog98 : Real.log (9 * 10 ^ 8 : ℝ) ≤ 25 := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have he2 : (5 : ℝ) / 2 ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
        have hpow : ((5 : ℝ) / 2) ^ 25 ≤ Real.exp 25 := by
          have h1 : ((5 : ℝ) / 2) ^ 25 ≤ Real.exp 1 ^ 25 := pow_le_pow_left₀ (by norm_num) he2 25
          rwa [Real.exp_one_pow, Nat.cast_ofNat] at h1
        norm_num at hpow ⊢; linarith only [hpow]
      have ha1 : 1 ≤ a := by linarith only [ha_ge]
      have h25a : 25 ≤ (3 * C.Kc + 25 + |innerC0|) * a := by
        have : (0 : ℝ) ≤ 3 * C.Kc + |innerC0| := by positivity
        nlinarith only [ha1, this]
      calc wf - profW ν β x
          ≤ Real.log (10 ^ 4 * P ^ 2) - Real.log (P ^ 2 / (9 * 10 ^ 4)) := sub_le_sub hwf_le hlog_lo
        _ = Real.log (9 * 10 ^ 8 : ℝ) := hlog_sub
        _ ≤ 25 := hlog98
        _ ≤ (3 * C.Kc + 25 + |innerC0|) * a := h25a
  have hbh_sub : bh - ζ ≤ 3 * (C.Kh + C.Kc) * a / P := by
    have heq : bh - ζ = (C.Kh + C.Kc) * Real.log P / P := by
      unfold bh ζ cutPoint; field_simp [hP_pos.ne']; ring
    rw [heq]
    have hmul : (C.Kh + C.Kc) * Real.log P ≤ (C.Kh + C.Kc) * (3 * a) :=
      mul_le_mul_of_nonneg_left hlogP_le (by positivity)
    calc (C.Kh + C.Kc) * Real.log P / P
        ≤ (C.Kh + C.Kc) * (3 * a) / P := div_le_div_of_nonneg_right hmul hP_pos.le
      _ = 3 * (C.Kh + C.Kc) * a / P := by ring
  exact ⟨hζ_lo, hζ_lt1, hbh_gt1, hbh_hi, hE_hi, hE_hot_lo, hd_basic, hd_strip, hbh_sub⟩

set_option maxHeartbeats 4000000 in
/-- **Three-region burning-density bounds (`M = 2, m = 1`) on all of `Icc s₀ S`**:
under `ChartCtx`, `ChartGaugeH1'`, and `RegionalHypH2`, the burning density `hs = burnDensity ... ys`
satisfies `xNorm as hs ≤ Nburn.eval as * As` and `∀ x ≥ 0, |hs x| ≤ Nburn.eval as * As * Ps^2 * (1 + x)`
for all `s ∈ Icc s₀ S`. -/
private lemma burnDensity_bounds_on_Icc {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) {Cstar S0 Ccap : ℝ}
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) :
    ∃ (Nburn : PosPoly) (β₀ : ℝ), 4 < β₀ ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        β₀ ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ∀ s ∈ Icc s₀ S,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let As := M₀.eval as ^ 2 * (y.β s) ^ (2 - 2 * pExp ρ) +
            ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s) ^ (-pExp ρ)
          let hs := fun x => burnDensity ν ρ χ F T ys x
          xNorm as hs ≤ Nburn.eval as * As ∧
          (∀ x ≥ 0, |hs x| ≤ Nburn.eval as * As * Ps ^ 2 * (1 + x)) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ1 : 1 ≤ ρ := by omega
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρR1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := by linarith only [hp1]
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hR0 : 0 < C.R := C.hR_pos
  have hJf6 : 6 ≤ C.Jf := le_trans C.hH C.hJf
  obtain ⟨βAs, hAs_thm⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βBD, hBD_jm⟩ := burnDensity_joint_cont_and_measurable hν
  obtain ⟨βDP, hβDP4, hDP⟩ := profile_depth_and_peak_bounds hν C
  obtain ⟨βS, hβS4, hS⟩ := Dyn.V.ref_scale_bounds
  obtain ⟨βF, hβF4, hF_up⟩ := Dyn.V.profF_global_upper
  obtain ⟨βμ, hβμ1, hμ_as⟩ := refMu_asymp_canon hν1 hν2
  obtain ⟨_, _, βsp, _, _, hβsp1, hsp⟩ :=
    chart_speed_two_sided_of_gauge (ρ := ρ) hν1 hν2 C.hKminus_pos C.hKmp M₀ Ng
  -- Smallness thresholds for large `β`
  set cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcB_pos : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  -- 1. `Nn(a) Δ ≤ 1 / 32`, `Nδ(a) Δ ≤ 1`, `2 * Ccap^{ρ-1} * Nδ(a) Δ ≤ 1`, `Ng(a) Δ ≤ 1/4`
  set Ccap_fac : ℝ := max 1 (2 * Ccap ^ (ρ - 1))
  have hCcap_fac_pos : 0 < Ccap_fac := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Q1 : PosPoly := (Nn.add (Nδ.add Ng)).mul M₀
  obtain ⟨βQ1, _, hQ1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q1 hpm1
    (show (0 : ℝ) < 1 / (32 * Ccap_fac) by positivity)
  -- 2. `2^ρ * Nn(a)^2 * (1 + 2 * Nn(a) * a) / (cB * β^{p - 1}) ≤ 1 / 32`
  --    (so on `[0, ζ]`: `2^ρ Nn(a)^2 (1 + Nn(a) P) / B ≤ 1/32` and `Nn(a) (1 + Nn(a) P) / B ≤ 1/32`)
  set Cstrip : ℝ := 3 * C.Kc + 25 + |innerC0|
  have hCstrip_pos : 0 < Cstrip := by dsimp only [Cstrip]; linarith only [C.hKc, abs_nonneg innerC0]
  let Q2 : PosPoly := (PosPoly.const (2 ^ ρ * 32 * ((Cstrip + 2) ^ 2 + 2)) (by positivity)).mul
    (((Nn.add (PosPoly.const 1 one_pos)).pow 2).mul
      ((Nn.add (PosPoly.const 2 two_pos)).mul (posOneAdd.pow 2)))
  obtain ⟨βQ2, _, hQ2⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q2 hpm1
    (show (0 : ℝ) < cB / 32 by positivity)
  -- 3. `B - calW β ≥ 4 + 2 log(3 R)` (so `3 Ξ ≥ 1 + 2 Ξ` and `y_h ≥ -B` on `[1, 2 Ξ]`)
  obtain ⟨βB, hβB4, hB_big⟩ := Dyn.V.chartB_large_bounds hρ C.hKminus_pos C.hKmp 1
    (2 * |Real.log (3 * C.R)| + 10)
  -- 4. `P ≥ 300 * R` (so `P^2 / (9 * 10^4 * R^2) ≥ 1`)
  set βR : ℝ := max (300 * C.R + 2) 10
  -- Assemble the `Nburn : PosPoly` independent of `s₀, S, y`!
  set Ccold : ℝ := 500000 * (2 ^ ρ : ℝ)
  have hCcold_pos : 0 < Ccold := by positivity
  let Ncold : PosPoly :=
    (PosPoly.const Ccold hCcold_pos).mul
      ((posOneAdd.pow 2).mul ((Nn.pow 3).add (PosPoly.const 1 one_pos)))
  set CstripM : ℝ := 200 * (2 ^ ρ : ℝ) * (Cstrip + 1) ^ 2
  have hCstripM_pos : 0 < CstripM := by positivity
  let NstripPt : PosPoly :=
    (PosPoly.const CstripM hCstripM_pos).mul
      ((posOneAdd.pow 2).mul ((Nn.pow 3).add (PosPoly.const 1 one_pos)))
  set CstripL2c : ℝ := 3 * (C.Kh + C.Kc) + 1
  have hCstripL2c_pos : 0 < CstripL2c := by dsimp only [CstripL2c]; linarith only [C.hKc, C.hKf, C.hKh]
  let NstripL2 : PosPoly :=
    (PosPoly.const CstripL2c hCstripL2c_pos).mul (posOneAdd.mul (Nn.mul NstripPt))
  set Chot : ℝ := 600 * Cstar
  have hChot_pos : 0 < Chot := by positivity
  let Nhot : PosPoly :=
    (PosPoly.const Chot hChot_pos).mul
      (posOneAdd.mul ((Nn.add (PosPoly.const 2 two_pos)).mul (Nδ.pow 2)))
  let Nburn : PosPoly :=
    (PosPoly.const 20 (by norm_num)).mul (Ncold.add (NstripPt.add (NstripL2.add Nhot)))
  set β₀ : ℝ := max (max (max (max βAs βBD) (max βDP βS)) (max (max βF βμ) (max βsp βQ1)))
    (max (max βQ2 βB) βR)
  have hβDP_le₀ : βDP ≤ β₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hβS_le₀ : βS ≤ β₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hβ₀_gt4 : 4 < β₀ := lt_of_lt_of_le hβS4 hβS_le₀
  refine ⟨Nburn, β₀, hβ₀_gt4, fun F₀ T₀ F T τmax y s₀ S hctx hβ₀ hH1 hH2 => ?_⟩
  have hpath := hctx.toChartPathCtx
  have hβsp_le : βsp ≤ y.β s₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _))) hβ₀
  have hsp_all := hsp y s₀ S hpath hβsp_le hH1
  -- `y.β` is nondecreasing on `[s₀, S]` (since `β' = β e ≥ 0`)
  have hβ_mono : MonotoneOn y.β (Icc s₀ S) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ S) hctx.cont_β ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact ((hctx.deriv_β t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have hcc := Ioo_subset_Icc_self ht
      have hd := (hctx.deriv_β t hcc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      rw [hd.deriv]; unfold ChartState.phiBeta
      exact mul_nonneg (lt_trans zero_lt_one (hctx.β_gt_one t hcc)).le (hH1 t hcc).2.2.1
  have hβ_ge_all : ∀ s ∈ Icc s₀ S, β₀ ≤ y.β s := fun s hs =>
    le_trans hβ₀ (hβ_mono ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ hs hs.1)
  have hβAs_all : ∀ s ∈ Icc s₀ S, βAs ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) (le_max_left _ _)))
      (hβ_ge_all s hs)
  have hβBD_all : ∀ s ∈ Icc s₀ S, βBD ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) (le_max_left _ _)))
      (hβ_ge_all s hs)
  have hjcont_all := (hBD_jm hρ hχ hctx hβBD_all).1
  -- First prove both bounds on `s ∈ Ioc s₀ S` (where `F(y.τ s, ·)` is `C²`)
  have hIoc : ∀ s ∈ Ioc s₀ S,
      let ys := y.state s
      let as := ys.a ν
      let Ps := ys.P ν
      let As := M₀.eval as ^ 2 * (y.β s) ^ (2 - 2 * pExp ρ) +
        ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s) ^ (-pExp ρ)
      let hs := fun x => burnDensity ν ρ χ F T ys x
      xNorm as hs ≤ Nburn.eval as * As ∧
      (∀ x ≥ 0, |hs x| ≤ Nburn.eval as * As * Ps ^ 2 * (1 + x)) := by
    intro s hs_oc
    have hs_cc : s ∈ Icc s₀ S := ⟨hs_oc.1.le, hs_oc.2⟩
    have hβs_ge : β₀ ≤ y.β s := hβ_ge_all s hs_cc
    have hβDP' : βDP ≤ y.β s := hβDP_le₀.trans hβs_ge
    have hβS' : βS ≤ y.β s := hβS_le₀.trans hβs_ge
    have hβF' : βF ≤ y.β s :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs_ge
    have hβμ' : βμ ≤ y.β s :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs_ge
    have hβQ1' : βQ1 ≤ y.β s :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs_ge
    have hβQ2' : βQ2 ≤ y.β s :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hβs_ge)
    have hβB' : βB ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hβs_ge)
    have hβR' : βR ≤ y.β s :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβs_ge)
    set ys := y.state s
    set β := y.β s
    set a := refA ν β
    set P := refP ν β
    set μ := refMu ν β
    set B := ys.B ρ
    set Δ := deltaScale M₀ ρ a β
    set δ := Nδ.eval a * Δ
    set As := M₀.eval a ^ 2 * β ^ (2 - 2 * pExp ρ) + ((ρ : ℝ) * C.Kplus) ^ pExp ρ * β ^ (-pExp ρ)
    set hs := fun x => burnDensity ν ρ χ F T ys x
    have hsc := hS ν hν β hβS'
    have hdp := hDP β hβDP'
    have hFu := hF_up ν hν β hβF'
    have hμb := hμ_as β hβμ'
    have hH1s := hH1 s hs_cc
    obtain ⟨hN15, hTcap, _⟩ := hH2 s hs_cc
    obtain ⟨⟨_, hN1⟩, hN2, hN3, _, hN5⟩ := hN15
    have hβ_pos : 0 < β := by linarith only [hβS4, hβS']
    have ha5 : 50000 ≤ a := hsc.1
    have ha_pos : 0 < a := by linarith only [ha5]
    have ha1 : 1 ≤ a := by linarith only [ha5]
    have hβ_le_P : β ≤ P := hsc.2.2.2.2.2.1
    have hP_le : P ≤ 2 * β * a := hsc.2.2.2.2.1
    have hP_ge4 : 4 < P := by linarith only [hβS4, hβS', hβ_le_P]
    have hP_pos : 0 < P := by linarith only [hP_ge4]
    have hP1 : 1 ≤ P := by linarith only [hP_ge4]
    have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha_pos.le) (Real.rpow_pos_of_pos hβ_pos _)
    have hδ_pos : 0 < δ := mul_pos (Nδ.eval_pos ha_pos.le) hΔ_pos
    have hB_lo : cB * β ^ pExp ρ ≤ B := by
      have hb : (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ B :=
        (Dyn.V.chartB_bounds hρ C.hKminus_pos hH1s.1 hH1s.2.1 hβ_pos).1
      have heq : (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ = cB * β ^ pExp ρ := by
        dsimp only [cB]
        rw [Real.div_rpow hβ_pos.le (mul_pos hρ0 hKp0).le, Real.rpow_neg (mul_pos hρ0 hKp0).le]
        ring
      exact heq.symm.le.trans hb
    have hB_ge1 : 1 ≤ B := (hB_big ν hν β hβB' (y.K s) ⟨hH1s.1, hH1s.2.1⟩).2.1
    have hB_pos : 0 < B := by linarith only [hB_ge1]
    have hAs_ge : Δ ^ 2 + B⁻¹ ≤ As :=
      (fimiv7_allpairinterface_A_bounds_proved M₀ ν hρ C.hKminus_pos ys hβ_pos hH1s.1 hH1s.2.1).1
    have hAs_pos : 0 < As := lt_of_lt_of_le (add_pos (sq_pos_of_pos hΔ_pos) (inv_pos.mpr hB_pos)) hAs_ge
    -- Smallness of `Nn Δ`, `Nδ Δ`, `Ng Δ`, and `Q2 / (cB * β^{p-1})`
    have hQ1_s : Q1.eval a * β ^ (1 - pExp ρ) ≤ 1 / (32 * Ccap_fac) := by
      have h := hQ1 ν hν β hβQ1'
      have hpow_neg : β ^ (-(pExp ρ - 1)) = β ^ (1 - pExp ρ) := by congr 1; ring
      rw [hpow_neg] at h
      exact h
    have hQ1_eval : Q1.eval a * β ^ (1 - pExp ρ) = (Nn.eval a + Nδ.eval a + Ng.eval a) * Δ := by
      dsimp only [Q1, Δ, deltaScale]; rw [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_add]; ring
    rw [hQ1_eval] at hQ1_s
    have hNn_Δ : Nn.eval a * Δ ≤ 1 / 32 := by
      have h1 : Nn.eval a * Δ ≤ (Nn.eval a + Nδ.eval a + Ng.eval a) * Δ := by
        have h2 : 0 ≤ (Nδ.eval a + Ng.eval a) * Δ := by
          have := Nδ.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; positivity
        linarith only [h2]
      have h3 : 1 / (32 * Ccap_fac) ≤ 1 / 32 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [le_max_left (1 : ℝ) (2 * Ccap ^ (ρ - 1))])
      linarith only [h1, hQ1_s, h3]
    have hNδ_Δ : Nδ.eval a * Δ ≤ 1 / (32 * Ccap_fac) := by
      have h1 : Nδ.eval a * Δ ≤ (Nn.eval a + Nδ.eval a + Ng.eval a) * Δ := by
        have h2 : 0 ≤ (Nn.eval a + Ng.eval a) * Δ := by
          have := Nn.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; positivity
        linarith only [h2]
      linarith only [h1, hQ1_s]
    have hδ_le1 : δ ≤ 1 := by
      have h3 : 1 / (32 * Ccap_fac) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [le_max_left (1 : ℝ) (2 * Ccap ^ (ρ - 1))]
      exact hNδ_Δ.trans h3
    have hCcap_δ : 2 * Ccap ^ (ρ - 1) * δ ≤ 1 := by
      have hle : 2 * Ccap ^ (ρ - 1) ≤ Ccap_fac := le_max_right _ _
      calc 2 * Ccap ^ (ρ - 1) * δ
          ≤ Ccap_fac * (1 / (32 * Ccap_fac)) := mul_le_mul hle hNδ_Δ hδ_pos.le hCcap_fac_pos.le
        _ = 1 / 32 := by field_simp [hCcap_fac_pos.ne']
        _ ≤ 1 := by norm_num
    have hNg_Δ : Ng.eval a * Δ ≤ 1 / 4 := by
      have h1 : Ng.eval a * Δ ≤ (Nn.eval a + Nδ.eval a + Ng.eval a) * Δ := by
        have h2 : 0 ≤ (Nn.eval a + Nδ.eval a) * Δ := by
          have := Nn.eval_nonneg ha_pos.le; have := Nδ.eval_nonneg ha_pos.le; positivity
        linarith only [h2]
      have h3 : 1 / (32 * Ccap_fac) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [le_max_left (1 : ℝ) (2 * Ccap ^ (ρ - 1))]
      linarith only [h1, hQ1_s, h3]
    have hh_abs : |y.h s| ≤ 1 / 4 := by
      have h1 : |ys.b| + |y.h s| + |y.cVelOn ν (Icc s₀ S) s| ≤ Ng.eval a * Δ := hH1s.2.2.2.2
      linarith only [h1, abs_nonneg ys.b, abs_nonneg (y.cVelOn ν (Icc s₀ S) s), hNg_Δ]
    -- Smallness of `2^ρ * Nn^2 * (1 + Nn * P) / B ≤ 1 / 32`
    have hQ2_s := hQ2 ν hν β hβQ2'
    have hQ2_B : 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + (Cstrip + 1) ^ 2 * a ^ 2) / B ≤ 1 / 32 := by
      have hβp_pos : 0 < β ^ pExp ρ := Real.rpow_pos_of_pos hβ_pos _
      have hpow_mul : β ^ (-(pExp ρ - 1)) * β ^ pExp ρ = β := by
        rw [← Real.rpow_add hβ_pos]; ring_nf; exact Real.rpow_one β
      have hQ2_β : Q2.eval a * β ≤ (cB / 32) * β ^ pExp ρ := by
        have h1 := mul_le_mul_of_nonneg_right hQ2_s hβp_pos.le
        calc Q2.eval a * β = Q2.eval a * β ^ (-(pExp ρ - 1)) * β ^ pExp ρ := by rw [mul_assoc, hpow_mul]
          _ ≤ (cB / 32) * β ^ pExp ρ := h1
      have hQ2_div : Q2.eval a * β / B ≤ 1 / 32 := by
        rw [div_le_iff₀ hB_pos]
        calc Q2.eval a * β ≤ (cB / 32) * β ^ pExp ρ := hQ2_β
          _ = (1 / 32) * (cB * β ^ pExp ρ) := by ring
          _ ≤ (1 / 32) * B := mul_le_mul_of_nonneg_left hB_lo (by norm_num)
      have hNn_nn : 0 ≤ Nn.eval a := Nn.eval_nonneg ha_pos.le
      have hnum : 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + (Cstrip + 1) ^ 2 * a ^ 2) ≤ Q2.eval a * β := by
        have hQ2_eval : Q2.eval a =
            2 ^ ρ * 32 * ((Cstrip + 2) ^ 2 + 2) *
              ((Nn.eval a + 1) ^ 2 * ((Nn.eval a + 2) * (a + 1) ^ 2)) := by
          dsimp only [Q2]
          simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_add, eval_posOneAdd]
          ring
        rw [hQ2_eval]
        have hβ1 : 1 ≤ β := by linarith only [hβS4, hβS']
        have h1 : 1 + Nn.eval a * P + (Cstrip + 1) ^ 2 * a ^ 2 ≤
            (4 * ((Cstrip + 2) ^ 2 + 2) * (Nn.eval a + 2) * (a + 1) ^ 2) * β := by
          have hP2 : Nn.eval a * P ≤ Nn.eval a * (2 * β * a) := mul_le_mul_of_nonneg_left hP_le hNn_nn
          have ha2_le : a ^ 2 ≤ (a + 1) ^ 2 := by nlinarith only [ha1]
          have ha_le2 : a ≤ (a + 1) ^ 2 := by nlinarith only [ha1]
          have h1_le2 : 1 ≤ (a + 1) ^ 2 := by nlinarith only [ha1]
          have hCs_le : (Cstrip + 1) ^ 2 ≤ (Cstrip + 2) ^ 2 + 2 := by nlinarith only [hCstrip_pos]
          have hT1 : (1 : ℝ) ≤ ((Cstrip + 2) ^ 2 + 2) * (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
            have hc1 : (1 : ℝ) ≤ (Cstrip + 2) ^ 2 + 2 := by nlinarith only [hCstrip_pos]
            have hc2 : (1 : ℝ) ≤ Nn.eval a + 2 := by linarith only [hNn_nn]
            have h12 : 1 ≤ ((Cstrip + 2) ^ 2 + 2) * (Nn.eval a + 2) := by nlinarith only [hc1, hc2]
            have h34 : 1 ≤ (a + 1) ^ 2 * β := by nlinarith only [h1_le2, hβ1]
            nlinarith only [h12, h34]
          have hT2 : Nn.eval a * P ≤ 2 * ((Cstrip + 2) ^ 2 + 2) * (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
            have hc1 : (1 : ℝ) ≤ (Cstrip + 2) ^ 2 + 2 := by nlinarith only [hCstrip_pos]
            have h2a : Nn.eval a * (2 * β * a) ≤ 2 * (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
              have hnn1 : 0 ≤ 2 * β := by positivity
              have hna : Nn.eval a * a ≤ (Nn.eval a + 2) * (a + 1) ^ 2 := by
                have := mul_le_mul (by linarith only [] : Nn.eval a ≤ Nn.eval a + 2) ha_le2 ha_pos.le (by linarith only [hNn_nn])
                exact this
              nlinarith only [hna, hnn1]
            have hstep : 2 * (Nn.eval a + 2) * (a + 1) ^ 2 * β ≤
                2 * ((Cstrip + 2) ^ 2 + 2) * (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
              have hpos : 0 ≤ 2 * (Nn.eval a + 2) * (a + 1) ^ 2 * β := by positivity
              nlinarith only [hc1, hpos]
            linarith only [hP2, h2a, hstep]
          have hT3 : (Cstrip + 1) ^ 2 * a ^ 2 ≤ ((Cstrip + 2) ^ 2 + 2) * (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
            have hstep1 : (Cstrip + 1) ^ 2 * a ^ 2 ≤ ((Cstrip + 2) ^ 2 + 2) * (a + 1) ^ 2 :=
              mul_le_mul hCs_le ha2_le (sq_nonneg a) (by positivity)
            have hc2 : (1 : ℝ) ≤ (Nn.eval a + 2) * β := by nlinarith only [hNn_nn, hβ1]
            have hpos : 0 ≤ ((Cstrip + 2) ^ 2 + 2) * (a + 1) ^ 2 := by positivity
            nlinarith only [hstep1, hc2, hpos]
          linarith only [hT1, hT2, hT3]
        have hfac_nn : 0 ≤ (2 : ℝ) ^ ρ * (Nn.eval a + 1) ^ 2 := by positivity
        calc 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + (Cstrip + 1) ^ 2 * a ^ 2)
            ≤ 2 ^ ρ * (Nn.eval a + 1) ^ 2 * ((4 * ((Cstrip + 2) ^ 2 + 2) * (Nn.eval a + 2) * (a + 1) ^ 2) * β) :=
              mul_le_mul_of_nonneg_left h1 hfac_nn
          _ ≤ 2 ^ ρ * 32 * ((Cstrip + 2) ^ 2 + 2) * ((Nn.eval a + 1) ^ 2 * ((Nn.eval a + 2) * (a + 1) ^ 2)) * β := by
              have hnonneg : 0 ≤ (2 : ℝ) ^ ρ * ((Cstrip + 2) ^ 2 + 2) * (Nn.eval a + 1) ^ 2 *
                  (Nn.eval a + 2) * (a + 1) ^ 2 * β := by positivity
              linarith only [hnonneg]
      exact (div_le_div_of_nonneg_right hnum hB_pos.le).trans hQ2_div
    set ζ := cutPoint (-C.Kc) P
    set bh := cutPoint C.Kh P
    set wf := sSup (profW ν β '' Ici 0)
    set d := fun x => wf - profW ν β x
    set u := ys.rawZu ν ρ F
    set v := ys.rawZv ν ρ T
    set E := profEvalE ν β
    set f := profF ν β
    obtain ⟨hζ_lo, hζ_lt1, hbh_gt1, hbh_hi, hE_hi, hE_hot_lo, hd_basic, hd_strip, hbh_sub⟩ := hdp
    have hζ_pos : 0 < ζ := by linarith only [hζ_lo]
    -- Reference fuel `f` bound on `[0, 1]`: `0 < f x ≤ 4 * P`
    have hf_cold : ∀ x ∈ Icc (0 : ℝ) 1, 0 < f x ∧ f x ≤ 4 * P := by
      intro x hx
      obtain ⟨hf0, hfle⟩ := hFu.1 x hx.1
      refine ⟨hf0, ?_⟩
      have h1x : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (1 + x) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by linarith only [hx.1]) (by linarith only [hx.2]) (by norm_num)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      calc f x ≤ 2 * β * (1 + x) ^ (1 / 4 : ℝ) := hfle
        _ ≤ 2 * β * 2 := mul_le_mul_of_nonneg_left h1x (by positivity)
        _ = 4 * β := by ring
        _ ≤ 4 * P := by linarith only [hβ_le_P]
    -- **Region 1: Cold `[0, ζ]`** (`|hs x| ≤ Ncold(a) * As`)
    have hcold_bd : ∀ x ∈ Icc (0 : ℝ) ζ, |hs x| ≤ Ncold.eval a * As := by
      intro x hx
      by_cases hχ0 : χ (ys.lam ρ * x) = 0
      · dsimp only [hs]; unfold burnDensity; rw [hχ0, zero_mul, zero_mul, abs_zero]
        exact mul_nonneg (Ncold.eval_nonneg ha_pos.le) hAs_pos.le
      -- Bound `|u x| ≤ 5 * a^2 * Nn(a) * P * Δ` via Mean Value Theorem on `[x, ζ]`
      have hu_bd : |u x| ≤ 5 * a ^ 2 * Nn.eval a * P * Δ := by
        have huζ : |u ζ| ≤ Nn.eval a * Δ := by
          have h1 : |u ζ| + |v ζ| ≤ Nn.eval a * Δ :=
            (hN2 ζ ⟨le_rfl, le_trans hζ_lt1.le hbh_gt1.le⟩).1
          linarith only [h1, abs_nonneg (v ζ)]
        rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
        · have ha2P : 1 ≤ 5 * a ^ 2 * P := by nlinarith only [ha1, hP1]
          have hnn : 0 ≤ Nn.eval a * Δ := mul_nonneg (Nn.eval_nonneg ha_pos.le) hΔ_pos.le
          nlinarith only [huζ, ha2P, hnn]
        · have hF_c2 : ContDiff ℝ 2 (F (y.τ s)) :=
            hctx.sol.contDiffSpace_F (y.τ s) (hctx.τ_mem_Ioo_of_Ioc hs_oc)
          have hprof_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refF canonK canonK' ν β) (Ici 0) :=
            ((hAs_thm ν hν).2.2.2.2.2.2.2 β (hβAs_all s hs_cc)).2.2.2.2.2.2.1.1
          have hu_cont : ContinuousOn u (Icc x ζ) := by
            have h1 : Continuous (fun z => ys.q * ν * F (y.τ s) (ys.lam ρ * z)) :=
              continuous_const.mul (hF_c2.continuous.comp (continuous_const.mul continuous_id))
            have h2 : ContinuousOn f (Icc x ζ) :=
              (hprof_c.continuousOn.mono fun z (hz : z ∈ Icc x ζ) => hx.1.trans hz.1).congr
                fun z (hz : z ∈ Icc x ζ) => Dyn.V.profF_eq_pc1 (hx.1.trans hz.1)
            exact h1.continuousOn.sub h2
          have hu_diff : ∀ t ∈ Ioo x ζ, HasDerivAt u (deriv u t) t := fun t ht => by
            have ht0 : 0 < t := lt_of_le_of_lt hx.1 ht.1
            have hd1 : DifferentiableAt ℝ (fun z => ys.q * ν * F (y.τ s) (ys.lam ρ * z)) t :=
              ((hF_c2.differentiable (by simp) (ys.lam ρ * t)).comp t
                (differentiableAt_const _ |>.mul differentiableAt_id)).const_mul _
            have hd2 : DifferentiableAt ℝ f t := by
              have hmem : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht0
              have hev : f =ᶠ[𝓝 t] ProfileC1.refF canonK canonK' ν β :=
                Filter.eventually_of_mem hmem fun z hz => Dyn.V.profF_eq_pc1 (le_of_lt hz)
              have hd_ref : DifferentiableAt ℝ (ProfileC1.refF canonK canonK' ν β) t :=
                (hprof_c.differentiableOn (by simp) t ht0.le).differentiableAt (Ici_mem_nhds ht0)
              exact hd_ref.congr_of_eventuallyEq hev
            exact (hd1.sub hd2).hasDerivAt
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) hx_lt hu_cont hu_diff
          have hc_cc : c ∈ Icc (0 : ℝ) ζ := ⟨hx.1.trans hc.1.le, hc.2.le⟩
          have hc_le1 : c ≤ 1 := hc_cc.2.trans hζ_lt1.le
          have hN1c := (hN1 c hc_cc).2.2.1
          have hgw_lo : Real.exp (-(a / (2 * ν))) ≤ gwNu a ν c := by
            unfold gwNu
            apply Real.exp_le_exp.mpr
            have hc2 : c ^ 2 ≤ 1 := by nlinarith only [hc_cc.1, hc_le1]
            have h1 : a * c ^ 2 / (2 * ν) ≤ a / (2 * ν) := by
              rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * ν)]
              nlinarith only [ha_pos, hc2]
            have hEq : a / ν * c ^ 2 / 2 = a * c ^ 2 / (2 * ν) := by ring
            linarith only [h1, hEq]
          have hμ_exp : μ * Real.exp (a / (2 * ν)) ≤ 4 * a ^ 2 := by
            have h1 : μ ≤ 2 * (a * √(2 * a / (Real.pi * ν)) * Real.exp (-(a / (2 * ν)))) := hμb.2
            have hsqrt_le : √(2 * a / (Real.pi * ν)) ≤ 2 * a := by
              have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
              have hden : (3 / 2 : ℝ) ≤ Real.pi * ν := by nlinarith only [hpi, hν1]
              have hquot : 2 * a / (Real.pi * ν) ≤ (2 * a) ^ 2 := by
                rw [div_le_iff₀ (by positivity)]
                nlinarith only [ha1, hden]
              calc √(2 * a / (Real.pi * ν)) ≤ √((2 * a) ^ 2) := Real.sqrt_le_sqrt hquot
                _ = 2 * a := Real.sqrt_sq (by positivity)
            have h1' : μ ≤ 4 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by
              calc μ ≤ 2 * (a * √(2 * a / (Real.pi * ν)) * Real.exp (-(a / (2 * ν)))) := h1
                _ ≤ 2 * (a * (2 * a) * Real.exp (-(a / (2 * ν)))) := by gcongr
                _ = 4 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by ring
            have hmul := mul_le_mul_of_nonneg_right h1' (Real.exp_pos (a / (2 * ν))).le
            have hex : Real.exp (-(a / (2 * ν))) * Real.exp (a / (2 * ν)) = 1 := by
              rw [← Real.exp_add]; simp
            calc μ * Real.exp (a / (2 * ν))
                ≤ (4 * a ^ 2 * Real.exp (-(a / (2 * ν)))) * Real.exp (a / (2 * ν)) := hmul
              _ = 4 * a ^ 2 * (Real.exp (-(a / (2 * ν))) * Real.exp (a / (2 * ν))) := by ring
              _ = 4 * a ^ 2 := by rw [hex, mul_one]
          have hdu_c : |deriv u c| ≤ 4 * a ^ 2 * Nn.eval a * P * Δ := by
            have hgw_pos : 0 < gwNu a ν c := Real.exp_pos _
            have h1 : |deriv u c| ≤ Nn.eval a * μ * P * Δ / gwNu a ν c := (le_div_iff₀' hgw_pos).mpr hN1c
            have h2 : (gwNu a ν c)⁻¹ ≤ Real.exp (a / (2 * ν)) := by
              have h := inv_anti₀ (Real.exp_pos _) hgw_lo
              rwa [← Real.exp_neg, neg_neg] at h
            have hnn : 0 ≤ Nn.eval a * P * Δ := by
              have := Nn.eval_nonneg ha_pos.le; positivity
            have hμ_nn : 0 ≤ μ := hFu.2.2.1.le
            calc |deriv u c| ≤ Nn.eval a * μ * P * Δ * (gwNu a ν c)⁻¹ := by
                  rw [← div_eq_mul_inv]; exact h1
              _ ≤ Nn.eval a * μ * P * Δ * Real.exp (a / (2 * ν)) :=
                  mul_le_mul_of_nonneg_left h2 (by have := Nn.eval_nonneg ha_pos.le; positivity)
              _ = (Nn.eval a * P * Δ) * (μ * Real.exp (a / (2 * ν))) := by ring
              _ ≤ (Nn.eval a * P * Δ) * (4 * a ^ 2) := mul_le_mul_of_nonneg_left hμ_exp hnn
              _ = 4 * a ^ 2 * Nn.eval a * P * Δ := by ring
          have hsub : |u x - u ζ| ≤ 4 * a ^ 2 * Nn.eval a * P * Δ := by
            have heq : u ζ - u x = deriv u c * (ζ - x) := by
              have hne : ζ - x ≠ 0 := (sub_pos.mpr hx_lt).ne'
              field_simp [hne] at hslope; linarith only [hslope]
            have hlen : ζ - x ≤ 1 := by linarith only [hx.1, hζ_lt1]
            calc |u x - u ζ| = |u ζ - u x| := abs_sub_comm _ _
              _ = |deriv u c| * (ζ - x) := by rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hx_lt)]
              _ ≤ (4 * a ^ 2 * Nn.eval a * P * Δ) * 1 :=
                  mul_le_mul hdu_c hlen (sub_pos.mpr hx_lt).le (by have := Nn.eval_nonneg ha_pos.le; positivity)
              _ = 4 * a ^ 2 * Nn.eval a * P * Δ := mul_one _
          have htri : |u x| ≤ |u x - u ζ| + |u ζ| := by
            have := abs_add_le (u x - u ζ) (u ζ); simpa using this
          have h1 : Nn.eval a * Δ ≤ a ^ 2 * Nn.eval a * P * Δ := by
            have hnn : 0 ≤ Nn.eval a * Δ := mul_nonneg (Nn.eval_nonneg ha_pos.le) hΔ_pos.le
            have ha2P : 1 ≤ a ^ 2 * P := by nlinarith only [ha1, hP1]
            nlinarith only [hnn, ha2P]
          linarith only [htri, hsub, huζ, h1]
      -- Now combine `(N1)`, `(N5)`, `burning_decomposition`, and `√(E x) ≤ 4 P^{-5/4} exp(-d x / 8)`
      obtain ⟨hv_bd, hd_le_P, _, hE_S0⟩ := hN1 x hx
      change |v x| ≤ Nn.eval a * Δ * (1 + d x) at hv_bd
      change d x ≤ Nn.eval a * P at hd_le_P
      change E x ≤ P ^ (-S0) at hE_S0
      have hd_nn : 0 ≤ d x := (hd_basic x hx.1).1
      have hE_d : E x ≤ 10 ^ 4 * P ^ 2 * Real.exp (-d x) := (hd_basic x hx.1).2
      have hE_P4 : E x ≤ P ^ (-4 : ℝ) :=
        hE_S0.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hS0]))
      have hsqrtE : √(E x) ≤ 4 * P ^ (-(5 / 4 : ℝ)) * Real.exp (-(d x / 8)) := by
        have hE_pos : 0 < E x := Real.exp_pos _
        have hsplit : √(E x) = (E x) ^ (3 / 8 : ℝ) * (E x) ^ (1 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hE_pos]; congr 1; norm_num
        have h1 : (E x) ^ (3 / 8 : ℝ) ≤ P ^ (-(3 / 2 : ℝ)) := by
          calc (E x) ^ (3 / 8 : ℝ) ≤ (P ^ (-4 : ℝ)) ^ (3 / 8 : ℝ) :=
                Real.rpow_le_rpow hE_pos.le hE_P4 (by norm_num)
            _ = P ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_mul hP_pos.le]; congr 1; norm_num
        have h2 : (E x) ^ (1 / 8 : ℝ) ≤ 4 * P ^ (1 / 4 : ℝ) * Real.exp (-(d x / 8)) := by
          calc (E x) ^ (1 / 8 : ℝ)
              ≤ (10 ^ 4 * P ^ 2 * Real.exp (-d x)) ^ (1 / 8 : ℝ) :=
                Real.rpow_le_rpow hE_pos.le hE_d (by norm_num)
            _ = (10 ^ 4 : ℝ) ^ (1 / 8 : ℝ) * (P ^ 2) ^ (1 / 8 : ℝ) * (Real.exp (-d x)) ^ (1 / 8 : ℝ) := by
                rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
                  Real.mul_rpow (by positivity) (sq_nonneg P)]
            _ ≤ 4 * P ^ (1 / 4 : ℝ) * Real.exp (-(d x / 8)) := by
                have hc1 : (10 ^ 4 : ℝ) ^ (1 / 8 : ℝ) ≤ 4 := by
                  have hle : (10 ^ 4 : ℝ) ≤ 4 ^ (8 : ℝ) := by norm_num
                  calc (10 ^ 4 : ℝ) ^ (1 / 8 : ℝ) ≤ (4 ^ (8 : ℝ)) ^ (1 / 8 : ℝ) :=
                        Real.rpow_le_rpow (by positivity) hle (by norm_num)
                    _ = 4 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
                have hc2 : (P ^ 2) ^ (1 / 8 : ℝ) = P ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_natCast P 2, ← Real.rpow_mul hP_pos.le]; congr 1; norm_num
                have hc3 : (Real.exp (-d x)) ^ (1 / 8 : ℝ) = Real.exp (-(d x / 8)) := by
                  rw [← Real.exp_mul]; congr 1; ring
                rw [hc2, hc3]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hP_pos.le _)) (Real.exp_pos _).le
        calc √(E x) = (E x) ^ (3 / 8 : ℝ) * (E x) ^ (1 / 8 : ℝ) := hsplit
          _ ≤ P ^ (-(3 / 2 : ℝ)) * (4 * P ^ (1 / 4 : ℝ) * Real.exp (-(d x / 8))) :=
              mul_le_mul h1 h2 (Real.rpow_nonneg hE_pos.le _) (Real.rpow_nonneg hP_pos.le _)
          _ = 4 * (P ^ (-(3 / 2 : ℝ)) * P ^ (1 / 4 : ℝ)) * Real.exp (-(d x / 8)) := by ring
          _ = 4 * P ^ (-(5 / 4 : ℝ)) * Real.exp (-(d x / 8)) := by
              rw [← Real.rpow_add hP_pos]; congr 2; norm_num
      have hyhv_B : |ys.yh ν x + v x| / B ≤ Nn.eval a * (1 + d x) / B :=
        hN5.2.2 x ⟨hx.1, hx.2.trans (hζ_lt1.le.trans hbh_gt1.le)⟩ hχ0
      have hyhv_abs : |ys.yh ν x + v x| ≤ Nn.eval a * (1 + d x) :=
        (div_le_div_iff_of_pos_right hB_pos).mp hyhv_B
      have hNn_1d_B : 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + d x) / B ≤ 1 / 32 := by
        have h1 : 1 + d x ≤ 1 + Nn.eval a * P + (Cstrip + 1) ^ 2 * a ^ 2 := by
          have hnn : 0 ≤ (Cstrip + 1) ^ 2 * a ^ 2 := by positivity
          linarith only [hd_le_P, hnn]
        calc 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + d x) / B
            ≤ 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + (Cstrip + 1) ^ 2 * a ^ 2) / B := by gcongr
          _ ≤ 1 / 32 := hQ2_B
      have hyhv_le_ρB : |ys.yh ν x + v x| ≤ ρ * B := by
        have hNn_nn : 0 ≤ Nn.eval a := Nn.eval_nonneg ha_pos.le
        have hle : Nn.eval a ≤ 2 ^ ρ * (Nn.eval a + 1) ^ 2 := by
          have h2ρ : (1 : ℝ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
          have hsq : Nn.eval a ≤ (Nn.eval a + 1) ^ 2 := by nlinarith only [hNn_nn]
          nlinarith only [h2ρ, hsq, hNn_nn]
        have h1 : |ys.yh ν x + v x| / B ≤ 1 / 32 :=
          hyhv_B.trans ((div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (by linarith only [hd_nn])) hB_pos.le).trans hNn_1d_B)
        have h2 : |ys.yh ν x + v x| ≤ (1 / 32) * B := (div_le_iff₀ hB_pos).mp h1
        have h3 : (1 / 32 : ℝ) * B ≤ ρ * B := mul_le_mul_of_nonneg_right (by linarith only [hρR1]) hB_pos.le
        linarith only [h2, h3]
      have hQ_nn : 0 ≤ lawQB ρ B (ys.yh ν x + v x) := by
        have h := QB_nonneg hB_pos hρR1 (neg_le_of_abs_le hyhv_le_ρB)
        unfold lawQB; rw [← Real.rpow_natCast]; exact h
      have hQ_le : lawQB ρ B (ys.yh ν x + v x) ≤ 2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) ^ 2 * B⁻¹ := by
        have h1 := lawQB_le_sq_of_ge_one hρ1 hB_pos hyhv_le_ρB
        have hsq : (ys.yh ν x + v x) ^ 2 ≤ (Nn.eval a * (1 + d x)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyhv_abs 2
        calc lawQB ρ B (ys.yh ν x + v x)
            ≤ 2 ^ ρ * (ys.yh ν x + v x) ^ 2 / B := h1
          _ ≤ 2 ^ ρ * (Nn.eval a * (1 + d x)) ^ 2 / B := by gcongr
          _ = 2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) ^ 2 * B⁻¹ := by rw [div_eq_mul_inv, mul_pow]; ring
      have hQ_lin : lawQB ρ B (ys.yh ν x + v x) ≤ (1 / 32) * (1 + d x) := by
        have hNn_sq : Nn.eval a ^ 2 ≤ (Nn.eval a + 1) ^ 2 := by
          have := Nn.eval_nonneg ha_pos.le; nlinarith only [this]
        have hNn_1d_B' : 2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) / B ≤ 1 / 32 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNn_sq (by positivity)) (by linarith only [hd_nn])) hB_pos.le).trans hNn_1d_B
        calc lawQB ρ B (ys.yh ν x + v x)
            ≤ (2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) / B) * (1 + d x) := by
              rw [div_eq_mul_inv]; linarith only [hQ_le, show 2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) ^ 2 * B⁻¹ =
                2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) * B⁻¹ * (1 + d x) by ring]
          _ ≤ (1 / 32) * (1 + d x) := mul_le_mul_of_nonneg_right hNn_1d_B' (by linarith only [hd_nn])
      have hv_lin : |v x| ≤ (1 / 32) * (1 + d x) :=
        hv_bd.trans (mul_le_mul_of_nonneg_right hNn_Δ (by linarith only [hd_nn]))
      have hexp_damp : (1 + d x) ^ 2 * Real.exp (|v x| + lawQB ρ B (ys.yh ν x + v x)) *
          Real.exp (-(d x / 8)) ≤ 10000 := by
        have hex1 : |v x| + lawQB ρ B (ys.yh ν x + v x) + -(d x / 8) ≤ 1 / 16 + -(d x / 16) := by
          linarith only [hv_lin, hQ_lin]
        have he16 : Real.exp (1 / 16 : ℝ) ≤ 2 := by
          have h15 := Real.add_one_le_exp (-(1 / 16 : ℝ))
          have hmul : Real.exp (1 / 16 : ℝ) * Real.exp (-(1 / 16 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
          nlinarith only [h15, hmul, Real.exp_pos (1 / 16 : ℝ)]
        calc (1 + d x) ^ 2 * Real.exp (|v x| + lawQB ρ B (ys.yh ν x + v x)) * Real.exp (-(d x / 8))
            = (1 + d x) ^ 2 * Real.exp (|v x| + lawQB ρ B (ys.yh ν x + v x) + -(d x / 8)) := by
              rw [mul_assoc, ← Real.exp_add]
          _ ≤ (1 + d x) ^ 2 * Real.exp (1 / 16 + -(d x / 16)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex1) (sq_nonneg _)
          _ = Real.exp (1 / 16) * ((1 + d x) ^ 2 * Real.exp (-(d x / 16))) := by rw [Real.exp_add]; ring
          _ ≤ 2 * 5000 := mul_le_mul he16 (one_add_sq_mul_exp_neg_div_16 hd_nn) (by positivity) (by norm_num)
          _ = 10000 := by norm_num
      have h1d_le_sq : 1 + d x ≤ (1 + d x) ^ 2 := by nlinarith only [hd_nn]
      have hchi_le1 : |χ (ys.lam ρ * x)| ≤ 1 := by
        rw [abs_of_nonneg (hχ.2.2.1 _).1]; exact (hχ.2.2.1 _).2
      have hdecomp := burning_decomposition (f x) (u x) (v x) (lawQB ρ B (ys.yh ν x + v x))
      have hbrack : |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x| ≤
          (|u x| * |v x| + |f x| * v x ^ 2) * Real.exp |v x| +
          (|f x| + |u x|) * lawQB ρ B (ys.yh ν x + v x) * Real.exp (|v x| + lawQB ρ B (ys.yh ν x + v x)) := by
        rw [hdecomp]
        have ht1 : |u x * (Real.exp (v x) - 1)| ≤ |u x| * |v x| * Real.exp |v x| := by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_mul_exp (v x)) (abs_nonneg _)
        have ht2 : |f x * (Real.exp (v x) - 1 - v x)| ≤ |f x| * v x ^ 2 * Real.exp |v x| := by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le (v x)) (abs_nonneg _)
        have ht3 : |(f x + u x) * Real.exp (v x) * (Real.exp (lawQB ρ B (ys.yh ν x + v x)) - 1)| ≤
            (|f x| + |u x|) * lawQB ρ B (ys.yh ν x + v x) * Real.exp (|v x| + lawQB ρ B (ys.yh ν x + v x)) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (exp_sub_one_bounds hQ_nn).1]
          have h1 := abs_add_le (f x) (u x)
          have h2 : Real.exp (v x) ≤ Real.exp |v x| := Real.exp_le_exp.mpr (le_abs_self _)
          have h3 := (exp_sub_one_bounds hQ_nn).2
          calc |f x + u x| * Real.exp (v x) * (Real.exp (lawQB ρ B (ys.yh ν x + v x)) - 1)
              ≤ (|f x| + |u x|) * Real.exp |v x| * (lawQB ρ B (ys.yh ν x + v x) * Real.exp (lawQB ρ B (ys.yh ν x + v x))) :=
                mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)) h3
                  (exp_sub_one_bounds hQ_nn).1 (by positivity)
            _ = (|f x| + |u x|) * lawQB ρ B (ys.yh ν x + v x) * Real.exp (|v x| + lawQB ρ B (ys.yh ν x + v x)) := by
                rw [Real.exp_add]; ring
        have htri := (abs_add_le (u x * (Real.exp (v x) - 1) + f x * (Real.exp (v x) - 1 - v x))
          ((f x + u x) * Real.exp (v x) * (Real.exp (lawQB ρ B (ys.yh ν x + v x)) - 1))).trans
          (add_le_add (abs_add_le _ _) le_rfl)
        linarith only [htri, ht1, ht2, ht3]
      have hf_abs : |f x| ≤ 4 * P := by
        have h := hf_cold x ⟨hx.1, hx.2.trans hζ_lt1.le⟩; rw [abs_of_pos h.1]; exact h.2
      have hP_m14 : P * P ^ (-(5 / 4 : ℝ)) ≤ 1 := by
        have heq : P * P ^ (-(5 / 4 : ℝ)) = P ^ (-(1 / 4 : ℝ)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one P]
          rw [← Real.rpow_add hP_pos]; congr 1; norm_num
        rw [heq]; exact Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
      have hv_sq : v x ^ 2 ≤ Nn.eval a ^ 2 * Δ ^ 2 * (1 + d x) ^ 2 := by
        rw [← sq_abs (v x)]
        calc |v x| ^ 2 ≤ (Nn.eval a * Δ * (1 + d x)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv_bd 2
          _ = Nn.eval a ^ 2 * Δ ^ 2 * (1 + d x) ^ 2 := by ring
      have hev_le : Real.exp |v x| ≤ Real.exp (|v x| + lawQB ρ B (ys.yh ν x + v x)) :=
        Real.exp_le_exp.mpr (by linarith only [hQ_nn])
      have hNn_nn : 0 ≤ Nn.eval a := Nn.eval_nonneg ha_pos.le
      have hmain : (|u x| * |v x| + |f x| * v x ^ 2) * Real.exp |v x| +
          (|f x| + |u x|) * lawQB ρ B (ys.yh ν x + v x) * Real.exp (|v x| + lawQB ρ B (ys.yh ν x + v x)) ≤
          ((9 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 + 5 * a ^ 2 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * B⁻¹) * P) *
            ((1 + d x) ^ 2 * Real.exp (|v x| + lawQB ρ B (ys.yh ν x + v x))) := by
        have ht1 : |u x| * |v x| ≤ 5 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 * P * (1 + d x) ^ 2 := by
          calc |u x| * |v x|
              ≤ (5 * a ^ 2 * Nn.eval a * P * Δ) * (Nn.eval a * Δ * (1 + d x)) :=
                mul_le_mul hu_bd hv_bd (abs_nonneg _) (by positivity)
            _ = 5 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 * P * (1 + d x) := by ring
            _ ≤ 5 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 * P * (1 + d x) ^ 2 :=
                mul_le_mul_of_nonneg_left h1d_le_sq (by positivity)
        have ht2 : |f x| * v x ^ 2 ≤ 4 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 * P * (1 + d x) ^ 2 := by
          have ha2 : 1 ≤ a ^ 2 := by nlinarith only [ha1]
          calc |f x| * v x ^ 2
              ≤ (4 * P) * (Nn.eval a ^ 2 * Δ ^ 2 * (1 + d x) ^ 2) :=
                mul_le_mul hf_abs hv_sq (sq_nonneg _) (by positivity)
            _ = 4 * (1 * (Nn.eval a ^ 2 * Δ ^ 2 * P * (1 + d x) ^ 2)) := by ring
            _ ≤ 4 * (a ^ 2 * (Nn.eval a ^ 2 * Δ ^ 2 * P * (1 + d x) ^ 2)) := by
                gcongr
            _ = 4 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 * P * (1 + d x) ^ 2 := by ring
        have ht3 : (|f x| + |u x|) * lawQB ρ B (ys.yh ν x + v x) ≤
            5 * a ^ 2 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * B⁻¹ * P * (1 + d x) ^ 2 := by
          have hu_le : |u x| ≤ a ^ 2 * P := by
            calc |u x| ≤ 5 * a ^ 2 * (Nn.eval a * Δ) * P := by linarith only [hu_bd]
              _ ≤ 5 * a ^ 2 * (1 / 32) * P := by gcongr
              _ ≤ a ^ 2 * P := by nlinarith only [sq_nonneg a, hP_pos]
          have hf_le : |f x| ≤ 4 * a ^ 2 * P := by
            have ha2 : 1 ≤ a ^ 2 := by nlinarith only [ha1]
            nlinarith only [hf_abs, ha2, hP_pos]
          have hfu5 : |f x| + |u x| ≤ 5 * a ^ 2 * (Nn.eval a + 1) * P := by
            have hnn : 0 ≤ 5 * a ^ 2 * Nn.eval a * P := by positivity
            linarith only [hu_le, hf_le, hnn]
          calc (|f x| + |u x|) * lawQB ρ B (ys.yh ν x + v x)
              ≤ (5 * a ^ 2 * (Nn.eval a + 1) * P) * (2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) ^ 2 * B⁻¹) :=
                mul_le_mul hfu5 hQ_le hQ_nn (by positivity)
            _ = 5 * a ^ 2 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * B⁻¹ * P * (1 + d x) ^ 2 := by ring
        have h12 : (|u x| * |v x| + |f x| * v x ^ 2) * Real.exp |v x| ≤
            (9 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 * P * (1 + d x) ^ 2) *
              Real.exp (|v x| + lawQB ρ B (ys.yh ν x + v x)) :=
          mul_le_mul (by linarith only [ht1, ht2]) hev_le (Real.exp_pos _).le (by positivity)
        have h3' := mul_le_mul_of_nonneg_right ht3 (Real.exp_pos (|v x| + lawQB ρ B (ys.yh ν x + v x))).le
        linarith only [h12, h3']
      have hcoef : 9 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 +
          5 * a ^ 2 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * B⁻¹ ≤
          10 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) * As := by
        have h2ρ : (1 : ℝ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
        have hNn2 : Nn.eval a ^ 2 ≤ Nn.eval a ^ 3 + 1 := by
          rcases le_or_gt 1 (Nn.eval a) with h | h <;> nlinarith only [h, hNn_nn]
        have hNn3 : (Nn.eval a + 1) * Nn.eval a ^ 2 ≤ 2 * (Nn.eval a ^ 3 + 1) := by
          nlinarith only [hNn2, hNn_nn]
        have h1 : 9 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 ≤
            10 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) * Δ ^ 2 := by
          have hsub : 9 * a ^ 2 * Nn.eval a ^ 2 ≤ 10 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) := by
            have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
            have h3 : 9 * a ^ 2 * Nn.eval a ^ 2 ≤ 10 * 1 * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) := by
              nlinarith only [hNn2, ha2_nn, hNn_nn]
            have h4 : 10 * 1 * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) ≤
                10 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) := by
              gcongr
            linarith only [h3, h4]
          exact mul_le_mul_of_nonneg_right hsub (sq_nonneg Δ)
        have h2 : 5 * a ^ 2 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * B⁻¹ ≤
            10 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) * B⁻¹ := by
          have hsub : 5 * a ^ 2 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 ≤
              10 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) := by
            have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
            have h2ρ0 : (0 : ℝ) ≤ 2 ^ ρ := by positivity
            calc 5 * a ^ 2 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2
                = 5 * 2 ^ ρ * a ^ 2 * ((Nn.eval a + 1) * Nn.eval a ^ 2) := by ring
              _ ≤ 5 * 2 ^ ρ * (a ^ 2 + 1) * (2 * (Nn.eval a ^ 3 + 1)) := by
                  gcongr; linarith only []
              _ = 10 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) := by ring
          exact mul_le_mul_of_nonneg_right hsub (inv_nonneg.mpr hB_pos.le)
        have h3 := add_le_add h1 h2
        have h4 : 10 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) * (Δ ^ 2 + B⁻¹) ≤
            10 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) * As :=
          mul_le_mul_of_nonneg_left hAs_ge (by positivity)
        linarith only [h3, h4]
      dsimp only [hs]; unfold burnDensity
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hNcold_ge : 500000 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) ≤ Ncold.eval a := by
        dsimp only [Ncold, Ccold]
        simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_add, PosPoly.eval_pow, eval_posOneAdd]
        have h1 : a ^ 2 + 1 ≤ (1 + a) ^ 2 := by nlinarith only [ha_pos]
        have hnn : 0 ≤ 500000 * (2 : ℝ) ^ ρ * (Nn.eval a ^ 3 + 1) := by positivity
        nlinarith only [h1, hnn]
      calc |χ (ys.lam ρ * x)| * √(E x) *
              |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x|
          ≤ 1 * (4 * P ^ (-(5 / 4 : ℝ)) * Real.exp (-(d x / 8))) *
              (((9 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 +
                5 * a ^ 2 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * B⁻¹) * P) *
                ((1 + d x) ^ 2 * Real.exp (|v x| + lawQB ρ B (ys.yh ν x + v x)))) := by
            refine mul_le_mul (mul_le_mul hchi_le1 hsqrtE (Real.sqrt_nonneg _) zero_le_one)
              (hbrack.trans hmain) (abs_nonneg _) (by positivity)
        _ = 4 * (9 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 +
              5 * a ^ 2 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * B⁻¹) *
              (P * P ^ (-(5 / 4 : ℝ))) *
              ((1 + d x) ^ 2 * Real.exp (|v x| + lawQB ρ B (ys.yh ν x + v x)) * Real.exp (-(d x / 8))) := by ring
        _ ≤ 4 * (10 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) * As) * 1 * 10000 := by
            have hcoef_nn : 0 ≤ 9 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 +
                5 * a ^ 2 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * B⁻¹ := by positivity
            have hA_mul : 4 * (9 * a ^ 2 * Nn.eval a ^ 2 * Δ ^ 2 +
                5 * a ^ 2 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * B⁻¹) *
                (P * P ^ (-(5 / 4 : ℝ))) ≤
                4 * (10 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) * As) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hcoef (by norm_num)) hP_m14 (by positivity) (by positivity)
            exact mul_le_mul hA_mul hexp_damp (by positivity) (by positivity)
        _ = 400000 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) * As := by ring
        _ ≤ 500000 * 2 ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) * As := by
            have hnn : 0 ≤ (2 : ℝ) ^ ρ * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) * As := by positivity
            linarith only [hnn]
        _ ≤ Ncold.eval a * As := mul_le_mul_of_nonneg_right hNcold_ge hAs_pos.le
    -- **Region 2: Strip `[ζ, bh]`** (`|hs x| ≤ NstripPt(a) * √(E x) * As`)
    have hstrip_bd : ∀ x ∈ Icc ζ bh, |hs x| ≤ NstripPt.eval a * √(E x) * As := by
      intro x hx
      by_cases hχ0 : χ (ys.lam ρ * x) = 0
      · dsimp only [hs]; unfold burnDensity; rw [hχ0, zero_mul, zero_mul, abs_zero]
        have := NstripPt.eval_nonneg ha_pos.le; positivity
      obtain ⟨huv_bd, _, _, hf_bd⟩ := hN2 x hx
      change |u x| + |v x| ≤ Nn.eval a * Δ at huv_bd
      change f x ≤ Nn.eval a at hf_bd
      have hu_le : |u x| ≤ Nn.eval a * Δ := by linarith only [huv_bd, abs_nonneg (v x)]
      have hv_le : |v x| ≤ Nn.eval a * Δ := by linarith only [huv_bd, abs_nonneg (u x)]
      have hv_le1 : |v x| ≤ 1 := hv_le.trans (hNn_Δ.trans (by norm_num))
      have hx0 : 0 ≤ x := by linarith only [hζ_lo, hx.1]
      have hd_nn : 0 ≤ d x := (hd_basic x hx0).1
      have hd_le : d x ≤ Cstrip * a := hd_strip x hx
      have hyhv_B : |ys.yh ν x + v x| / B ≤ Nn.eval a * (1 + d x) / B :=
        hN5.2.2 x ⟨hx0, hx.2⟩ hχ0
      have hyhv_abs : |ys.yh ν x + v x| ≤ Nn.eval a * (1 + d x) :=
        (div_le_div_iff_of_pos_right hB_pos).mp hyhv_B
      have h1d_strip : 1 + d x ≤ (Cstrip + 1) * a := by nlinarith only [hd_le, ha1]
      have h1d_sq_le : (1 + d x) ^ 2 ≤ 1 + Nn.eval a * P + (Cstrip + 1) ^ 2 * a ^ 2 := by
        have hsq : (1 + d x) ^ 2 ≤ ((Cstrip + 1) * a) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hd_nn]) h1d_strip 2
        have hnn : 0 ≤ Nn.eval a * P := mul_nonneg (Nn.eval_nonneg ha_pos.le) hP_pos.le
        nlinarith only [hsq, hnn]
      have h1d_le : 1 + d x ≤ 1 + Nn.eval a * P + (Cstrip + 1) ^ 2 * a ^ 2 := by
        have hle_sq : 1 + d x ≤ (1 + d x) ^ 2 := by nlinarith only [hd_nn]
        exact hle_sq.trans h1d_sq_le
      have hyhv_le_ρB : |ys.yh ν x + v x| ≤ ρ * B := by
        have hNn_nn : 0 ≤ Nn.eval a := Nn.eval_nonneg ha_pos.le
        have hle : Nn.eval a ≤ 2 ^ ρ * (Nn.eval a + 1) ^ 2 := by
          have h2ρ : (1 : ℝ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
          have hsq : Nn.eval a ≤ (Nn.eval a + 1) ^ 2 := by nlinarith only [hNn_nn]
          nlinarith only [h2ρ, hsq, hNn_nn]
        have h1 : |ys.yh ν x + v x| / B ≤ 1 / 32 :=
          hyhv_B.trans ((div_le_div_of_nonneg_right
            (mul_le_mul hle h1d_le (by linarith only [hd_nn]) (by positivity)) hB_pos.le).trans hQ2_B)
        have h2 : |ys.yh ν x + v x| ≤ (1 / 32) * B := (div_le_iff₀ hB_pos).mp h1
        have h3 : (1 / 32 : ℝ) * B ≤ ρ * B := mul_le_mul_of_nonneg_right (by linarith only [hρR1]) hB_pos.le
        linarith only [h2, h3]
      have hQ_nn : 0 ≤ lawQB ρ B (ys.yh ν x + v x) := by
        have h := QB_nonneg hB_pos hρR1 (neg_le_of_abs_le hyhv_le_ρB)
        unfold lawQB; rw [← Real.rpow_natCast]; exact h
      have hQ_le : lawQB ρ B (ys.yh ν x + v x) ≤ 2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) ^ 2 * B⁻¹ := by
        have h1 := lawQB_le_sq_of_ge_one hρ1 hB_pos hyhv_le_ρB
        have hsq : (ys.yh ν x + v x) ^ 2 ≤ (Nn.eval a * (1 + d x)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyhv_abs 2
        calc lawQB ρ B (ys.yh ν x + v x)
            ≤ 2 ^ ρ * (ys.yh ν x + v x) ^ 2 / B := h1
          _ ≤ 2 ^ ρ * (Nn.eval a * (1 + d x)) ^ 2 / B := by gcongr
          _ = 2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) ^ 2 * B⁻¹ := by rw [div_eq_mul_inv, mul_pow]; ring
      have hQ_le1 : lawQB ρ B (ys.yh ν x + v x) ≤ 1 := by
        have hNn_sq : Nn.eval a ^ 2 ≤ (Nn.eval a + 1) ^ 2 := by
          have := Nn.eval_nonneg ha_pos.le; nlinarith only [this]
        have hstep : 2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) ^ 2 / B ≤ 1 / 32 := by
          have hnum : 2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) ^ 2 ≤
              2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + (Cstrip + 1) ^ 2 * a ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNn_sq (by positivity)) h1d_sq_le (sq_nonneg _) (by positivity)
          exact (div_le_div_of_nonneg_right hnum hB_pos.le).trans hQ2_B
        calc lawQB ρ B (ys.yh ν x + v x)
            ≤ 2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) ^ 2 * B⁻¹ := hQ_le
          _ = 2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) ^ 2 / B := (div_eq_mul_inv _ _).symm
          _ ≤ 1 / 32 := hstep
          _ ≤ 1 := by norm_num
      have hev : Real.exp |v x| ≤ 3 :=
        (Real.exp_le_exp.mpr hv_le1).trans (by have := Real.exp_one_lt_d9; linarith only [this])
      have heQ : Real.exp (lawQB ρ B (ys.yh ν x + v x)) ≤ 3 :=
        (Real.exp_le_exp.mpr hQ_le1).trans (by have := Real.exp_one_lt_d9; linarith only [this])
      have hf_pos : 0 < f x := (hFu.1 x hx0).1
      have hf_abs : |f x| ≤ Nn.eval a := by rw [abs_of_pos hf_pos]; exact hf_bd
      have hu_le1 : |u x| ≤ 1 := hu_le.trans (hNn_Δ.trans (by norm_num))
      have hdecomp := burning_decomposition (f x) (u x) (v x) (lawQB ρ B (ys.yh ν x + v x))
      have hchi_le1 : |χ (ys.lam ρ * x)| ≤ 1 := by
        rw [abs_of_nonneg (hχ.2.2.1 _).1]; exact (hχ.2.2.1 _).2
      have hbrack : |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x| ≤
          NstripPt.eval a * As := by
        rw [hdecomp]
        have hNn_nn : 0 ≤ Nn.eval a := Nn.eval_nonneg ha_pos.le
        have ht1 : |u x * (Real.exp (v x) - 1)| ≤ 3 * Nn.eval a ^ 2 * Δ ^ 2 := by
          rw [abs_mul]
          calc |u x| * |Real.exp (v x) - 1|
              ≤ (Nn.eval a * Δ) * ((Nn.eval a * Δ) * 3) :=
                mul_le_mul hu_le ((abs_exp_sub_one_le_mul_exp (v x)).trans
                  (mul_le_mul hv_le hev (Real.exp_pos _).le (by positivity)))
                  (abs_nonneg _) (by positivity)
            _ = 3 * Nn.eval a ^ 2 * Δ ^ 2 := by ring
        have ht2 : |f x * (Real.exp (v x) - 1 - v x)| ≤ 3 * Nn.eval a ^ 3 * Δ ^ 2 := by
          rw [abs_mul]
          have hv2 : v x ^ 2 ≤ Nn.eval a ^ 2 * Δ ^ 2 := by
            rw [← sq_abs (v x)]; calc |v x| ^ 2 ≤ (Nn.eval a * Δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv_le 2
              _ = Nn.eval a ^ 2 * Δ ^ 2 := by ring
          calc |f x| * |Real.exp (v x) - 1 - v x|
              ≤ Nn.eval a * (Nn.eval a ^ 2 * Δ ^ 2 * 3) :=
                mul_le_mul hf_abs ((abs_exp_sub_one_sub_le (v x)).trans
                  (mul_le_mul hv2 hev (Real.exp_pos _).le (by positivity))) (abs_nonneg _) hNn_nn
            _ = 3 * Nn.eval a ^ 3 * Δ ^ 2 := by ring
        have ht3 : |(f x + u x) * Real.exp (v x) * (Real.exp (lawQB ρ B (ys.yh ν x + v x)) - 1)| ≤
            9 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * (Cstrip + 1) ^ 2 * a ^ 2 * B⁻¹ := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (exp_sub_one_bounds hQ_nn).1]
          have hfu : |f x + u x| ≤ Nn.eval a + 1 := (abs_add_le _ _).trans (by linarith only [hf_abs, hu_le1])
          have hev' : Real.exp (v x) ≤ 3 := (Real.exp_le_exp.mpr (le_abs_self _)).trans hev
          have hQ_a : lawQB ρ B (ys.yh ν x + v x) ≤
              2 ^ ρ * Nn.eval a ^ 2 * (Cstrip + 1) ^ 2 * a ^ 2 * B⁻¹ := by
            have hsq : (1 + d x) ^ 2 ≤ ((Cstrip + 1) * a) ^ 2 :=
              pow_le_pow_left₀ (by linarith only [hd_nn]) h1d_strip 2
            calc lawQB ρ B (ys.yh ν x + v x)
                ≤ 2 ^ ρ * Nn.eval a ^ 2 * (1 + d x) ^ 2 * B⁻¹ := hQ_le
              _ ≤ 2 ^ ρ * Nn.eval a ^ 2 * ((Cstrip + 1) * a) ^ 2 * B⁻¹ := by gcongr
              _ = 2 ^ ρ * Nn.eval a ^ 2 * (Cstrip + 1) ^ 2 * a ^ 2 * B⁻¹ := by ring
          calc |f x + u x| * Real.exp (v x) * (Real.exp (lawQB ρ B (ys.yh ν x + v x)) - 1)
              ≤ (Nn.eval a + 1) * 3 * ((2 ^ ρ * Nn.eval a ^ 2 * (Cstrip + 1) ^ 2 * a ^ 2 * B⁻¹) * 3) :=
                mul_le_mul (mul_le_mul hfu hev' (Real.exp_pos _).le (by positivity))
                  ((exp_sub_one_bounds hQ_nn).2.trans (mul_le_mul hQ_a heQ (Real.exp_pos _).le (by positivity)))
                  (exp_sub_one_bounds hQ_nn).1 (by positivity)
            _ = 9 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * (Cstrip + 1) ^ 2 * a ^ 2 * B⁻¹ := by ring
        have htri := (abs_add_le (u x * (Real.exp (v x) - 1) + f x * (Real.exp (v x) - 1 - v x))
          ((f x + u x) * Real.exp (v x) * (Real.exp (lawQB ρ B (ys.yh ν x + v x)) - 1))).trans
          (add_le_add (abs_add_le _ _) le_rfl)
        have hNn2 : Nn.eval a ^ 2 ≤ Nn.eval a ^ 3 + 1 := by
          rcases le_or_gt 1 (Nn.eval a) with h | h <;> nlinarith only [h, hNn_nn]
        have hNst_ge : 200 * 2 ^ ρ * (Cstrip + 1) ^ 2 * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) ≤ NstripPt.eval a := by
          dsimp only [NstripPt, CstripM]
          simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_add, PosPoly.eval_pow, eval_posOneAdd]
          have h1 : a ^ 2 + 1 ≤ (1 + a) ^ 2 := by nlinarith only [ha_pos]
          have hnn : 0 ≤ 200 * (2 : ℝ) ^ ρ * (Cstrip + 1) ^ 2 * (Nn.eval a ^ 3 + 1) := by positivity
          nlinarith only [h1, hnn]
        have h2ρ : (1 : ℝ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
        have hCs1 : (1 : ℝ) ≤ (Cstrip + 1) ^ 2 := by nlinarith only [hCstrip_pos]
        have hA1 : 3 * Nn.eval a ^ 2 * Δ ^ 2 + 3 * Nn.eval a ^ 3 * Δ ^ 2 ≤ NstripPt.eval a * Δ ^ 2 := by
          have hsub : 3 * Nn.eval a ^ 2 + 3 * Nn.eval a ^ 3 ≤ NstripPt.eval a := by
            have h1 : 3 * Nn.eval a ^ 2 + 3 * Nn.eval a ^ 3 ≤ 6 * (Nn.eval a ^ 3 + 1) := by linarith only [hNn2]
            have h2 : (1 : ℝ) ≤ 2 ^ ρ * (Cstrip + 1) ^ 2 * (a ^ 2 + 1) := by
              have ha2 : 1 ≤ a ^ 2 + 1 := by nlinarith only [sq_nonneg a]
              have h12 : (1 : ℝ) ≤ 2 ^ ρ * (Cstrip + 1) ^ 2 := by nlinarith only [h2ρ, hCs1]
              nlinarith only [h12, ha2]
            have h3 : 6 * (Nn.eval a ^ 3 + 1) ≤
                200 * 2 ^ ρ * (Cstrip + 1) ^ 2 * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) := by
              have hcube : 0 ≤ Nn.eval a ^ 3 + 1 := by positivity
              nlinarith only [h2, hcube]
            linarith only [h1, h3, hNst_ge]
          nlinarith only [hsub, sq_nonneg Δ]
        have hA2 : 9 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * (Cstrip + 1) ^ 2 * a ^ 2 * B⁻¹ ≤
            NstripPt.eval a * B⁻¹ := by
          have hsub : 9 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * (Cstrip + 1) ^ 2 * a ^ 2 ≤
              NstripPt.eval a := by
            have hNn3 : (Nn.eval a + 1) * Nn.eval a ^ 2 ≤ 2 * (Nn.eval a ^ 3 + 1) := by
              nlinarith only [hNn2, hNn_nn]
            calc 9 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * (Cstrip + 1) ^ 2 * a ^ 2
                = 9 * 2 ^ ρ * (Cstrip + 1) ^ 2 * a ^ 2 * ((Nn.eval a + 1) * Nn.eval a ^ 2) := by ring
              _ ≤ 9 * 2 ^ ρ * (Cstrip + 1) ^ 2 * (a ^ 2 + 1) * (2 * (Nn.eval a ^ 3 + 1)) := by
                  gcongr; linarith only []
              _ = 18 * 2 ^ ρ * (Cstrip + 1) ^ 2 * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) := by ring
              _ ≤ 200 * 2 ^ ρ * (Cstrip + 1) ^ 2 * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) := by
                  have hnn : 0 ≤ (2 : ℝ) ^ ρ * (Cstrip + 1) ^ 2 * (a ^ 2 + 1) * (Nn.eval a ^ 3 + 1) := by
                    positivity
                  linarith only [hnn]
              _ ≤ NstripPt.eval a := hNst_ge
          exact mul_le_mul_of_nonneg_right hsub (inv_nonneg.mpr hB_pos.le)
        have hsum_le : (3 * Nn.eval a ^ 2 * Δ ^ 2 + 3 * Nn.eval a ^ 3 * Δ ^ 2) +
            9 * (Nn.eval a + 1) * 2 ^ ρ * Nn.eval a ^ 2 * (Cstrip + 1) ^ 2 * a ^ 2 * B⁻¹ ≤
            NstripPt.eval a * (Δ ^ 2 + B⁻¹) := by linarith only [hA1, hA2]
        have hAs_mul := mul_le_mul_of_nonneg_left hAs_ge (NstripPt.eval_nonneg ha_pos.le)
        linarith only [htri, ht1, ht2, ht3, hsum_le, hAs_mul]
      dsimp only [hs]; unfold burnDensity
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |χ (ys.lam ρ * x)| * √(E x) *
              |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x|
          ≤ 1 * √(E x) * (NstripPt.eval a * As) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hchi_le1 (Real.sqrt_nonneg _)) hbrack
              (abs_nonneg _) (by positivity)
        _ = NstripPt.eval a * √(E x) * As := by ring
    -- **Region 3: Hot `[bh, 2 Ξ]`** (`|hs x| ≤ Nhot(a) * As * (1 + x)`)
    have hhot_bd : ∀ x ∈ Icc bh (2 * ys.Xi ρ C.R), |hs x| ≤ Nhot.eval a * As * (1 + x) := by
      intro x hx
      have hx1 : 1 ≤ x := le_trans hbh_gt1.le hx.1
      have hx0 : 0 ≤ x := by linarith only [hx1]
      have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
      have hXi_ge1 : 1 ≤ ys.Xi ρ C.R := by
        unfold ChartState.Xi
        rw [one_le_div hlam_pos]
        unfold ChartState.lam
        have hB_calW : calW β + (2 * |Real.log (3 * C.R)| + 10) ≤ B :=
          (hB_big ν hν β hβB' (y.K s) ⟨hH1s.1, hH1s.2.1⟩).2.2.1
        have hlogR : -|Real.log (3 * C.R)| ≤ Real.log C.R + 2 := by
          have hmul : Real.log (3 * C.R) = Real.log 3 + Real.log C.R :=
            Real.log_mul (by norm_num) hR0.ne'
          have h3 : Real.log 3 ≤ 2 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith only [this]
          have habs : -|Real.log (3 * C.R)| ≤ Real.log (3 * C.R) := neg_abs_le _
          linarith only [hmul, h3, habs]
        have h1 : (calW β - B) / 2 + y.h s ≤ Real.log C.R := by
          linarith only [hB_calW, (abs_le.mp hh_abs).2, hlogR]
        exact (Real.exp_le_exp.mpr h1).trans (le_of_eq (Real.exp_log hR0))
      have h1x_3Xi : 1 + x ≤ 3 * ys.Xi ρ C.R := by linarith only [hx.2, hXi_ge1]
      -- Prove `y_h(x) ≥ -B` on `[1, 2 Ξ]`
      have hyh_ge : -B ≤ ys.yh ν x := by
        have hE_lo := hE_hot_lo x hx1
        have h1 : P ^ 2 / (9 * 10 ^ 4 * (ys.Xi ρ C.R) ^ 2) ≤ E x := by
          have hsq : (1 + x) ^ 2 ≤ (3 * ys.Xi ρ C.R) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hx0]) h1x_3Xi 2
          calc P ^ 2 / (9 * 10 ^ 4 * (ys.Xi ρ C.R) ^ 2)
              = P ^ 2 / (10 ^ 4 * (3 * ys.Xi ρ C.R) ^ 2) := by ring
            _ ≤ P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) :=
                div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) (by nlinarith only [hsq])
            _ ≤ E x := hE_lo
        have hP_300R : 300 * C.R ≤ P := by
          have h1' : 300 * C.R ≤ βR := by dsimp only [βR]; linarith only [le_max_left (300 * C.R + 2) (10 : ℝ)]
          linarith only [h1', hβR', hβ_le_P]
        have hratio_ge1 : (ys.lam ρ) ^ 2 ≤ E x := by
          have hlam_Xi : (ys.lam ρ) ^ 2 = C.R ^ 2 / (ys.Xi ρ C.R) ^ 2 := by
            unfold ChartState.Xi; field_simp [hlam_pos.ne']
          rw [hlam_Xi]
          have hnum : C.R ^ 2 ≤ P ^ 2 / (9 * 10 ^ 4) := by
            rw [le_div_iff₀ (by positivity)]
            have hsq : (300 * C.R) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by positivity) hP_300R 2
            linarith only [hsq]
          calc C.R ^ 2 / (ys.Xi ρ C.R) ^ 2
              ≤ (P ^ 2 / (9 * 10 ^ 4)) / (ys.Xi ρ C.R) ^ 2 :=
                div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = P ^ 2 / (9 * 10 ^ 4 * (ys.Xi ρ C.R) ^ 2) := by ring
            _ ≤ E x := h1
        have hlam_exp := ChartCtx.lam_sq_eq ys ρ
        rw [hlam_exp] at hratio_ge1
        change Real.exp (calW β - B + 2 * ys.h) ≤ Real.exp (profW ν β x) at hratio_ge1
        have hlog := Real.exp_le_exp.mp hratio_ge1
        unfold ChartState.yh ChartState.Wh
        change -B ≤ profW ν β x - (calW β + 2 * ys.h)
        linarith only [hlog]
      have hQyh_nn : 0 ≤ lawQB ρ B (ys.yh ν x) := by
        have h := QB_nonneg (z := ys.yh ν x) hB_pos hρR1 (by nlinarith only [hyh_ge, hρR1, hB_pos])
        rw [Real.rpow_natCast] at h
        exact h
      -- Exact identity `1 + (yh + v) / (ρ B) = T(τ, λ x) / Θ`
      set X := 1 + (ys.yh ν x + v x) / ((ρ : ℝ) * B)
      set Y := 1 + ys.yh ν x / ((ρ : ℝ) * B)
      have hTh_pos : 0 < ys.Theta ρ := hctx.Theta_pos hρ hs_cc
      have hqTh : ys.q * ys.Theta ρ = (ρ : ℝ) * B := Dyn.V.q_mul_Theta_eq hρ hβ_pos (hctx.K_pos s hs_cc)
      have hX_eq : X = T (y.τ s) (ys.lam ρ * x) / ys.Theta ρ := by
        dsimp only [X]
        have hyhv : ys.yh ν x + v x = ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) := by
          change (profW ν β x - ys.Wh) + (ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) - profW ν β x + ys.Wh) = _
          ring
        rw [hyhv, ← hqTh]
        have hq_pos : 0 < ys.q := hctx.q_pos hs_cc
        field_simp [hq_pos.ne', hTh_pos.ne']; ring
      have hX_nn : 0 ≤ X := by rw [hX_eq]; exact div_nonneg (hTcap (ys.lam ρ * x)).1 hTh_pos.le
      have hX_le : X ≤ Ccap := by
        rw [hX_eq, div_le_iff₀ hTh_pos]; exact (hTcap (ys.lam ρ * x)).2
      have hY_pos : 0 < Y := by
        dsimp only [Y]
        have h1 : -1 / (ρ : ℝ) ≤ ys.yh ν x / ((ρ : ℝ) * B) := by
          rw [div_le_div_iff₀ hρ0 (mul_pos hρ0 hB_pos)]
          nlinarith only [hyh_ge, hρ0]
        have h2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
        have h3 : 1 / (ρ : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hρ0 two_pos]; linarith only [h2]
        have h1' : -(1 / (ρ : ℝ)) = -1 / (ρ : ℝ) := by ring
        linarith only [h1, h1', h3]
      obtain ⟨hF_nn, hF_le, hf_le, hv_lo, hv_hi, _⟩ := hN3 x hx
      change -(Nn.eval a * δ * √(x / bh)) ≤ v x at hv_lo
      change v x ≤ 2 * δ at hv_hi
      -- Exponential comparison `exp(v + Q_B(yh + v)) ≤ 3 * exp(Q_B(yh))`
      have hexp_hot : Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) ≤
          3 * Real.exp (lawQB ρ B (ys.yh ν x)) := by
        have hdiff_id : v x + lawQB ρ B (ys.yh ν x + v x) =
            lawQB ρ B (ys.yh ν x) + B * (X ^ ρ - Y ^ ρ) := by
          unfold lawQB; dsimp only [X, Y]; ring
        rw [hdiff_id, Real.exp_add]
        have hBdiff : B * (X ^ ρ - Y ^ ρ) ≤ 1 := by
          rcases le_or_gt (v x) 0 with hv0 | hv0
          · have hXY : X ≤ Y := by
              dsimp only [X, Y]
              have : (ys.yh ν x + v x) / ((ρ : ℝ) * B) ≤ ys.yh ν x / ((ρ : ℝ) * B) :=
                div_le_div_of_nonneg_right (by linarith only [hv0]) (by positivity)
              linarith only [this]
            have hpow : X ^ ρ ≤ Y ^ ρ := pow_le_pow_left₀ hX_nn hXY ρ
            have : B * (X ^ ρ - Y ^ ρ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB_pos.le (by linarith only [hpow])
            linarith only [this]
          · have hYX : Y ≤ X := by
              dsimp only [X, Y]
              have : ys.yh ν x / ((ρ : ℝ) * B) ≤ (ys.yh ν x + v x) / ((ρ : ℝ) * B) :=
                div_le_div_of_nonneg_right (by linarith only [hv0]) (by positivity)
              linarith only [this]
            have hmv := rpow_sub_rpow_le_mul hY_pos hYX hρR1
            rw [Real.rpow_natCast, Real.rpow_natCast] at hmv
            have hXmY : X - Y = v x / ((ρ : ℝ) * B) := by dsimp only [X, Y]; ring
            have hXrpow : X ^ ((ρ : ℝ) - 1) = X ^ (ρ - 1) := by
              rw [← Real.rpow_natCast, Nat.cast_sub hρ1, Nat.cast_one]
            rw [hXmY, hXrpow] at hmv
            have h1 : B * (X ^ ρ - Y ^ ρ) ≤ X ^ (ρ - 1) * v x := by
              calc B * (X ^ ρ - Y ^ ρ)
                  ≤ B * ((ρ : ℝ) * X ^ (ρ - 1) * (v x / ((ρ : ℝ) * B))) :=
                    mul_le_mul_of_nonneg_left hmv hB_pos.le
                _ = X ^ (ρ - 1) * v x := by field_simp [hρ0.ne', hB_pos.ne']
            have h2 : X ^ (ρ - 1) * v x ≤ Ccap ^ (ρ - 1) * (2 * δ) :=
              mul_le_mul (pow_le_pow_left₀ hX_nn hX_le (ρ - 1)) hv_hi hv0.le (by positivity)
            linarith only [h1, h2, hCcap_δ]
        have he1 : Real.exp (B * (X ^ ρ - Y ^ ρ)) ≤ 3 :=
          (Real.exp_le_exp.mpr hBdiff).trans (by have := Real.exp_one_lt_d9; linarith only [this])
        calc Real.exp (lawQB ρ B (ys.yh ν x)) * Real.exp (B * (X ^ ρ - Y ^ ρ))
            ≤ Real.exp (lawQB ρ B (ys.yh ν x)) * 3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
          _ = 3 * Real.exp (lawQB ρ B (ys.yh ν x)) := by ring
      -- Bound `√(E x) * |(f + u) exp(v + Q_B) - f - u - f v|` using `(N3)`
      have hfu_eq : f x + u x = ys.fullFuel ν ρ F x := by
        change profF ν β x + (ys.q * ν * F (y.τ s) (ys.lam ρ * x) - profF ν β x) =
          ys.q * ν * F (y.τ s) (ys.lam ρ * x)
        ring
      have hE0_pos : 0 < E x * Real.exp (lawQB ρ B (ys.yh ν x)) :=
        mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have hinv_sqrtE : (√(E x))⁻¹ ≤ 100 * (1 + x) / P := by
        have hlo := hE_hot_lo x hx1
        have hsq : √(P ^ 2 / (10 ^ 4 * (1 + x) ^ 2)) ≤ √(E x) := Real.sqrt_le_sqrt hlo
        have hsimp : √(P ^ 2 / (10 ^ 4 * (1 + x) ^ 2)) = P / (100 * (1 + x)) := by
          rw [Real.sqrt_div (sq_nonneg P), Real.sqrt_sq hP_pos.le,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith only [hx0])]
          have h100 : √(10 ^ 4 : ℝ) = 100 := by
            rw [show (10 ^ 4 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h100]
        rw [hsimp] at hsq
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < P / (100 * (1 + x))) hsq
        rwa [inv_div] at hinv
      have hP_Jf : P ^ (-C.Jf) / P ≤ 1 := by
        have h1 : P ^ (-C.Jf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hJf6])
        exact (div_le_one hP_pos).mpr (h1.trans hP1)
      have hterm1 : √(E x) * (ys.fullFuel ν ρ F x * (Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) + 1)) ≤
          400 * Cstar * a * δ ^ 2 * (1 + x) := by
        have he4 : Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) + 1 ≤
            4 * Real.exp (lawQB ρ B (ys.yh ν x)) := by
          have h1 : 1 ≤ Real.exp (lawQB ρ B (ys.yh ν x)) := Real.one_le_exp hQyh_nn
          linarith only [hexp_hot, h1]
        have hbhx : √(bh / x) ≤ 1 := by
          rw [Real.sqrt_le_one]; exact (div_le_one (by linarith only [hx1])).mpr hx.1
        have hcancel : √(E x) * ((E x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ *
            (4 * Real.exp (lawQB ρ B (ys.yh ν x)))) = 4 * (√(E x))⁻¹ := by
          have hEpos : 0 < E x := Real.exp_pos _
          have hsE : √(E x) * √(E x) = E x := Real.mul_self_sqrt hEpos.le
          have hsE_ne : √(E x) ≠ 0 := (Real.sqrt_pos.mpr hEpos).ne'
          have hQ_ne : Real.exp (lawQB ρ B (ys.yh ν x)) ≠ 0 := (Real.exp_pos _).ne'
          have h1 : √(E x) * (E x)⁻¹ = (√(E x))⁻¹ := by
            calc √(E x) * (E x)⁻¹ = √(E x) * (√(E x) * √(E x))⁻¹ := by rw [hsE]
              _ = √(E x) * ((√(E x))⁻¹ * (√(E x))⁻¹) := by rw [mul_inv]
              _ = (√(E x) * (√(E x))⁻¹) * (√(E x))⁻¹ := by ring
              _ = 1 * (√(E x))⁻¹ := by rw [mul_inv_cancel₀ hsE_ne]
              _ = (√(E x))⁻¹ := one_mul _
          rw [mul_inv, ← mul_assoc, ← mul_assoc, ← mul_assoc, h1]
          field_simp [hQ_ne]
        calc √(E x) * (ys.fullFuel ν ρ F x * (Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) + 1))
            ≤ √(E x) * ((Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
                (E x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x)) *
                (4 * Real.exp (lawQB ρ B (ys.yh ν x)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hF_le he4 (by positivity) (by positivity))
                (Real.sqrt_nonneg _)
          _ = (Cstar * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x)) *
              (√(E x) * ((E x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ *
                (4 * Real.exp (lawQB ρ B (ys.yh ν x))))) := by ring
          _ = Cstar * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x) * (4 * (√(E x))⁻¹) := by rw [hcancel]
          _ ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * 1 * (4 * (100 * (1 + x) / P)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hbhx (by positivity))
                (mul_le_mul_of_nonneg_left hinv_sqrtE (by norm_num)) (by positivity) (by positivity)
          _ = 400 * Cstar * a * δ ^ 2 * (1 + x) * (P ^ (-C.Jf) / P) := by ring
          _ ≤ 400 * Cstar * a * δ ^ 2 * (1 + x) * 1 :=
              mul_le_mul_of_nonneg_left hP_Jf (by positivity)
          _ = 400 * Cstar * a * δ ^ 2 * (1 + x) := mul_one _
      have hterm2 : √(E x) * (f x * |v x|) ≤ 100 * (Nn.eval a + 2) * Cstar * a * δ ^ 2 * (1 + x) := by
        have hxbh_ge1 : 1 ≤ √(x / bh) := by
          rw [Real.one_le_sqrt]; exact (one_le_div (by linarith only [hbh_gt1])).mpr hx.1
        have hv_abs : |v x| ≤ (Nn.eval a + 2) * δ * √(x / bh) := by
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · have : 0 ≤ 2 * δ * √(x / bh) := by positivity
            linarith only [hv_lo, this]
          · have h1 : 2 * δ ≤ 2 * δ * √(x / bh) := le_mul_of_one_le_right (by positivity) hxbh_ge1
            have h2 : 0 ≤ Nn.eval a * δ * √(x / bh) := by have := Nn.eval_nonneg ha_pos.le; positivity
            linarith only [hv_hi, h1, h2]
        have hsqrt_cancel : √(bh / x) * √(x / bh) = 1 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : bh / x * (x / bh) = 1 := by field_simp [(by linarith only [hx1] : x ≠ 0), (by linarith only [hbh_gt1] : bh ≠ 0)]
          rw [this, Real.sqrt_one]
        have hQinv_le1 : (Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Real.one_le_exp hQyh_nn)
        have hEcancel : √(E x) * (E x)⁻¹ = (√(E x))⁻¹ := by
          have hEpos : 0 < E x := Real.exp_pos _
          have hsE : √(E x) * √(E x) = E x := Real.mul_self_sqrt hEpos.le
          have hsE_ne : √(E x) ≠ 0 := (Real.sqrt_pos.mpr hEpos).ne'
          calc √(E x) * (E x)⁻¹ = √(E x) * (√(E x) * √(E x))⁻¹ := by rw [hsE]
            _ = √(E x) * ((√(E x))⁻¹ * (√(E x))⁻¹) := by rw [mul_inv]
            _ = (√(E x) * (√(E x))⁻¹) * (√(E x))⁻¹ := by ring
            _ = 1 * (√(E x))⁻¹ := by rw [mul_inv_cancel₀ hsE_ne]
            _ = (√(E x))⁻¹ := one_mul _
        have hf_nn : 0 ≤ f x := (hFu.1 x hx0).1.le
        calc √(E x) * (f x * |v x|)
            ≤ √(E x) * ((Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
                (E x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x)) *
                ((Nn.eval a + 2) * δ * √(x / bh))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hf_le hv_abs (abs_nonneg _) (by positivity))
                (Real.sqrt_nonneg _)
          _ = (Nn.eval a + 2) * Cstar * a * δ ^ 2 * δ * P ^ (-C.Jf) *
              (√(E x) * (E x)⁻¹) * (Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * (√(bh / x) * √(x / bh)) := by
              rw [mul_inv]; ring
          _ = (Nn.eval a + 2) * Cstar * a * δ ^ 2 * δ * P ^ (-C.Jf) *
              (√(E x))⁻¹ * (Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ := by rw [hEcancel, hsqrt_cancel, mul_one]
          _ ≤ (Nn.eval a + 2) * Cstar * a * δ ^ 2 * 1 * P ^ (-C.Jf) * (100 * (1 + x) / P) * 1 := by
              have hNn_nn : 0 ≤ Nn.eval a := Nn.eval_nonneg ha_pos.le
              have h1 : (Nn.eval a + 2) * Cstar * a * δ ^ 2 * δ * P ^ (-C.Jf) ≤
                  (Nn.eval a + 2) * Cstar * a * δ ^ 2 * 1 * P ^ (-C.Jf) := by gcongr
              have h2 := mul_le_mul h1 hinv_sqrtE (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
              exact mul_le_mul h2 hQinv_le1 (inv_nonneg.mpr (Real.exp_pos _).le) (by positivity)
          _ = 100 * (Nn.eval a + 2) * Cstar * a * δ ^ 2 * (1 + x) * (P ^ (-C.Jf) / P) := by ring
          _ ≤ 100 * (Nn.eval a + 2) * Cstar * a * δ ^ 2 * (1 + x) * 1 :=
              mul_le_mul_of_nonneg_left hP_Jf (by have := Nn.eval_nonneg ha_pos.le; positivity)
          _ = 100 * (Nn.eval a + 2) * Cstar * a * δ ^ 2 * (1 + x) := mul_one _
      have hchi_le1 : |χ (ys.lam ρ * x)| ≤ 1 := by
        rw [abs_of_nonneg (hχ.2.2.1 _).1]; exact (hχ.2.2.1 _).2
      have hbrack_hot : |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x| ≤
          ys.fullFuel ν ρ F x * (Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) + 1) + f x * |v x| := by
        have heq : (f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x =
            ys.fullFuel ν ρ F x * (Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - 1) - f x * v x := by
          linear_combination (Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - 1) * hfu_eq
        rw [heq]
        have h1 : |ys.fullFuel ν ρ F x * (Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - 1)| ≤
            ys.fullFuel ν ρ F x * (Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) + 1) := by
          rw [abs_mul, abs_of_nonneg hF_nn]
          refine mul_le_mul_of_nonneg_left ?_ hF_nn
          have htri := abs_sub (Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))) 1
          rwa [abs_of_pos (Real.exp_pos _), abs_one] at htri
        have h2 : |f x * v x| = f x * |v x| := by
          rw [abs_mul, abs_of_pos (hFu.1 x hx0).1]
        have htri := abs_sub (ys.fullFuel ν ρ F x * (Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - 1))
          (f x * v x)
        linarith only [htri, h1, h2]
      have hNhot_ge : 600 * Cstar * a * (Nn.eval a + 2) * Nδ.eval a ^ 2 ≤ Nhot.eval a := by
        dsimp only [Nhot, Chot]
        simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_add, PosPoly.eval_pow, eval_posOneAdd]
        have h1 : a ≤ 1 + a := by linarith only []
        have hnn : 0 ≤ 600 * Cstar * (Nn.eval a + 2) * Nδ.eval a ^ 2 := by
          have := Nn.eval_nonneg ha_pos.le; positivity
        nlinarith only [h1, hnn]
      have hδ2_As : δ ^ 2 ≤ Nδ.eval a ^ 2 * As := by
        dsimp only [δ]; rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by linarith only [hAs_ge, inv_pos.mpr hB_pos]) (sq_nonneg _)
      dsimp only [hs]; unfold burnDensity
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |χ (ys.lam ρ * x)| * √(E x) *
              |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x|
          ≤ 1 * (√(E x) * (ys.fullFuel ν ρ F x * (Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) + 1) + f x * |v x|)) := by
            have h1 := mul_le_mul_of_nonneg_left hbrack_hot (Real.sqrt_nonneg (E x))
            have h2 := mul_le_mul_of_nonneg_right hchi_le1 (by positivity : 0 ≤ √(E x) *
              |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x|)
            linarith only [h1, h2]
        _ = √(E x) * (ys.fullFuel ν ρ F x * (Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) + 1)) +
              √(E x) * (f x * |v x|) := by ring
        _ ≤ 400 * Cstar * a * δ ^ 2 * (1 + x) + 100 * (Nn.eval a + 2) * Cstar * a * δ ^ 2 * (1 + x) :=
            add_le_add hterm1 hterm2
        _ ≤ 600 * (Nn.eval a + 2) * Cstar * a * δ ^ 2 * (1 + x) := by
            have hNn_nn : 0 ≤ Nn.eval a := Nn.eval_nonneg ha_pos.le
            have hbase : 0 ≤ Cstar * a * δ ^ 2 * (1 + x) := by positivity
            nlinarith only [hNn_nn, hbase]
        _ ≤ 600 * (Nn.eval a + 2) * Cstar * a * (Nδ.eval a ^ 2 * As) * (1 + x) := by
            have hNn_nn : 0 ≤ Nn.eval a := Nn.eval_nonneg ha_pos.le
            have hfac : 0 ≤ 600 * (Nn.eval a + 2) * Cstar * a := by positivity
            have h1 := mul_le_mul_of_nonneg_left hδ2_As hfac
            exact mul_le_mul_of_nonneg_right h1 (by linarith only [hx0])
        _ = (600 * Cstar * a * (Nn.eval a + 2) * Nδ.eval a ^ 2) * As * (1 + x) := by ring
        _ ≤ Nhot.eval a * As * (1 + x) := by
            have hfac : 0 ≤ As * (1 + x) := by positivity
            have := mul_le_mul_of_nonneg_right hNhot_ge hfac
            linarith only [this]
    -- **Region 4: Far `x > 2 Ξ`** (`hs x = 0`)
    have hfar_zero : ∀ x > 2 * ys.Xi ρ C.R, hs x = 0 := by
      intro x hx
      have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
      have hge : 2 * C.R ≤ |ys.lam ρ * x| := by
        have h1 : 2 * C.R < ys.lam ρ * x := by
          have := mul_lt_mul_of_pos_left hx hlam_pos
          unfold ChartState.Xi at this
          have heq : ys.lam ρ * (2 * (C.R / ys.lam ρ)) = 2 * C.R := by field_simp [hlam_pos.ne']
          linarith only [this, heq]
        rw [abs_of_pos (by linarith only [h1, hR0])]; exact h1.le
      dsimp only [hs]; unfold burnDensity; rw [hχ.2.2.2.2 _ hge, zero_mul, zero_mul]
    -- **Combine pointwise bound on all `x ≥ 0`**
    have hNburn_eval : Nburn.eval a =
        20 * (Ncold.eval a + NstripPt.eval a + NstripL2.eval a + Nhot.eval a) := by
      dsimp only [Nburn]
      simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_add]; ring
    have hpt : ∀ x ≥ (0 : ℝ), |hs x| ≤ Nburn.eval a * As * P ^ 2 * (1 + x) := by
      intro x hx
      have hNcold_nn := Ncold.eval_nonneg ha_pos.le
      have hNst_nn := NstripPt.eval_nonneg ha_pos.le
      have hNst2_nn := NstripL2.eval_nonneg ha_pos.le
      have hNhot_nn := Nhot.eval_nonneg ha_pos.le
      have h1x : 1 ≤ 1 + x := by linarith only [hx]
      have hP2 : 1 ≤ P ^ 2 := by nlinarith only [hP1]
      rcases le_or_gt x ζ with hxζ | hxζ
      · calc |hs x| ≤ Ncold.eval a * As := hcold_bd x ⟨hx, hxζ⟩
          _ ≤ (Ncold.eval a * As) * (P ^ 2 * (1 + x)) :=
              le_mul_of_one_le_right (mul_nonneg hNcold_nn hAs_pos.le) (by nlinarith only [hP2, h1x])
          _ ≤ Nburn.eval a * As * P ^ 2 * (1 + x) := by
              rw [hNburn_eval]
              have h1 : Ncold.eval a ≤ 20 * (Ncold.eval a + NstripPt.eval a + NstripL2.eval a + Nhot.eval a) := by
                linarith only [hNcold_nn, hNst_nn, hNst2_nn, hNhot_nn]
              have hfac : 0 ≤ As * P ^ 2 * (1 + x) := by positivity
              have := mul_le_mul_of_nonneg_right h1 hfac
              linarith only [this]
      · rcases le_or_gt x bh with hxbh | hxbh
        · have hsqrtE : √(E x) ≤ 100 * P := by
            have h1 := hE_hi x hx
            calc √(E x) ≤ √(10 ^ 4 * P ^ 2) := Real.sqrt_le_sqrt h1
              _ = √((100 * P) ^ 2) := by congr 1; ring
              _ = 100 * P := Real.sqrt_sq (by positivity)
          have h100P : 100 * P ≤ 20 * P ^ 2 := by
            -- Since `P ≥ 50000`? Wait: `P ≥ β ≥ 5` isn't `≥ 5` enough? We have `P ≥ a ≥ 50000` (`hsc.2.2.2.2.2.2.1`)!
            have haP : a ≤ P := hsc.2.2.2.2.2.2.1
            nlinarith only [ha5, haP]
          calc |hs x| ≤ NstripPt.eval a * √(E x) * As := hstrip_bd x ⟨hxζ.le, hxbh⟩
            _ ≤ NstripPt.eval a * (100 * P) * As := by gcongr
            _ ≤ NstripPt.eval a * (20 * P ^ 2) * As := by gcongr
            _ = (20 * NstripPt.eval a) * As * P ^ 2 * 1 := by ring
            _ ≤ Nburn.eval a * As * P ^ 2 * (1 + x) := by
                rw [hNburn_eval]
                have h1 : 20 * NstripPt.eval a ≤
                    20 * (Ncold.eval a + NstripPt.eval a + NstripL2.eval a + Nhot.eval a) := by
                  linarith only [hNcold_nn, hNst2_nn, hNhot_nn]
                exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hAs_pos.le) (sq_nonneg P))
                  h1x zero_le_one (by positivity)
        · rcases le_or_gt x (2 * ys.Xi ρ C.R) with hxXi | hxXi
          · calc |hs x| ≤ Nhot.eval a * As * (1 + x) := hhot_bd x ⟨hxbh.le, hxXi⟩
              _ ≤ (Nhot.eval a * As * (1 + x)) * P ^ 2 :=
                  le_mul_of_one_le_right (by positivity) hP2
              _ ≤ Nburn.eval a * As * P ^ 2 * (1 + x) := by
                  rw [hNburn_eval]
                  have h1 : Nhot.eval a ≤ 20 * (Ncold.eval a + NstripPt.eval a + NstripL2.eval a + Nhot.eval a) := by
                    linarith only [hNcold_nn, hNst_nn, hNst2_nn, hNhot_nn]
                  have hfac : 0 ≤ As * P ^ 2 * (1 + x) := by positivity
                  have := mul_le_mul_of_nonneg_right h1 hfac
                  linarith only [this]
          · rw [hfar_zero x hxXi, abs_zero]
            have := Nburn.eval_nonneg ha_pos.le; positivity
    -- **Combine `xNorm` bound via 3-piece integral split on `Ioi 0`**
    have hhs_meas : Measurable (fun x => if 0 ≤ x then hs x else 0) := by
      have hm_all := (hBD_jm hρ hχ hctx hβBD_all).2
      have hcomp := hm_all.comp (measurable_const.prodMk measurable_id : Measurable fun x : ℝ => (s, x))
      convert hcomp using 1
      ext x
      simp only [Function.comp_apply, Function.uncurry, hs_cc, true_and, hs, ys]
    have hhs_int : IntegrableOn (fun x => hs x ^ 2 * gw a x) (Ioi 0) := by
      have hm_lp :=
        memLp_ouMeasure_of_poly_bound (M := Nburn.eval a * As * P ^ 2) ha_pos 1 hhs_meas fun x hx => by
          simp only [hx, ↓reduceIte, pow_one]; exact hpt x hx
      refine (integrableOn_sq_mul_gw_of_memLp hm_lp).congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [(mem_Ioi.mp hx).le, ↓reduceIte]
    -- Split `Ioi 0 = Ioc 0 ζ ∪ Ioc ζ bh ∪ Ioi bh`
    have hsplit_set : Ioi (0 : ℝ) = Ioc 0 ζ ∪ (Ioc ζ bh ∪ Ioi bh) := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro hx0
        rcases le_or_gt x ζ with h1 | h1
        · exact Or.inl ⟨hx0, h1⟩
        · rcases le_or_gt x bh with h2 | h2
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr h2)
      · rintro (⟨hx0, _⟩ | ⟨h1, _⟩ | h2)
        · exact hx0
        · linarith only [hζ_pos, h1]
        · linarith only [hbh_gt1, h2]
    have hdisj1 : Disjoint (Ioc 0 ζ) (Ioc ζ bh ∪ Ioi bh) :=
      Set.disjoint_left.mpr fun x h1 h2 => by
        rcases h2 with h2 | h2
        · exact not_lt.mpr h1.2 h2.1
        · exact not_lt.mpr (h1.2.trans (hζ_lt1.le.trans hbh_gt1.le)) h2
    have hdisj2 : Disjoint (Ioc ζ bh) (Ioi bh) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2
    have hsub1 : Ioc 0 ζ ⊆ Ioi 0 := fun _ h => h.1
    have hsub2 : Ioc ζ bh ⊆ Ioi 0 := fun _ h => lt_trans hζ_pos h.1
    have hsub3 : Ioi bh ⊆ Ioi 0 := fun _ h => lt_trans (lt_trans zero_lt_one hbh_gt1) h
    have hint1 : IntegrableOn (fun x => hs x ^ 2 * gw a x) (Ioc 0 ζ) := hhs_int.mono_set hsub1
    have hint2 : IntegrableOn (fun x => hs x ^ 2 * gw a x) (Ioc ζ bh) := hhs_int.mono_set hsub2
    have hint3 : IntegrableOn (fun x => hs x ^ 2 * gw a x) (Ioi bh) := hhs_int.mono_set hsub3
    have hint_eq : (∫ x in Ioi (0 : ℝ), hs x ^ 2 * gw a x) =
        (∫ x in Ioc 0 ζ, hs x ^ 2 * gw a x) +
        (∫ x in Ioc ζ bh, hs x ^ 2 * gw a x) +
        (∫ x in Ioi bh, hs x ^ 2 * gw a x) := by
      rw [hsplit_set, setIntegral_union hdisj1 (measurableSet_Ioc.union measurableSet_Ioi) hint1 (hint2.union hint3),
        setIntegral_union hdisj2 measurableSet_Ioi hint2 hint3, add_assoc]
    -- Integral 1 (Cold): `≤ (Ncold(a) * As)^2`
    have hI1 : (∫ x in Ioc 0 ζ, hs x ^ 2 * gw a x) ≤ (Ncold.eval a * As) ^ 2 := by
      have h1 : (∫ x in Ioc 0 ζ, hs x ^ 2 * gw a x) ≤ ∫ _ in Ioc 0 ζ, (Ncold.eval a * As) ^ 2 := by
        refine setIntegral_mono_on hint1 (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx => ?_
        have hgw1 : gw a x ≤ 1 := by
          unfold gw
          apply Real.exp_le_one_iff.mpr
          have h0 : 0 ≤ a * x ^ 2 / 2 := by positivity
          linarith only [h0]
        have hsq : hs x ^ 2 ≤ (Ncold.eval a * As) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcold_bd x ⟨hx.1.le, hx.2⟩) 2
        calc hs x ^ 2 * gw a x ≤ (Ncold.eval a * As) ^ 2 * 1 :=
              mul_le_mul hsq hgw1 (gw_pos a x).le (sq_nonneg _)
          _ = (Ncold.eval a * As) ^ 2 := mul_one _
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hζ_pos.le, sub_zero] at h1
      exact h1.trans (mul_le_of_le_one_left (sq_nonneg _) hζ_lt1.le)
    -- Integral 2 (Strip): `≤ (NstripL2(a) * As)^2`
    have hI2 : (∫ x in Ioc ζ bh, hs x ^ 2 * gw a x) ≤ (NstripL2.eval a * As) ^ 2 := by
      have hC_int : (∫ x in Ioc ζ bh, hs x ^ 2 * gw a x) ≤
          ∫ _ in Ioc ζ bh, (NstripPt.eval a * As) ^ 2 * (Nn.eval a ^ 2 * P) := by
        refine setIntegral_mono_on hint2 (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx => ?_
        have hxcc : x ∈ Icc ζ bh := ⟨hx.1.le, hx.2⟩
        obtain ⟨_, hgw_bd, hE_bd, _⟩ := hN2 x hxcc
        have hbd := hstrip_bd x hxcc
        have hsq : hs x ^ 2 ≤ (NstripPt.eval a * As) ^ 2 * E x := by
          rw [← sq_abs]
          calc |hs x| ^ 2 ≤ (NstripPt.eval a * √(E x) * As) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd 2
            _ = (NstripPt.eval a * As) ^ 2 * (√(E x)) ^ 2 := by ring
            _ = (NstripPt.eval a * As) ^ 2 * E x := by rw [Real.sq_sqrt (show 0 ≤ E x from (Real.exp_pos _).le)]
        have hEg : E x * gw a x ≤ Nn.eval a ^ 2 * P := by
          calc E x * gw a x ≤ (Nn.eval a * P ^ 2) * (Nn.eval a / P) :=
                mul_le_mul hE_bd hgw_bd (gw_pos a x).le (by have := Nn.eval_nonneg ha_pos.le; positivity)
            _ = Nn.eval a ^ 2 * P := by field_simp [hP_pos.ne']
        calc hs x ^ 2 * gw a x ≤ ((NstripPt.eval a * As) ^ 2 * E x) * gw a x :=
              mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
          _ = (NstripPt.eval a * As) ^ 2 * (E x * gw a x) := by ring
          _ ≤ (NstripPt.eval a * As) ^ 2 * (Nn.eval a ^ 2 * P) :=
              mul_le_mul_of_nonneg_left hEg (sq_nonneg _)
      rw [setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc_of_le (le_trans hζ_lt1.le hbh_gt1.le)] at hC_int
      have hlen_P : (bh - ζ) * P ≤ CstripL2c * a := by
        calc (bh - ζ) * P ≤ (3 * (C.Kh + C.Kc) * a / P) * P := mul_le_mul_of_nonneg_right hbh_sub hP_pos.le
          _ = 3 * (C.Kh + C.Kc) * a := div_mul_cancel₀ _ hP_pos.ne'
          _ ≤ CstripL2c * a := by dsimp only [CstripL2c]; nlinarith only [ha_pos]
      have hNstL2_ge : CstripL2c * a * Nn.eval a * NstripPt.eval a ≤ NstripL2.eval a := by
        dsimp only [NstripL2]
        simp only [PosPoly.eval_mul, PosPoly.eval_const, eval_posOneAdd]
        have h1 : a ≤ 1 + a := by linarith only []
        have hnn : 0 ≤ CstripL2c * Nn.eval a * NstripPt.eval a := by
          have := Nn.eval_nonneg ha_pos.le; have := NstripPt.eval_nonneg ha_pos.le; positivity
        nlinarith only [h1, hnn]
      have hCstripL2_ge1 : 1 ≤ CstripL2c := by dsimp only [CstripL2c]; linarith only [C.hKc, C.hKf, C.hKh]
      calc (∫ x in Ioc ζ bh, hs x ^ 2 * gw a x)
          ≤ (bh - ζ) * ((NstripPt.eval a * As) ^ 2 * (Nn.eval a ^ 2 * P)) := hC_int
        _ = ((bh - ζ) * P) * ((NstripPt.eval a * As) ^ 2 * Nn.eval a ^ 2) := by ring
        _ ≤ (CstripL2c * a) * ((NstripPt.eval a * As) ^ 2 * Nn.eval a ^ 2) :=
            mul_le_mul_of_nonneg_right hlen_P (by positivity)
        _ ≤ (CstripL2c * a) ^ 2 * ((NstripPt.eval a * As) ^ 2 * Nn.eval a ^ 2) := by
            have h1 : 1 ≤ CstripL2c * a := by nlinarith only [hCstripL2_ge1, ha1]
            exact mul_le_mul_of_nonneg_right (by nlinarith only [h1]) (by positivity)
        _ = (CstripL2c * a * Nn.eval a * NstripPt.eval a * As) ^ 2 := by ring
        _ ≤ (NstripL2.eval a * As) ^ 2 :=
            pow_le_pow_left₀ (by have := Nn.eval_nonneg ha_pos.le; have := NstripPt.eval_nonneg ha_pos.le; positivity)
              (mul_le_mul_of_nonneg_right hNstL2_ge hAs_pos.le) 2
    -- Integral 3 (Hot + Far): `≤ 25 * (Nhot(a) * As)^2`
    have hI3 : (∫ x in Ioi bh, hs x ^ 2 * gw a x) ≤ 25 * (Nhot.eval a * As) ^ 2 := by
      have hdom_int : IntegrableOn (fun x : ℝ => (1 + x) ^ 2 * Real.exp (-(x ^ 2 / 2))) (Ioi 0) := by
        have hm := memLp_ouMeasure_of_poly_bound (a := 1) (M := 1) one_pos 1
          (by fun_prop : Measurable fun x : ℝ => 1 + x) fun x hx => by
            rw [abs_of_nonneg (by linarith only [hx]), one_mul, pow_one]
        refine (integrableOn_sq_mul_gw_of_memLp hm).congr_fun (fun x _ => ?_) measurableSet_Ioi
        unfold gw; ring_nf
      have hdom_bd : (∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * Real.exp (-(x ^ 2 / 2))) ≤ 25 := by
        have hpt2 : ∀ x ∈ Ioi (0 : ℝ), (1 + x) ^ 2 * Real.exp (-(x ^ 2 / 2)) ≤ 24 * Real.exp (-x) := by
          intro x _
          have hpoly : (1 + x) ^ 2 ≤ 8 * Real.exp (x ^ 2 / 4) := by
            have h1 := Real.add_one_le_exp (x ^ 2 / 4)
            have h2 : (1 + x) ^ 2 ≤ 8 * (x ^ 2 / 4 + 1) := by nlinarith only [sq_nonneg (x - 1)]
            exact h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
          have hquad : -(x ^ 2 / 4) ≤ 1 - x := by nlinarith only [sq_nonneg (x / 2 - 1)]
          have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          calc (1 + x) ^ 2 * Real.exp (-(x ^ 2 / 2))
              ≤ (8 * Real.exp (x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
            _ = 8 * Real.exp (-(x ^ 2 / 4)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ 8 * Real.exp (1 - x) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by norm_num)
            _ = 8 * Real.exp 1 * Real.exp (-x) := by rw [sub_eq_add_neg, Real.exp_add]; ring
            _ ≤ 8 * 3 * Real.exp (-x) := mul_le_mul_of_nonneg_right (by linarith only [he1]) (Real.exp_pos _).le
            _ = 24 * Real.exp (-x) := by ring
        have hint_exp : IntegrableOn (fun x : ℝ => 24 * Real.exp (-x)) (Ioi 0) := by
          have h1 : IntegrableOn (fun x : ℝ => 24 * Real.exp ((-1 : ℝ) * x)) (Ioi 0) :=
            (integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0).const_mul 24
          exact h1.congr_fun (fun x _ => by simp) measurableSet_Ioi
        have hmono := setIntegral_mono_on hdom_int hint_exp measurableSet_Ioi hpt2
        have heval : (∫ x in Ioi (0 : ℝ), 24 * Real.exp (-x)) = 24 := by
          rw [integral_const_mul]
          have h := integral_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0
          simp only [neg_mul, one_mul, mul_zero, Real.exp_zero, div_neg, div_one, neg_neg] at h
          rw [h, mul_one]
        linarith only [hmono, heval]
      have hpt_hot : ∀ x ∈ Ioi bh,
          hs x ^ 2 * gw a x ≤ (Nhot.eval a * As) ^ 2 * ((1 + x) ^ 2 * Real.exp (-(x ^ 2 / 2))) := by
        intro x hx
        have hxbh : bh ≤ x := (mem_Ioi.mp hx).le
        have hx0 : 0 ≤ x := by linarith only [hbh_gt1, hxbh]
        have hgw_le : gw a x ≤ Real.exp (-(x ^ 2 / 2)) := by
          unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [ha1, sq_nonneg x]
        have hhs_le : |hs x| ≤ Nhot.eval a * As * (1 + x) := by
          rcases le_or_gt x (2 * ys.Xi ρ C.R) with hxXi | hxXi
          · exact hhot_bd x ⟨hxbh, hxXi⟩
          · rw [hfar_zero x hxXi, abs_zero]; have := Nhot.eval_nonneg ha_pos.le; positivity
        have hsq : hs x ^ 2 ≤ (Nhot.eval a * As) ^ 2 * (1 + x) ^ 2 := by
          rw [← sq_abs]
          calc |hs x| ^ 2 ≤ (Nhot.eval a * As * (1 + x)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hhs_le 2
            _ = (Nhot.eval a * As) ^ 2 * (1 + x) ^ 2 := by ring
        calc hs x ^ 2 * gw a x ≤ ((Nhot.eval a * As) ^ 2 * (1 + x) ^ 2) * Real.exp (-(x ^ 2 / 2)) :=
              mul_le_mul hsq hgw_le (gw_pos a x).le (by positivity)
          _ = (Nhot.eval a * As) ^ 2 * ((1 + x) ^ 2 * Real.exp (-(x ^ 2 / 2))) := by ring
      have h1 : (∫ x in Ioi bh, hs x ^ 2 * gw a x) ≤
          ∫ x in Ioi bh, (Nhot.eval a * As) ^ 2 * ((1 + x) ^ 2 * Real.exp (-(x ^ 2 / 2))) :=
        setIntegral_mono_on hint3 ((hdom_int.mono_set hsub3).const_mul _) measurableSet_Ioi hpt_hot
      rw [integral_const_mul] at h1
      have h2 : (∫ x in Ioi bh, (1 + x) ^ 2 * Real.exp (-(x ^ 2 / 2))) ≤
          ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * Real.exp (-(x ^ 2 / 2)) :=
        setIntegral_mono_set hdom_int (Eventually.of_forall fun x => by positivity)
          (Eventually.of_forall hsub3)
      exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans hdom_bd) (sq_nonneg _)).trans_eq (mul_comm _ _))
    have hxNorm_bd : xNorm a hs ≤ Nburn.eval a * As := by
      unfold xNorm
      rw [hint_eq]
      have hsum_le : (∫ x in Ioc 0 ζ, hs x ^ 2 * gw a x) +
          (∫ x in Ioc ζ bh, hs x ^ 2 * gw a x) +
          (∫ x in Ioi bh, hs x ^ 2 * gw a x) ≤ (Nburn.eval a * As) ^ 2 := by
        have hNcold_nn := Ncold.eval_nonneg ha_pos.le
        have hNst_nn := NstripPt.eval_nonneg ha_pos.le
        have hNst2_nn := NstripL2.eval_nonneg ha_pos.le
        have hNhot_nn := Nhot.eval_nonneg ha_pos.le
        have hsq : (Ncold.eval a * As) ^ 2 + (NstripL2.eval a * As) ^ 2 +
            25 * (Nhot.eval a * As) ^ 2 ≤ (Nburn.eval a * As) ^ 2 := by
          rw [hNburn_eval]
          have hA0 : 0 ≤ As ^ 2 := sq_nonneg As
          have h1 : Ncold.eval a ^ 2 + NstripL2.eval a ^ 2 + 25 * Nhot.eval a ^ 2 ≤
              (20 * (Ncold.eval a + NstripPt.eval a + NstripL2.eval a + Nhot.eval a)) ^ 2 := by
            nlinarith only [hNcold_nn, hNst_nn, hNst2_nn, hNhot_nn]
          nlinarith only [h1, hA0]
        linarith only [hI1, hI2, hI3, hsq]
      calc √((∫ x in Ioc 0 ζ, hs x ^ 2 * gw a x) +
              (∫ x in Ioc ζ bh, hs x ^ 2 * gw a x) +
              (∫ x in Ioi bh, hs x ^ 2 * gw a x))
          ≤ √((Nburn.eval a * As) ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = Nburn.eval a * As := Real.sqrt_sq (mul_nonneg (Nburn.eval_nonneg ha_pos.le) hAs_pos.le)
    exact ⟨hxNorm_bd, hpt⟩
  -- Transfer from `Ioc s₀ S` to ALL `s ∈ Icc s₀ S` (specifically `s = s₀`) via continuity & DCT!
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
  swap
  · exact hIoc s ⟨hs_gt, hs.2⟩
  -- Case `s = s₀`: approximate along `s_n = s₀ + (S - s₀) / (n + 2) ∈ Ioc s₀ S`
  let sn : ℕ → ℝ := fun n => s₀ + (S - s₀) / (n + 2 : ℝ)
  have hsn_oc : ∀ n : ℕ, sn n ∈ Ioc s₀ S := fun n => by
    have hdiff : 0 < S - s₀ := sub_pos.mpr hctx.s₀_lt_s₁
    have hden : (1 : ℝ) ≤ (n + 2 : ℝ) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith only [this]
    have h1 : 0 < (S - s₀) / (n + 2 : ℝ) := by positivity
    have h2 : (S - s₀) / (n + 2 : ℝ) ≤ S - s₀ := div_le_self hdiff.le hden
    exact ⟨by dsimp only [sn]; linarith only [h1], by dsimp only [sn]; linarith only [h2]⟩
  have hsn_cc : ∀ n : ℕ, sn n ∈ Icc s₀ S := fun n => ⟨(hsn_oc n).1.le, (hsn_oc n).2⟩
  have hsn_lim : Tendsto sn atTop (𝓝 s₀) := by
    have hdiv : Tendsto (fun n : ℕ => (S - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [sn] using tendsto_const_nhds.add hdiv
  have hsn_nhdsW : Tendsto sn atTop (𝓝[Icc s₀ S] s₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sn hsn_lim (Eventually.of_forall hsn_cc)
  -- Continuity of `refA ∘ y.β`, `refP ∘ y.β`, and `As` on `Icc s₀ S`
  have hcont_a : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := by
    intro t ht
    have hsc := hS ν hν (y.β t) (hβS_le₀.trans (hβ_ge_all t ht))
    exact hsc.2.2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt.comp (hctx.cont_β t ht) (fun _ _ => mem_univ _)
  have hcont_P : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := by
    intro t ht
    have hsc := hS ν hν (y.β t) (hβS_le₀.trans (hβ_ge_all t ht))
    exact hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt.comp (hctx.cont_β t ht) (fun _ _ => mem_univ _)
  have hcont_A : ContinuousOn (fun t => M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) +
      ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)) (Icc s₀ S) := by
    have h1 : ContinuousOn (fun t => M₀.eval (refA ν (y.β t)) ^ 2) (Icc s₀ S) :=
      (M₀.continuous_eval.comp_continuousOn hcont_a).pow 2
    have h2 : ContinuousOn (fun t => (y.β t) ^ (2 - 2 * pExp ρ)) (Icc s₀ S) :=
      hctx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne'
    have h3 : ContinuousOn (fun t => (y.β t) ^ (-pExp ρ)) (Icc s₀ S) :=
      hctx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne'
    exact (h1.mul h2).add (continuousOn_const.mul h3)
  have ht_a : Tendsto (fun n => refA ν (y.β (sn n))) atTop (𝓝 (refA ν (y.β s₀))) :=
    (hcont_a s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩).tendsto.comp hsn_nhdsW
  have ht_P : Tendsto (fun n => refP ν (y.β (sn n))) atTop (𝓝 (refP ν (y.β s₀))) :=
    (hcont_P s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩).tendsto.comp hsn_nhdsW
  have ht_A : Tendsto (fun n => M₀.eval (refA ν (y.β (sn n))) ^ 2 * (y.β (sn n)) ^ (2 - 2 * pExp ρ) +
      ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β (sn n)) ^ (-pExp ρ)) atTop
      (𝓝 (M₀.eval (refA ν (y.β s₀)) ^ 2 * (y.β s₀) ^ (2 - 2 * pExp ρ) +
        ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s₀) ^ (-pExp ρ))) :=
    (hcont_A s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩).tendsto.comp hsn_nhdsW
  have ht_h : ∀ x ≥ (0 : ℝ),
      Tendsto (fun n => burnDensity ν ρ χ F T (y.state (sn n)) x) atTop
        (𝓝 (burnDensity ν ρ χ F T (y.state s₀) x)) := by
    intro x hx
    have hc := (hjcont_all x hx) (s₀, x) ⟨⟨le_rfl, hctx.s₀_lt_s₁.le⟩, ⟨hx, le_rfl⟩⟩
    have hpair : Tendsto (fun n => (sn n, x)) atTop (𝓝[Icc s₀ S ×ˢ Icc 0 x] (s₀, x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hsn_lim.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall fun n => ⟨hsn_cc n, ⟨hx, le_rfl⟩⟩)
    have hcomp_t : ∀ (G : ℝ × ℝ → ℝ),
        ContinuousWithinAt G (Icc s₀ S ×ˢ Icc 0 x) (s₀, x) →
        Tendsto (fun n => G (sn n, x)) atTop (𝓝 (G (s₀, x))) :=
      fun G hG => hG.tendsto.comp hpair
    exact hcomp_t _ hc
  -- Pointwise bound at `s₀` by limit
  have hpt₀ : ∀ x ≥ (0 : ℝ),
      |burnDensity ν ρ χ F T (y.state s₀) x| ≤
        Nburn.eval (refA ν (y.β s₀)) *
          (M₀.eval (refA ν (y.β s₀)) ^ 2 * (y.β s₀) ^ (2 - 2 * pExp ρ) +
            ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s₀) ^ (-pExp ρ)) *
          refP ν (y.β s₀) ^ 2 * (1 + x) := by
    intro x hx
    have hlhs : Tendsto (fun n => |burnDensity ν ρ χ F T (y.state (sn n)) x|) atTop
        (𝓝 |burnDensity ν ρ χ F T (y.state s₀) x|) := (ht_h x hx).abs
    have hrhs : Tendsto (fun n => Nburn.eval (refA ν (y.β (sn n))) *
        (M₀.eval (refA ν (y.β (sn n))) ^ 2 * (y.β (sn n)) ^ (2 - 2 * pExp ρ) +
          ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β (sn n)) ^ (-pExp ρ)) *
        refP ν (y.β (sn n)) ^ 2 * (1 + x)) atTop
        (𝓝 (Nburn.eval (refA ν (y.β s₀)) *
          (M₀.eval (refA ν (y.β s₀)) ^ 2 * (y.β s₀) ^ (2 - 2 * pExp ρ) +
            ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s₀) ^ (-pExp ρ)) *
          refP ν (y.β s₀) ^ 2 * (1 + x))) :=
      ((((Nburn.continuous_eval.tendsto _).comp ht_a).mul ht_A).mul (ht_P.pow 2)).mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => (hIoc (sn n) (hsn_oc n)).2 x hx)
  -- `xNorm` bound at `s₀` by Dominated Convergence on `Ioi 0`
  have ha0_ge : 50000 ≤ refA ν (y.β s₀) :=
    (hS ν hν (y.β s₀) (hβS_le₀.trans (hβ_ge_all s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩))).1
  have ha0_pos : 0 < refA ν (y.β s₀) := by linarith only [ha0_ge]
  -- `refA ν (y.β (sn n)) ≥ refA ν (y.β s₀)` since `y.β` is monotone and `refA ν` is monotone on `[βS, ∞)`
  have ha_ge_a0 : ∀ n : ℕ, refA ν (y.β s₀) ≤ refA ν (y.β (sn n)) := fun n => by
    have hβ_le : y.β s₀ ≤ y.β (sn n) := hβ_mono ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ (hsn_cc n) (hsn_oc n).1.le
    have hβS0 : βS ≤ y.β s₀ := hβS_le₀.trans (hβ_ge_all s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩)
    have hmonoA : MonotoneOn (refA ν) (Ici βS) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici βS) ?_ ?_ ?_
      · intro β hβ; exact (hS ν hν β hβ).2.2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt
      · intro β hβ; rw [interior_Ici] at hβ
        exact (hS ν hν β hβ.le).2.2.2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt
      · intro β hβ; rw [interior_Ici] at hβ
        have h1 := (hS ν hν β hβ.le).2.2.2.2.2.2.2.2.2.1
        have hβp : 0 < β := by linarith only [hβS4, mem_Ioi.mp hβ]
        have : (0 : ℝ) < β * deriv (refA ν) β := by linarith only [h1]
        exact (pos_of_mul_pos_right this hβp.le).le
    exact hmonoA hβS0 (hβS0.trans hβ_le) hβ_le
  -- Uniform envelope `M_unif` on compact `Icc s₀ S` for `Nburn(a) * A * P^2`
  have hcont_M : ContinuousOn (fun t => Nburn.eval (refA ν (y.β t)) *
      (M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) +
        ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)) *
      refP ν (y.β t) ^ 2) (Icc s₀ S) :=
    ((Nburn.continuous_eval.comp_continuousOn hcont_a).mul hcont_A).mul (hcont_P.pow 2)
  obtain ⟨M_unif, hM_unif⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_M
  set M0 : ℝ := max 0 M_unif
  have hM0_nn : 0 ≤ M0 := le_max_left _ _
  have hbound_int : IntegrableOn (fun x : ℝ => (M0 * (1 + x)) ^ 2 * gw (refA ν (y.β s₀)) x) (Ioi 0) := by
    have hm := memLp_ouMeasure_of_poly_bound (a := refA ν (y.β s₀)) (M := M0) ha0_pos 1
      (by fun_prop : Measurable fun x : ℝ => M0 * (1 + x)) fun x hx => by
        rw [abs_of_nonneg (by positivity), pow_one]
    exact integrableOn_sq_mul_gw_of_memLp hm
  have hfn_aesm : ∀ n : ℕ, AEStronglyMeasurable
      (fun x => burnDensity ν ρ χ F T (y.state (sn n)) x ^ 2 * gw (refA ν (y.β (sn n))) x)
      (volume.restrict (Ioi 0)) := fun n => by
    have hmeas_n : Measurable (fun x => if 0 ≤ x then burnDensity ν ρ χ F T (y.state (sn n)) x else 0) := by
      have hm_all := (hBD_jm hρ hχ hctx hβBD_all).2
      have hcomp := hm_all.comp (measurable_const.prodMk measurable_id : Measurable fun x : ℝ => (sn n, x))
      convert hcomp using 1
      ext x
      simp only [Function.comp_apply, Function.uncurry, hsn_cc n, true_and]
    have h1 : AEStronglyMeasurable
        (fun x => (if 0 ≤ x then burnDensity ν ρ χ F T (y.state (sn n)) x else 0) ^ 2 *
          gw (refA ν (y.β (sn n))) x) (volume.restrict (Ioi 0)) :=
      ((hmeas_n.pow_const 2).mul (continuous_gw _).measurable).aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [(mem_Ioi.mp hx).le, ↓reduceIte]
  have hdom_ae : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖burnDensity ν ρ χ F T (y.state (sn n)) x ^ 2 * gw (refA ν (y.β (sn n))) x‖ ≤
        (M0 * (1 + x)) ^ 2 * gw (refA ν (y.β s₀)) x := fun n => by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
    have hpt_n := (hIoc (sn n) (hsn_oc n)).2 x hx0
    have hMn : Nburn.eval (refA ν (y.β (sn n))) *
        (M₀.eval (refA ν (y.β (sn n))) ^ 2 * (y.β (sn n)) ^ (2 - 2 * pExp ρ) +
          ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β (sn n)) ^ (-pExp ρ)) *
        refP ν (y.β (sn n)) ^ 2 ≤ M0 := by
      have h1 := hM_unif (sn n) (hsn_cc n)
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans (le_max_right _ _))
    have hhs_le : |burnDensity ν ρ χ F T (y.state (sn n)) x| ≤ M0 * (1 + x) :=
      hpt_n.trans (mul_le_mul_of_nonneg_right hMn (by linarith only [hx0]))
    have hsq : burnDensity ν ρ χ F T (y.state (sn n)) x ^ 2 ≤ (M0 * (1 + x)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hhs_le 2
    have hgw_le : gw (refA ν (y.β (sn n))) x ≤ gw (refA ν (y.β s₀)) x := by
      unfold gw; apply Real.exp_le_exp.mpr
      have h1 := ha_ge_a0 n
      nlinarith only [h1, sq_nonneg x]
    exact mul_le_mul hsq hgw_le (gw_pos _ _).le (sq_nonneg _)
  have hlim_ae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun n => burnDensity ν ρ χ F T (y.state (sn n)) x ^ 2 * gw (refA ν (y.β (sn n))) x)
        atTop (𝓝 (burnDensity ν ρ χ F T (y.state s₀) x ^ 2 * gw (refA ν (y.β s₀)) x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1 := (ht_h x (mem_Ioi.mp hx).le).pow 2
    have h2 : Tendsto (fun n => gw (refA ν (y.β (sn n))) x) atTop (𝓝 (gw (refA ν (y.β s₀)) x)) := by
      unfold gw
      exact Real.continuous_exp.continuousAt.tendsto.comp
        (((ht_a.mul tendsto_const_nhds).neg).div_const 2)
    exact h1.mul h2
  have hdct := tendsto_integral_of_dominated_convergence _ hfn_aesm hbound_int hdom_ae hlim_ae
  have hxNorm₀ : xNorm (refA ν (y.β s₀)) (fun x => burnDensity ν ρ χ F T (y.state s₀) x) ≤
      Nburn.eval (refA ν (y.β s₀)) *
        (M₀.eval (refA ν (y.β s₀)) ^ 2 * (y.β s₀) ^ (2 - 2 * pExp ρ) +
          ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s₀) ^ (-pExp ρ)) := by
    unfold xNorm
    have hrhs : Tendsto (fun n => (Nburn.eval (refA ν (y.β (sn n))) *
        (M₀.eval (refA ν (y.β (sn n))) ^ 2 * (y.β (sn n)) ^ (2 - 2 * pExp ρ) +
          ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β (sn n)) ^ (-pExp ρ))) ^ 2) atTop
        (𝓝 ((Nburn.eval (refA ν (y.β s₀)) *
          (M₀.eval (refA ν (y.β s₀)) ^ 2 * (y.β s₀) ^ (2 - 2 * pExp ρ) +
            ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s₀) ^ (-pExp ρ))) ^ 2)) :=
      (((Nburn.continuous_eval.tendsto _).comp ht_a).mul ht_A).pow 2
    have hle_sq : (∫ x in Ioi (0 : ℝ),
        burnDensity ν ρ χ F T (y.state s₀) x ^ 2 * gw (refA ν (y.β s₀)) x) ≤
        (Nburn.eval (refA ν (y.β s₀)) *
          (M₀.eval (refA ν (y.β s₀)) ^ 2 * (y.β s₀) ^ (2 - 2 * pExp ρ) +
            ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s₀) ^ (-pExp ρ))) ^ 2 := by
      refine le_of_tendsto_of_tendsto hdct hrhs (Eventually.of_forall fun n => ?_)
      have h1 := (hIoc (sn n) (hsn_oc n)).1
      unfold xNorm at h1
      have hnn_int : 0 ≤ ∫ x in Ioi (0 : ℝ),
          burnDensity ν ρ χ F T (y.state (sn n)) x ^ 2 * gw (refA ν (y.β (sn n))) x :=
        integral_nonneg fun x => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
      dsimp only
      rw [← Real.sq_sqrt hnn_int]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hA0_nn : 0 ≤ M₀.eval (refA ν (y.β s₀)) ^ 2 * (y.β s₀) ^ (2 - 2 * pExp ρ) +
        ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s₀) ^ (-pExp ρ) := by
      have hβ0_pos : 0 < y.β s₀ := lt_trans zero_lt_one (hctx.β_gt_one s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩)
      have := Real.rpow_nonneg hβ0_pos.le (2 - 2 * pExp ρ)
      have := Real.rpow_nonneg hβ0_pos.le (-pExp ρ)
      have := Real.rpow_nonneg (mul_pos hρ0 hKp0).le (pExp ρ)
      positivity
    calc √(∫ x in Ioi (0 : ℝ), burnDensity ν ρ χ F T (y.state s₀) x ^ 2 * gw (refA ν (y.β s₀)) x)
        ≤ √((Nburn.eval (refA ν (y.β s₀)) *
            (M₀.eval (refA ν (y.β s₀)) ^ 2 * (y.β s₀) ^ (2 - 2 * pExp ρ) +
              ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s₀) ^ (-pExp ρ))) ^ 2) := Real.sqrt_le_sqrt hle_sq
      _ = Nburn.eval (refA ν (y.β s₀)) *
            (M₀.eval (refA ν (y.β s₀)) ^ 2 * (y.β s₀) ^ (2 - 2 * pExp ρ) +
              ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s₀) ^ (-pExp ρ)) :=
          Real.sqrt_sq (mul_nonneg (Nburn.eval_nonneg ha0_pos.le) hA0_nn)
  exact ⟨hxNorm₀, hpt₀⟩

/-! ### 3. #25 Corollary `fimiv7:allpairinterface` (`fimiv7_allpairinterface_of`) -/

set_option maxHeartbeats 1500000 in
/-- **#25 Corollary `fimiv7:allpairinterface` (paper line 25751).**
Proves `fimiv7_allpairinterface_statement' PF ρ C χ` using ONLY the general-`k` burning theorem
`Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C` (already proved and audited in `DynVI_5.lean`),
with **zero** `Need.*` hypotheses. -/
theorem fimiv7_allpairinterface_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hTraj : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C) :
    fimiv7_allpairinterface_statement' PF ρ C χ := by
  have hν1 : 1 / 2 ≤ ν := PF.hν1
  have hν2 : ν < 1 := PF.hν2
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  intro hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
  obtain ⟨Clog, βlog, hβlog1, hlog_bd⟩ := allpair_logderiv_any_rho hν ρ C M₀
  by_cases hρ : 2 ≤ ρ
  · have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
    have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
    have hp_pos : 0 < pExp ρ := lt_trans zero_lt_one hp1
    have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
    obtain ⟨Nburn, βburn, hβburn4, hburn⟩ :=
      burnDensity_bounds_on_Icc hν1 hν2 hρ C hχ M₀ Ng Nδ Nn hCstar hS0 hCcap
    obtain ⟨_, Cv, βsp, _, hCv_pos, hβsp1, hsp⟩ :=
      chart_speed_two_sided_of_gauge (ρ := ρ) hν1 hν2 C.hKminus_pos C.hKmp M₀ Ng
    obtain ⟨βcomp, hβcomp4, hcomp⟩ := allpairAfnA_comparable hν hρ C M₀
    obtain ⟨βBD, hBD_jm⟩ := burnDensity_joint_cont_and_measurable hν
    obtain ⟨βS, hβS4, hS⟩ := Dyn.V.ref_scale_bounds
    obtain ⟨βDP, hβDP4, hDP⟩ := profile_depth_and_peak_bounds hν C
    obtain ⟨βT, hT⟩ := thermal_shapes canonColdFamily
    obtain ⟨βAs, hAs_thm⟩ := ProfileC1.assemblev3_theorem canonColdFamily
    -- Instantiate `Dyn.VI.trajsourcev6_theorem_gen_statement` with `k = Ng.deg + 2`, `Mexp = 2`, `m = 1`
    set CA : ℝ := 2 * (M₀.deg : ℝ) + 2 * pExp ρ
    have hCA_nn : 0 ≤ CA := by dsimp only [CA]; positivity
    let N_VI : PosPoly := (PosPoly.const (Real.exp 7) (Real.exp_pos 7)).mul (posOneAdd.mul Nburn)
    obtain ⟨σ, βVI, hσ_pos, hβVI_min, hVI_q⟩ :=
      hTraj hρ ((Ng.deg + 2 : ℕ) : ℝ) Cv CA 2 1 N_VI
        (Nat.cast_nonneg _) hCv_pos hCA_nn (by norm_num)
    set βstar : ℝ := max (max (max βmin βlog) (max βburn βsp))
      (max (max βcomp βBD) (max (max βS βDP) (max (max βT βAs) βVI)))
    have hβmin_le : βmin ≤ βstar :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hβlog_le : βlog ≤ βstar :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hβburn_le : βburn ≤ βstar :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hβsp_le : βsp ≤ βstar :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hβcomp_le : βcomp ≤ βstar :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hβBD_le : βBD ≤ βstar :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hβS_le : βS ≤ βstar :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hβDP_le : βDP ≤ βstar :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hβT_le : βT ≤ βstar :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hβAs_le : βAs ≤ βstar :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hβVI_le : βVI ≤ βstar :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    refine ⟨Clog, σ, Nburn, βstar, hσ_pos, hβmin_le, fun β hβ => hlog_bd β (hβlog_le.trans hβ), fun q => ?_⟩
    obtain ⟨Nq_VI, _, hVI_use⟩ := hVI_q q 1 one_pos
    set cK_rat : ℝ := Real.exp 7 * (2 * C.Kplus / C.Kminus) ^ pExp ρ
    have hcK_rat_pos : 0 < cK_rat := by
      dsimp only [cK_rat]
      exact mul_pos (Real.exp_pos 7) (Real.rpow_pos_of_pos (div_pos (by linarith only [hKp0]) C.hKminus_pos) _)
    let Nq : PosPoly := (PosPoly.const cK_rat hcK_rat_pos).mul (posOneAdd.mul Nq_VI)
    refine ⟨Nq, fun F₀ T₀ F T τmax y s₀ S hctx hβ₀ hβmin_all hH1 hH2 => ?_⟩
    have hpath := hctx.toChartPathCtx
    have hsp_all := hsp y s₀ S hpath (hβsp_le.trans hβ₀) hH1
    have hβ_mono : MonotoneOn y.β (Icc s₀ S) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ S) hctx.cont_β ?_ ?_
      · intro t ht; rw [interior_Icc] at ht
        exact ((hctx.deriv_β t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have hcc := Ioo_subset_Icc_self ht
        have hd := (hctx.deriv_β t hcc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        rw [hd.deriv]; unfold ChartState.phiBeta
        exact mul_nonneg (lt_trans zero_lt_one (hctx.β_gt_one t hcc)).le (hH1 t hcc).2.2.1
    have hβ_ge_all : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
      hβ₀.trans (hβ_mono ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ ht ht.1)
    have hburn_all := hburn F₀ T₀ F T τmax y s₀ S hctx (hβburn_le.trans hβ₀) hH1 hH2
    -- Construct the slow path `Dyn.V.IsSlowPathOnPow` with `allpairAfnA ρ C M₀`
    have hAfn_reg := allpairAfnA_regular hρ C M₀
    have hslow : Dyn.V.IsSlowPathOnPow ν ρ ((Ng.deg + 2 : ℕ) : ℝ) Cv CA y.β (allpairAfnA ρ C M₀) s₀ S := by
      refine ⟨hctx.s₀_lt_s₁, hctx.cont_β, fun t ht => ?_, fun t ht => ?_, hAfn_reg.1, hAfn_reg.2⟩
      · have hsc := hS ν hν (y.β t) (hβS_le.trans (hβ_ge_all t ht))
        have ha_ge1 : 1 ≤ refA ν (y.β t) := by linarith only [hsc.1]
        exact ⟨hctx.β_gt_one t ht, by linarith only [ha_ge1], (hAfn_reg.2 _ ha_ge1).1⟩
      · have hsp_t := hsp_all.2.2.2.1 t ht
        refine ⟨hsp_t.2.2.1, ?_⟩
        have hrpow : (refA ν (y.β t)) ^ ((Ng.deg + 2 : ℕ) : ℝ) = (refA ν (y.β t)) ^ (Ng.deg + 2) :=
          Real.rpow_natCast _ _
        rw [hrpow]; exact hsp_t.2.2.2
    -- Build the measurable truncated burning density `h_cut`
    let h_cut : ℝ → ℝ → ℝ := fun t x =>
      if t ∈ Icc s₀ S ∧ 0 ≤ x then burnDensity ν ρ χ F T (y.state t) x else 0
    have h_cut_meas : Measurable (Function.uncurry h_cut) :=
      (hBD_jm hρ hχ hctx fun t ht => hβBD_le.trans (hβ_ge_all t ht)).2
    have h_cut_inputs : ∀ t ∈ Icc s₀ S,
        let at' := refA ν (y.β t)
        let Pt := refP ν (y.β t)
        xNorm at' (h_cut t) ≤ N_VI.eval at' * allpairAfnA ρ C M₀ at' ∧
        ∀ x ≥ 0, |h_cut t x| ≤ N_VI.eval at' * allpairAfnA ρ C M₀ at' * Pt ^ (2 : ℝ) * (1 + x) ^ (1 : ℕ) := by
      intro t ht
      obtain ⟨hxN, hpt⟩ := hburn_all t ht
      have hsc := hS ν hν (y.β t) (hβS_le.trans (hβ_ge_all t ht))
      have ha_pos : 0 < refA ν (y.β t) := by linarith only [hsc.1]
      have hcomp_t := (hcomp (y.β t) (hβcomp_le.trans (hβ_ge_all t ht))).1
      have hNVI_ge : Real.exp 7 * refA ν (y.β t) * Nburn.eval (refA ν (y.β t)) ≤ N_VI.eval (refA ν (y.β t)) := by
        dsimp only [N_VI]
        simp only [PosPoly.eval_mul, PosPoly.eval_const, eval_posOneAdd]
        have h1 : refA ν (y.β t) ≤ 1 + refA ν (y.β t) := by linarith only []
        have hnn : 0 ≤ Real.exp 7 * Nburn.eval (refA ν (y.β t)) :=
          mul_nonneg (Real.exp_pos 7).le (Nburn.eval_nonneg ha_pos.le)
        nlinarith only [h1, hnn]
      have hmul_le : Nburn.eval (refA ν (y.β t)) *
          (M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) +
            ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)) ≤
          N_VI.eval (refA ν (y.β t)) * allpairAfnA ρ C M₀ (refA ν (y.β t)) := by
        have h1 := mul_le_mul_of_nonneg_left hcomp_t (Nburn.eval_nonneg ha_pos.le)
        have hA_pos : 0 < allpairAfnA ρ C M₀ (refA ν (y.β t)) := (hAfn_reg.2 _ (by linarith only [hsc.1])).1
        have h2 := mul_le_mul_of_nonneg_right hNVI_ge hA_pos.le
        linarith only [h1, h2]
      have hxN_eq : xNorm (refA ν (y.β t)) (h_cut t) =
          xNorm (refA ν (y.β t)) (fun x => burnDensity ν ρ χ F T (y.state t) x) := by
        unfold xNorm
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        simp only [h_cut, ht, (mem_Ioi.mp hx).le, and_self, ↓reduceIte]
      refine ⟨hxN_eq.le.trans (hxN.trans hmul_le), fun x hx => ?_⟩
      simp only [h_cut, ht, hx, and_self, ↓reduceIte, pow_one]
      have hPt_sq : refP ν (y.β t) ^ (2 : ℝ) = refP ν (y.β t) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [hPt_sq]
      exact (hpt x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmul_le (sq_nonneg _)) (by linarith only [hx]))
    -- Apply `hVI_use` Part (2) on `E = Icc s₀ S`
    have hVI_burn := (hVI_use s₀ S y.β (allpairAfnA ρ C M₀)
      (fun t ht => hβVI_le.trans (hβ_ge_all t ht)) hslow).2
      h_cut h_cut_meas h_cut_inputs (Icc s₀ S) measurableSet_Icc Subset.rfl
    intro s hs hβs
    have hH1s := hH1 s hs
    have hβs_pos : 0 < y.β s := lt_trans zero_lt_one (hctx.β_gt_one s hs)
    have hsc_s := hS ν hν (y.β s) (hβS_le.trans (hβ_ge_all s hs))
    have has_pos : 0 < refA ν (y.β s) := by linarith only [hsc_s.1]
    have hA_bds := fimiv7_allpairinterface_A_bounds_proved M₀ ν hρ C.hKminus_pos (y.state s) hβs_pos hH1s.1 hH1s.2.1
    obtain ⟨hxNs, hpts⟩ := hburn_all s hs
    obtain ⟨hInt_VI, hEst_VI, _⟩ := hVI_burn s hs hβs
    -- Identify the integrand of `fimiv7_allpairinterface_statement'` with `hVI_burn`'s integrand on `Icc s₀ S`
    have hE_meas : ∀ t ∈ Icc s₀ S, Measurable (profEvalE ν (y.β t)) := fun t ht => by
      have hW_c : ContinuousOn (ProfileC1.refW canonK canonK' ν (y.β t)) (Ici 0) :=
        ((hAs_thm ν hν).2.2.2.2.2.2.2 (y.β t) (hβAs_le.trans (hβ_ge_all t ht))).2.2.2.2.2.2.1.2.continuousOn
      have hW_cont : Continuous (profW ν (y.β t)) := by
        have heq : profW ν (y.β t) = fun x => ProfileC1.refW canonK canonK' ν (y.β t) |x| := by
          funext x
          have h1 := Dyn.V.profW_eq_pc1 (ν := ν) (β := y.β t) (abs_nonneg x)
          unfold profW at h1 ⊢; rwa [abs_abs] at h1
        rw [heq]; exact hW_c.comp_continuous continuous_abs fun x => abs_nonneg x
      exact (Real.continuous_exp.comp hW_cont).measurable
    have hsrc_eq : ∀ t ∈ Icc s₀ S,
        R10.burnSource ν (PF.coupled (y.β s) hβs).prof
          (R10.toLpOU (refA ν (y.β s)) (fun x =>
            (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) *
              burnDensity ν ρ χ F T (y.state t) x : ℂ))) =
        (R10.toLpOU (refA ν (y.β s)) (fun x => (-(√(profEvalE ν (y.β t) x) * h_cut t x) : ℂ)),
         R10.toLpOU (refA ν (y.β s)) (fun x => (ν⁻¹ * √(profEvalE ν (y.β t) x) * h_cut t x : ℂ))) := by
      intro t ht
      have hht_eq_ae :
          R10.toLpOU (refA ν (y.β s)) (fun x =>
            (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) *
              burnDensity ν ρ χ F T (y.state t) x : ℂ)) =
          R10.toLpOU (refA ν (y.β s)) (fun x =>
            (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * h_cut t x : ℂ)) := by
        refine toLpOU_congr_ae ?_
        filter_upwards [(withDensity_absolutelyContinuous (volume.restrict (Ioi (0 : ℝ))) _).ae_le
          (ae_restrict_mem (μ := volume) measurableSet_Ioi)] with x hx
        simp only [h_cut, ht, (mem_Ioi.mp hx).le, and_self, ↓reduceIte]
      rw [hht_eq_ae]
      set Bx : ℝ := 2 * (y.state t).Xi ρ C.R
      have hBx_pos : 0 < Bx := mul_pos two_pos (div_pos C.hR_pos (Real.exp_pos _))
      have hsc_t := hS ν hν (y.β t) (hβS_le.trans (hβ_ge_all t ht))
      have hat_pos : 0 < refA ν (y.β t) := by linarith only [hsc_t.1]
      have hPt_pos : 0 < refP ν (y.β t) := by linarith only [hsc_t.2.2.2.2.2.2.1, hat_pos]
      have hPs_pos : 0 < refP ν (y.β s) := by linarith only [hsc_s.2.2.2.2.2.2.1, has_pos]
      set At := M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) +
        ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)
      have hAt_nn : 0 ≤ At := by
        have hβt_pos : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t ht)
        have := Real.rpow_nonneg hβt_pos.le (2 - 2 * pExp ρ)
        have := Real.rpow_nonneg hβt_pos.le (-pExp ρ)
        have := Real.rpow_nonneg (mul_pos hρ0 hKp0).le (pExp ρ)
        positivity
      set Mh : ℝ := Nburn.eval (refA ν (y.β t)) * At * refP ν (y.β t) ^ 2 * (1 + Bx)
      have hMh_nn : 0 ≤ Mh := by have := Nburn.eval_nonneg hat_pos.le; positivity
      set Et_hi : ℝ := 10 ^ 4 * refP ν (y.β t) ^ 2
      have hEt_hi_nn : 0 ≤ Et_hi := by positivity
      set Es_lo : ℝ := min (refP ν (y.β s) ^ 2 * Real.exp (-depth (refA ν (y.β s)) 1 0) / 10 ^ 4)
        (refP ν (y.β s) ^ 2 / (10 ^ 4 * (1 + max 1 Bx) ^ 2))
      have hEs_lo_pos : 0 < Es_lo := lt_min (by positivity) (by positivity)
      have hht_m : Measurable (h_cut t) := h_cut_meas.comp (measurable_const.prodMk measurable_id)
      have hht_supp : ∀ x > Bx, h_cut t x = 0 := fun x hx => by
        dsimp only [h_cut]; split_ifs with hcond
        · have hlam_pos : 0 < (y.state t).lam ρ := Real.exp_pos _
          have hge : 2 * C.R ≤ |(y.state t).lam ρ * x| := by
            have h1 : 2 * C.R < (y.state t).lam ρ * x := by
              have h2 := mul_lt_mul_of_pos_left hx hlam_pos
              have heq : (y.state t).lam ρ * Bx = 2 * C.R := by
                dsimp only [Bx]; unfold ChartState.Xi; field_simp [hlam_pos.ne']
              linarith only [h2, heq]
            rw [abs_of_pos (by linarith only [h1, C.hR_pos])]; exact h1.le
          unfold burnDensity; rw [hχ.2.2.2.2 _ hge, zero_mul, zero_mul]
        · rfl
      have hht_bd : ∀ x ∈ Icc 0 Bx, |h_cut t x| ≤ Mh := fun x hx => by
        simp only [h_cut, ht, hx.1, and_self, ↓reduceIte]
        exact ((hburn_all t ht).2 x hx.1).trans
          (mul_le_mul_of_nonneg_left (by linarith only [hx.2])
            (mul_nonneg (mul_nonneg (Nburn.eval_nonneg hat_pos.le) hAt_nn) (sq_nonneg _)))
      have hEt_bd : ∀ x ∈ Icc 0 Bx, profEvalE ν (y.β t) x ≤ Et_hi := fun x hx =>
        (hDP (y.β t) (hβDP_le.trans (hβ_ge_all t ht))).2.2.2.2.1 x hx.1
      have hEs_bd : ∀ x ∈ Icc 0 Bx, Es_lo ≤ profEvalE ν (y.β s) x := fun x hx => by
        obtain ⟨_, hcold_s, hhot_s⟩ := hT (y.β s) (hβT_le.trans (hβ_ge_all s hs)) ν hν
        have hE_eq_s : profEvalE ν (y.β s) x =
            Real.exp (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x) := by
          unfold profEvalE profW; rw [abs_of_nonneg hx.1]
        rw [hE_eq_s]
        rcases le_or_gt x 1 with hx1 | hx1
        · refine le_trans (min_le_left _ _) ?_
          have h1 := (hcold_s x ⟨hx.1, hx1⟩).1
          have hd_mono : depth (refA ν (y.β s)) 1 x ≤ depth (refA ν (y.β s)) 1 0 := by
            rw [depth_one_eq_integral, depth_one_eq_integral]
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              ((thermalV_continuous (refA ν (y.β s))).intervalIntegrable (μ := volume) 0 x)
              ((thermalV_continuous (refA ν (y.β s))).intervalIntegrable (μ := volume) x 1)
            have hnn : 0 ≤ ∫ z in (0 : ℝ)..x, thermalV (refA ν (y.β s)) z :=
              intervalIntegral.integral_nonneg hx.1 fun z hz => by
                rw [thermalV_eq_Wd]; exact Wd_nonneg has_pos.le hz.1
            linarith only [hadd, hnn]
          have hex : Real.exp (-depth (refA ν (y.β s)) 1 0) ≤ Real.exp (-depth (refA ν (y.β s)) 1 x) :=
            Real.exp_le_exp.mpr (by linarith only [hd_mono])
          have h2 : refP ν (y.β s) ^ 2 * Real.exp (-depth (refA ν (y.β s)) 1 0) / 10 ^ 4 ≤
              refP ν (y.β s) ^ 2 * Real.exp (-depth (refA ν (y.β s)) 1 x) / 10 ^ 4 := by gcongr
          exact h2.trans h1
        · refine le_trans (min_le_right _ _) ?_
          have h1 := (hhot_s x hx1.le).1
          have hsq : (1 + x) ^ 2 ≤ (1 + max 1 Bx) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2, le_max_right 1 Bx]) 2
          have h2 : refP ν (y.β s) ^ 2 / (10 ^ 4 * (1 + max 1 Bx) ^ 2) ≤
              refP ν (y.β s) ^ 2 / (10 ^ 4 * (1 + x) ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [hsq])
          exact h2.trans h1
      exact burnSource_eq_explicit_of_compact_supp hMh_nn hEt_hi_nn hEs_lo_pos
        hht_m hht_supp hht_bd (hE_meas t ht) (hE_meas s hs) hEt_bd hEs_bd
    have hEq_int : EqOn
        (fun t => |s - t| ^ q * Real.exp (σ * refA ν (y.β s) * |s - t|) *
          (let ht := fun x => burnDensity ν ρ χ F T (y.state t) x
           let src : H2Space (refA ν (y.β s)) :=
             R10.burnSource ν (PF.coupled (y.β s) hβs).prof
               (R10.toLpOU (refA ν (y.β s)) (fun x =>
                 (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * ht x : ℂ)))
           let out := (PF.five (y.β s) hβs).splitKernel (s - t) (src, 0)
           (PF.five (y.β s) hβs).augYNorm C.M out + ‖out.1‖))
        (fun t => |s - t| ^ q * Real.exp (σ * refA ν (y.β s) * |s - t|) *
          (let Et := profEvalE ν (y.β t)
           let src : H2Space (refA ν (y.β s)) :=
             (R10.toLpOU (refA ν (y.β s)) (fun x => (-(√(Et x) * h_cut t x) : ℂ)),
              R10.toLpOU (refA ν (y.β s)) (fun x => (ν⁻¹ * √(Et x) * h_cut t x : ℂ)))
           let out := (PF.five (y.β s) hβs).splitKernel (s - t) (src, 0)
           (PF.five (y.β s) hβs).augYNorm C.M out + ‖out.1‖)) (Icc s₀ S) :=
      fun t ht => by dsimp only; rw [hsrc_eq t ht]
    have hInt_out := hInt_VI.congr_fun (fun t ht => (hEq_int ht).symm) measurableSet_Icc
    have hEst_out : (∫ t in Icc s₀ S, |s - t| ^ q * Real.exp (σ * refA ν (y.β s) * |s - t|) *
        (let ht := fun x => burnDensity ν ρ χ F T (y.state t) x
         let src : H2Space (refA ν (y.β s)) :=
           R10.burnSource ν (PF.coupled (y.β s) hβs).prof
             (R10.toLpOU (refA ν (y.β s)) (fun x =>
               (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * ht x : ℂ)))
         let out := (PF.five (y.β s) hβs).splitKernel (s - t) (src, 0)
         (PF.five (y.β s) hβs).augYNorm C.M out + ‖out.1‖)) ≤
        (Nq.eval (refA ν (y.β s)) / refA ν (y.β s) ^ q) *
          (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 + ((y.state s).B ρ)⁻¹) := by
      rw [setIntegral_congr_fun measurableSet_Icc hEq_int]
      have hcomp_s := (hcomp (y.β s) (hβcomp_le.trans (hβ_ge_all s hs))).2
      have hNq_ge : cK_rat * refA ν (y.β s) * Nq_VI.eval (refA ν (y.β s)) ≤ Nq.eval (refA ν (y.β s)) := by
        dsimp only [Nq]; simp only [PosPoly.eval_mul, PosPoly.eval_const, eval_posOneAdd]
        have h1 : refA ν (y.β s) ≤ 1 + refA ν (y.β s) := by linarith only []
        have hnn : 0 ≤ cK_rat * Nq_VI.eval (refA ν (y.β s)) :=
          mul_nonneg hcK_rat_pos.le (Nq_VI.eval_nonneg has_pos.le)
        nlinarith only [h1, hnn]
      have hA_to_DB : allpairAfnA ρ C M₀ (refA ν (y.β s)) ≤
          cK_rat * refA ν (y.β s) * (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 + ((y.state s).B ρ)⁻¹) := by
        have h1 := hA_bds.2
        calc allpairAfnA ρ C M₀ (refA ν (y.β s))
            ≤ Real.exp 7 * refA ν (y.β s) *
                (M₀.eval (refA ν (y.β s)) ^ 2 * (y.β s) ^ (2 - 2 * pExp ρ) +
                  ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s) ^ (-pExp ρ)) := hcomp_s
          _ ≤ Real.exp 7 * refA ν (y.β s) *
                ((2 * C.Kplus / C.Kminus) ^ pExp ρ *
                  (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 + ((y.state s).B ρ)⁻¹)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = cK_rat * refA ν (y.β s) *
                (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 + ((y.state s).B ρ)⁻¹) := by
              dsimp only [cK_rat]; ring
      have hDB_nn : 0 ≤ deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 + ((y.state s).B ρ)⁻¹ := by
        have hBs_pos : 0 < (y.state s).B ρ := by
          unfold ChartState.B chartB ChartTraj.state
          exact Real.rpow_pos_of_pos (div_pos hβs_pos (mul_pos hρ0 (hctx.K_pos s hs))) _
        positivity
      calc (∫ t in Icc s₀ S, |s - t| ^ q * Real.exp (σ * refA ν (y.β s) * |s - t|) *
            (let Et := profEvalE ν (y.β t)
             let src : H2Space (refA ν (y.β s)) :=
               (R10.toLpOU (refA ν (y.β s)) (fun x => (-(√(Et x) * h_cut t x) : ℂ)),
                R10.toLpOU (refA ν (y.β s)) (fun x => (ν⁻¹ * √(Et x) * h_cut t x : ℂ)))
             let out := (PF.five (y.β s) hβs).splitKernel (s - t) (src, 0)
             (PF.five (y.β s) hβs).augYNorm C.M out + ‖out.1‖))
          ≤ Nq_VI.eval (refA ν (y.β s)) * allpairAfnA ρ C M₀ (refA ν (y.β s)) / refA ν (y.β s) ^ q := hEst_VI
        _ ≤ Nq_VI.eval (refA ν (y.β s)) *
              (cK_rat * refA ν (y.β s) *
                (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 + ((y.state s).B ρ)⁻¹)) /
              refA ν (y.β s) ^ q :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA_to_DB (Nq_VI.eval_nonneg has_pos.le))
              (pow_nonneg has_pos.le q)
        _ = (cK_rat * refA ν (y.β s) * Nq_VI.eval (refA ν (y.β s)) / refA ν (y.β s) ^ q) *
              (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 + ((y.state s).B ρ)⁻¹) := by ring
        _ ≤ (Nq.eval (refA ν (y.β s)) / refA ν (y.β s) ^ q) *
              (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 + ((y.state s).B ρ)⁻¹) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNq_ge (pow_nonneg has_pos.le q)) hDB_nn
    refine ⟨hA_bds.1, hxNs, hpts, ⟨hInt_out, hEst_out⟩, fun x => ?_⟩
    -- Exact split `(fimiv7:nonlinearsplit)`
    dsimp only
    have hsplit := allpair_split (χ ((y.state s).lam ρ * x))
      (profEvalE ν (y.β s) x * ((profF ν (y.β s) x + (y.state s).rawZu ν ρ F x) *
        Real.exp ((y.state s).rawZv ν ρ T x) - profF ν (y.β s) x - (y.state s).rawZu ν ρ F x -
        profF ν (y.β s) x * (y.state s).rawZv ν ρ T x))
      (profEvalE ν (y.β s) x * ((profF ν (y.β s) x + (y.state s).cutVu ν ρ χ F x) *
        Real.exp ((y.state s).cutVv ν ρ χ T x) - profF ν (y.β s) x - (y.state s).cutVu ν ρ χ F x -
        profF ν (y.β s) x * (y.state s).cutVv ν ρ χ T x))
      (profEvalE ν (y.β s) x * (profF ν (y.β s) x + (y.state s).rawZu ν ρ F x) *
        Real.exp ((y.state s).rawZv ν ρ T x) *
        (Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) - 1))
      (profEvalE ν (y.β s) x * (profF ν (y.β s) x + (y.state s).cutVu ν ρ χ F x) *
        Real.exp ((y.state s).cutVv ν ρ χ T x) *
        (Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).cutVv ν ρ χ T x)) - 1))
    rw [hsplit]
    congr 2
    unfold burnDensity
    dsimp only
    have hβeq : (y.state s).β = y.β s := rfl
    rw [hβeq]
    have hEsq : √(profEvalE ν (y.β s) x) * √(profEvalE ν (y.β s) x) = profEvalE ν (y.β s) x :=
      Real.mul_self_sqrt (Real.exp_pos _).le
    rw [Real.exp_add]
    linear_combination
      -(χ ((y.state s).lam ρ * x) *
        ((profF ν (y.β s) x + (y.state s).rawZu ν ρ F x) *
          (Real.exp ((y.state s).rawZv ν ρ T x) *
            Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x))) -
          profF ν (y.β s) x - (y.state s).rawZu ν ρ F x -
          profF ν (y.β s) x * (y.state s).rawZv ν ρ T x)) * hEsq
  · -- Case `ρ < 2`: impossible inside `ChartCtx`!
    refine ⟨Clog, 1, PosPoly.const 1 one_pos, max βmin βlog, one_pos, le_max_left _ _,
      fun β hβ => hlog_bd β (le_trans (le_max_right _ _) hβ), fun q => ⟨PosPoly.const 1 one_pos,
        fun F₀ T₀ F T τmax y s₀ S hctx _ _ _ _ =>
          absurd (chart_rho_ge_two_of_pathCtx hctx.toChartPathCtx) hρ⟩⟩

end ThermoBlowup.Dyn.VIIA
