/-
Copyright (c) 2026. All rights reserved.

# Track EVIIA (Part 11): Group C and Group D Row Bounds for `#35 fimiv7:interior`

Delivers uniform `thetaCore` bounds (both `𝒴` and `X²`, plus Bochner integrability) for all
five output-frozen defect rows `defectJstU/V` (Group C) and the pair-defect row + atom (Group D):
- `interior_row_C1`: `((𝓛_t - 𝓛_s) W̄_t)` via `Dyn.VI.trajsourcev6_difference_gen_statement` and
  `stripSup_upgrade_of_T1_T2`,
- `interior_row_C2`: `k̄_t (2 a_t F_t + 2 μ_t F_t^0 - 2 a_s F_s - 2 μ_s F_s^0)` via
  `Need.artificialv4_opnorm_kernel`, `Need.interior_parts34` part (2), and far-tail absorption,
- `interior_row_C3`: `∑_{i ∈ centralModes} (λ_i + a_s) ψ_{i,s}(R̄_t - k̄_t (F_t - F_s)) φ_{i,s}`
  via `central_impulse_path_bound`, `Need.interior_parts34` parts (2) & (4), and `psiFn_remR_eq_zero`,
- `interior_rows_C4_C5`: `-k̄_t e_t Ḟ_{a,t}` (via `prepared_row_with_proj_bound`) and
  `-(F_{a,t} - F_{a,s}) k̄_t'` (via `Need.artificialv4_opnorm_kernel`, `Need.geomprepv4_Fa_diff`,
  and far-tail absorption),
- `interior_row_D`: `Ss.splitKernel (s - t) (-E_{st} F_{a,s}, E_{st})` + `kDeriv` atom `E_{ss}`
  via `splitKernel_pairVec_eq`, `refColAt_ouRep_and_ell_eq_one`, `fimiv7_pinderivative_proved`,
  `pinFnAt_differentiableAt_and_bound`, `filtWv_continuousOn_x`, `fimiv7_pair_of`, and
  `factorJ_ratio_bounds`.
-/
import ThermoBlowup.DynVIIA10

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate Pointwise

namespace ThermoBlowup.Dyn.VIIA

open ThermoBlowup ThermoBlowup.Dyn

/-! ### 1. Lightweight helpers for Group C & Group D -/

/-- Uniform `x2Norm` bound from a polynomial envelope on `[0, ∞)` for `a ≥ 1`. -/
lemma x2Norm_le_of_poly_bound {a M : ℝ} (ha1 : 1 ≤ a) (hM : 0 ≤ M) (k : ℕ) {u v : ℝ → ℝ}
    (hu_m : Measurable u) (hv_m : Measurable v)
    (hbd : ∀ x ≥ 0, |u x| + |v x| ≤ M * (1 + x) ^ k) :
    x2Norm a u v ≤ M * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ ((2 * k : ℕ) : ℝ) * gw 1 x) := by
  have ha0 : 0 < a := by linarith only [ha1]
  have hdom_int : IntegrableOn (fun x : ℝ => M ^ 2 * ((1 + x) ^ ((2 * k : ℕ) : ℝ) * gw 1 x)) (Ioi 0) :=
    (integrableOn_poly_gw' (Nat.cast_nonneg (2 * k)) one_pos).const_mul (M ^ 2)
  have hmemU : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) :=
    memLp_ouMeasure_of_poly_bound (M := M) ha0 k hu_m fun x hx => by
      linarith only [hbd x hx, abs_nonneg (v x)]
  have hmemV : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) :=
    memLp_ouMeasure_of_poly_bound (M := M) ha0 k hv_m fun x hx => by
      linarith only [hbd x hx, abs_nonneg (u x)]
  have hsq_int : IntegrableOn (fun x : ℝ => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) := by
    have hrew : (fun x : ℝ => (u x ^ 2 + v x ^ 2) * gw a x) =
        fun x => u x ^ 2 * gw a x + v x ^ 2 * gw a x := by funext x; ring
    rw [hrew]
    exact (integrableOn_sq_mul_gw_of_memLp hmemU).add (integrableOn_sq_mul_gw_of_memLp hmemV)
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      (u x ^ 2 + v x ^ 2) * gw a x ≤ M ^ 2 * ((1 + x) ^ ((2 * k : ℕ) : ℝ) * gw 1 x) := fun x hx => by
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    have hgw_le : gw a x ≤ gw 1 x := by
      unfold gw
      apply Real.exp_le_exp.mpr
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith only [ha1, hx2]
    have hsq_le : u x ^ 2 + v x ^ 2 ≤ M ^ 2 * (1 + x) ^ ((2 * k : ℕ) : ℝ) := by
      have h1 : u x ^ 2 + v x ^ 2 ≤ (|u x| + |v x|) ^ 2 := by
        rw [add_sq, sq_abs, sq_abs]; nlinarith only [abs_nonneg (u x), abs_nonneg (v x)]
      have h2 := pow_le_pow_left₀ (add_nonneg (abs_nonneg (u x)) (abs_nonneg (v x))) (hbd x hx0) 2
      rw [mul_pow, ← pow_mul, mul_comm k 2] at h2
      rw [← Real.rpow_natCast (1 + x) (2 * k)] at h2
      exact h1.trans h2
    have h1 := mul_le_mul hsq_le hgw_le (gw_pos a x).le
      (mul_nonneg (sq_nonneg M) (Real.rpow_nonneg (by linarith only [hx0]) _))
    linarith only [h1]
  unfold x2Norm
  have hint_le := setIntegral_mono_on hsq_int hdom_int measurableSet_Ioi hpt
  rw [integral_const_mul] at hint_le
  refine (Real.sqrt_le_sqrt hint_le).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

/-- Exact homogeneity of `pinFnAt` under division by a real constant. -/
lemma pinFnAt_div (wPin : ℝ → ℝ) (ν β c : ℝ) (u v : ℝ → ℝ) :
    pinFnAt wPin ν β (fun x => u x / c) (fun x => v x / c) = pinFnAt wPin ν β u v / c := by
  unfold pinFnAt pinRaw
  have hfun : (fun x => wPin (innerC0 + refP ν β * (x - 1)) * (v x / c)) =
      fun x => (wPin (innerC0 + refP ν β * (x - 1)) * v x) / c := by funext x; ring
  dsimp only
  rw [hfun, integral_div]
  ring

/-- `dilOp` commutes with division by a real constant. -/
lemma dilOp_div_const (g : ℝ → ℝ) (c x : ℝ) :
    dilOp (fun z => g z / c) x = dilOp g x / c := by
  unfold dilOp
  rw [deriv_div_const]
  ring

/-- Exponential integral bound `∫ r in Icc s₀ s, exp (-λ * (s - r)) ≤ λ⁻¹` for `λ > 0`, `s₀ ≤ s`. -/
lemma setIntegral_exp_neg_mul_le {s₀ s lam : ℝ} (hs : s₀ ≤ s) (hlam : 0 < lam) :
    (∫ r in Icc s₀ s, Real.exp (-(lam * (s - r)))) ≤ lam⁻¹ := by
  have hcont : ContinuousOn (fun r => Real.exp (-(lam * (s - r)))) (Icc s₀ s) :=
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).neg)).continuousOn
  have h1 : (∫ r in Icc s₀ s, Real.exp (-(lam * (s - r)))) =
      ∫ r in s₀..s, Real.exp (-(lam * (s - r))) := by
    rw [intervalIntegral.integral_of_le hs, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
  rw [h1]
  have hF : ∀ r ∈ uIcc s₀ s,
      HasDerivAt (fun x => lam⁻¹ * Real.exp (-(lam * (s - x)))) (Real.exp (-(lam * (s - r)))) r := fun r _ => by
    have hd1 : HasDerivAt (fun x => -(lam * (s - x))) lam r := by
      have h := (hasDerivAt_const r (-(lam * s))).add ((hasDerivAt_id r).const_mul lam)
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp only [Pi.add_apply, id_eq]; ring)).congr_deriv (by ring)
    have hd2 := (Real.hasDerivAt_exp _).comp r hd1 |>.const_mul lam⁻¹
    have hmul : lam⁻¹ * (Real.exp (-(lam * (s - r))) * lam) = Real.exp (-(lam * (s - r))) := by
      rw [mul_comm (Real.exp _), ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    rwa [hmul] at hd2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable_of_Icc hs)]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hnn : 0 ≤ lam⁻¹ * Real.exp (-(lam * (s - s₀))) := by positivity
  linarith only [hnn]

/-- Weighted exponential moment `∫ r in Icc s₀ s, (s - r) * exp (-λ * (s - r)) ≤ 4 / λ²` for `λ > 0`, `s₀ ≤ s`. -/
lemma setIntegral_sub_mul_exp_neg_le {s₀ s lam : ℝ} (hs : s₀ ≤ s) (hlam : 0 < lam) :
    (∫ r in Icc s₀ s, (s - r) * Real.exp (-(lam * (s - r)))) ≤ 4 / lam ^ 2 := by
  have hint1 : IntegrableOn (fun r => (s - r) * Real.exp (-(lam * (s - r)))) (Icc s₀ s) :=
    ((continuous_const.sub continuous_id).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).neg))).continuousOn.integrableOn_Icc
  have hint2 : IntegrableOn (fun r => (2 / lam) * Real.exp (-((lam / 2) * (s - r)))) (Icc s₀ s) :=
    (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).neg))).continuousOn.integrableOn_Icc
  have hpt : ∀ r ∈ Icc s₀ s,
      (s - r) * Real.exp (-(lam * (s - r))) ≤ (2 / lam) * Real.exp (-((lam / 2) * (s - r))) := fun r hr => by
    have hsr : 0 ≤ s - r := sub_nonneg.mpr hr.2
    have hu : (lam / 2) * (s - r) ≤ Real.exp ((lam / 2) * (s - r)) := by
      have := Real.add_one_le_exp ((lam / 2) * (s - r)); linarith only [this]
    have hexp_sp : Real.exp (-(lam * (s - r))) =
        Real.exp (-((lam / 2) * (s - r))) * (Real.exp ((lam / 2) * (s - r)))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hexp_sp]
    have h1 : (s - r) * (Real.exp ((lam / 2) * (s - r)))⁻¹ ≤ 2 / lam := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hlam]
      nlinarith only [hu]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-((lam / 2) * (s - r)))).le
    linarith only [h2]
  have hle := setIntegral_mono_on hint1 hint2 measurableSet_Icc hpt
  rw [integral_const_mul] at hle
  have hbase := setIntegral_exp_neg_mul_le hs (half_pos hlam)
  have hmul := mul_le_mul_of_nonneg_left hbase (show 0 ≤ 2 / lam by positivity)
  refine (hle.trans hmul).trans_eq ?_
  rw [inv_div, div_mul_div_comm, sq]; ring

/-- Global upper bounds `profEvalE ν β x ≤ exp 10 * refP ν β ^ 2` and `0 < profF ν β x ≤ 2 * β * (1 + x)`
for all `x ≥ 0` and large `β`. -/
lemma profEvalE_and_profF_global_upper :
    ∃ β₁ : ℝ, 4 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
      (∀ x ≥ 0, 0 < profEvalE ν β x ∧ profEvalE ν β x ≤ Real.exp 10 * refP ν β ^ 2) ∧
      (∀ x ≥ 0, 0 < profF ν β x ∧ profF ν β x ≤ 2 * β * (1 + x)) := by
  obtain ⟨βD, hβD, hD⟩ := Dyn.V.refDepth_bounds
  obtain ⟨βF, hβF, hF⟩ := Dyn.V.profF_global_upper
  obtain ⟨βA, _, hA⟩ := refA_facts_eventually
  refine ⟨max (max βD βF) (max βA 16), lt_of_lt_of_le (by norm_num : (4 : ℝ) < 16)
    ((le_max_right _ _).trans (le_max_right _ _)), fun ν hν β hβ => ?_⟩
  have hDβ := hD ν hν β ((le_max_left _ _).trans ((le_max_left _ _).trans hβ))
  have hFβ := hF ν hν β ((le_max_right _ _).trans ((le_max_left _ _).trans hβ))
  have hAβ := hA β ((le_max_left _ _).trans ((le_max_right _ _).trans hβ)) ν hν
  have hP0 : 0 < refP ν β := by linarith only [hAβ.2.2.2.1]
  have hβ0 : 0 < β := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans hβ)]
  refine ⟨fun x hx => ⟨Real.exp_pos _, ?_⟩, fun x hx => ⟨(hFβ.1 x hx).1, ?_⟩⟩
  · have hW_le : profW ν β x ≤ 2 * Real.log (refP ν β) + 10 := by
      have h1 : profW ν β x ≤ sSup (profW ν β '' Ici 0) := le_csSup hDβ.1 ⟨x, hx, rfl⟩
      have h2 := (abs_le.mp hDβ.2.2.1).2
      linarith only [h1, h2]
    unfold profEvalE
    calc Real.exp (profW ν β x) ≤ Real.exp (2 * Real.log (refP ν β) + 10) := Real.exp_le_exp.mpr hW_le
      _ = Real.exp (2 * Real.log (refP ν β)) * Real.exp 10 := Real.exp_add _ _
      _ = refP ν β ^ 2 * Real.exp 10 := by
          rw [show (2 : ℝ) * Real.log (refP ν β) = ((2 : ℕ) : ℝ) * Real.log (refP ν β) by push_cast; rfl,
            Real.exp_nat_mul, Real.exp_log hP0]
      _ = Real.exp 10 * refP ν β ^ 2 := by ring
  · have hrp : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by norm_num)
    rw [Real.rpow_one] at hrp
    exact (hFβ.1 x hx).2.trans (mul_le_mul_of_nonneg_left hrp (by positivity))

/-! ### 2. Row C1 (`((𝓛_t - 𝓛_s) W̄_t)`) via `trajsourcev6_difference_gen_statement` -/

set_option maxHeartbeats 1600000 in
/-- **Row C1 (`((𝓛_t - 𝓛_s) W̄_t)`)**: `≤ N(as) * thetaCore * tp.frakC as * Δs` in `𝒴`
(and `× Ps` in `X²`), unconditionally from `Dyn.VI.trajsourcev6_difference_gen_statement` +
`stripSup_upgrade_of_T1_T2` + `factorJ_ratio_bounds`. -/
theorem interior_row_C1 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hDiff : Dyn.VI.trajsourcev6_difference_gen_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let μs := ys.mu ν
          let Es := profEvalE ν (y.β s)
          let fs := profF ν (y.β s)
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let fC1 : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              let at' := refA ν (y.β t)
              let μt := refMu ν (y.β t)
              let Et := profEvalE ν (y.β t)
              let ft := profF ν (y.β t)
              let barWu := fun z => (y.state t).filtWu PF ρ χ F T ht z / y.factorJ ν ρ s₀ t
              let barWv := fun z => (y.state t).filtWv PF ρ χ F T ht z / y.factorJ ν ρ s₀ t
              let dU := fun x => (at' - as) * dilOp barWu x + (μt - μs) * barWu x -
                ((Et x - Es x) * barWu x + (Et x * ft x - Es x * fs x) * barWv x)
              let dV := fun x => (at' - as) * dilOp barWv x +
                ν⁻¹ * ((Et x - Es x) * barWu x + (Et x * ft x - Es x * fs x) * barWv x)
              ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t)
                ((R10.toLpOU as (fun x => (dU x : ℂ)), R10.toLpOU as (fun x => (dV x : ℂ))), 0)
            else 0
          IntegrableOn fC1 (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (fC1 t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(fC1 t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (fC1 t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(fC1 t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨Cv, βsp, hCv_pos, _, hsp⟩ := isSlowPathOnPow_exp PF.hν1 PF.hν2 hρ C.hKminus_pos C.hKmp M₀ Ng
  let N_in : PosPoly := (posOneAdd.mul (tp.CZ.add tp.CD)).add (tp.CP.add tp.CD)
  obtain ⟨K, σ_d, β_d, hK_pos, hσ_d, hβ_d_min, hdiff_q⟩ := hDiff hρ ((Ng.deg : ℝ) + 4) Cv M₀ N_in (by positivity) hCv_pos
  obtain ⟨Nq0, hdiff0⟩ := hdiff_q 0
  obtain ⟨βJ, _, hJ⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng hσ_d
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨βEF, _, hEF⟩ := profEvalE_and_profF_global_upper
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βp1, hp1⟩ := ProfileC1.refProfile_Icc_contDiffAt canonColdFamily
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  have hlim_P : Tendsto (fun β => (4 * (1 + |innerC0| + max C.M K * (3 * refA ν β)) + 1) / refP ν β) atTop (𝓝 0) := by
    have h1 := posPoly_refA_mul_exp_neg_tendsto_zero
      (PosPoly.linear (4 * (1 + |innerC0|) + 2) (12 * max C.M K) (by positivity) (by positivity))
      hν (show (0 : ℝ) < 1 / 2 by norm_num)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
      have ha0 : 0 < refA ν β := by linarith only [hFb.1]
      have hP0 : 0 < refP ν β := by linarith only [hFb.2.2.2.1]
      have hMK : 0 ≤ max C.M K := le_max_of_le_right hK_pos.le
      positivity
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
      have ha0 : 0 < refA ν β := by linarith only [hFb.1]
      have hP0 : 0 < refP ν β := by linarith only [hFb.2.2.2.1]
      have h1' : (4 * (1 + |innerC0| + max C.M K * (3 * refA ν β)) + 1) / refP ν β ≤
          (4 * (1 + |innerC0| + max C.M K * (3 * refA ν β)) + 1) * Real.exp (-(1 / 2 * refA ν β)) := by
        rw [div_eq_mul_inv, Real.exp_neg]
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) ?_) ?_
        · have heq : (1 / 2 : ℝ) * refA ν β = refA ν β / 2 := by ring
          rw [heq]; exact hFb.2.2.2.2.2.2.1
        · have : 0 ≤ max C.M K := le_max_of_le_right hK_pos.le; positivity
      refine h1'.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      simp only [PosPoly.eval_linear]; linarith only [abs_nonneg innerC0]
  obtain ⟨βstrip, hβstrip⟩ := eventually_atTop.mp (hlim_P.eventually (gt_mem_nhds one_pos))
  set κ : ℝ := (2 + 324 * K)⁻¹
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hκ_le1 : κ ≤ 1 := by dsimp only [κ]; rw [inv_le_one_iff₀]; right; linarith only [hK_pos]
  let Nfin : PosPoly := (PosPoly.const (2 + 324 * K) (by positivity)).mul Nq0
  set βstar : ℝ := max (max (max βsp β_d) (max βJ βreg)) (max (max βEF (max βAs βp1)) (max (max βF βC) (max βstrip 16)))
  have hβstar_min : βmin ≤ βstar :=
    hβ_d_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set μs := refMu ν (y.β s)
  set Es := profEvalE ν (y.β s)
  set fs := profF ν (y.β s)
  set Δs := deltaScale M₀ ρ as (y.β s)
  set Js := y.factorJ ν ρ s₀ s
  set Ds := PF.coupled (y.β s) hβs
  set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has1 : 1 ≤ as := by linarith only [has50]
  have has0 : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hpath := hsp 0 y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1
  have hJ_s := hJ y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  let Wu' : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then κ * (y.state t).filtWu PF ρ χ F T h x else 0 else 0
  let Wv' : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then κ * (y.state t).filtWv PF ρ χ F T h x else 0 else 0
  have hpos_m : Measurable (fun p : ℝ × ℝ => if 0 < p.2 then (1 : ℝ) else 0) :=
    measurable_const.ite ((measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_snd) measurable_const
  have hWu'_m : Measurable (Function.uncurry Wu') := by
    have heq : Function.uncurry Wu' = fun p : ℝ × ℝ =>
        κ * ((if 0 < p.2 then (1 : ℝ) else 0) *
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).filtWu PF ρ χ F T h p.2 else 0 else 0)) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · simp only [Function.uncurry, Wu', ite_eq_left htx, ite_eq_left htx.1, ite_eq_left htx.2, one_mul]
        split_ifs <;> ring
      · by_cases hx : 0 < x
        · have ht : t ∉ Icc s₀ S := fun h => htx ⟨h, hx⟩
          simp only [Function.uncurry, Wu', ite_eq_right htx, ite_eq_right ht, ite_eq_left hx, mul_zero]
        · simp only [Function.uncurry, Wu', ite_eq_right htx, ite_eq_right hx, zero_mul, mul_zero]
    rw [heq]; exact measurable_const.mul (hpos_m.mul hreg_all.hm_Wu)
  have hWv'_m : Measurable (Function.uncurry Wv') := by
    have heq : Function.uncurry Wv' = fun p : ℝ × ℝ =>
        κ * ((if 0 < p.2 then (1 : ℝ) else 0) *
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).filtWv PF ρ χ F T h p.2 else 0 else 0)) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · simp only [Function.uncurry, Wv', ite_eq_left htx, ite_eq_left htx.1, ite_eq_left htx.2, one_mul]
        split_ifs <;> ring
      · by_cases hx : 0 < x
        · have ht : t ∉ Icc s₀ S := fun h => htx ⟨h, hx⟩
          simp only [Function.uncurry, Wv', ite_eq_right htx, ite_eq_right ht, ite_eq_left hx, mul_zero]
        · simp only [Function.uncurry, Wv', ite_eq_right htx, ite_eq_right hx, zero_mul, mul_zero]
    rw [heq]; exact measurable_const.mul (hpos_m.mul hreg_all.hm_Wv)
  have hDWu'_eq : ∀ t x, dilOp (Wu' t) x =
      κ * (if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWu PF ρ χ F T h) x else 0 else 0) := fun t x => by
    rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
    · have hnot : ¬ (t ∈ Icc s₀ S ∧ 0 < x) := fun h => not_lt_of_gt hxneg h.2
      rw [ite_eq_right hnot, mul_zero]
      have hev : Wu' t =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hxneg) fun z hz => by
          simp only [Wu', ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < z => not_lt_of_gt (mem_Iio.mp hz) h.2)]
      unfold dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero]
    · simp only [dilOp, zero_mul, neg_zero, lt_self_iff_false, and_false, ↓reduceIte, mul_zero]
    · by_cases ht : t ∈ Icc s₀ S
      · have hβt := hβ_min t ht
        rw [ite_eq_left (And.intro ht hxpos), dite_eq_left hβt]
        have hev : Wu' t =ᶠ[𝓝 x] fun z => κ * (y.state t).filtWu PF ρ χ F T hβt z :=
          Filter.eventually_of_mem (Ioi_mem_nhds hxpos) fun z hz => by
            simp only [Wu', ite_eq_left (And.intro ht (mem_Ioi.mp hz)), dite_eq_left hβt]
        unfold dilOp; rw [hev.deriv_eq, deriv_const_mul_field]; ring
      · have hnot : ¬ (t ∈ Icc s₀ S ∧ 0 < x) := fun h => ht h.1
        rw [ite_eq_right hnot, mul_zero]
        have hzero : Wu' t = fun _ => (0 : ℝ) := funext fun z => by simp only [Wu', ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < z => ht h.1)]
        unfold dilOp; rw [hzero, deriv_const, mul_zero, neg_zero]
  have hDWv'_eq : ∀ t x, dilOp (Wv' t) x =
      κ * (if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWv PF ρ χ F T h) x else 0 else 0) := fun t x => by
    rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
    · have hnot : ¬ (t ∈ Icc s₀ S ∧ 0 < x) := fun h => not_lt_of_gt hxneg h.2
      rw [ite_eq_right hnot, mul_zero]
      have hev : Wv' t =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hxneg) fun z hz => by
          simp only [Wv', ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < z => not_lt_of_gt (mem_Iio.mp hz) h.2)]
      unfold dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero]
    · simp only [dilOp, zero_mul, neg_zero, lt_self_iff_false, and_false, ↓reduceIte, mul_zero]
    · by_cases ht : t ∈ Icc s₀ S
      · have hβt := hβ_min t ht
        rw [ite_eq_left (And.intro ht hxpos), dite_eq_left hβt]
        have hev : Wv' t =ᶠ[𝓝 x] fun z => κ * (y.state t).filtWv PF ρ χ F T hβt z :=
          Filter.eventually_of_mem (Ioi_mem_nhds hxpos) fun z hz => by
            simp only [Wv', ite_eq_left (And.intro ht (mem_Ioi.mp hz)), dite_eq_left hβt]
        unfold dilOp; rw [hev.deriv_eq, deriv_const_mul_field]; ring
      · have hnot : ¬ (t ∈ Icc s₀ S ∧ 0 < x) := fun h => ht h.1
        rw [ite_eq_right hnot, mul_zero]
        have hzero : Wv' t = fun _ => (0 : ℝ) := funext fun z => by simp only [Wv', ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < z => ht h.1)]
        unfold dilOp; rw [hzero, deriv_const, mul_zero, neg_zero]
  have hDWu'_m : Measurable (Function.uncurry fun t => dilOp (Wu' t)) := by
    have heq : (Function.uncurry fun t => dilOp (Wu' t)) = fun p : ℝ × ℝ =>
        κ * (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then dilOp ((y.state p.1).filtWu PF ρ χ F T h) p.2 else 0 else 0) := by
      ext ⟨t, x⟩; exact hDWu'_eq t x
    rw [heq]; exact measurable_const.mul hreg_all.hm_DWu
  have hDWv'_m : Measurable (Function.uncurry fun t => dilOp (Wv' t)) := by
    have heq : (Function.uncurry fun t => dilOp (Wv' t)) = fun p : ℝ × ℝ =>
        κ * (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then dilOp ((y.state p.1).filtWv PF ρ χ F T h) p.2 else 0 else 0) := by
      ext ⟨t, x⟩; exact hDWv'_eq t x
    rw [heq]; exact measurable_const.mul hreg_all.hm_DWv
  have hW'_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t)
      let Pt := refP ν (y.β t)
      let Et := profEvalE ν (y.β t)
      let Δt := deltaScale M₀ ρ at' (y.β t)
      let DWu := dilOp (Wu' t)
      let DWv := dilOp (Wv' t)
      stripSupFn Pt K (Wu' t) (Wv' t) + xNorm at' (fun x => √(Et x) * Wu' t x) ≤ N_in.eval at' * Δt ∧
      (∀ x ≥ 0, |Wu' t x| + |Wv' t x| ≤ N_in.eval at' * Pt * Δt * (1 + x) ^ 2) ∧
      prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => DWu x / (Pt * Δt)) (fun x => DWv x / (Pt * Δt)) ≤ N_in.eval at' ∧
      (∀ x ≥ 0, |DWu x| + |DWv x| ≤ N_in.eval at' * Pt * Δt * (1 + x) ^ 4) := by
    intro t ht
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t)
    set Pt := refP ν (y.β t)
    set Et := profEvalE ν (y.β t)
    set Δt := deltaScale M₀ ρ at' (y.β t)
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat50 : 50000 ≤ at' := hFt.1
    have hat1 : 1 ≤ at' := by linarith only [hat50]
    have hat0 : 0 < at' := by linarith only [hat50]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt1 : 1 < Pt := by linarith only [hPt8]
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβt16 : 16 ≤ y.β t := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
    have hβt0 : 0 < y.β t := by linarith only [hβt16]
    have hΔt0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβt0 _)
    have hlogP_le : Real.log Pt ≤ 2 * at' := by
      have h1 : Pt ≤ Real.exp (2 * at') := by
        have hβ_exp : y.β t ≤ Real.exp at' := by
          have := Real.exp_le_exp.mpr hFt.2.2.1; rwa [Real.exp_log hβt0] at this
        have h2a_exp : 2 * at' ≤ Real.exp at' := by
          have := Real.add_one_le_exp (at' / 2)
          have h2 : (at' / 2 + 1) ^ 2 ≤ Real.exp (at' / 2) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hat0]) this 2
          rw [← Real.exp_nat_mul] at h2
          have h3 : (2 : ℕ) * (at' / 2) = at' := by push_cast; ring
          rw [h3] at h2; nlinarith only [h2, hat50]
        calc Pt ≤ 2 * y.β t * at' := hFt.2.2.2.2.2.1
          _ = y.β t * (2 * at') := by ring
          _ ≤ Real.exp at' * Real.exp at' := mul_le_mul hβ_exp h2a_exp (by positivity) (Real.exp_pos _).le
          _ = Real.exp (2 * at') := by rw [← Real.exp_add]; congr 1; ring
      have := Real.log_le_log hPt0 h1; rwa [Real.log_exp] at this
    have hPM : 4 * (1 + |innerC0| + max C.M K * Real.log Pt) < Pt := by
      have hstr := hβstrip (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
      rw [div_lt_one hPt0] at hstr
      have hlog_le3 : Real.log Pt ≤ 3 * at' := by linarith only [hlogP_le, hat0]
      have hMK : 0 ≤ max C.M K := le_max_of_le_right hK_pos.le
      nlinarith only [hstr, hlog_le3, hMK]
    have hT := hTube t ht hβt
    simp only [state_a_eq, state_P_eq] at hT
    have hNin_eq : N_in.eval at' = (1 + at') * (tp.CZ.eval at' + tp.CD.eval at') + (tp.CP.eval at' + tp.CD.eval at') := by
      dsimp only [N_in]; simp only [PosPoly.eval_add, PosPoly.eval_mul, eval_posOneAdd]
    have hCZ_nn := tp.CZ.eval_nonneg hat0.le
    have hCD_nn := tp.CD.eval_nonneg hat0.le
    have hCP_nn := tp.CP.eval_nonneg hat0.le
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hup := stripSup_upgrade_of_T1_T2 hat1 hPt1 C.hM_pos hK_pos hCZ_nn hCD_nn hΔt0.le hlogP_le hPM
        ⟨(hreg_all.reg_W t ht hβt).1, (hreg_all.reg_W t ht hβt).2.1⟩ hT.2.1 hT.2.2.1
      have hstrip_pos : ∀ x ∈ stripSet Pt K, 0 < x := fun x hx => by
        have hK_le : K * Real.log Pt ≤ max C.M K * Real.log Pt :=
          mul_le_mul_of_nonneg_right (le_max_right C.M K) (Real.log_pos hPt1).le
        have h1 := (abs_le.mp hx.2).1
        unfold etaCoord at h1
        have hPx : -(K * Real.log Pt) - innerC0 ≤ Pt * (x - 1) := by linarith only [h1]
        have hbd : -(Pt / 4) < Pt * (x - 1) := by
          have := abs_le.mp (le_refl |innerC0|)
          nlinarith only [hPM, hK_le, hPx, this.2]
        nlinarith only [hbd, hPt0]
      have hss_eq : stripSupFn Pt K (Wu' t) (Wv' t) =
          κ * stripSupFn Pt K ((y.state t).filtWu PF ρ χ F T hβt) ((y.state t).filtWv PF ρ χ F T hβt) := by
        unfold stripSupFn
        have himg : ((fun x => max |Wu' t x| |Wv' t x|) '' stripSet Pt K) =
            (fun y => κ * y) '' ((fun x => max |(y.state t).filtWu PF ρ χ F T hβt x| |(y.state t).filtWv PF ρ χ F T hβt x|) '' stripSet Pt K) := by
          ext z; simp only [mem_image]; constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨max |(y.state t).filtWu PF ρ χ F T hβt x| |(y.state t).filtWv PF ρ χ F T hβt x|, ⟨x, hx, rfl⟩, ?_⟩
            simp only [Wu', Wv', ite_eq_left (And.intro ht (hstrip_pos x hx)), dite_eq_left hβt,
              abs_mul, abs_of_pos hκ_pos, mul_max_of_nonneg _ _ hκ_pos.le]
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨x, hx, ?_⟩
            simp only [Wu', Wv', ite_eq_left (And.intro ht (hstrip_pos x hx)), dite_eq_left hβt,
              abs_mul, abs_of_pos hκ_pos, mul_max_of_nonneg _ _ hκ_pos.le]
        have hsm_img : ((fun y => κ * y) '' ((fun x => max |(y.state t).filtWu PF ρ χ F T hβt x| |(y.state t).filtWv PF ρ χ F T hβt x|) '' stripSet Pt K)) =
            κ • ((fun x => max |(y.state t).filtWu PF ρ χ F T hβt x| |(y.state t).filtWv PF ρ χ F T hβt x|) '' stripSet Pt K) := rfl
        rw [himg, hsm_img, Real.sSup_smul_of_nonneg hκ_pos.le]; rfl
      have hxn_eq : xNorm at' (fun x => √(Et x) * Wu' t x) =
          κ * xNorm at' (fun x => √(Et x) * (y.state t).filtWu PF ρ χ F T hβt x) := by
        unfold xNorm
        have hcongr : Set.EqOn (fun x => (√(Et x) * Wu' t x) ^ 2 * gw at' x)
            (fun x => κ ^ 2 * ((√(Et x) * (y.state t).filtWu PF ρ χ F T hβt x) ^ 2 * gw at' x)) (Ioi 0) := fun x hx => by
          simp only [Wu', ite_eq_left (And.intro ht (mem_Ioi.mp hx)), dite_eq_left hβt]; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
          Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ_pos.le]
      rw [hss_eq, hxn_eq, ← mul_add]
      have hmul := mul_le_mul_of_nonneg_left hup hκ_pos.le
      have hcancel : κ * ((2 + 324 * K) * (1 + at') * (tp.CZ.eval at' + tp.CD.eval at') * Δt) =
          (1 + at') * (tp.CZ.eval at' + tp.CD.eval at') * Δt := by
        dsimp only [κ]; rw [← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      rw [hcancel] at hmul
      rw [hNin_eq]
      have hnn : 0 ≤ (tp.CP.eval at' + tp.CD.eval at') * Δt := by positivity
      linarith only [hmul, hnn]
    · intro x hx
      have hT3 := hT.2.2.2.1 x hx
      have hW_le : |Wu' t x| + |Wv' t x| ≤ tp.CP.eval at' * Pt * Δt * (1 + x) ^ 2 := by
        rcases eq_or_lt_of_le hx with rfl | hxpos
        · simp only [Wu', Wv', lt_self_iff_false, and_false, ↓reduceIte, abs_zero, add_zero]; positivity
        · simp only [Wu', Wv', ite_eq_left (And.intro ht hxpos), dite_eq_left hβt, abs_mul, abs_of_pos hκ_pos, ← mul_add]
          have h1 : |(y.state t).filtWu PF ρ χ F T hβt x| + |(y.state t).filtWv PF ρ χ F T hβt x| ≤
              tp.CP.eval at' * Pt * Δt * (1 + x) ^ 2 := by
            linarith only [hT3, abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
          exact (mul_le_of_le_one_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) hκ_le1).trans h1
      rw [hNin_eq]
      have hnn : 0 ≤ ((1 + at') * (tp.CZ.eval at' + tp.CD.eval at') + tp.CD.eval at') * Pt * Δt * (1 + x) ^ 2 := by positivity
      linarith only [hW_le, hnn]
    · have hDW_nn : ∀ x ≥ 0,
          dilOp (Wu' t) x / (Pt * Δt) = κ * (dilOp ((y.state t).filtWu PF ρ χ F T hβt) x / (Pt * Δt)) ∧
          dilOp (Wv' t) x / (Pt * Δt) = κ * (dilOp ((y.state t).filtWv PF ρ χ F T hβt) x / (Pt * Δt)) := fun x hx => by
        rw [hDWu'_eq, hDWv'_eq]
        rcases eq_or_lt_of_le hx with rfl | hxpos
        · simp [dilOp]
        · simp only [ite_eq_left (And.intro ht hxpos), dite_eq_left hβt]; constructor <;> ring
      rw [prepFnNorm_congr_nonneg hcut_nn hDW_nn]
      have hfin_DW : IsPrepFinite Pt C.Jsp C.Kin
          (fun x => dilOp ((y.state t).filtWu PF ρ χ F T hβt) x / (Pt * Δt))
          (fun x => dilOp ((y.state t).filtWv PF ρ χ F T hβt) x / (Pt * Δt)) := by
        refine isPrepFinite_of_poly_bound (k := 4) hCD_nn (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => ?_
        rw [abs_div, abs_div, abs_of_pos (mul_pos hPt0 hΔt0), ← add_div]
        exact (div_le_div_of_nonneg_right (hT.2.1 x hx) (mul_pos hPt0 hΔt0).le).trans_eq
          (by field_simp [hPt0.ne', hΔt0.ne']; ring)
      have hsm : prepFnNorm at' Pt C.H C.Jsp C.Kin
          (fun x => κ * (dilOp ((y.state t).filtWu PF ρ χ F T hβt) x / (Pt * Δt)))
          (fun x => κ * (dilOp ((y.state t).filtWv PF ρ χ F T hβt) x / (Pt * Δt))) ≤
          prepFnNorm at' Pt C.H C.Jsp C.Kin
          (fun x => dilOp ((y.state t).filtWu PF ρ χ F T hβt) x / (Pt * Δt))
          (fun x => dilOp ((y.state t).filtWv PF ρ χ F T hβt) x / (Pt * Δt)) :=
        (prepFnNorm_smul_le (a := at') (H := C.H) (c := κ) hPt0.le hcut_nn hfin_DW).trans
          (by rw [abs_of_pos hκ_pos]; exact mul_le_of_le_one_left (prepFnNorm_nonneg hPt0.le hcut_nn _ _) hκ_le1)
      have hT1 : prepFnNorm at' Pt C.H C.Jsp C.Kin
          (fun x => dilOp ((y.state t).filtWu PF ρ χ F T hβt) x / (Pt * Δt))
          (fun x => dilOp ((y.state t).filtWv PF ρ χ F T hβt) x / (Pt * Δt)) ≤ tp.CD.eval at' := hT.1
      have hle := hsm.trans hT1
      rw [hNin_eq]
      have hnn : 0 ≤ (1 + at') * (tp.CZ.eval at' + tp.CD.eval at') + tp.CP.eval at' := by positivity
      linarith only [hle, hnn]
    · intro x hx
      rw [hDWu'_eq, hDWv'_eq]
      have h1 : |κ * (if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWu PF ρ χ F T h) x else 0 else 0)| +
          |κ * (if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWv PF ρ χ F T h) x else 0 else 0)| ≤
          tp.CD.eval at' * Pt * Δt * (1 + x) ^ 4 := by
        rcases eq_or_lt_of_le hx with rfl | hxpos
        · simp only [lt_self_iff_false, and_false, ↓reduceIte, mul_zero, abs_zero, add_zero]; positivity
        · simp only [ite_eq_left (And.intro ht hxpos), dite_eq_left hβt, abs_mul, abs_of_pos hκ_pos, ← mul_add]
          exact (mul_le_of_le_one_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) hκ_le1).trans (hT.2.1 x hx)
      rw [hNin_eq]
      have hnn : 0 ≤ ((1 + at') * (tp.CZ.eval at' + tp.CD.eval at') + tp.CP.eval at') * Pt * Δt * (1 + x) ^ 4 := by positivity
      linarith only [h1, hnn]
  have hdiff_res := hdiff0 s₀ S y.β Wu' Wv' hctx.s₀_lt_s₁ hctx.cont_β
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    (fun t ht => ⟨(hpath.2.2.2.1 t ht).1, (hpath.2.2.2.1 t ht).2⟩)
    hWu'_m hWv'_m hDWu'_m hDWv'_m hW'_bds s hs hβs
  simp only [pow_zero, one_mul, zero_add, pow_one] at hdiff_res
  let outOf : ℝ → AugSpace as := fun t =>
    let at' := refA ν (y.β t); let μt := refMu ν (y.β t); let Et := profEvalE ν (y.β t); let ft := profF ν (y.β t)
    let dU := fun x => (at' - as) * dilOp (Wu' t) x + (μt - μs) * Wu' t x -
      ((Et x - Es x) * Wu' t x + (Et x * ft x - Es x * fs x) * Wv' t x)
    let dV := fun x => (at' - as) * dilOp (Wv' t) x +
      ν⁻¹ * ((Et x - Es x) * Wu' t x + (Et x * ft x - Es x * fs x) * Wv' t x)
    Ss.splitKernel (s - t) ((R10.toLpOU as (fun x => (dU x : ℂ)), R10.toLpOU as (fun x => (dV x : ℂ))), 0)
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
    refine chartPathCtx_continuousOn_eps hctx.toChartPathCtx (fun β hβ' => ?_) (fun t ht =>
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ :=
      hC (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcμ : ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, _, _, _, _, _, dμ, _, _, _⟩ :=
      hC (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    exact dμ.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, hPd, _⟩ := (hF (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  -- Joint continuity & measurability of `(t, x) ↦ (profEvalE ν (y.β t) x, profF ν (y.β t) x)` on `Icc s₀ S ×ˢ univ`
  have hβ_As : ∀ t ∈ Icc s₀ S, βAs ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_p1 : ∀ t ∈ Icc s₀ S, βp1 ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_EF : ∀ t ∈ Icc s₀ S, βEF ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))
  have hc_profFW : ContinuousOn (Function.uncurry fun t x => profF ν (y.β t) x) (Icc s₀ S ×ˢ univ) ∧
      ContinuousOn (Function.uncurry fun t x => profW ν (y.β t) x) (Icc s₀ S ×ˢ univ) := by
    constructor
    · intro ⟨t₀, x₀⟩ hp
      have ht₀ : t₀ ∈ Icc s₀ S := hp.1
      set X : ℝ := |x₀| + 1
      have hX0 : 0 ≤ X := by positivity
      have hbcf_c : ContinuousAt (ProfileC1.refFBcfIcc canonK canonK' ν X) (y.β t₀) :=
        (hp1 (y.β t₀) (hβ_p1 t₀ ht₀) ν hν X hX0).1.continuousAt
      have hbcf_t : ContinuousWithinAt (fun t => ProfileC1.refFBcfIcc canonK canonK' ν X (y.β t)) (Icc s₀ S) t₀ :=
        hbcf_c.comp_continuousWithinAt (hctx.cont_β t₀ ht₀)
      have hAs0 := (hAs ν hν).2.2.2.2.2.2.2 (y.β t₀) (hβ_As t₀ ht₀)
      have hFx_c : Continuous (fun x : ℝ => profF ν (y.β t₀) x) :=
        continuousOn_univ.mp (hAs0.2.2.2.2.2.2.1.1.continuousOn.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _))
      rw [Metric.continuousWithinAt_iff] at hbcf_t ⊢
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := hbcf_t (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hFx_c.continuousAt (ε / 2) (half_pos hε)
      refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, fun ⟨t, x⟩ htx hdist => ?_⟩
      have hdt : dist t t₀ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
      have hdx2 : dist x x₀ < δ₂ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
      have hdx1 : dist x x₀ < 1 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
      have hxX : |x| ∈ Icc (0 : ℝ) X := ⟨abs_nonneg x, by
        rw [Real.dist_eq] at hdx1; linarith only [abs_sub_abs_le_abs_sub x x₀, hdx1]⟩
      have hAs_t := (hAs ν hν).2.2.2.2.2.2.2 (y.β t) (hβ_As t htx.1)
      have hcFt : ContinuousOn (ProfileC1.refF canonK canonK' ν (y.β t)) (Icc 0 X) :=
        hAs_t.2.2.2.2.2.2.1.1.continuousOn.mono fun _ hz => hz.1
      have hcF0 : ContinuousOn (ProfileC1.refF canonK canonK' ν (y.β t₀)) (Icc 0 X) :=
        hAs0.2.2.2.2.2.2.1.1.continuousOn.mono fun _ hz => hz.1
      have heval_t : ProfileC1.refFBcfIcc canonK canonK' ν X (y.β t) ⟨|x|, hxX⟩ = profF ν (y.β t) x := by
        unfold ProfileC1.refFBcfIcc; rw [dite_eq_left hcFt]; rfl
      have heval_0 : ProfileC1.refFBcfIcc canonK canonK' ν X (y.β t₀) ⟨|x|, hxX⟩ = profF ν (y.β t₀) x := by
        unfold ProfileC1.refFBcfIcc; rw [dite_eq_left hcF0]; rfl
      have hA : dist (profF ν (y.β t) x) (profF ν (y.β t₀) x) < ε / 2 := by
        rw [← heval_t, ← heval_0]
        exact (BoundedContinuousFunction.dist_coe_le_dist ⟨|x|, hxX⟩).trans_lt (h1 htx.1 hdt)
      dsimp only [Function.uncurry]
      exact (dist_triangle _ (profF ν (y.β t₀) x) _).trans_lt (by linarith only [hA, h2 hdx2])
    · intro ⟨t₀, x₀⟩ hp
      have ht₀ : t₀ ∈ Icc s₀ S := hp.1
      set X : ℝ := |x₀| + 1
      have hX0 : 0 ≤ X := by positivity
      have hbcf_c : ContinuousAt (ProfileC1.refWBcfIcc canonK canonK' ν X) (y.β t₀) :=
        (hp1 (y.β t₀) (hβ_p1 t₀ ht₀) ν hν X hX0).2.2.1.continuousAt
      have hbcf_t : ContinuousWithinAt (fun t => ProfileC1.refWBcfIcc canonK canonK' ν X (y.β t)) (Icc s₀ S) t₀ :=
        hbcf_c.comp_continuousWithinAt (hctx.cont_β t₀ ht₀)
      have hAs0 := (hAs ν hν).2.2.2.2.2.2.2 (y.β t₀) (hβ_As t₀ ht₀)
      have hWx_c : Continuous (fun x : ℝ => profW ν (y.β t₀) x) :=
        continuousOn_univ.mp (hAs0.2.2.2.2.2.2.1.2.continuousOn.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _))
      rw [Metric.continuousWithinAt_iff] at hbcf_t ⊢
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := hbcf_t (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hWx_c.continuousAt (ε / 2) (half_pos hε)
      refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, fun ⟨t, x⟩ htx hdist => ?_⟩
      have hdt : dist t t₀ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
      have hdx2 : dist x x₀ < δ₂ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
      have hdx1 : dist x x₀ < 1 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
      have hxX : |x| ∈ Icc (0 : ℝ) X := ⟨abs_nonneg x, by
        rw [Real.dist_eq] at hdx1; linarith only [abs_sub_abs_le_abs_sub x x₀, hdx1]⟩
      have hAs_t := (hAs ν hν).2.2.2.2.2.2.2 (y.β t) (hβ_As t htx.1)
      have hcWt : ContinuousOn (ProfileC1.refW canonK canonK' ν (y.β t)) (Icc 0 X) :=
        hAs_t.2.2.2.2.2.2.1.2.continuousOn.mono fun _ hz => hz.1
      have hcW0 : ContinuousOn (ProfileC1.refW canonK canonK' ν (y.β t₀)) (Icc 0 X) :=
        hAs0.2.2.2.2.2.2.1.2.continuousOn.mono fun _ hz => hz.1
      have heval_t : ProfileC1.refWBcfIcc canonK canonK' ν X (y.β t) ⟨|x|, hxX⟩ = profW ν (y.β t) x := by
        unfold ProfileC1.refWBcfIcc; rw [dite_eq_left hcWt]; rfl
      have heval_0 : ProfileC1.refWBcfIcc canonK canonK' ν X (y.β t₀) ⟨|x|, hxX⟩ = profW ν (y.β t₀) x := by
        unfold ProfileC1.refWBcfIcc; rw [dite_eq_left hcW0]; rfl
      have hA : dist (profW ν (y.β t) x) (profW ν (y.β t₀) x) < ε / 2 := by
        rw [← heval_t, ← heval_0]
        exact (BoundedContinuousFunction.dist_coe_le_dist ⟨|x|, hxX⟩).trans_lt (h1 htx.1 hdt)
      dsimp only [Function.uncurry]
      exact (dist_triangle _ (profW ν (y.β t₀) x) _).trans_lt (by linarith only [hA, h2 hdx2])
  have hm_ind1 : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc s₀ S) → Measurable (fun t => if t ∈ Icc s₀ S then g t else 0) := fun g hg => by
    have h1 : Measurable ((Icc s₀ S).piecewise g (fun _ => 0)) :=
      hg.measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : (Icc s₀ S).piecewise g (fun _ => 0) = fun t => if t ∈ Icc s₀ S then g t else 0 := by
      ext t; by_cases ht : t ∈ Icc s₀ S
      · simp only [Set.piecewise_eq_of_mem _ _ _ ht, ite_eq_left ht]
      · simp only [Set.piecewise_eq_of_notMem _ _ _ ht, ite_eq_right ht]
    exact heq ▸ h1
  have hjm_cont : ∀ G : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry G) (Icc s₀ S ×ˢ univ) →
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then G t x else 0) := fun G hG => by
    have h1 : Measurable ((Icc s₀ S ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry G) (fun _ => 0)) :=
      hG.measurable_piecewise continuousOn_const (measurableSet_Icc.prod MeasurableSet.univ)
    have heq : (Icc s₀ S ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry G) (fun _ => 0) =
        Function.uncurry fun t x => if t ∈ Icc s₀ S then G t x else 0 := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · have htx : (t, x) ∈ Icc s₀ S ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
        simp only [Set.piecewise_eq_of_mem _ _ _ htx, Function.uncurry, ite_eq_left ht]
      · have htx : (t, x) ∉ Icc s₀ S ×ˢ (univ : Set ℝ) := fun h => ht h.1
        simp only [Set.piecewise_eq_of_notMem _ _ _ htx, Function.uncurry, ite_eq_right ht]
    exact heq ▸ h1
  have hc_Et : ContinuousOn (Function.uncurry fun t x => profEvalE ν (y.β t) x) (Icc s₀ S ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn hc_profFW.2
  have hm_Et := hjm_cont _ hc_Et
  have hm_ft := hjm_cont _ hc_profFW.1
  have hEs_c : Continuous Es :=
    Real.continuous_exp.comp (continuousOn_univ.mp
      (((hAs ν hν).2.2.2.2.2.2.2 (y.β s) (hβ_As s hs)).2.2.2.2.2.2.1.2.continuousOn.comp
        continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))
  have hfs_c : Continuous fs :=
    continuousOn_univ.mp
      (((hAs ν hν).2.2.2.2.2.2.2 (y.β s) (hβ_As s hs)).2.2.2.2.2.2.1.1.continuousOn.comp
        continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _))
  have hm_a_sub : Measurable (fun t => if t ∈ Icc s₀ S then refA ν (y.β t) - as else 0) :=
    hm_ind1 _ (hca.sub continuousOn_const)
  have hm_μ_sub : Measurable (fun t => if t ∈ Icc s₀ S then refMu ν (y.β t) - μs else 0) :=
    hm_ind1 _ (hcμ.sub continuousOn_const)
  let dUm : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then
      (refA ν (y.β t) - as) * dilOp (Wu' t) x + (refMu ν (y.β t) - μs) * Wu' t x -
        ((profEvalE ν (y.β t) x - Es x) * Wu' t x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * Wv' t x)
    else 0
  let dVm : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then
      (refA ν (y.β t) - as) * dilOp (Wv' t) x +
        ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * Wu' t x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * Wv' t x)
    else 0
  have hdUm_m : Measurable (Function.uncurry dUm) := by
    have heq : Function.uncurry dUm = fun p : ℝ × ℝ =>
        (if p.1 ∈ Icc s₀ S then refA ν (y.β p.1) - as else 0) * dilOp (Wu' p.1) p.2 +
        (if p.1 ∈ Icc s₀ S then refMu ν (y.β p.1) - μs else 0) * Wu' p.1 p.2 -
        (((if p.1 ∈ Icc s₀ S then profEvalE ν (y.β p.1) p.2 else 0) - Es p.2) * Wu' p.1 p.2 +
         ((if p.1 ∈ Icc s₀ S then profEvalE ν (y.β p.1) p.2 else 0) *
          (if p.1 ∈ Icc s₀ S then profF ν (y.β p.1) p.2 else 0) - Es p.2 * fs p.2) * Wv' p.1 p.2) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, dUm, ite_eq_left ht]
      · have hWu0 : Wu' t x = 0 := by simp only [Wu', ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => ht h.1)]
        have hWv0 : Wv' t x = 0 := by simp only [Wv', ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => ht h.1)]
        have hDWu0 : dilOp (Wu' t) x = 0 := by
          rw [hDWu'_eq, ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => ht h.1), mul_zero]
        simp only [Function.uncurry, dUm, ite_eq_right ht, hWu0, hWv0, hDWu0, mul_zero, add_zero, sub_zero]
    rw [heq]
    exact ((hm_a_sub.comp measurable_fst).mul hDWu'_m).add ((hm_μ_sub.comp measurable_fst).mul hWu'_m) |>.sub
      (((hm_Et.sub (hEs_c.measurable.comp measurable_snd)).mul hWu'_m).add
        (((hm_Et.mul hm_ft).sub ((hEs_c.mul hfs_c).measurable.comp measurable_snd)).mul hWv'_m))
  have hdVm_m : Measurable (Function.uncurry dVm) := by
    have heq : Function.uncurry dVm = fun p : ℝ × ℝ =>
        (if p.1 ∈ Icc s₀ S then refA ν (y.β p.1) - as else 0) * dilOp (Wv' p.1) p.2 +
        ν⁻¹ * (((if p.1 ∈ Icc s₀ S then profEvalE ν (y.β p.1) p.2 else 0) - Es p.2) * Wu' p.1 p.2 +
         ((if p.1 ∈ Icc s₀ S then profEvalE ν (y.β p.1) p.2 else 0) *
          (if p.1 ∈ Icc s₀ S then profF ν (y.β p.1) p.2 else 0) - Es p.2 * fs p.2) * Wv' p.1 p.2) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, dVm, ite_eq_left ht]
      · have hWu0 : Wu' t x = 0 := by simp only [Wu', ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => ht h.1)]
        have hWv0 : Wv' t x = 0 := by simp only [Wv', ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => ht h.1)]
        have hDWv0 : dilOp (Wv' t) x = 0 := by
          rw [hDWv'_eq, ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => ht h.1), mul_zero]
        simp only [Function.uncurry, dVm, ite_eq_right ht, hWu0, hWv0, hDWv0, mul_zero, add_zero]
    rw [heq]
    exact ((hm_a_sub.comp measurable_fst).mul hDWv'_m).add
      (measurable_const.mul (((hm_Et.sub (hEs_c.measurable.comp measurable_snd)).mul hWu'_m).add
        (((hm_Et.mul hm_ft).sub ((hEs_c.mul hfs_c).measurable.comp measurable_snd)).mul hWv'_m)))
  -- Uniform polynomial envelope on `Icc s₀ S × [0, ∞)` for `(dUm, dVm)` (for `MemLp` & `AEStronglyMeasurable`)
  have hcΔ : ContinuousOn (fun t => deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) (Icc s₀ S) := by
    unfold deltaScale
    exact (M₀.continuous_eval.comp_continuousOn hca).mul
      (hctx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne')
  have hEF_s := hEF ν hν (y.β s) (hβ_EF s hs)
  have hcont_env : ContinuousOn (fun t =>
      ((|refA ν (y.β t) - as| + |refMu ν (y.β t) - μs| +
        (1 + ν⁻¹) * (Real.exp 10 * refP ν (y.β t) ^ 2 + Real.exp 10 * Ps ^ 2 +
          Real.exp 10 * refP ν (y.β t) ^ 2 * (2 * y.β t) + Real.exp 10 * Ps ^ 2 * (2 * y.β s))) *
        (N_in.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)))) (Icc s₀ S) := by
    refine (((((hca.sub continuousOn_const).abs.add (hcμ.sub continuousOn_const).abs).add
      (continuousOn_const.mul ((((continuousOn_const.mul (hcP.pow 2)).add continuousOn_const).add
        ((continuousOn_const.mul (hcP.pow 2)).mul (continuousOn_const.mul hctx.cont_β))).add continuousOn_const)))).mul
      (((N_in.continuous_eval.comp_continuousOn hca).mul hcP).mul hcΔ))
  obtain ⟨M_env, hM_env⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_env
  have hd_env : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |dUm t x| + |dVm t x| ≤ (max 0 M_env) * (1 + x) ^ 4 := fun t ht x hx => by
    have hEF_t := hEF ν hν (y.β t) (hβ_EF t ht)
    have hW_t := hW'_bds t ht
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))]
    have hΔt0 : 0 < deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) :=
      mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβt0 _)
    have h1x : 1 ≤ 1 + x := by linarith only [hx]
    have h1x_24 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
    have h1x_34 : (1 + x) ^ 3 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
    have hEt_le : |profEvalE ν (y.β t) x - Es x| ≤ Real.exp 10 * refP ν (y.β t) ^ 2 + Real.exp 10 * Ps ^ 2 := by
      have := abs_sub (profEvalE ν (y.β t) x) (Es x)
      rw [abs_of_pos (hEF_t.1 x hx).1, abs_of_pos (hEF_s.1 x hx).1] at this
      linarith only [this, (hEF_t.1 x hx).2, (hEF_s.1 x hx).2]
    have hEft_le : |profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x| ≤
        (Real.exp 10 * refP ν (y.β t) ^ 2 * (2 * y.β t) + Real.exp 10 * Ps ^ 2 * (2 * y.β s)) * (1 + x) := by
      have h1 := abs_sub (profEvalE ν (y.β t) x * profF ν (y.β t) x) (Es x * fs x)
      rw [abs_of_pos (mul_pos (hEF_t.1 x hx).1 (hEF_t.2 x hx).1), abs_of_pos (mul_pos (hEF_s.1 x hx).1 (hEF_s.2 x hx).1)] at h1
      have h2 := mul_le_mul (hEF_t.1 x hx).2 (hEF_t.2 x hx).2 (hEF_t.2 x hx).1.le (by positivity)
      have h3 := mul_le_mul (hEF_s.1 x hx).2 (hEF_s.2 x hx).2 (hEF_s.2 x hx).1.le (by positivity)
      linarith only [h1, h2, h3]
    set B := N_in.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)
    have hB_nn : 0 ≤ B := by dsimp only [B]; have := N_in.eval_nonneg hat0.le; positivity
    have hW_pt : |Wu' t x| + |Wv' t x| ≤ B * (1 + x) ^ 2 := hW_t.2.1 x hx
    have hDW_pt : |dilOp (Wu' t) x| + |dilOp (Wv' t) x| ≤ B * (1 + x) ^ 4 := hW_t.2.2.2 x hx
    set react : ℝ := (profEvalE ν (y.β t) x - Es x) * Wu' t x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * Wv' t x
    have hreact_le : |react| ≤ (Real.exp 10 * refP ν (y.β t) ^ 2 + Real.exp 10 * Ps ^ 2 +
        Real.exp 10 * refP ν (y.β t) ^ 2 * (2 * y.β t) + Real.exp 10 * Ps ^ 2 * (2 * y.β s)) * B * (1 + x) ^ 4 := by
      have htri := abs_add_le ((profEvalE ν (y.β t) x - Es x) * Wu' t x)
        ((profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * Wv' t x)
      rw [abs_mul, abs_mul] at htri
      have hWu_le : |Wu' t x| ≤ B * (1 + x) ^ 4 :=
        (by linarith only [hW_pt, abs_nonneg (Wv' t x)] : |Wu' t x| ≤ B * (1 + x) ^ 2).trans
          (mul_le_mul_of_nonneg_left h1x_24 hB_nn)
      have hWv_le : |Wv' t x| ≤ B * (1 + x) ^ 2 := by linarith only [hW_pt, abs_nonneg (Wu' t x)]
      have h1 := mul_le_mul hEt_le hWu_le (abs_nonneg (Wu' t x)) (by positivity)
      have h2 := mul_le_mul hEft_le hWv_le (abs_nonneg (Wv' t x)) (by positivity)
      have h2' : (Real.exp 10 * refP ν (y.β t) ^ 2 * (2 * y.β t) + Real.exp 10 * Ps ^ 2 * (2 * y.β s)) * (1 + x) *
          (B * (1 + x) ^ 2) ≤
          (Real.exp 10 * refP ν (y.β t) ^ 2 * (2 * y.β t) + Real.exp 10 * Ps ^ 2 * (2 * y.β s)) * B * (1 + x) ^ 4 := by
        have hrew : (1 + x) * (B * (1 + x) ^ 2) = B * (1 + x) ^ 3 := by ring
        rw [mul_assoc, hrew, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left h1x_34 (by positivity)
      linarith only [htri, h1, h2, h2']
    have hdU_le : |dUm t x| ≤ |refA ν (y.β t) - as| * |dilOp (Wu' t) x| + |refMu ν (y.β t) - μs| * |Wu' t x| + |react| := by
      dsimp only [dUm]; rw [ite_eq_left ht]
      have h1 := abs_sub ((refA ν (y.β t) - as) * dilOp (Wu' t) x + (refMu ν (y.β t) - μs) * Wu' t x) react
      have h2 := abs_add_le ((refA ν (y.β t) - as) * dilOp (Wu' t) x) ((refMu ν (y.β t) - μs) * Wu' t x)
      rw [abs_mul, abs_mul] at h2; linarith only [h1, h2]
    have hdV_le : |dVm t x| ≤ |refA ν (y.β t) - as| * |dilOp (Wv' t) x| + ν⁻¹ * |react| := by
      dsimp only [dVm]; rw [ite_eq_left ht]
      have h1 := abs_add_le ((refA ν (y.β t) - as) * dilOp (Wv' t) x) (ν⁻¹ * react)
      have hν0 : 0 < ν := by linarith only [PF.hν1]
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0)] at h1; exact h1
    have hM_t : (|refA ν (y.β t) - as| + |refMu ν (y.β t) - μs| +
        (1 + ν⁻¹) * (Real.exp 10 * refP ν (y.β t) ^ 2 + Real.exp 10 * Ps ^ 2 +
          Real.exp 10 * refP ν (y.β t) ^ 2 * (2 * y.β t) + Real.exp 10 * Ps ^ 2 * (2 * y.β s))) * B ≤ max 0 M_env := by
      have h1 := hM_env t ht; rw [Real.norm_eq_abs] at h1
      exact ((le_abs_self _).trans h1).trans (le_max_right 0 M_env)
    have hν0 : 0 < ν := by linarith only [PF.hν1]
    have hterm1 : |refA ν (y.β t) - as| * (|dilOp (Wu' t) x| + |dilOp (Wv' t) x|) ≤ |refA ν (y.β t) - as| * B * (1 + x) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hDW_pt (abs_nonneg (refA ν (y.β t) - as)); linarith only [this]
    have hterm2 : |refMu ν (y.β t) - μs| * |Wu' t x| ≤ |refMu ν (y.β t) - μs| * B * (1 + x) ^ 4 := by
      have hWu_le : |Wu' t x| ≤ B * (1 + x) ^ 4 :=
        (by linarith only [hW_pt, abs_nonneg (Wv' t x)] : |Wu' t x| ≤ B * (1 + x) ^ 2).trans
          (mul_le_mul_of_nonneg_left h1x_24 hB_nn)
      have := mul_le_mul_of_nonneg_left hWu_le (abs_nonneg (refMu ν (y.β t) - μs)); linarith only [this]
    have hterm3 : (1 + ν⁻¹) * |react| ≤ (1 + ν⁻¹) * (Real.exp 10 * refP ν (y.β t) ^ 2 + Real.exp 10 * Ps ^ 2 +
        Real.exp 10 * refP ν (y.β t) ^ 2 * (2 * y.β t) + Real.exp 10 * Ps ^ 2 * (2 * y.β s)) * B * (1 + x) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hreact_le (show 0 ≤ 1 + ν⁻¹ by positivity); linarith only [this]
    have hmul_M := mul_le_mul_of_nonneg_right hM_t (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 4)
    linarith only [hdU_le, hdV_le, hterm1, hterm2, hterm3, hmul_M]
  -- Exact identity on `Icc s₀ S`: `fC1 t = ((κ⁻¹ * (Js / Jt) : ℝ) : ℂ) • outOf t`
  have hfa_eq : ∀ t ∈ Icc s₀ S,
      (if ht : βmin ≤ y.β t then
        let at' := refA ν (y.β t); let μt := refMu ν (y.β t); let Et := profEvalE ν (y.β t); let ft := profF ν (y.β t)
        let barWu := fun z => (y.state t).filtWu PF ρ χ F T ht z / y.factorJ ν ρ s₀ t
        let barWv := fun z => (y.state t).filtWv PF ρ χ F T ht z / y.factorJ ν ρ s₀ t
        let dU := fun x => (at' - as) * dilOp barWu x + (μt - μs) * barWu x -
          ((Et x - Es x) * barWu x + (Et x * ft x - Es x * fs x) * barWv x)
        let dV := fun x => (at' - as) * dilOp barWv x +
          ν⁻¹ * ((Et x - Es x) * barWu x + (Et x * ft x - Es x * fs x) * barWv x)
        ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (dU x : ℂ)), R10.toLpOU as (fun x => (dV x : ℂ))), 0)
      else 0) =
      (((κ⁻¹ * (Js / y.factorJ ν ρ s₀ t) : ℝ)) : ℂ) • outOf t := fun t ht => by
    have hβt := hβ_min t ht
    rw [dite_eq_left hβt]
    set Jt := y.factorJ ν ρ s₀ t
    have hJt0 : 0 < Jt := Real.exp_pos _
    have hdUm_mem : MemLp (fun x => (dUm t x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := max 0 M_env) has0 4
        (hdUm_m.comp (measurable_const.prodMk measurable_id))
        fun x hx => by linarith only [hd_env t ht x hx, abs_nonneg (dVm t x)]
    have hdVm_mem : MemLp (fun x => (dVm t x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := max 0 M_env) has0 4
        (hdVm_m.comp (measurable_const.prodMk measurable_id))
        fun x hx => by linarith only [hd_env t ht x hx, abs_nonneg (dUm t x)]
    have hU_congr : ∀ x > 0,
        ((((refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWu PF ρ χ F T hβt z / Jt) x +
          (refMu ν (y.β t) - μs) * ((y.state t).filtWu PF ρ χ F T hβt x / Jt) -
          ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / Jt) +
            (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / Jt))) : ℝ) : ℂ) =
        (((κ⁻¹ / Jt : ℝ)) : ℂ) * (dUm t x : ℂ) := fun x hx => by
      have hWu_x : Wu' t x = κ * (y.state t).filtWu PF ρ χ F T hβt x := by
        simp only [Wu', ite_eq_left (And.intro ht hx), dite_eq_left hβt]
      have hWv_x : Wv' t x = κ * (y.state t).filtWv PF ρ χ F T hβt x := by
        simp only [Wv', ite_eq_left (And.intro ht hx), dite_eq_left hβt]
      have hDWu_x : dilOp (Wu' t) x = κ * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x := by
        rw [hDWu'_eq, ite_eq_left (And.intro ht hx), dite_eq_left hβt]
      rw [dilOp_div_const]
      dsimp only [dUm]; rw [ite_eq_left ht, hWu_x, hWv_x, hDWu_x]
      rw [← Complex.ofReal_mul]; refine congrArg Complex.ofReal ?_
      field_simp [hκ_pos.ne', hJt0.ne']
    have hV_congr : ∀ x > 0,
        ((((refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWv PF ρ χ F T hβt z / Jt) x +
          ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / Jt) +
            (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / Jt))) : ℝ) : ℂ) =
        (((κ⁻¹ / Jt : ℝ)) : ℂ) * (dVm t x : ℂ) := fun x hx => by
      have hWu_x : Wu' t x = κ * (y.state t).filtWu PF ρ χ F T hβt x := by
        simp only [Wu', ite_eq_left (And.intro ht hx), dite_eq_left hβt]
      have hWv_x : Wv' t x = κ * (y.state t).filtWv PF ρ χ F T hβt x := by
        simp only [Wv', ite_eq_left (And.intro ht hx), dite_eq_left hβt]
      have hDWv_x : dilOp (Wv' t) x = κ * dilOp ((y.state t).filtWv PF ρ χ F T hβt) x := by
        rw [hDWv'_eq, ite_eq_left (And.intro ht hx), dite_eq_left hβt]
      rw [dilOp_div_const]
      dsimp only [dVm]; rw [ite_eq_left ht, hWu_x, hWv_x, hDWv_x]
      rw [← Complex.ofReal_mul]; refine congrArg Complex.ofReal ?_
      field_simp [hκ_pos.ne', hJt0.ne']
    have hdUm_eq : ∀ x > 0, (dUm t x : ℂ) =
        ((((refA ν (y.β t) - as) * dilOp (Wu' t) x + (refMu ν (y.β t) - μs) * Wu' t x -
          ((profEvalE ν (y.β t) x - Es x) * Wu' t x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * Wv' t x)) : ℝ) : ℂ) :=
      fun x _ => by dsimp only [dUm]; rw [ite_eq_left ht]
    have hdVm_eq : ∀ x > 0, (dVm t x : ℂ) =
        ((((refA ν (y.β t) - as) * dilOp (Wv' t) x +
          ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * Wu' t x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * Wv' t x)) : ℝ) : ℂ) :=
      fun x _ => by dsimp only [dVm]; rw [ite_eq_left ht]
    set src_out : H2Space as :=
      (R10.toLpOU as (fun x => ((((refA ν (y.β t) - as) * dilOp (Wu' t) x + (refMu ν (y.β t) - μs) * Wu' t x -
          ((profEvalE ν (y.β t) x - Es x) * Wu' t x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * Wv' t x)) : ℝ) : ℂ)),
       R10.toLpOU as (fun x => ((((refA ν (y.β t) - as) * dilOp (Wv' t) x +
          ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * Wu' t x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * Wv' t x)) : ℝ) : ℂ)))
    have hsrc_eq : ((R10.toLpOU as (fun x => ((((refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWu PF ρ χ F T hβt z / Jt) x +
          (refMu ν (y.β t) - μs) * ((y.state t).filtWu PF ρ χ F T hβt x / Jt) -
          ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / Jt) +
            (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / Jt))) : ℝ) : ℂ)),
        R10.toLpOU as (fun x => ((((refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWv PF ρ χ F T hβt z / Jt) x +
          ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / Jt) +
            (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / Jt))) : ℝ) : ℂ))) : H2Space as) =
        (((κ⁻¹ / Jt : ℝ)) : ℂ) • src_out := by
      refine Prod.ext ?_ ?_
      · show R10.toLpOU as _ = (((κ⁻¹ / Jt : ℝ)) : ℂ) • src_out.1
        rw [toLpOU_congr_pos hU_congr, toLpOU_smul_of_memLp _ hdUm_mem, toLpOU_congr_pos hdUm_eq]
      · show R10.toLpOU as _ = (((κ⁻¹ / Jt : ℝ)) : ℂ) • src_out.2
        rw [toLpOU_congr_pos hV_congr, toLpOU_smul_of_memLp _ hdVm_mem, toLpOU_congr_pos hdVm_eq]
    have hpair_sm : ((((κ⁻¹ / Jt : ℝ)) : ℂ) • src_out, (0 : ℂ)) = (((κ⁻¹ / Jt : ℝ)) : ℂ) • (src_out, (0 : ℂ)) := by
      ext <;> simp
    change ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t) (_, (0 : ℂ)) =
      (((κ⁻¹ * (Js / Jt) : ℝ)) : ℂ) • Ss.splitKernel (s - t) (src_out, (0 : ℂ))
    rw [hsrc_eq, hpair_sm, splitKernel_smul, smul_smul, ← Complex.ofReal_mul]
    congr 2; ring
  -- `AEStronglyMeasurable` of `fC1`, `augYNorm (fC1)`, and `‖(fC1).1‖`
  have hsrc_m : AEStronglyMeasurable (fun t =>
      ((R10.toLpOU as (fun x => (dUm t x : ℂ)), R10.toLpOU as (fun x => (dVm t x : ℂ))) : H2Space as))
      (volume.restrict (Icc s₀ S)) :=
    aestronglyMeasurable_toLpOU_pair_of_joint (s₀ := s₀) (S := S) (M := max 0 M_env) has0 4 hdUm_m hdVm_m hd_env
  have hout_m : AEStronglyMeasurable outOf (volume.restrict (Icc s₀ S)) := by
    have hsk := aestronglyMeasurable_splitKernel_of Ss s measurableSet_Icc
      (hsrc_m.prodMk (aestronglyMeasurable_const (b := (0 : ℂ))))
    refine hsk.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hU_e : ∀ x > 0, (dUm t x : ℂ) =
        ((((refA ν (y.β t) - as) * dilOp (Wu' t) x + (refMu ν (y.β t) - μs) * Wu' t x -
          ((profEvalE ν (y.β t) x - Es x) * Wu' t x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * Wv' t x)) : ℝ) : ℂ) :=
      fun x _ => by dsimp only [dUm]; rw [ite_eq_left ht]
    have hV_e : ∀ x > 0, (dVm t x : ℂ) =
        ((((refA ν (y.β t) - as) * dilOp (Wv' t) x +
          ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * Wu' t x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * Wv' t x)) : ℝ) : ℂ) :=
      fun x _ => by dsimp only [dVm]; rw [ite_eq_left ht]
    dsimp only [outOf]; rw [toLpOU_congr_pos hU_e, toLpOU_congr_pos hV_e]
  have hsc_m : AEStronglyMeasurable (fun t => (((κ⁻¹ * (Js / y.factorJ ν ρ s₀ t) : ℝ)) : ℂ))
      (volume.restrict (Icc s₀ S)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((continuousOn_const.mul (continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne')).aestronglyMeasurable measurableSet_Icc)
  let fC1 : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let at' := refA ν (y.β t); let μt := refMu ν (y.β t); let Et := profEvalE ν (y.β t); let ft := profF ν (y.β t)
      let barWu := fun z => (y.state t).filtWu PF ρ χ F T ht z / y.factorJ ν ρ s₀ t
      let barWv := fun z => (y.state t).filtWv PF ρ χ F T ht z / y.factorJ ν ρ s₀ t
      let dU := fun x => (at' - as) * dilOp barWu x + (μt - μs) * barWu x -
        ((Et x - Es x) * barWu x + (Et x * ft x - Es x * fs x) * barWv x)
      let dV := fun x => (at' - as) * dilOp barWv x +
        ν⁻¹ * ((Et x - Es x) * barWu x + (Et x * ft x - Es x * fs x) * barWv x)
      ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t)
        ((R10.toLpOU as (fun x => (dU x : ℂ)), R10.toLpOU as (fun x => (dV x : ℂ))), 0)
    else 0
  have hf_m : AEStronglyMeasurable fC1 (volume.restrict (Icc s₀ S)) :=
    (hsc_m.smul hout_m).congr (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact (hfa_eq t ht).symm)
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
  have hf_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (fC1 t).1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
    dsimp only [fC1]; rw [hfa_eq t ht]
    exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
  have hf_Y_m := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
    (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hf_m hf_dom_ae
  have hf_X_m : AEStronglyMeasurable (fun t => ‖(fC1 t).1‖) (volume.restrict (Icc s₀ S)) :=
    (continuous_fst.comp_aestronglyMeasurable hf_m).norm
  -- Pointwise domination by `κ⁻¹ * exp (σ_d * as * |s - t|) * outOf`
  have hpt_Y : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
      Ss.augYNorm C.M (fC1 t) ≤ κ⁻¹ * (Real.exp (σ_d * as * |s - t|) * Ss.augYNorm C.M (outOf t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
    dsimp only [fC1]; rw [hfa_eq t ht]
    have hd : R10.pairFormDomain Ds.ha (outOf t).1 := splitKernel_mem_pairFormDomain Ss hPhi_dom hne _
    have hsc := augYNorm_smul_le_of Ss C.M (((κ⁻¹ * (Js / y.factorJ ν ρ s₀ t) : ℝ)) : ℂ) hd
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr hκ_pos) (hJ_s t ht).1)] at hsc
    refine hsc.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hJ_s t ht).2.1 (augYNorm_nonneg_of Ss C.M _)) (inv_pos.mpr hκ_pos).le
  have hpt_X : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
      ‖(fC1 t).1‖ ≤ κ⁻¹ * (Real.exp (σ_d * as * |s - t|) * ‖(outOf t).1‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    dsimp only [fC1]; rw [hfa_eq t ht, Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (inv_pos.mpr hκ_pos) (hJ_s t ht).1), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hJ_s t ht).2.1 (norm_nonneg _)) (inv_pos.mpr hκ_pos).le
  have hdomY_int : IntegrableOn (fun t => κ⁻¹ * (Real.exp (σ_d * as * |s - t|) * Ss.augYNorm C.M (outOf t))) (Icc s₀ S) :=
    hdiff_res.1.const_mul κ⁻¹
  have hdomX_int : IntegrableOn (fun t => κ⁻¹ * (Real.exp (σ_d * as * |s - t|) * ‖(outOf t).1‖)) (Icc s₀ S) :=
    hdiff_res.2.1.const_mul κ⁻¹
  have hY_int : IntegrableOn (fun t => Ss.augYNorm C.M (fC1 t)) (Icc s₀ S) :=
    hdomY_int.mono' hf_Y_m (hpt_Y.mono fun t ht => by rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact ht)
  have hX_int : IntegrableOn (fun t => ‖(fC1 t).1‖) (Icc s₀ S) :=
    hdomX_int.mono' hf_X_m (hpt_X.mono fun t ht => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ht)
  have hf_int := integrableOn_augSpace_of_augYNorm_and_fst Ss C.M hf_m hY_int hX_int
  -- Final integral comparison to `Nfin.eval as * thetaCore * tp.frakC as * Δs`
  have hκ_inv : κ⁻¹ = 2 + 324 * K := inv_inv _
  have hNfin_eq : Nfin.eval as = (2 + 324 * K) * Nq0.eval as := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
  have hθ_ge : Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ) ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_P_neg_p_add_mu_P_2_sub_p (M₀ := M₀) (H' := H') (ys := y.state s)
      has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hfc1 : 1 ≤ tp.frakC as := (frakC_bounds tp has0.le).1
  have hNq0_nn := Nq0.eval_nonneg has0.le
  have hμs_nn : 0 ≤ μs := hFs.2.2.2.2.2.2.2.1.le
  have hPsum_nn : 0 ≤ Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ) :=
    add_nonneg (Real.rpow_nonneg hPs0.le _) (mul_nonneg hμs_nn (Real.rpow_nonneg hPs0.le _))
  refine ⟨hf_int, hY_int, hX_int, ?_, ?_⟩
  · have hI1 := integral_mono_ae hY_int hdomY_int hpt_Y
    rw [integral_const_mul] at hI1
    have hI := hI1.trans (mul_le_mul_of_nonneg_left hdiff_res.2.2.1 (inv_pos.mpr hκ_pos).le)
    rw [hκ_inv] at hI
    have hdiv_le : Nq0.eval as * Δs / as ≤ Nq0.eval as * Δs :=
      div_le_self (mul_nonneg hNq0_nn hΔs0.le) has1
    have h1 : (2 + 324 * K) * (Nq0.eval as * Δs / as * (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ))) ≤
        Nfin.eval as * (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) * Δs := by
      rw [hNfin_eq]
      have hA := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv_le hPsum_nn) (show 0 ≤ 2 + 324 * K by positivity)
      linarith only [hA]
    have h2 : Nfin.eval as * (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) * Δs ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
      have hA := mul_le_mul_of_nonneg_left hθ_ge (Nfin.eval_nonneg has0.le)
      have hB := le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1
      exact mul_le_mul_of_nonneg_right (hA.trans hB) hΔs0.le
    exact hI.trans (h1.trans h2)
  · have hI1 := integral_mono_ae hX_int hdomX_int hpt_X
    rw [integral_const_mul] at hI1
    have hI := hI1.trans (mul_le_mul_of_nonneg_left hdiff_res.2.2.2 (inv_pos.mpr hκ_pos).le)
    rw [hκ_inv] at hI
    have hdiv_le : Nq0.eval as * Δs / as ≤ Nq0.eval as * Δs :=
      div_le_self (mul_nonneg hNq0_nn hΔs0.le) has1
    have hP1 : Ps ^ (1 - pExp ρ) + μs * Ps ^ (2 - pExp ρ) ≤ Ps * (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) := by
      have hpow : Ps ^ (1 - pExp ρ) = Ps * Ps ^ (-pExp ρ) := by
        rw [show (1 - pExp ρ : ℝ) = 1 + (-pExp ρ) by ring, Real.rpow_add hPs0, Real.rpow_one]
      rw [hpow, mul_add]
      have hle : μs * Ps ^ (2 - pExp ρ) ≤ Ps * (μs * Ps ^ (2 - pExp ρ)) :=
        le_mul_of_one_le_left (mul_nonneg hμs_nn (Real.rpow_nonneg hPs0.le _)) hPs1
      linarith only [hle]
    have h1 : (2 + 324 * K) * (Nq0.eval as * Δs / as * (Ps ^ (1 - pExp ρ) + μs * Ps ^ (2 - pExp ρ))) ≤
        Nfin.eval as * (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) * Ps * Δs := by
      rw [hNfin_eq]
      have hA := mul_le_mul hdiv_le hP1
        (add_nonneg (Real.rpow_nonneg hPs0.le _) (mul_nonneg hμs_nn (Real.rpow_nonneg hPs0.le _)))
        (mul_nonneg hNq0_nn hΔs0.le)
      have hB := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 + 324 * K by positivity)
      linarith only [hB]
    have h2 : Nfin.eval as * (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) * Ps * Δs ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
      have hA := mul_le_mul_of_nonneg_left hθ_ge (Nfin.eval_nonneg has0.le)
      have hB := le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA.trans hB) hPs0.le) hΔs0.le
    exact hI.trans (h1.trans h2)

/-! ### 3. Row C2 (`k̄_t (2 a_t F_t + 2 μ_t F_t^0 - 2 a_s F_s - 2 μ_s F_s^0)`) -/

set_option maxHeartbeats 1600000 in
/-- **Row C2 (`k̄_t (2 a_t F_t + 2 μ_t F_t^0 - 2 a_s F_s - 2 μ_s F_s^0)`)**:
`nearSet` via `Need.artificialv4_opnorm_kernel` (`q = 1`) + `Need.interior_parts34` part (2);
`farSet` split into `t`-part (via `prepared_row_with_proj_bound` raw `.1`, `c = 1, J' = 6`) and
`s`-part (via `Need.artificialv4_opnorm_kernel` `q = 0` + `slowPath_far_absorption_const`). -/
theorem interior_row_C2 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let μs := ys.mu ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let fC2 := rawRowKernel PF ρ y s₀ s hβs
            (fun t x => y.k t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x -
              2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x))
            (fun t x => y.k t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x))
          IntegrableOn fC2 (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (fC2 t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(fC2 t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (fC2 t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(fC2 t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  obtain ⟨σop, βop, NqOp, hσop_pos, hβop_min, hop⟩ := hOp
  have hcols' := hcols; obtain ⟨Ncol, βcol, _, hcol⟩ := hcols'
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, _, _, h34_g, h34_c2, _, _, _⟩ := hP34'
  obtain ⟨Nprof, βp32, _, hp32⟩ := fimiv7_P32_profiles_proved PF.hν1 PF.hν2 C
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨Cnear, _, βsp0, hCnear1, _, _, hsp0⟩ := chart_speed_two_sided_of_gauge (ρ := ρ) PF.hν1 PF.hν2 C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨Cv, βsp, hCv_pos, _, hsp⟩ := isSlowPathOnPow_exp PF.hν1 PF.hν2 hρ C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βJ, _, hJ⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng (show 0 < σop / 2 by positivity)
  obtain ⟨C_J, hCJ_pos, hAbs_J⟩ := Dyn.V.slowPath_far_absorption_const (p := pExp ρ)
    (k := (Ng.deg : ℝ) + 4) (Cv := Cv) (η := σop / 2) (D := 0) (d := (tp.K.deg : ℝ)) (J' := 6)
    (by linarith only [hp1]) (by positivity) hCv_pos (by positivity) le_rfl (Nat.cast_nonneg _) (by norm_num)
  obtain ⟨NrpP2, βrpP2, _, hrpP2⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 2
  obtain ⟨NrpΔ, βrpΔ, _, hrpΔ⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (1 - pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  -- Global `t`-part prepared + envelope bound for `prepared_row_with_proj_bound` (`c = 1, Mexp = 0, J' = 6, m = 2`)
  let N_t : PosPoly := ((PosPoly.const 4 (by norm_num)).mul (posOneAdd.mul tp.K)).mul ((N34.add Nprof).add Ncol) |>.mul NrpP2
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_t
    1 0 6 2 le_rfl (by norm_num)
  -- Near-set `|y.k t| ≤ NK_near(as) * Δs`
  set CΔ : ℝ := Real.exp (|1 - pExp ρ| / 2) * (M₀.coeff 0)⁻¹
  have hCΔ_pos : 0 < CΔ := by have := M₀.pos_zero; positivity
  let NΔ_near : PosPoly := ((PosPoly.const (CΔ * (2 : ℝ) ^ (M₀.deg + NrpΔ.deg)) (by positivity)).mul (M₀.mul (NrpΔ.mul NrpΔ)))
  let NK_near : PosPoly := ((PosPoly.const ((2 : ℝ) ^ tp.K.deg) (by positivity)).mul tp.K).mul NΔ_near
  -- Global constant `CK` for `|y.k t| ≤ CK * (1 + max as at') ^ tp.K.deg`
  set CK : ℝ := (∑ j ∈ Finset.range (tp.K.deg + 1), tp.K.coeff j) + 1
  have hCK_pos : 0 < CK := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (tp.K.deg + 1), tp.K.coeff j := Finset.sum_nonneg fun j _ => tp.K.nonneg j
    linarith only [hnn]
  -- Final `PosPoly`
  let N_s : PosPoly := (PosPoly.const 4 (by norm_num)).mul (posOneAdd.mul (N34.add Nprof))
  let Nnear_tot : PosPoly := ((PosPoly.const (8 * Cnear) (by positivity)).mul (NK_near.mul N34)).mul (NqOp 1)
  let Nfar_t : PosPoly := (Nout.mul NrpP2).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero))
  let Nfar_s : PosPoly := ((PosPoly.const (CK * C_J * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity)).mul (N_s.mul (NqOp 0)))
  let Nfin : PosPoly := Nnear_tot.add (Nfar_t.add Nfar_s)
  set βstar : ℝ := max (max (max (max βop βcol) (max β34 βp32)) (max (max βreg βsc) (max βsp0 βsp)))
    (max (max (max βJ βrpP2) (max βrpΔ βF)) (max (max βC βpr) 16))
  have hβstar_min : βmin ≤ βstar :=
    hβop_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set μs := refMu ν (y.β s)
  set Δs := deltaScale M₀ ρ as (y.β s); set Js := y.factorJ ν ρ s₀ s
  set Ds := PF.coupled (y.β s) hβs; set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has1 : 1 ≤ as := by linarith only [has50]
  have has0 : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
    hH1 hH2 hH3 hTube
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hsp0_all := hsp0 y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hpath1 := hsp 0 y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hJ_s := hJ y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 s hs
  obtain ⟨kY, kX, hk_nn, hk_mom, hk_op⟩ := hop (y.β s) hβs
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
  -- Helper: `cutPoint` nonnegativity for any `t ∈ Icc s₀ S`
  have hcut_nn : ∀ t ∈ Icc s₀ S, 0 ≤ cutPoint C.Kin (refP ν (y.β t)) ∧ 0 ≤ cutPoint C.Kout (refP ν (y.β t)) := fun t ht => by
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hPt8 : 10 ^ 8 ≤ refP ν (y.β t) := hFt.2.2.2.1
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [hPt8]
    have hlogP8 : 8 ≤ Real.log (refP ν (y.β t)) := by
      have h1' : Real.exp 8 ≤ refP ν (y.β t) := by
        have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
        have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
      have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
    have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
    have hKout1 : 1 ≤ C.Kout := hKin1.trans C.Kin_le_Kout
    constructor
    · unfold cutPoint
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log (refP ν (y.β t)) - innerC0) hPt0.le]
    · unfold cutPoint
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKout1, hlogP8] : 0 ≤ C.Kout * Real.log (refP ν (y.β t)) - innerC0) hPt0.le]
  -- Helper: continuous `a, μ, J` on `Icc s₀ S`
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ :=
      hC (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
    refine chartPathCtx_continuousOn_eps hctx.toChartPathCtx (fun β hβ' => ?_) (fun t ht =>
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hm_a : Measurable (fun t => if t ∈ Icc s₀ S then refA ν (y.β t) else 0) := by
    have h1 : Measurable ((Icc s₀ S).piecewise (fun t => refA ν (y.β t)) (fun _ => 0)) :=
      hca.measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : (Icc s₀ S).piecewise (fun t => refA ν (y.β t)) (fun _ => 0) = fun t => if t ∈ Icc s₀ S then refA ν (y.β t) else 0 := by
      ext t; by_cases ht : t ∈ Icc s₀ S
      · simp only [Set.piecewise_eq_of_mem _ _ _ ht, ite_eq_left ht]
      · simp only [Set.piecewise_eq_of_notMem _ _ _ ht, ite_eq_right ht]
    exact heq ▸ h1
  -- Split into `t`-part `(Gu_t, Gv_t)` and `s`-part `(Gu_s, Gv_s)`
  let Gu_t : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then y.k t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x) else 0
  let Gv_t : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then y.k t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x) else 0
  have hGu_t_m : Measurable (Function.uncurry Gu_t) := by
    have heq : Function.uncurry Gu_t = fun p => (if p.1 ∈ Icc s₀ S then y.k p.1 else 0) *
        (2 * (if p.1 ∈ Icc s₀ S then refA ν (y.β p.1) else 0) * (if p.1 ∈ Icc s₀ S then refFaU ν (y.β p.1) p.2 else 0) +
         2 * (if p.1 ∈ Icc s₀ S then refMu ν (y.β p.1) else 0) * (if p.1 ∈ Icc s₀ S then refF0U ν (y.β p.1) p.2 else 0)) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gu_t, ite_eq_left ht]
      · simp only [Function.uncurry, Gu_t, ite_eq_right ht, zero_mul]
    rw [heq]
    exact (hreg_all.hm_k.comp measurable_fst).mul
      (((measurable_const.mul (hm_a.comp measurable_fst)).mul hreg_all.hm_FaU).add
        ((measurable_const.mul (hreg_all.hm_μ.comp measurable_fst)).mul hreg_all.hm_F0U))
  have hGv_t_m : Measurable (Function.uncurry Gv_t) := by
    have heq : Function.uncurry Gv_t = fun p => (if p.1 ∈ Icc s₀ S then y.k p.1 else 0) *
        (2 * (if p.1 ∈ Icc s₀ S then refA ν (y.β p.1) else 0) * (if p.1 ∈ Icc s₀ S then refFaV ν (y.β p.1) p.2 else 0)) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gv_t, ite_eq_left ht]
      · simp only [Function.uncurry, Gv_t, ite_eq_right ht, zero_mul]
    rw [heq]
    exact (hreg_all.hm_k.comp measurable_fst).mul ((measurable_const.mul (hm_a.comp measurable_fst)).mul hreg_all.hm_FaV)
  -- Prepared & envelope bounds for `(Gu_t, Gv_t)` (and `v_s` at `t = s`)
  have hgt_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t); let μt := refMu ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin
        (fun x => 2 * at' * refFaU ν (y.β t) x + 2 * μt * refF0U ν (y.β t) x)
        (fun x => 2 * at' * refFaV ν (y.β t) x) ≤ N_s.eval at' * Pt ^ 2 ∧
      (∀ x ≥ 0, |2 * at' * refFaU ν (y.β t) x + 2 * μt * refF0U ν (y.β t) x| + |2 * at' * refFaV ν (y.β t) x| ≤
        (2 * (1 + at') * (Ncol.eval at' + Nprof.eval at')) * Pt ^ 2 * (1 + x) ^ 2) := fun t ht => by
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set μt := refMu ν (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt1 : 1 ≤ Pt := by linarith only [hPt8]
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hμt_nn : 0 ≤ μt := hFt.2.2.2.2.2.2.2.1.le
    have hμt_le1 : μt ≤ 1 := (hsc_all t ht).2.2.2.1.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]) (by linarith only [hp1]))
    have hcol_t := (hcol (y.β t) hβt ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))).2.1
    have hg_t := h34_g (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
    have hp32_t := hp32 (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))) 0 (by simp)
    have hFaU_m : Measurable (refFaU ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refFaU ν (y.β t) x else 0) = refFaU ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ (hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id))
    have hFaV_m' : Measurable (refFaV ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refFaV ν (y.β t) x else 0) = refFaV ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ (hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id))
    have hF0U_m : Measurable (refF0U ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refF0U ν (y.β t) x else 0) = refF0U ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ (hreg_all.hm_F0U.comp (measurable_const.prodMk measurable_id))
    have hpt1 : ∀ x ≥ 0, |2 * at' * refFaU ν (y.β t) x| + |2 * at' * refFaV ν (y.β t) x| ≤
        2 * at' * Ncol.eval at' * Pt ^ 2 * (1 + x) ^ 2 := fun x hx => by
      rw [abs_mul (2 * at'), abs_mul (2 * at'), abs_of_pos (mul_pos two_pos hat0), ← mul_add]
      have h1 := hcol_t x hx
      have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      have hP12 : Pt ≤ Pt ^ 2 := by nlinarith only [hPt1]
      have hA : Ncol.eval at' * Pt * (1 + x) ≤ Ncol.eval at' * Pt ^ 2 * (1 + x) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hP12 (Ncol.eval_nonneg hat0.le)) h1x (by linarith only [hx])
          (mul_nonneg (Ncol.eval_nonneg hat0.le) (sq_nonneg Pt))
      have hB := mul_le_mul_of_nonneg_left (h1.trans hA) (by positivity : 0 ≤ 2 * at')
      linarith only [hB]
    have hpt2 : ∀ x ≥ 0, |2 * μt * refF0U ν (y.β t) x| + |(0 : ℝ)| ≤
        2 * Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := fun x hx => by
      rw [abs_zero, add_zero, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hμt_nn)]
      have h1 : |refF0U ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
        have := hp32_t.2 x hx
        linarith only [this, abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
          abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
      have h2 := mul_le_mul (show 2 * μt ≤ 2 by linarith only [hμt_le1]) h1 (abs_nonneg _) zero_le_two
      linarith only [h2]
    constructor
    · have hmem1U : MemLp (fun x => ((2 * at' * refFaU ν (y.β t) x : ℝ) : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := 2 * at' * Ncol.eval at' * Pt ^ 2) hat0 2 (measurable_const.mul hFaU_m)
          fun x hx => by linarith only [hpt1 x hx, abs_nonneg (2 * at' * refFaV ν (y.β t) x)]
      have hmem1V : MemLp (fun x => ((2 * at' * refFaV ν (y.β t) x : ℝ) : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := 2 * at' * Ncol.eval at' * Pt ^ 2) hat0 2 (measurable_const.mul hFaV_m')
          fun x hx => by linarith only [hpt1 x hx, abs_nonneg (2 * at' * refFaU ν (y.β t) x)]
      have hmem2U : MemLp (fun x => ((2 * μt * refF0U ν (y.β t) x : ℝ) : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := 2 * Nprof.eval at' * Pt ^ 2) hat0 2 (measurable_const.mul hF0U_m)
          fun x hx => by have h := hpt2 x hx; rw [abs_zero, add_zero] at h; exact h
      have hmem2V : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := 0) hat0 0 measurable_const fun _ _ => by simp
      have hfin1 : IsPrepFinite Pt C.Jsp C.Kin (fun x => 2 * at' * refFaU ν (y.β t) x) (fun x => 2 * at' * refFaV ν (y.β t) x) :=
        isPrepFinite_of_poly_bound (k := 2) (by have := Ncol.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) (hcut_nn t ht).1 hpt1
      have hfin2 : IsPrepFinite Pt C.Jsp C.Kin (fun x => 2 * μt * refF0U ν (y.β t) x) (fun _ => 0) :=
        isPrepFinite_of_poly_bound (k := 2) (by have := Nprof.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) (hcut_nn t ht).1 hpt2
      have hfin_Fa : IsPrepFinite Pt C.Jsp C.Kin (fun x => refFaU ν (y.β t) x / Pt ^ 2) (fun x => refFaV ν (y.β t) x / Pt ^ 2) :=
        isPrepFinite_of_poly_bound (k := 1) (Ncol.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) (hcut_nn t ht).1
          fun x hx => by
            rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hPt0), ← add_div, pow_one]
            refine (div_le_div_of_nonneg_right (hcol_t x hx) (sq_nonneg Pt)).trans ?_
            have hP12 : Pt ≤ Pt ^ 2 := by nlinarith only [hPt1]
            rw [div_le_iff₀ (sq_pos_of_pos hPt0)]
            have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP12 (Ncol.eval_nonneg hat0.le)) (by linarith only [hx] : 0 ≤ 1 + x)
            linarith only [hA]
      have hfin_F0 : IsPrepFinite Pt C.Jsp C.Kin (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (fun _ => 0) :=
        isPrepFinite_of_poly_bound (M := Nprof.eval at' * Pt ^ 2) (k := 2) (by have := Nprof.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) (hcut_nn t ht).1
          fun x hx => by
            rw [abs_zero, add_zero, abs_div, abs_of_pos (Real.rpow_pos_of_pos hPt0 _)]
            have h1 : |refF0U ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
              have := hp32_t.2 x hx
              linarith only [this, abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
                abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
            have hP_ge : 1 ≤ Pt ^ (3 / 2 : ℝ) := Real.one_le_rpow hPt1 (by norm_num)
            exact (div_le_div_of_nonneg_right h1 (Real.rpow_pos_of_pos hPt0 _).le).trans
              (div_le_self (by have := Nprof.eval_nonneg hat0.le; positivity) hP_ge)
      have hp1 : prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => 2 * at' * refFaU ν (y.β t) x) (fun x => 2 * at' * refFaV ν (y.β t) x) ≤
          2 * at' * N34.eval at' * Pt ^ 2 := by
        have hrewU : (fun x => 2 * at' * refFaU ν (y.β t) x) = fun x => (2 * at' * Pt ^ 2) * (refFaU ν (y.β t) x / Pt ^ 2) := by
          funext x; field_simp [hPt0.ne']
        have hrewV : (fun x => 2 * at' * refFaV ν (y.β t) x) = fun x => (2 * at' * Pt ^ 2) * (refFaV ν (y.β t) x / Pt ^ 2) := by
          funext x; field_simp [hPt0.ne']
        rw [hrewU, hrewV]
        have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := 2 * at' * Pt ^ 2) hPt0.le (hcut_nn t ht).1 hfin_Fa
        rw [abs_of_pos (by positivity)] at hsm
        exact hsm.trans ((mul_le_mul_of_nonneg_left hg_t.1 (by positivity)).trans_eq (by ring))
      have hp2 : prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => 2 * μt * refF0U ν (y.β t) x) (fun _ => 0) ≤
          2 * Nprof.eval at' * Pt ^ 2 := by
        have hrewU : (fun x => 2 * μt * refF0U ν (y.β t) x) = fun x => (2 * μt * Pt ^ (3 / 2 : ℝ)) * (refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) := by
          funext x; field_simp [(Real.rpow_pos_of_pos hPt0 (3 / 2 : ℝ)).ne']
        have hrewV : (fun _ : ℝ => (0 : ℝ)) = fun _ => (2 * μt * Pt ^ (3 / 2 : ℝ)) * (0 : ℝ) := by funext _; ring
        rw [hrewU]; conv_lhs => arg 7; rw [hrewV]
        have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := 2 * μt * Pt ^ (3 / 2 : ℝ)) hPt0.le (hcut_nn t ht).1 hfin_F0
        rw [abs_of_nonneg (by positivity)] at hsm
        have hF0_le : prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (fun _ => 0) ≤ Nprof.eval at' := by
          have h1 := hp32_t.1
          linarith only [h1, prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le (hcut_nn t ht).1
              (fun x => refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (fun x => refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ)),
            prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le (hcut_nn t ht).1
              (fun _ => 0) (fun x => (profW ν (y.β t) x - (calW (y.β t) + 2 * 0)) / Pt ^ (3 / 2 : ℝ))]
        have hP32_2 : Pt ^ (3 / 2 : ℝ) ≤ Pt ^ 2 := by
          rw [show Pt ^ 2 = Pt ^ (2 : ℝ) by norm_cast]; exact Real.rpow_le_rpow_of_exponent_le hPt1 (by norm_num)
        have hsc_le : 2 * μt * Pt ^ (3 / 2 : ℝ) ≤ 2 * Pt ^ 2 := by nlinarith only [hμt_nn, hμt_le1, hP32_2, Real.rpow_nonneg hPt0.le (3 / 2 : ℝ)]
        exact hsm.trans ((mul_le_mul hsc_le hF0_le (prepFnNorm_nonneg hPt0.le (hcut_nn t ht).1 _ _) (by positivity)).trans_eq (by ring))
      have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le (hcut_nn t ht).1 hmem1U hmem1V hmem2U hmem2V hfin1 hfin2
      have hrewV : (fun x => 2 * at' * refFaV ν (y.β t) x + 0) = fun x => 2 * at' * refFaV ν (y.β t) x := by funext x; ring
      rw [hrewV] at hadd
      have hNs_eq : N_s.eval at' = 4 * ((1 + at') * (N34.eval at' + Nprof.eval at')) := by
        dsimp only [N_s]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, eval_posOneAdd]
      rw [hNs_eq]
      have hN34_nn := N34.eval_nonneg hat0.le; have hNp_nn := Nprof.eval_nonneg hat0.le
      have hcoef : 2 * (2 * at' * N34.eval at' + 2 * Nprof.eval at') ≤ 4 * ((1 + at') * (N34.eval at' + Nprof.eval at')) := by
        nlinarith only [hat0, hN34_nn, hNp_nn]
      have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg Pt)
      linarith only [hadd, hp1, hp2, hmul]
    · intro x hx
      have htri := abs_add_le (2 * at' * refFaU ν (y.β t) x) (2 * μt * refF0U ν (y.β t) x)
      have h1 := hpt1 x hx; have h2 := hpt2 x hx; rw [abs_zero, add_zero] at h2
      have hNc_nn := Ncol.eval_nonneg hat0.le; have hNp_nn := Nprof.eval_nonneg hat0.le
      have hP2_nn : 0 ≤ Pt ^ 2 * (1 + x) ^ 2 := by positivity
      have hcoef : 2 * at' * Ncol.eval at' + 2 * Nprof.eval at' ≤ 2 * (1 + at') * (Ncol.eval at' + Nprof.eval at') := by
        nlinarith only [hat0, hNc_nn, hNp_nn]
      have hmul := mul_le_mul_of_nonneg_right hcoef hP2_nn
      linarith only [htri, h1, h2, hmul]
  -- 1. Global integrability + `farSet` bound for `t`-part `f_t` via `prepared_row_with_proj_bound` raw `.1`
  have hGt_pr_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu_t t) (Gv_t t) ≤ N_t.eval at' * Real.exp (1 * at') ∧
      ∀ x ≥ 0, |Gu_t t x| + |Gv_t t x| ≤ N_t.eval at' * Real.exp (1 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun t ht => by
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set μt := refMu ν (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt0 : 0 < Pt := by linarith only [hFt.2.2.2.1]
    have hk_le : |y.k t| ≤ tp.K.eval at' := by
      have h1 : |y.k t| ≤ tp.K.eval at' * deltaScale M₀ ρ at' (y.β t) := (hTube t ht hβt).2.2.2.2.1
      exact h1.trans (mul_le_of_le_one_right (tp.K.eval_nonneg hat0.le) (hsc_all t ht).2.2.2.2.1)
    have hP2_exp : Pt ^ 2 ≤ NrpP2.eval at' * Real.exp (1 * at') := by
      have h1 := (hrpP2 (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).2.2.1
      rw [show Pt ^ (2 : ℝ) = Pt ^ 2 by norm_cast, show (2 / 2 : ℝ) = 1 by norm_num] at h1; exact h1
    have hNt_eq : N_t.eval at' = 4 * ((1 + at') * tp.K.eval at') * (N34.eval at' + Nprof.eval at' + Ncol.eval at') * NrpP2.eval at' := by
      dsimp only [N_t]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, eval_posOneAdd]
    have hgb := hgt_bds t ht
    have hfin_base : IsPrepFinite Pt C.Jsp C.Kin
        (fun x => 2 * at' * refFaU ν (y.β t) x + 2 * μt * refF0U ν (y.β t) x)
        (fun x => 2 * at' * refFaV ν (y.β t) x) :=
      isPrepFinite_of_poly_bound (k := 2) (by have := Ncol.eval_nonneg hat0.le; have := Nprof.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) (hcut_nn t ht).1 hgb.2
    have hGu_eq : Gu_t t = fun x => y.k t * (2 * at' * refFaU ν (y.β t) x + 2 * μt * refF0U ν (y.β t) x) := by
      funext x; dsimp only [Gu_t, at', μt]; rw [ite_eq_left ht]
    have hGv_eq : Gv_t t = fun x => y.k t * (2 * at' * refFaV ν (y.β t) x) := by
      funext x; dsimp only [Gv_t, at']; rw [ite_eq_left ht]
    have hN34_nn := N34.eval_nonneg hat0.le; have hNp_nn := Nprof.eval_nonneg hat0.le
    have hNc_nn := Ncol.eval_nonneg hat0.le; have hK_nn := tp.K.eval_nonneg hat0.le
    have hNrp_nn := NrpP2.eval_nonneg hat0.le
    constructor
    · rw [hGu_eq, hGv_eq]
      have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := y.k t) hPt0.le (hcut_nn t ht).1 hfin_base
      have hNs_eq : N_s.eval at' = 4 * ((1 + at') * (N34.eval at' + Nprof.eval at')) := by
        dsimp only [N_s]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, eval_posOneAdd]
      have h1 : |y.k t| * (N_s.eval at' * Pt ^ 2) ≤ tp.K.eval at' * (N_s.eval at' * (NrpP2.eval at' * Real.exp (1 * at'))) :=
        mul_le_mul hk_le (mul_le_mul_of_nonneg_left hP2_exp (N_s.eval_nonneg hat0.le))
          (mul_nonneg (N_s.eval_nonneg hat0.le) (sq_nonneg Pt)) hK_nn
      refine (hsm.trans ((mul_le_mul_of_nonneg_left hgb.1 (abs_nonneg (y.k t))).trans h1)).trans ?_
      rw [hNt_eq, hNs_eq]
      have hnn : 0 ≤ 4 * ((1 + at') * tp.K.eval at') * Ncol.eval at' * NrpP2.eval at' * Real.exp (1 * at') := by positivity
      linarith only [hnn]
    · intro x hx
      rw [hGu_eq, hGv_eq, Real.rpow_zero, mul_one, abs_mul, abs_mul, ← mul_add]
      have hgb2 : |2 * at' * refFaU ν (y.β t) x + 2 * μt * refF0U ν (y.β t) x| + |2 * at' * refFaV ν (y.β t) x| ≤
          2 * (1 + at') * (Ncol.eval at' + Nprof.eval at') * Pt ^ 2 * (1 + x) ^ 2 := hgb.2 x hx
      have h1 := mul_le_mul hk_le hgb2 (add_nonneg (abs_nonneg _) (abs_nonneg _)) hK_nn
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2_exp
        (show 0 ≤ tp.K.eval at' * (2 * (1 + at') * (Ncol.eval at' + Nprof.eval at')) by positivity)) (sq_nonneg (1 + x))
      have h12 : |y.k t| * (|2 * at' * refFaU ν (y.β t) x + 2 * μt * refF0U ν (y.β t) x| + |2 * at' * refFaV ν (y.β t) x|) ≤
          tp.K.eval at' * (2 * (1 + at') * (Ncol.eval at' + Nprof.eval at')) * (NrpP2.eval at' * Real.exp (1 * at')) * (1 + x) ^ 2 := by
        linarith only [h1, h2]
      refine h12.trans ?_
      rw [hNt_eq]
      have hnn1 : 0 ≤ 2 * (1 + at') * tp.K.eval at' * (Ncol.eval at' + Nprof.eval at') * NrpP2.eval at' * Real.exp (1 * at') * (1 + x) ^ 2 := by positivity
      have hnn2 : 0 ≤ 4 * (1 + at') * tp.K.eval at' * N34.eval at' * NrpP2.eval at' * Real.exp (1 * at') * (1 + x) ^ 2 := by positivity
      linarith only [hnn1, hnn2]
  have hpr_t := (hpr y s₀ S Gu_t Gv_t hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))
    hH1 hGu_t_m hGv_t_m hGt_pr_bds s hs hβs).1
  -- 2. Global integrability + `farSet` bound for `s`-part `f_s` via `Need.artificialv4_opnorm_kernel` (`q = 0`)
  let vsU : ℝ → ℝ := fun x => 2 * as * refFaU ν (y.β s) x + 2 * μs * refF0U ν (y.β s) x
  let vsV : ℝ → ℝ := fun x => 2 * as * refFaV ν (y.β s) x
  have hvsU_m : Measurable vsU := by
    have hFaU_m : Measurable (refFaU ν (y.β s)) := by
      have heq : (fun x => if s ∈ Icc s₀ S then refFaU ν (y.β s) x else 0) = refFaU ν (y.β s) := by funext x; rw [ite_eq_left hs]
      rw [← heq]; exact hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id)
    have hF0U_m : Measurable (refF0U ν (y.β s)) := by
      have heq : (fun x => if s ∈ Icc s₀ S then refF0U ν (y.β s) x else 0) = refF0U ν (y.β s) := by funext x; rw [ite_eq_left hs]
      rw [← heq]; exact hreg_all.hm_F0U.comp (measurable_const.prodMk measurable_id)
    exact (measurable_const.mul hFaU_m).add (measurable_const.mul hF0U_m)
  have hvsV_m : Measurable vsV := by
    have hFaV_m : Measurable (refFaV ν (y.β s)) := by
      have heq : (fun x => if s ∈ Icc s₀ S then refFaV ν (y.β s) x else 0) = refFaV ν (y.β s) := by funext x; rw [ite_eq_left hs]
      rw [← heq]; exact hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id)
    exact measurable_const.mul hFaV_m
  have hvs_bds := hgt_bds s hs
  have hvs_memU : MemLp (fun x => (vsU x : ℂ)) 2 (ouMeasure as) :=
    memLp_ouMeasure_of_poly_bound (M := 2 * (1 + as) * (Ncol.eval as + Nprof.eval as) * Ps ^ 2) has0 2 hvsU_m
      fun x hx => by linarith only [hvs_bds.2 x hx, abs_nonneg (vsV x)]
  have hvs_memV : MemLp (fun x => (vsV x : ℂ)) 2 (ouMeasure as) :=
    memLp_ouMeasure_of_poly_bound (M := 2 * (1 + as) * (Ncol.eval as + Nprof.eval as) * Ps ^ 2) has0 2 hvsV_m
      fun x hx => by linarith only [hvs_bds.2 x hx, abs_nonneg (vsU x)]
  have hvs_fin_in : IsPrepFinite Ps C.Jsp C.Kin vsU vsV :=
    isPrepFinite_of_poly_bound (k := 2) (by have := Ncol.eval_nonneg has0.le; have := Nprof.eval_nonneg has0.le; positivity)
      (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).1 hvs_bds.2
  have hvs_fin_out : IsPrepFinite Ps C.Jsp C.Kout vsU vsV :=
    isPrepFinite_of_poly_bound (k := 2) (by have := Ncol.eval_nonneg has0.le; have := Nprof.eval_nonneg has0.le; positivity)
      (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).2 hvs_bds.2
  have hvs_prep_out : prepFnNorm as Ps C.H C.Jsp C.Kout vsU vsV ≤ N_s.eval as * Ps ^ 2 :=
    (prepFnNorm_mono_cut hPs1 C.Kin_le_Kout (isPrepFinite_bddAbove_2 hvs_fin_in)).trans hvs_bds.1
  set vsH : H2Space as := (R10.toLpOU as (fun x => (vsU x : ℂ)), R10.toLpOU as (fun x => (vsV x : ℂ)))
  have hvs_op : ∀ τ : ℝ, Ss.augYNorm C.M (Ss.splitKernel τ (vsH, 0)) ≤ kY τ * (N_s.eval as * Ps ^ 2) ∧
      ‖(Ss.splitKernel τ (vsH, 0)).1‖ ≤ kX τ * (N_s.eval as * Ps ^ 2) := fun τ => by
    have h1 := hk_op τ vsH vsU vsV hvsU_m hvsV_m hvs_fin_out
      (by dsimp only [vsH]; rw [R10.toLpOU_eq_of_memLp hvs_memU]; exact hvs_memU.coeFn_toLp)
      (by dsimp only [vsH]; rw [R10.toLpOU_eq_of_memLp hvs_memV]; exact hvs_memV.coeFn_toLp)
    exact ⟨h1.1.trans (mul_le_mul_of_nonneg_left hvs_prep_out (hk_nn τ).1),
      h1.2.trans (mul_le_mul_of_nonneg_left hvs_prep_out (hk_nn τ).2)⟩
  let f_s : ℝ → AugSpace as := fun t =>
    (((Js / y.factorJ ν ρ s₀ t * y.k t : ℝ)) : ℂ) • Ss.splitKernel (s - t) (vsH, 0)
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
  have hfs_m : AEStronglyMeasurable f_s (volume.restrict (Icc s₀ S)) := by
    have hsc : AEStronglyMeasurable (fun t => (((Js / y.factorJ ν ρ s₀ t * y.k t : ℝ)) : ℂ)) (volume.restrict (Icc s₀ S)) := by
      have hk_m : AEStronglyMeasurable y.k (volume.restrict (Icc s₀ S)) :=
        hreg_all.hm_k.aestronglyMeasurable.congr (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; rw [ite_eq_left ht])
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne').aestronglyMeasurable measurableSet_Icc).mul hk_m)
    exact hsc.smul (aestronglyMeasurable_splitKernel_of Ss s measurableSet_Icc aestronglyMeasurable_const)
  have hfs_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (f_s t).1 := by
    filter_upwards [hne_ae] with t hne; exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
  have hfs_Y_m := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
    (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hfs_m hfs_dom_ae
  have hfs_X_m : AEStronglyMeasurable (fun t => ‖(f_s t).1‖) (volume.restrict (Icc s₀ S)) :=
    (continuous_fst.comp_aestronglyMeasurable hfs_m).norm
  -- Near-set `|y.k t| ≤ NK_near(as) * Δs` and far-set `Js/Jt * |y.k t| ≤ CK * C_J * Ps^(-6) * exp (σop * as * |s - t|)`
  have hk_near : ∀ t ∈ Icc s₀ S, |refA ν (y.β t) - as| ≤ 1 → |y.k t| ≤ NK_near.eval as * Δs := fun t ht hnear => by
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
    have hΔt0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβt0 _)
    have hat_le : at' ≤ as + 1 := by linarith only [(abs_le.mp hnear).2]
    have hK_le : tp.K.eval at' ≤ (2 : ℝ) ^ tp.K.deg * tp.K.eval as :=
      (tp.K.eval_mono hat0.le hat_le).trans (posPoly_eval_add_one_le tp.K has1)
    have hM0_t : M₀.eval at' ≤ (2 : ℝ) ^ M₀.deg * M₀.eval as :=
      (M₀.eval_mono hat0.le hat_le).trans (posPoly_eval_add_one_le M₀ has1)
    have hNrp_t : NrpΔ.eval at' ≤ (2 : ℝ) ^ NrpΔ.deg * NrpΔ.eval as :=
      (NrpΔ.eval_mono hat0.le hat_le).trans (posPoly_eval_add_one_le NrpΔ has1)
    have hβt_rp := (hrpΔ (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).1
    have hβs_rp := (hrpΔ (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.1
    have hexp_near : Real.exp ((1 - pExp ρ) / 2 * at') ≤ Real.exp (|1 - pExp ρ| / 2) * Real.exp ((1 - pExp ρ) / 2 * as) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : (1 - pExp ρ) / 2 * (at' - as) ≤ |1 - pExp ρ| / 2 := by
        have := abs_mul ((1 - pExp ρ) / 2) (at' - as)
        have hle : |(1 - pExp ρ) / 2| * |at' - as| ≤ |1 - pExp ρ| / 2 := by
          rw [abs_div, abs_two]; exact mul_le_of_le_one_right (by positivity) hnear
        linarith only [(le_abs_self _).trans (this ▸ hle)]
      linarith only [h1]
    have hM0_lo : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    have hΔt_le : Δt ≤ NΔ_near.eval as * Δs := by
      have h1 : (y.β t) ^ (1 - pExp ρ) ≤ Real.exp (|1 - pExp ρ| / 2) * NrpΔ.eval at' * NrpΔ.eval as * (y.β s) ^ (1 - pExp ρ) := by
        have hA := hβt_rp.trans (mul_le_mul_of_nonneg_left hexp_near (NrpΔ.eval_nonneg hat0.le))
        have hB := mul_le_mul_of_nonneg_left hβs_rp (show 0 ≤ NrpΔ.eval at' * Real.exp (|1 - pExp ρ| / 2) by have := NrpΔ.eval_nonneg hat0.le; positivity)
        have hC : Real.exp (|1 - pExp ρ| / 2) * NrpΔ.eval at' * (NrpΔ.eval as * (y.β s) ^ (1 - pExp ρ)) =
            Real.exp (|1 - pExp ρ| / 2) * NrpΔ.eval at' * NrpΔ.eval as * (y.β s) ^ (1 - pExp ρ) := by ring
        linarith only [hA, hB, hC]
      have h2 : M₀.eval at' * (y.β t) ^ (1 - pExp ρ) ≤
          (2 : ℝ) ^ (M₀.deg + NrpΔ.deg) * Real.exp (|1 - pExp ρ| / 2) * M₀.eval as * (NrpΔ.eval as * NrpΔ.eval as) * (y.β s) ^ (1 - pExp ρ) := by
        have hA := mul_le_mul hM0_t h1 (Real.rpow_nonneg hβt0.le _) (by have := M₀.eval_nonneg has0.le; positivity)
        have hB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNrp_t (NrpΔ.eval_nonneg has0.le))
          (show 0 ≤ (2 : ℝ) ^ M₀.deg * M₀.eval as * Real.exp (|1 - pExp ρ| / 2) by have := M₀.eval_nonneg has0.le; positivity)
        have hC := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hβs0.le (1 - pExp ρ))
        rw [pow_add]
        linarith only [hA, hC]
      have h3 : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
        unfold Δs deltaScale
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (Real.rpow_nonneg hβs0.le _) ?_
        rw [← div_eq_inv_mul, one_le_div M₀.pos_zero]; exact hM0_lo
      have hNΔ_eq : NΔ_near.eval as = CΔ * (2 : ℝ) ^ (M₀.deg + NrpΔ.deg) * (M₀.eval as * (NrpΔ.eval as * NrpΔ.eval as)) := by
        dsimp only [NΔ_near]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      rw [hNΔ_eq]; dsimp only [CΔ]
      have h4 := mul_le_mul_of_nonneg_left h3
        (show 0 ≤ (2 : ℝ) ^ (M₀.deg + NrpΔ.deg) * Real.exp (|1 - pExp ρ| / 2) * M₀.eval as * (NrpΔ.eval as * NrpΔ.eval as) by
          have := M₀.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; positivity)
      change M₀.eval at' * (y.β t) ^ (1 - pExp ρ) ≤ _
      linarith only [h2, h4]
    have hk_t : |y.k t| ≤ tp.K.eval at' * Δt := (hTube t ht hβt).2.2.2.2.1
    have hNK_eq : NK_near.eval as = (2 : ℝ) ^ tp.K.deg * tp.K.eval as * NΔ_near.eval as := by
      dsimp only [NK_near]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    rw [hNK_eq]
    have h1 := mul_le_mul hK_le hΔt_le hΔt0.le (by have := tp.K.eval_nonneg has0.le; positivity)
    linarith only [hk_t, h1]
  have hk_far_sc : ∀ t ∈ Icc s₀ S, 1 < |refA ν (y.β t) - as| →
      Js / y.factorJ ν ρ s₀ t * |y.k t| ≤ (CK * C_J * Ps ^ (-6 : ℝ)) * Real.exp (σop * as * |s - t|) := fun t ht hfar => by
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat50 : 50000 ≤ at' := hFt.1
    have hat0 : 0 < at' := by linarith only [hat50]
    have hk_le : |y.k t| ≤ CK * (1 + max as at') ^ tp.K.deg := by
      have h1 : |y.k t| ≤ tp.K.eval at' := by
        have h' : |y.k t| ≤ tp.K.eval at' * deltaScale M₀ ρ at' (y.β t) := (hTube t ht hβt).2.2.2.2.1
        exact h'.trans (mul_le_of_le_one_right (tp.K.eval_nonneg hat0.le) (hsc_all t ht).2.2.2.2.1)
      have h2 : tp.K.eval at' ≤ (∑ j ∈ Finset.range (tp.K.deg + 1), tp.K.coeff j) * (1 + at') ^ tp.K.deg := by
        unfold PosPoly.eval; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjd : j ≤ tp.K.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow : at' ^ j ≤ (1 + at') ^ tp.K.deg :=
          (pow_le_pow_left₀ hat0.le (by linarith only [hat0]) j).trans (pow_le_pow_right₀ (by linarith only [hat0]) hjd)
        exact mul_le_mul_of_nonneg_left hpow (tp.K.nonneg j)
      have h3 : (1 + at') ^ tp.K.deg ≤ (1 + max as at') ^ tp.K.deg :=
        pow_le_pow_left₀ (by linarith only [hat0]) (by linarith only [le_max_right as at']) _
      have hsum_le : ∑ j ∈ Finset.range (tp.K.deg + 1), tp.K.coeff j ≤ CK := by dsimp only [CK]; linarith
      exact h1.trans (h2.trans (mul_le_mul hsum_le h3 (pow_nonneg (by linarith only [hat0]) _) hCK_pos.le))
    have habs := hAbs_J hρ rfl hpath1 hs ht (by linarith only [has50]) (by linarith only [hat50]) hfar
    rw [Real.rpow_natCast, zero_mul, Real.exp_zero, mul_one] at habs
    have hexp_sp : Real.exp (σop / 2 * as * |s - t|) = Real.exp (σop * as * |s - t|) * Real.exp (-(σop / 2 * as * |s - t|)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 := mul_le_mul (hJ_s t ht).2.1 hk_le (abs_nonneg (y.k t)) (Real.exp_pos _).le
    rw [hexp_sp] at h1
    calc Js / y.factorJ ν ρ s₀ t * |y.k t|
        ≤ CK * (Real.exp (-(σop / 2 * as * |s - t|)) * (1 + max as at') ^ tp.K.deg) * Real.exp (σop * as * |s - t|) := by
          linarith only [h1]
      _ ≤ CK * (C_J * Ps ^ (-6 : ℝ)) * Real.exp (σop * as * |s - t|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hCK_pos.le) (Real.exp_pos _).le
      _ = (CK * C_J * Ps ^ (-6 : ℝ)) * Real.exp (σop * as * |s - t|) := by ring
  have hk_glob_sc : ∀ t ∈ Icc s₀ S,
      Js / y.factorJ ν ρ s₀ t * |y.k t| ≤ (8 * NK_near.eval as * Δs + CK * C_J * Ps ^ (-6 : ℝ)) * Real.exp (σop * as * |s - t|) := fun t ht => by
    rcases le_or_gt |refA ν (y.β t) - as| 1 with hnear | hfar
    · have h1 := mul_le_mul ((hJ_s t ht).2.2.1 hnear) (hk_near t ht hnear) (abs_nonneg (y.k t)) (by norm_num)
      have hexp1 : 1 ≤ Real.exp (σop * as * |s - t|) := Real.one_le_exp (by positivity)
      have h2 := le_mul_of_one_le_right (show 0 ≤ 8 * NK_near.eval as * Δs by have := NK_near.eval_nonneg has0.le; positivity) hexp1
      have hnn : 0 ≤ CK * C_J * Ps ^ (-6 : ℝ) * Real.exp (σop * as * |s - t|) := by positivity
      linarith only [h1, h2, hnn]
    · have h1 := hk_far_sc t ht hfar
      have hnn : 0 ≤ 8 * NK_near.eval as * Δs * Real.exp (σop * as * |s - t|) := by
        have := NK_near.eval_nonneg has0.le; positivity
      linarith only [h1, hnn]
  have hk0_Y : Integrable (fun τ => Real.exp (σop * as * |τ|) * kY τ) := by simpa [pow_zero, one_mul] using (hk_mom 0).1
  have hk0_X : Integrable (fun τ => Real.exp (σop * as * |τ|) * kX τ) := by simpa [pow_zero, one_mul] using (hk_mom 0).2.1
  have hk0_Y_s : IntegrableOn (fun t => Real.exp (σop * as * |s - t|) * kY (s - t)) (Icc s₀ S) :=
    (hk0_Y.comp_sub_left s).integrableOn (s := Icc s₀ S)
  have hk0_X_s : IntegrableOn (fun t => Real.exp (σop * as * |s - t|) * kX (s - t)) (Icc s₀ S) :=
    (hk0_X.comp_sub_left s).integrableOn (s := Icc s₀ S)
  have hfs_Y_int : IntegrableOn (fun t => Ss.augYNorm C.M (f_s t)) (Icc s₀ S) := by
    refine (hk0_Y_s.const_mul ((8 * NK_near.eval as * Δs + CK * C_J * Ps ^ (-6 : ℝ)) * (N_s.eval as * Ps ^ 2))).mono' hfs_Y_m ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
    rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]
    have hsc := augYNorm_smul_le_of Ss C.M (((Js / y.factorJ ν ρ s₀ t * y.k t : ℝ)) : ℂ)
      (splitKernel_mem_pairFormDomain Ss hPhi_dom hne (vsH, 0))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hJ_s t ht).1] at hsc
    have h1 := hsc.trans (mul_le_mul (hk_glob_sc t ht) (hvs_op (s - t)).1 (augYNorm_nonneg_of Ss C.M _) (by have := NK_near.eval_nonneg has0.le; positivity))
    linarith only [h1]
  have hfs_X_int : IntegrableOn (fun t => ‖(f_s t).1‖) (Icc s₀ S) := by
    refine (hk0_X_s.const_mul ((8 * NK_near.eval as * Δs + CK * C_J * Ps ^ (-6 : ℝ)) * (N_s.eval as * Ps ^ 2))).mono' hfs_X_m ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (hJ_s t ht).1]
    have h1 := mul_le_mul (hk_glob_sc t ht) (hvs_op (s - t)).2 (norm_nonneg _) (by have := NK_near.eval_nonneg has0.le; positivity)
    linarith only [h1]
  have hfs_int := integrableOn_augSpace_of_augYNorm_and_fst Ss C.M hfs_m hfs_Y_int hfs_X_int
  -- 3. Combine `fC2 = f_t - f_s` on `Icc s₀ S` (giving global integrability!)
  let fC2 := rawRowKernel PF ρ y s₀ s hβs
    (fun t x => y.k t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x -
      2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x))
    (fun t x => y.k t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x))
  let f_t : ℝ → AugSpace as := fun t =>
    ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
      ((R10.toLpOU as (fun x => (Gu_t t x : ℂ)), R10.toLpOU as (fun x => (Gv_t t x : ℂ))), 0)
  have hfC2_eq_sub : ∀ t ∈ Icc s₀ S, fC2 t = f_t t - f_s t := fun t ht => by
    have hGu_mem : MemLp (fun x => (Gu_t t x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := N_t.eval (refA ν (y.β t)) * Real.exp (1 * refA ν (y.β t))) has0 2
        (hGu_t_m.comp (measurable_const.prodMk measurable_id))
        fun x hx => by have := (hGt_pr_bds t ht).2 x hx; rw [Real.rpow_zero, mul_one] at this; linarith only [this, abs_nonneg (Gv_t t x)]
    have hGv_mem : MemLp (fun x => (Gv_t t x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := N_t.eval (refA ν (y.β t)) * Real.exp (1 * refA ν (y.β t))) has0 2
        (hGv_t_m.comp (measurable_const.prodMk measurable_id))
        fun x hx => by have := (hGt_pr_bds t ht).2 x hx; rw [Real.rpow_zero, mul_one] at this; linarith only [this, abs_nonneg (Gu_t t x)]
    have hU_sub : (fun x => ((y.k t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x -
        2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x) : ℝ) : ℂ)) =
        fun x => (Gu_t t x : ℂ) + ((-(y.k t) : ℝ) : ℂ) * (vsU x : ℂ) := by
      funext x; dsimp only [Gu_t, vsU]; rw [ite_eq_left ht]; push_cast; ring
    have hV_sub : (fun x => ((y.k t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x) : ℝ) : ℂ)) =
        fun x => (Gv_t t x : ℂ) + ((-(y.k t) : ℝ) : ℂ) * (vsV x : ℂ) := by
      funext x; dsimp only [Gv_t, vsV]; rw [ite_eq_left ht]; push_cast; ring
    set src_t : H2Space as := (R10.toLpOU as (fun x => (Gu_t t x : ℂ)), R10.toLpOU as (fun x => (Gv_t t x : ℂ)))
    have hsrc : ((R10.toLpOU as (fun x => ((y.k t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x -
          2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x) : ℝ) : ℂ)),
        R10.toLpOU as (fun x => ((y.k t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x) : ℝ) : ℂ))) : H2Space as) =
        src_t + ((-(y.k t) : ℝ) : ℂ) • vsH := by
      refine Prod.ext ?_ ?_
      · show R10.toLpOU as _ = src_t.1 + ((-(y.k t) : ℝ) : ℂ) • vsH.1
        rw [hU_sub, toLpOU_add_of_memLp hGu_mem (hvs_memU.const_mul _), toLpOU_smul_of_memLp _ hvs_memU]
      · show R10.toLpOU as _ = src_t.2 + ((-(y.k t) : ℝ) : ℂ) • vsH.2
        rw [hV_sub, toLpOU_add_of_memLp hGv_mem (hvs_memV.const_mul _), toLpOU_smul_of_memLp _ hvs_memV]
    have hpair_add : (src_t + ((-(y.k t) : ℝ) : ℂ) • vsH, (0 : ℂ)) =
        (src_t, (0 : ℂ)) + ((-(y.k t) : ℝ) : ℂ) • (vsH, (0 : ℂ)) := by ext <;> simp
    dsimp only [fC2, rawRowKernel, f_t, f_s]
    change ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (_, (0 : ℂ)) =
      ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (src_t, (0 : ℂ)) -
      (((Js / y.factorJ ν ρ s₀ t * y.k t : ℝ)) : ℂ) • Ss.splitKernel (s - t) (vsH, (0 : ℂ))
    rw [hsrc, hpair_add, splitKernel_add, splitKernel_smul, smul_add, smul_smul]
    rw [show (((Js / y.factorJ ν ρ s₀ t : ℝ)) : ℂ) * ((-(y.k t) : ℝ) : ℂ) = -(((Js / y.factorJ ν ρ s₀ t * y.k t : ℝ)) : ℂ) by push_cast; ring,
      neg_smul, ← sub_eq_add_neg]
  have hfC2_int : IntegrableOn fC2 (Icc s₀ S) :=
    (hpr_t.1.sub hfs_int).congr_fun (fun t ht => (hfC2_eq_sub t ht).symm) measurableSet_Icc
  have hfC2_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (fC2 t).1 := by
    filter_upwards [hne_ae] with t hne; exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
  have hfC2_Y_m := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
    (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hfC2_int.aestronglyMeasurable hfC2_dom_ae
  have hfC2_X_m : AEStronglyMeasurable (fun t => ‖(fC2 t).1‖) (volume.restrict (Icc s₀ S)) :=
    (continuous_fst.comp_aestronglyMeasurable hfC2_int.aestronglyMeasurable).norm
  have htri_Y_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
      Ss.augYNorm C.M (fC2 t) ≤ Ss.augYNorm C.M (f_t t) + Ss.augYNorm C.M (f_s t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
    rw [hfC2_eq_sub t ht, sub_eq_add_neg]
    set ut : AugSpace as := f_t t
    set vt : AugSpace as := f_s t
    have hdt : R10.pairFormDomain Ds.ha ut.1 := (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
    have hds : R10.pairFormDomain Ds.ha vt.1 := (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
    have hds_neg : R10.pairFormDomain Ds.ha (-vt).1 := hds.neg
    have h1 := augYNorm_add_le Ss C.M (x := ut) (y := -vt) hdt hds_neg
    have hneg : Ss.augYNorm C.M (-vt) ≤ Ss.augYNorm C.M vt := by
      have := augYNorm_smul_le_of Ss C.M (-1 : ℂ) hds; simpa using this
    linarith only [h1, hneg]
  have htri_X_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), ‖(fC2 t).1‖ ≤ ‖(f_t t).1‖ + ‖(f_s t).1‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hfC2_eq_sub t ht]; exact norm_sub_le (f_t t).1 (f_s t).1
  have hfC2_Y_int : IntegrableOn (fun t => Ss.augYNorm C.M (fC2 t)) (Icc s₀ S) :=
    (hpr_t.2.1.add hfs_Y_int).mono' hfC2_Y_m (htri_Y_ae.mono fun t ht => by rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact ht)
  have hfC2_X_int : IntegrableOn (fun t => ‖(fC2 t).1‖) (Icc s₀ S) :=
    (hpr_t.2.2.1.add hfs_X_int).mono' hfC2_X_m (htri_X_ae.mono fun t ht => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ht)
  -- 4. Split `Icc s₀ S = nearSet ∪ farSet` and bound both!
  set nearSet : Set ℝ := Icc s₀ S ∩ {t | |refA ν (y.β t) - as| ≤ 1}
  set farSet : Set ℝ := Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|}
  have hnear_m : MeasurableSet nearSet := by
    let g : ℝ → ℝ := (Icc s₀ S).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 2)
    have hg_m : Measurable g := ((hca.sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : nearSet = Icc s₀ S ∩ g ⁻¹' Iic 1 := by
      ext t; simp only [nearSet, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, g]
      exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩,
        fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩⟩
    rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Iic)
  have hfar_m : MeasurableSet farSet := by
    let g : ℝ → ℝ := (Icc s₀ S).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 0)
    have hg_m : Measurable g := ((hca.sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : farSet = Icc s₀ S ∩ g ⁻¹' Ioi 1 := by
      ext t; simp only [farSet, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, g]
      exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩,
        fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩⟩
    rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Ioi)
  have hunion : Icc s₀ S = nearSet ∪ farSet := by
    ext t; simp only [nearSet, farSet, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ht => (le_or_gt _ 1).imp (And.intro ht) (And.intro ht), fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint nearSet farSet := Set.disjoint_left.mpr fun t h1 h2 =>
    not_lt_of_ge (show |refA ν (y.β t) - as| ≤ 1 from h1.2) h2.2
  -- 4a. `nearSet` bound via `Need.artificialv4_opnorm_kernel` (`q = 1`) + `h34_c2`
  have hnear_pt : ∀ᵐ t ∂(volume.restrict nearSet),
      Ss.augYNorm C.M (fC2 t) ≤ (8 * NK_near.eval as * N34.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs) *
        (|s - t| * Real.exp (σop * as * |s - t|) * kY (s - t)) ∧
      ‖(fC2 t).1‖ ≤ (8 * NK_near.eval as * N34.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs) *
        (|s - t| * Real.exp (σop * as * |s - t|) * kX (s - t)) := by
    filter_upwards [ae_restrict_mem hnear_m, ae_restrict_of_ae_restrict_of_subset inter_subset_left hne_ae] with t ht hne
    have hβt := hβ_min t ht.1
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set μt := refMu ν (y.β t)
    have hlog_le : |Real.log (y.β t) - Real.log (y.β s)| ≤ Cnear * (y.state s).speedE ν ρ * |s - t| := by
      have h1 := (hsp0_all.2.2.2.2.1 s hs t ht.1 ht.2).2.2.2.2
      rwa [abs_sub_comm t s] at h1
    let dU : ℝ → ℝ := fun x => 2 * at' * refFaU ν (y.β t) x + 2 * μt * refF0U ν (y.β t) x - vsU x
    let dV : ℝ → ℝ := fun x => 2 * at' * refFaV ν (y.β t) x - vsV x
    have hgb_t := hgt_bds t ht.1
    have hU_m : Measurable (fun x => y.k t * dU x) := by
      have hFaU_m : Measurable (refFaU ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then refFaU ν (y.β t) x else 0) = refFaU ν (y.β t) := by funext x; rw [ite_eq_left ht.1]
        rw [← heq]; exact hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id)
      have hF0U_m : Measurable (refF0U ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then refF0U ν (y.β t) x else 0) = refF0U ν (y.β t) := by funext x; rw [ite_eq_left ht.1]
        rw [← heq]; exact hreg_all.hm_F0U.comp (measurable_const.prodMk measurable_id)
      exact measurable_const.mul (((measurable_const.mul hFaU_m).add (measurable_const.mul hF0U_m)).sub hvsU_m)
    have hV_m : Measurable (fun x => y.k t * dV x) := by
      have hFaV_m : Measurable (refFaV ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then refFaV ν (y.β t) x else 0) = refFaV ν (y.β t) := by funext x; rw [ite_eq_left ht.1]
        rw [← heq]; exact hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id)
      exact measurable_const.mul ((measurable_const.mul hFaV_m).sub hvsV_m)
    have hd_pt : ∀ x ≥ 0, |dU x| + |dV x| ≤
        (2 * (1 + at') * (Ncol.eval at' + Nprof.eval at') * Pt ^ 2 +
          2 * (1 + as) * (Ncol.eval as + Nprof.eval as) * Ps ^ 2) * (1 + x) ^ 2 := fun x hx => by
      have h1 := abs_sub (2 * at' * refFaU ν (y.β t) x + 2 * μt * refF0U ν (y.β t) x) (vsU x)
      have h2 := abs_sub (2 * at' * refFaV ν (y.β t) x) (vsV x)
      have h3 := hgb_t.2 x hx; have h4 := hvs_bds.2 x hx
      linarith only [h1, h2, h3, h4]
    have hd_fin : IsPrepFinite Ps C.Jsp C.Kout dU dV :=
      isPrepFinite_of_poly_bound (k := 2) (by
        have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht.1))))) ν hν
        have hat0 : 0 < at' := by linarith only [hFt.1]
        have := Ncol.eval_nonneg hat0.le; have := Nprof.eval_nonneg hat0.le
        have := Ncol.eval_nonneg has0.le; have := Nprof.eval_nonneg has0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).2 hd_pt
    have hkd_pt : ∀ x ≥ 0, |y.k t * dU x| + |y.k t * dV x| ≤
        (|y.k t| * (2 * (1 + at') * (Ncol.eval at' + Nprof.eval at') * Pt ^ 2 +
          2 * (1 + as) * (Ncol.eval as + Nprof.eval as) * Ps ^ 2)) * (1 + x) ^ 2 := fun x hx => by
      rw [abs_mul, abs_mul, ← mul_add]
      have := mul_le_mul_of_nonneg_left (hd_pt x hx) (abs_nonneg (y.k t)); linarith only [this]
    have hkd_fin : IsPrepFinite Ps C.Jsp C.Kout (fun x => y.k t * dU x) (fun x => y.k t * dV x) :=
      isPrepFinite_of_poly_bound (k := 2) (by
        have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht.1))))) ν hν
        have hat0 : 0 < at' := by linarith only [hFt.1]
        have := Ncol.eval_nonneg hat0.le; have := Nprof.eval_nonneg hat0.le
        have := Ncol.eval_nonneg has0.le; have := Nprof.eval_nonneg has0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).2 hkd_pt
    have hmemU : MemLp (fun x => ((y.k t * dU x : ℝ) : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound
        (M := |y.k t| * (2 * (1 + at') * (Ncol.eval at' + Nprof.eval at') * Pt ^ 2 +
          2 * (1 + as) * (Ncol.eval as + Nprof.eval as) * Ps ^ 2)) has0 2 hU_m
        fun x hx => by linarith only [hkd_pt x hx, abs_nonneg (y.k t * dV x)]
    have hmemV : MemLp (fun x => ((y.k t * dV x : ℝ) : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound
        (M := |y.k t| * (2 * (1 + at') * (Ncol.eval at' + Nprof.eval at') * Pt ^ 2 +
          2 * (1 + as) * (Ncol.eval as + Nprof.eval as) * Ps ^ 2)) has0 2 hV_m
        fun x hx => by linarith only [hkd_pt x hx, abs_nonneg (y.k t * dU x)]
    have hc2_prep := (h34_c2 (y.β s) (y.β t)
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht.1)))))
      ht.2).1
    have hd_eqU : dU = fun x => 2 * at' * refFaU ν (y.β t) x + 2 * μt * refF0U ν (y.β t) x -
        2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x := by funext x; dsimp only [dU, vsU]; ring
    have hd_eqV : dV = fun x => 2 * at' * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x := rfl
    have hprep_kd : prepFnNorm as Ps C.H C.Jsp C.Kout (fun x => y.k t * dU x) (fun x => y.k t * dV x) ≤
        NK_near.eval as * N34.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs * |s - t| := by
      have hsm := prepFnNorm_smul_le (a := as) (H := C.H) (c := y.k t) hPs0.le (hcut_nn s hs).2 hd_fin
      have h1 : N34.eval as * |Real.log (y.β t) - Real.log (y.β s)| * Ps ^ 2 ≤
          N34.eval as * (Cnear * (y.state s).speedE ν ρ * |s - t|) * Ps ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (N34.eval_nonneg has0.le)) (sq_nonneg Ps)
      have hc2' : prepFnNorm as Ps C.H C.Jsp C.Kout dU dV ≤
          N34.eval as * (Cnear * (y.state s).speedE ν ρ * |s - t|) * Ps ^ 2 := by
        rw [hd_eqU, hd_eqV]; exact hc2_prep.trans h1
      have h2 := mul_le_mul (hk_near t ht.1 ht.2) hc2' (prepFnNorm_nonneg hPs0.le (hcut_nn s hs).2 _ _)
        (mul_nonneg (NK_near.eval_nonneg has0.le) hΔs0.le)
      exact (hsm.trans h2).trans_eq (by ring)
    have hsrc_eqU : (fun x => ((y.k t * (2 * at' * refFaU ν (y.β t) x + 2 * μt * refF0U ν (y.β t) x -
        2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x) : ℝ) : ℂ)) = fun x => ((y.k t * dU x : ℝ) : ℂ) := by
      funext x; rw [hd_eqU]
    have hsrc_eqV : (fun x => ((y.k t * (2 * at' * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x) : ℝ) : ℂ)) =
        fun x => ((y.k t * dV x : ℝ) : ℂ) := rfl
    set src_t : H2Space as := (R10.toLpOU as (fun x => ((y.k t * dU x : ℝ) : ℂ)), R10.toLpOU as (fun x => ((y.k t * dV x : ℝ) : ℂ)))
    have hop_t := hk_op (s - t) src_t (fun x => y.k t * dU x) (fun x => y.k t * dV x) hU_m hV_m hkd_fin
      (by dsimp only [src_t]; rw [R10.toLpOU_eq_of_memLp hmemU]; exact hmemU.coeFn_toLp)
      (by dsimp only [src_t]; rw [R10.toLpOU_eq_of_memLp hmemV]; exact hmemV.coeFn_toLp)
    have hexp1 : 1 ≤ Real.exp (σop * as * |s - t|) := Real.one_le_exp (by positivity)
    have hJ8 := (hJ_s t ht.1).2.2.1 ht.2
    have hfC2_t : fC2 t = ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (src_t, 0) := by
      dsimp only [fC2, rawRowKernel, src_t]; rw [hsrc_eqU, hsrc_eqV]
    rw [hfC2_t]
    constructor
    · have hsc := augYNorm_smul_le_of Ss C.M ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ)
        (splitKernel_mem_pairFormDomain Ss hPhi_dom hne (src_t, 0))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hJ_s t ht.1).1] at hsc
      have h1 := hsc.trans (mul_le_mul hJ8 (hop_t.1.trans (mul_le_mul_of_nonneg_left hprep_kd (hk_nn (s - t)).1))
        (augYNorm_nonneg_of Ss C.M _) (by norm_num))
      have h2 := le_mul_of_one_le_right (show 0 ≤ 8 * NK_near.eval as * N34.eval as * Cnear * (y.state s).speedE ν ρ *
          Ps ^ 2 * Δs * |s - t| * kY (s - t) by
        have := NK_near.eval_nonneg has0.le; have := N34.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; have := (hk_nn (s - t)).1; positivity) hexp1
      linarith only [h1, h2]
    · rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hJ_s t ht.1).1]
      have h1 := mul_le_mul hJ8 (hop_t.2.trans (mul_le_mul_of_nonneg_left hprep_kd (hk_nn (s - t)).2))
        (norm_nonneg _) (by norm_num)
      have h2 := le_mul_of_one_le_right (show 0 ≤ 8 * NK_near.eval as * N34.eval as * Cnear * (y.state s).speedE ν ρ *
          Ps ^ 2 * Δs * |s - t| * kX (s - t) by
        have := NK_near.eval_nonneg has0.le; have := N34.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; have := (hk_nn (s - t)).2; positivity) hexp1
      linarith only [h1, h2]
  have hk1_Y : Integrable (fun τ => |τ| * Real.exp (σop * as * |τ|) * kY τ) := by simpa [pow_one] using (hk_mom 1).1
  have hk1_X : Integrable (fun τ => |τ| * Real.exp (σop * as * |τ|) * kX τ) := by simpa [pow_one] using (hk_mom 1).2.1
  have hnear_Y_le : (∫ t in nearSet, Ss.augYNorm C.M (fC2 t)) ≤
      Nnear_tot.eval as * ((y.state s).speedE ν ρ * Ps) * Δs := by
    have hdom_int : IntegrableOn (fun t => (8 * NK_near.eval as * N34.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs) *
        (|s - t| * Real.exp (σop * as * |s - t|) * kY (s - t))) nearSet :=
      ((hk1_Y.comp_sub_left s).integrableOn (s := nearSet)).const_mul _
    have h1 := integral_mono_ae (hfC2_Y_int.mono_set inter_subset_left) hdom_int (hnear_pt.mono fun _ h => h.1)
    rw [integral_const_mul] at h1
    have h2 : (∫ t in nearSet, |s - t| * Real.exp (σop * as * |s - t|) * kY (s - t)) ≤
        (NqOp 1).eval as / (Ps * as) := by
      have hle1 := setIntegral_le_integral (hk1_Y.comp_sub_left s) (Eventually.of_forall fun t => by have := (hk_nn (s - t)).1; positivity) (s := nearSet)
      rw [MeasureTheory.integral_sub_left_eq_self (f := fun τ => |τ| * Real.exp (σop * as * |τ|) * kY τ) volume s] at hle1
      have hm1 := (hk_mom 1).2.2.1; simp only [pow_one] at hm1
      exact hle1.trans hm1
    have hcoeff_nn : 0 ≤ 8 * NK_near.eval as * N34.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs := by
      have := NK_near.eval_nonneg has0.le; have := N34.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hcoeff_nn)
    have hNn_eq : Nnear_tot.eval as = 8 * Cnear * (NK_near.eval as * N34.eval as) * (NqOp 1).eval as := by
      dsimp only [Nnear_tot]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    have hP_div : Ps ^ 2 * ((NqOp 1).eval as / (Ps * as)) ≤ (NqOp 1).eval as * Ps := by
      have hEq : Ps ^ 2 * ((NqOp 1).eval as / (Ps * as)) = (NqOp 1).eval as * Ps / as := by field_simp [hPs0.ne', has0.ne']
      rw [hEq]; exact div_le_self (mul_nonneg ((NqOp 1).eval_nonneg has0.le) hPs0.le) has1
    rw [hNn_eq]
    have h4 := mul_le_mul_of_nonneg_left hP_div
      (show 0 ≤ 8 * NK_near.eval as * N34.eval as * Cnear * (y.state s).speedE ν ρ * Δs by
        have := NK_near.eval_nonneg has0.le; have := N34.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
    linarith only [h3, h4]
  have hnear_X_le : (∫ t in nearSet, ‖(fC2 t).1‖) ≤
      Nnear_tot.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs := by
    have hdom_int : IntegrableOn (fun t => (8 * NK_near.eval as * N34.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs) *
        (|s - t| * Real.exp (σop * as * |s - t|) * kX (s - t))) nearSet :=
      ((hk1_X.comp_sub_left s).integrableOn (s := nearSet)).const_mul _
    have h1 := integral_mono_ae (hfC2_X_int.mono_set inter_subset_left) hdom_int (hnear_pt.mono fun _ h => h.2)
    rw [integral_const_mul] at h1
    have h2 : (∫ t in nearSet, |s - t| * Real.exp (σop * as * |s - t|) * kX (s - t)) ≤
        (NqOp 1).eval as / (√Ps * as) := by
      have hle1 := setIntegral_le_integral (hk1_X.comp_sub_left s) (Eventually.of_forall fun t => by have := (hk_nn (s - t)).2; positivity) (s := nearSet)
      rw [MeasureTheory.integral_sub_left_eq_self (f := fun τ => |τ| * Real.exp (σop * as * |τ|) * kX τ) volume s] at hle1
      have hm1 := (hk_mom 1).2.2.2; simp only [pow_one] at hm1
      exact hle1.trans hm1
    have hcoeff_nn : 0 ≤ 8 * NK_near.eval as * N34.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs := by
      have := NK_near.eval_nonneg has0.le; have := N34.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hcoeff_nn)
    have hNn_eq : Nnear_tot.eval as = 8 * Cnear * (NK_near.eval as * N34.eval as) * (NqOp 1).eval as := by
      dsimp only [Nnear_tot]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    have hP_div : Ps ^ 2 * ((NqOp 1).eval as / (√Ps * as)) ≤ (NqOp 1).eval as * Ps ^ 2 := by
      have h1_le : 1 ≤ √Ps * as := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hPs1) has1
      have hEq : Ps ^ 2 * ((NqOp 1).eval as / (√Ps * as)) = (NqOp 1).eval as * Ps ^ 2 / (√Ps * as) := by ring
      rw [hEq]; exact div_le_self (mul_nonneg ((NqOp 1).eval_nonneg has0.le) (sq_nonneg Ps)) h1_le
    rw [hNn_eq]
    have h4 := mul_le_mul_of_nonneg_left hP_div
      (show 0 ≤ 8 * NK_near.eval as * N34.eval as * Cnear * (y.state s).speedE ν ρ * Δs by
        have := NK_near.eval_nonneg has0.le; have := N34.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
    linarith only [h3, h4]
  -- 4b. `farSet` bound: `f_t` via `hpr_t.2.2.2.2.2` + `f_s` via `hk_far_sc` & `hk_mom 0`
  have hP4_le : Ps ^ (-4 : ℝ) ≤ (M₀.coeff 0)⁻¹ * Ps ^ (-pExp ρ) * Δs := (hsc_all s hs).2.2.2.2.2.2.2.2
  have hfar_t_le : (∫ t in farSet, Ss.augYNorm C.M (f_t t) + ‖(f_t t).1‖) ≤
      Nfar_t.eval as * Ps ^ (-pExp ρ) * Δs := by
    have h1 := hpr_t.2.2.2.2.2
    have hexp_le : Real.exp (1 * as) ≤ NrpP2.eval as * Ps ^ 2 := by
      have h' := (hrpP2 (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.2.2
      rw [show Ps ^ (2 : ℝ) = Ps ^ 2 by norm_cast, show (2 / 2 : ℝ) = 1 by norm_num] at h'; exact h'
    have h2 : Nout.eval as * Real.exp (1 * as) / Ps ^ (6 : ℝ) ≤ Nout.eval as * NrpP2.eval as * Ps ^ (-4 : ℝ) := by
      have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Nout.eval_nonneg has0.le))
        (Real.rpow_nonneg hPs0.le (6 : ℝ))
      refine hA.trans_eq ?_
      have hpow : Ps ^ 2 / Ps ^ (6 : ℝ) = Ps ^ (-4 : ℝ) := by
        rw [show Ps ^ 2 = Ps ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hPs0]; norm_num
      rw [← hpow]; ring
    have h3 : Nout.eval as * NrpP2.eval as * Ps ^ (-4 : ℝ) ≤ Nfar_t.eval as * Ps ^ (-pExp ρ) * Δs := by
      have hNt_eq : Nfar_t.eval as = Nout.eval as * NrpP2.eval as * (M₀.coeff 0)⁻¹ := by
        dsimp only [Nfar_t]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      rw [hNt_eq]
      have hA := mul_le_mul_of_nonneg_left hP4_le (mul_nonneg (Nout.eval_nonneg has0.le) (NrpP2.eval_nonneg has0.le))
      linarith only [hA]
    exact h1.trans (h2.trans h3)
  have hfar_s_Y_le : (∫ t in farSet, Ss.augYNorm C.M (f_s t)) ≤ Nfar_s.eval as * Ps ^ (-pExp ρ) * Δs := by
    have hpt : ∀ᵐ t ∂(volume.restrict farSet),
        Ss.augYNorm C.M (f_s t) ≤ (CK * C_J * Ps ^ (-6 : ℝ) * (N_s.eval as * Ps ^ 2)) *
          (Real.exp (σop * as * |s - t|) * kY (s - t)) := by
      filter_upwards [ae_restrict_mem hfar_m, ae_restrict_of_ae_restrict_of_subset inter_subset_left hne_ae] with t ht hne
      have hsc := augYNorm_smul_le_of Ss C.M (((Js / y.factorJ ν ρ s₀ t * y.k t : ℝ)) : ℂ)
        (splitKernel_mem_pairFormDomain Ss hPhi_dom hne (vsH, 0))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hJ_s t ht.1).1] at hsc
      have h1 := hsc.trans (mul_le_mul (hk_far_sc t ht.1 ht.2) (hvs_op (s - t)).1 (augYNorm_nonneg_of Ss C.M _) (by positivity))
      linarith only [h1]
    have hdom_int : IntegrableOn (fun t => (CK * C_J * Ps ^ (-6 : ℝ) * (N_s.eval as * Ps ^ 2)) *
        (Real.exp (σop * as * |s - t|) * kY (s - t))) farSet :=
      ((hk0_Y.comp_sub_left s).integrableOn (s := farSet)).const_mul _
    have h1 := integral_mono_ae (hfs_Y_int.mono_set inter_subset_left) hdom_int hpt
    rw [integral_const_mul] at h1
    have h2 : (∫ t in farSet, Real.exp (σop * as * |s - t|) * kY (s - t)) ≤ (NqOp 0).eval as / Ps := by
      have hle1 := setIntegral_le_integral (hk0_Y.comp_sub_left s) (Eventually.of_forall fun t => by have := (hk_nn (s - t)).1; positivity) (s := farSet)
      rw [MeasureTheory.integral_sub_left_eq_self (f := fun τ => Real.exp (σop * as * |τ|) * kY τ) volume s] at hle1
      have hm0 := (hk_mom 0).2.2.1; simp only [pow_zero, one_mul, mul_one] at hm0
      exact hle1.trans hm0
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by have := N_s.eval_nonneg has0.le; positivity))
    have hP_comb : Ps ^ (-6 : ℝ) * Ps ^ 2 * Ps⁻¹ ≤ Ps ^ (-4 : ℝ) := by
      have h1' : Ps ^ (-6 : ℝ) * Ps ^ 2 = Ps ^ (-4 : ℝ) := by
        rw [show Ps ^ 2 = Ps ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hPs0]; norm_num
      rw [h1']; exact mul_le_of_le_one_right (Real.rpow_nonneg hPs0.le _) (inv_le_one_of_one_le₀ hPs1)
    have hNs_eq : Nfar_s.eval as = CK * C_J * (M₀.coeff 0)⁻¹ * (N_s.eval as * (NqOp 0).eval as) := by
      dsimp only [Nfar_s]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    rw [hNs_eq]
    have h4 : CK * C_J * Ps ^ (-6 : ℝ) * (N_s.eval as * Ps ^ 2) * ((NqOp 0).eval as / Ps) ≤
        CK * C_J * (N_s.eval as * (NqOp 0).eval as) * Ps ^ (-4 : ℝ) := by
      rw [div_eq_mul_inv]
      have hA := mul_le_mul_of_nonneg_left hP_comb (show 0 ≤ CK * C_J * (N_s.eval as * (NqOp 0).eval as) by
        have := N_s.eval_nonneg has0.le; have := (NqOp 0).eval_nonneg has0.le; positivity)
      linarith only [hA]
    have h5 := mul_le_mul_of_nonneg_left hP4_le (show 0 ≤ CK * C_J * (N_s.eval as * (NqOp 0).eval as) by
      have := N_s.eval_nonneg has0.le; have := (NqOp 0).eval_nonneg has0.le; positivity)
    linarith only [h3, h4, h5]
  have hfar_s_X_le : (∫ t in farSet, ‖(f_s t).1‖) ≤ Nfar_s.eval as * Ps ^ (-pExp ρ) * Δs := by
    have hpt : ∀ᵐ t ∂(volume.restrict farSet),
        ‖(f_s t).1‖ ≤ (CK * C_J * Ps ^ (-6 : ℝ) * (N_s.eval as * Ps ^ 2)) *
          (Real.exp (σop * as * |s - t|) * kX (s - t)) := by
      filter_upwards [ae_restrict_mem hfar_m] with t ht
      rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hJ_s t ht.1).1]
      have h1 := mul_le_mul (hk_far_sc t ht.1 ht.2) (hvs_op (s - t)).2 (norm_nonneg _) (by positivity)
      linarith only [h1]
    have hdom_int : IntegrableOn (fun t => (CK * C_J * Ps ^ (-6 : ℝ) * (N_s.eval as * Ps ^ 2)) *
        (Real.exp (σop * as * |s - t|) * kX (s - t))) farSet :=
      ((hk0_X.comp_sub_left s).integrableOn (s := farSet)).const_mul _
    have h1 := integral_mono_ae (hfs_X_int.mono_set inter_subset_left) hdom_int hpt
    rw [integral_const_mul] at h1
    have h2 : (∫ t in farSet, Real.exp (σop * as * |s - t|) * kX (s - t)) ≤ (NqOp 0).eval as / √Ps := by
      have hle1 := setIntegral_le_integral (hk0_X.comp_sub_left s) (Eventually.of_forall fun t => by have := (hk_nn (s - t)).2; positivity) (s := farSet)
      rw [MeasureTheory.integral_sub_left_eq_self (f := fun τ => Real.exp (σop * as * |τ|) * kX τ) volume s] at hle1
      have hm0 := (hk_mom 0).2.2.2; simp only [pow_zero, one_mul, mul_one] at hm0
      exact hle1.trans hm0
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by have := N_s.eval_nonneg has0.le; positivity))
    have hP_comb : Ps ^ (-6 : ℝ) * Ps ^ 2 * (√Ps)⁻¹ ≤ Ps ^ (-4 : ℝ) := by
      have h1' : Ps ^ (-6 : ℝ) * Ps ^ 2 = Ps ^ (-4 : ℝ) := by
        rw [show Ps ^ 2 = Ps ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hPs0]; norm_num
      rw [h1']; exact mul_le_of_le_one_right (Real.rpow_nonneg hPs0.le _) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hPs1))
    have hNs_eq : Nfar_s.eval as = CK * C_J * (M₀.coeff 0)⁻¹ * (N_s.eval as * (NqOp 0).eval as) := by
      dsimp only [Nfar_s]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    rw [hNs_eq]
    have h4 : CK * C_J * Ps ^ (-6 : ℝ) * (N_s.eval as * Ps ^ 2) * ((NqOp 0).eval as / √Ps) ≤
        CK * C_J * (N_s.eval as * (NqOp 0).eval as) * Ps ^ (-4 : ℝ) := by
      rw [div_eq_mul_inv]
      have hA := mul_le_mul_of_nonneg_left hP_comb (show 0 ≤ CK * C_J * (N_s.eval as * (NqOp 0).eval as) by
        have := N_s.eval_nonneg has0.le; have := (NqOp 0).eval_nonneg has0.le; positivity)
      linarith only [hA]
    have h5 := mul_le_mul_of_nonneg_left hP4_le (show 0 ≤ CK * C_J * (N_s.eval as * (NqOp 0).eval as) by
      have := N_s.eval_nonneg has0.le; have := (NqOp 0).eval_nonneg has0.le; positivity)
    linarith only [h3, h4, h5]
  -- 5. Assemble total `𝒴` and `X²` bounds on `Icc s₀ S = nearSet ∪ farSet`
  have hθ_eP : (y.state s).speedE ν ρ * Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_e_P (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hθ_Pp : Ps ^ (-pExp ρ) ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_P_neg_p (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hfc1 : 1 ≤ tp.frakC as := (frakC_bounds tp has0.le).1
  have hNfin_eq : Nfin.eval as = Nnear_tot.eval as + (Nfar_t.eval as + Nfar_s.eval as) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_add]
  have hfar_sub : farSet ⊆ Icc s₀ S := inter_subset_left
  refine ⟨hfC2_int, hfC2_Y_int, hfC2_X_int, ?_, ?_⟩
  · have hsp_int : (∫ t in Icc s₀ S, Ss.augYNorm C.M (fC2 t)) =
        (∫ t in nearSet, Ss.augYNorm C.M (fC2 t)) + (∫ t in farSet, Ss.augYNorm C.M (fC2 t)) := by
      rw [hunion]; exact setIntegral_union hdisj hfar_m (hfC2_Y_int.mono_set inter_subset_left) (hfC2_Y_int.mono_set hfar_sub)
    have hfar_Y : (∫ t in farSet, Ss.augYNorm C.M (fC2 t)) ≤ (Nfar_t.eval as + Nfar_s.eval as) * Ps ^ (-pExp ρ) * Δs := by
      have h1 := integral_mono_ae (hfC2_Y_int.mono_set hfar_sub)
        ((hpr_t.2.1.mono_set hfar_sub).add (hfs_Y_int.mono_set hfar_sub))
        (ae_restrict_of_ae_restrict_of_subset hfar_sub htri_Y_ae)
      have h2 : (∫ t in farSet, Ss.augYNorm C.M (f_t t) + Ss.augYNorm C.M (f_s t)) =
          (∫ t in farSet, Ss.augYNorm C.M (f_t t)) + (∫ t in farSet, Ss.augYNorm C.M (f_s t)) :=
        integral_add (hpr_t.2.1.mono_set hfar_sub) (hfs_Y_int.mono_set hfar_sub)
      have h3 : (∫ t in farSet, Ss.augYNorm C.M (f_t t)) ≤ ∫ t in farSet, Ss.augYNorm C.M (f_t t) + ‖(f_t t).1‖ :=
        integral_mono_ae (hpr_t.2.1.mono_set hfar_sub)
          ((hpr_t.2.1.mono_set hfar_sub).add (hpr_t.2.2.1.mono_set hfar_sub))
          (Eventually.of_forall fun _ => le_add_of_nonneg_right (norm_nonneg _))
      exact (h1.trans (h2.le.trans (add_le_add (h3.trans hfar_t_le) hfar_s_Y_le))).trans_eq (by ring)
    have htot := hsp_int.le.trans (add_le_add hnear_Y_le hfar_Y)
    have hA : Nnear_tot.eval as * ((y.state s).speedE ν ρ * Ps) * Δs + (Nfar_t.eval as + Nfar_s.eval as) * Ps ^ (-pExp ρ) * Δs ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
      rw [hNfin_eq]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_eP (Nnear_tot.eval_nonneg has0.le)) hΔs0.le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_Pp
        (add_nonneg (Nfar_t.eval_nonneg has0.le) (Nfar_s.eval_nonneg has0.le))) hΔs0.le
      linarith only [h1, h2]
    have hB : Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1) hΔs0.le
    exact htot.trans (hA.trans hB)
  · have hsp_int : (∫ t in Icc s₀ S, ‖(fC2 t).1‖) =
        (∫ t in nearSet, ‖(fC2 t).1‖) + (∫ t in farSet, ‖(fC2 t).1‖) := by
      rw [hunion]; exact setIntegral_union hdisj hfar_m (hfC2_X_int.mono_set inter_subset_left) (hfC2_X_int.mono_set hfar_sub)
    have hfar_X : (∫ t in farSet, ‖(fC2 t).1‖) ≤ (Nfar_t.eval as + Nfar_s.eval as) * Ps ^ (-pExp ρ) * Ps * Δs := by
      have h1 := integral_mono_ae (hfC2_X_int.mono_set hfar_sub)
        ((hpr_t.2.2.1.mono_set hfar_sub).add (hfs_X_int.mono_set hfar_sub))
        (ae_restrict_of_ae_restrict_of_subset hfar_sub htri_X_ae)
      have h2 : (∫ t in farSet, ‖(f_t t).1‖ + ‖(f_s t).1‖) =
          (∫ t in farSet, ‖(f_t t).1‖) + (∫ t in farSet, ‖(f_s t).1‖) :=
        integral_add (hpr_t.2.2.1.mono_set hfar_sub) (hfs_X_int.mono_set hfar_sub)
      have h3 : (∫ t in farSet, ‖(f_t t).1‖) ≤ ∫ t in farSet, Ss.augYNorm C.M (f_t t) + ‖(f_t t).1‖ :=
        integral_mono_ae (hpr_t.2.2.1.mono_set hfar_sub)
          ((hpr_t.2.1.mono_set hfar_sub).add (hpr_t.2.2.1.mono_set hfar_sub))
          (Eventually.of_forall fun _ => le_add_of_nonneg_left (augYNorm_nonneg_of Ss C.M _))
      have h4 : (Nfar_t.eval as + Nfar_s.eval as) * Ps ^ (-pExp ρ) * Δs ≤
          (Nfar_t.eval as + Nfar_s.eval as) * Ps ^ (-pExp ρ) * Ps * Δs :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
          (mul_nonneg (add_nonneg (Nfar_t.eval_nonneg has0.le) (Nfar_s.eval_nonneg has0.le)) (Real.rpow_nonneg hPs0.le _)) hPs1) hΔs0.le
      have h12 : (∫ t in farSet, ‖(fC2 t).1‖) ≤
          Nfar_t.eval as * Ps ^ (-pExp ρ) * Δs + Nfar_s.eval as * Ps ^ (-pExp ρ) * Δs :=
        h1.trans (h2.le.trans (add_le_add (h3.trans hfar_t_le) hfar_s_X_le))
      exact (h12.trans_eq (by ring)).trans h4
    have htot := hsp_int.le.trans (add_le_add hnear_X_le hfar_X)
    have hA : Nnear_tot.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs +
        (Nfar_t.eval as + Nfar_s.eval as) * Ps ^ (-pExp ρ) * Ps * Δs ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := by
      rw [hNfin_eq]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_eP (Nnear_tot.eval_nonneg has0.le)) hPs0.le) hΔs0.le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_Pp
        (add_nonneg (Nfar_t.eval_nonneg has0.le) (Nfar_s.eval_nonneg has0.le))) hPs0.le) hΔs0.le
      linarith only [h1, h2]
    have hB : Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1) hPs0.le) hΔs0.le
    exact htot.trans (hA.trans hB)

/-! ### 4. Row C3 (`((𝓛_s + a_s) Π_s [R̄_t - k̄_t (F_t - F_s)])`) -/

set_option maxHeartbeats 1600000 in
/-- **Row C3 (`∑_{i ∈ centralModes} (λ_{i,s} + a_s) ψ_{i,s}(R̄_t - k̄_t (F_t - F_s)) φ_{i,s}`)**:
bounded via `central_impulse_path_bound` (`q = 1, D = 1, J' = 6`), `Need.interior_parts34` parts (2) & (4),
and `psiFn_remR_eq_zero`. -/
theorem interior_row_C3 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let fC3 := rawRowKernel PF ρ y s₀ s hβs
            (fun t x => if ht : βmin ≤ y.β t then
              ∑ i ∈ centralModes, (Ss.eig i + as) *
                Ss.psiFn i
                  (fun z => (y.state t).remRu PF ρ χ F T ht z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                  (fun z => (y.state t).remRv PF ρ χ F T ht z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
                Ss.phiU i x else 0)
            (fun t x => if ht : βmin ≤ y.β t then
              ∑ i ∈ centralModes, (Ss.eig i + as) *
                Ss.psiFn i
                  (fun z => (y.state t).remRu PF ρ χ F T ht z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                  (fun z => (y.state t).remRv PF ρ χ F T ht z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
                Ss.phiV i x else 0)
          IntegrableOn fC3 (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (fC3 t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(fC3 t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (fC3 t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(fC3 t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hcols' := hcols; obtain ⟨Ncol, βcol, _, hcol⟩ := hcols'
  have hcr' := hcr; obtain ⟨Ncr, βcr, hβcr_min, hcr_bd⟩ := hcr'
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, hβ34_min, _, _, h34_c2, _, h34_gauss, h34_meas⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨Cnear, _, βsp0, hCnear1, _, _, hsp0⟩ := chart_speed_two_sided_of_gauge (ρ := ρ) PF.hν1 PF.hν2 C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βexp, _, hexp_cmp⟩ := exp_a_comparable_beta_P_mu PF.hν1 PF.hν2
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  -- Global envelope degree `d_C3` and constant `Cglob` for `central_impulse_path_bound` (`q = 1, D = 1, J' = 6`)
  let polySum : PosPoly → ℝ := fun P => (∑ j ∈ Finset.range (P.deg + 1), P.coeff j) + 1
  have hps_pos : ∀ P : PosPoly, 0 < polySum P := fun P => by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (P.deg + 1), P.coeff j := Finset.sum_nonneg fun j _ => P.nonneg j
    dsimp only [polySum]; linarith only [hnn]
  have hps_bd : ∀ (P : PosPoly) {a M : ℝ}, 0 ≤ a → a ≤ M → P.eval a ≤ polySum P * (1 + M) ^ P.deg := fun P {a M} ha haM => by
    have h1 : P.eval a ≤ (∑ j ∈ Finset.range (P.deg + 1), P.coeff j) * (1 + M) ^ P.deg := by
      unfold PosPoly.eval; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjd : j ≤ P.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : a ^ j ≤ (1 + M) ^ P.deg :=
        (pow_le_pow_left₀ ha (by linarith only [haM]) j).trans (pow_le_pow_right₀ (by linarith only [ha, haM]) hjd)
      exact mul_le_mul_of_nonneg_left hpow (P.nonneg j)
    have hle : ∑ j ∈ Finset.range (P.deg + 1), P.coeff j ≤ polySum P := by dsimp only [polySum]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg (by linarith only [ha, haM]) _))
  set Cgw : ℝ := √(∫ x in Ioi (0 : ℝ), (1 + x) ^ ((4 : ℕ) : ℝ) * gw 1 x) + 1
  have hCgw_pos : 0 < Cgw := by dsimp only [Cgw]; positivity
  set d_eig : ℕ := max Ncr.deg 1
  set d_env : ℕ := max tp.CP.deg (tp.K.deg + Ncol.deg)
  set d_C3 : ℕ := d_eig + Ncr.deg + d_env + 2
  set Cglob : ℝ := (polySum Ncr + 1) * polySum Ncr * Cgw *
    (polySum tp.CP + 2 * polySum tp.K * polySum Ncol) * (2 * Real.exp 7)
  have hCglob_pos : 0 < Cglob := by
    have := hps_pos Ncr; have := hps_pos tp.CP; have := hps_pos tp.K; have := hps_pos Ncol; positivity
  obtain ⟨Nimp_out, βimp, _, himp⟩ := central_impulse_path_bound PF C hP34 hρ hpν M₀ Ng 1 d_C3 1 6 zero_le_one (by norm_num)
  -- Near-set polynomial `N_near` for `|α_i t| ≤ N_near(as) * es * Ps^(3/2) * Δs * |s - t|`
  let N_near1 : PosPoly := (PosPoly.const (Cnear ^ 3 * (2 : ℝ) ^ (max tp.Xstar.deg tp.CP.deg)) (by positivity)).mul
    (N34.mul (tp.Xstar.add tp.CP))
  let N_near2 : PosPoly := (PosPoly.const (Cnear ^ 2 * (2 : ℝ) ^ tp.K.deg) (by positivity)).mul
    ((tp.K.mul Ncr).mul N34)
  let N_near : PosPoly := (Ncr.add posOneAdd).mul (N_near1.add N_near2)
  let Nfin : PosPoly := (PosPoly.const 2 two_pos).mul (Nimp_out.mul
    (N_near.add (PosPoly.const (Cglob * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity))))
  set βstar : ℝ := max (max (max (max βcol βcr) (max β34 βreg)) (max (max βsc βsp0) (max βexp βF))) (max βimp 16)
  have hβstar_min : βmin ≤ βstar :=
    hβcr_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  set as := refA ν (y.β s); set Ps := refP ν (y.β s)
  set Δs := deltaScale M₀ ρ as (y.β s); set Js := y.factorJ ν ρ s₀ s
  set Ds := PF.coupled (y.β s) hβs; set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has1 : 1 ≤ as := by linarith only [has50]
  have has0 : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
    hH1 hH2 hH3 hTube
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hsp0_all := hsp0 y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hcr_s := (hcr_bd (y.β s) hβs ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))).1
  have hcol_s := (hcol (y.β s) hβs ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))).2.1
  -- Masked field `Gu, Gv = R_t - k_t * (Fa_t - Fa_s)` on `Icc s₀ S × ℝ`
  let Gu : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
      (y.state t).remRu PF ρ χ F T ht x - y.k t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x) else 0 else 0
  let Gv : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
      (y.state t).remRv PF ρ χ F T ht x - y.k t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x) else 0 else 0
  have hFaUs_m : Measurable (refFaU ν (y.β s)) := by
    have heq : (fun x => if s ∈ Icc s₀ S then refFaU ν (y.β s) x else 0) = refFaU ν (y.β s) := by funext x; rw [ite_eq_left hs]
    exact heq ▸ (hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id))
  have hFaVs_m : Measurable (refFaV ν (y.β s)) := by
    have heq : (fun x => if s ∈ Icc s₀ S then refFaV ν (y.β s) x else 0) = refFaV ν (y.β s) := by funext x; rw [ite_eq_left hs]
    exact heq ▸ (hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id))
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p : ℝ × ℝ =>
        (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).remRu PF ρ χ F T h p.2 else 0 else 0) -
        (if p.1 ∈ Icc s₀ S then y.k p.1 else 0) * ((if p.1 ∈ Icc s₀ S then refFaU ν (y.β p.1) p.2 else 0) - refFaU ν (y.β s) p.2) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gu, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
      · simp only [Function.uncurry, Gu, ite_eq_right ht, zero_mul, sub_zero]
    rw [heq]; exact hreg_all.hm_Ru.sub ((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_FaU.sub (hFaUs_m.comp measurable_snd)))
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p : ℝ × ℝ =>
        (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).remRv PF ρ χ F T h p.2 else 0 else 0) -
        (if p.1 ∈ Icc s₀ S then y.k p.1 else 0) * ((if p.1 ∈ Icc s₀ S then refFaV ν (y.β p.1) p.2 else 0) - refFaV ν (y.β s) p.2) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gv, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
      · simp only [Function.uncurry, Gv, ite_eq_right ht, zero_mul, sub_zero]
    rw [heq]; exact hreg_all.hm_Rv.sub ((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_FaV.sub (hFaVs_m.comp measurable_snd)))
  -- Uniform polynomial envelope on `Icc s₀ S` (for `h34_meas` with constant path `fun _ => y.β s`!)
  have hG_pt : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      |Gu t x| + |Gv t x| ≤ (tp.CP.eval at' * Pt + tp.K.eval at' * (Ncol.eval at' * Pt + Ncol.eval as * Ps)) * (1 + x) ^ 2 := fun t ht x hx => by
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt0 : 0 < Pt := by linarith only [hFt.2.2.2.1]
    have hΔ1 : deltaScale M₀ ρ at' (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
    have hT3 := (hTube t ht hβt).2.2.2.1 x hx
    simp only [state_a_eq, state_P_eq] at hT3
    have hR_le : |(y.state t).remRu PF ρ χ F T hβt x| + |(y.state t).remRv PF ρ χ F T hβt x| ≤
        tp.CP.eval at' * Pt * (1 + x) ^ 2 := by
      have h1 : tp.CP.eval at' * Pt * deltaScale M₀ ρ at' (y.β t) * (1 + x) ^ 2 ≤ tp.CP.eval at' * Pt * (1 + x) ^ 2 := by
        have hA := mul_le_of_le_one_right (mul_nonneg (tp.CP.eval_nonneg hat0.le) hPt0.le) hΔ1
        exact mul_le_mul_of_nonneg_right hA (sq_nonneg (1 + x))
      linarith only [hT3, h1, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x), abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)]
    have hk_le : |y.k t| ≤ tp.K.eval at' := by
      have h1 : |y.k t| ≤ tp.K.eval at' * deltaScale M₀ ρ at' (y.β t) := (hTube t ht hβt).2.2.2.2.1
      exact h1.trans (mul_le_of_le_one_right (tp.K.eval_nonneg hat0.le) hΔ1)
    have hcol_t := (hcol (y.β t) hβt ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))).2.1 x hx
    have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
    have hFdiff : |refFaU ν (y.β t) x - refFaU ν (y.β s) x| + |refFaV ν (y.β t) x - refFaV ν (y.β s) x| ≤
        (Ncol.eval at' * Pt + Ncol.eval as * Ps) * (1 + x) ^ 2 := by
      have h1 := abs_sub (refFaU ν (y.β t) x) (refFaU ν (y.β s) x)
      have h2 := abs_sub (refFaV ν (y.β t) x) (refFaV ν (y.β s) x)
      have h3 := hcol_s x hx
      have h4 := mul_le_mul_of_nonneg_left h1x (add_nonneg (mul_nonneg (Ncol.eval_nonneg hat0.le) hPt0.le) (mul_nonneg (Ncol.eval_nonneg has0.le) hPs0.le))
      linarith only [h1, h2, hcol_t, h3, h4]
    have hGu_le : |Gu t x| ≤ |(y.state t).remRu PF ρ χ F T hβt x| + |y.k t| * |refFaU ν (y.β t) x - refFaU ν (y.β s) x| := by
      dsimp only [Gu]; rw [ite_eq_left ht, dite_eq_left hβt]
      have := abs_sub ((y.state t).remRu PF ρ χ F T hβt x) (y.k t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x))
      rw [abs_mul] at this; exact this
    have hGv_le : |Gv t x| ≤ |(y.state t).remRv PF ρ χ F T hβt x| + |y.k t| * |refFaV ν (y.β t) x - refFaV ν (y.β s) x| := by
      dsimp only [Gv]; rw [ite_eq_left ht, dite_eq_left hβt]
      have := abs_sub ((y.state t).remRv PF ρ χ F T hβt x) (y.k t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x))
      rw [abs_mul] at this; exact this
    have hmul := mul_le_mul hk_le hFdiff (add_nonneg (abs_nonneg _) (abs_nonneg _)) (tp.K.eval_nonneg hat0.le)
    linarith only [hGu_le, hGv_le, hR_le, hmul]
  -- Compact uniform bound `M_unif` on `Icc s₀ S` (for `h34_meas` measurability of `α_i`)
  have hca_cont : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := by
    have hbeta_c := hctx.cont_β
    refine fun t ht => ?_
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))) ν hν
    obtain ⟨_, ha', _, _⟩ := hFt.2.2.2.2.2.2.2.2.2.1
    exact ha'.continuousAt.comp_continuousWithinAt (hbeta_c t ht)
  have hcP_cont : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))) ν hν
    obtain ⟨_, hPd, _⟩ := hFt.2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  obtain ⟨M_unif, hM_unif⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((tp.CP.continuous_eval.comp_continuousOn hca_cont).mul hcP_cont).add
      ((tp.K.continuous_eval.comp_continuousOn hca_cont).mul
        (((Ncol.continuous_eval.comp_continuousOn hca_cont).mul hcP_cont).add continuousOn_const)))
  -- Apply `central_impulse_path_bound` to each `i ∈ centralModes`!
  have hmode_bd : ∀ i ∈ centralModes,
      let α : ℝ → ℝ := fun t => if t ∈ Icc s₀ S then (Ss.eig i + as) * Ss.psiFn i (Gu t) (Gv t) else 0
      let fi : ℝ → AugSpace as := fun t =>
        (((Js / y.factorJ ν ρ s₀ t * α t : ℝ)) : ℂ) • Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)
      IntegrableOn fi (Icc s₀ S) ∧
      IntegrableOn (fun t => Ss.augYNorm C.M (fi t)) (Icc s₀ S) ∧
      IntegrableOn (fun t => ‖(fi t).1‖) (Icc s₀ S) ∧
      (∫ t in Icc s₀ S, Ss.augYNorm C.M (fi t)) ≤
        Nimp_out.eval as * (N_near.eval as + Cglob * (M₀.coeff 0)⁻¹) * thetaCore ν ρ M₀ H' (y.state s) * Δs ∧
      (∫ t in Icc s₀ S, ‖(fi t).1‖) ≤
        Nimp_out.eval as * (N_near.eval as + Cglob * (M₀.coeff 0)⁻¹) * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := by
    intro i hi
    let α : ℝ → ℝ := fun t => if t ∈ Icc s₀ S then (Ss.eig i + as) * Ss.psiFn i (Gu t) (Gv t) else 0
    have hα_m : Measurable α := by
      have hpsi_m := ((h34_meas.2.2.2.2.2.2.2 i hi).2.2.2.2 s₀ S (fun _ => y.β s) Gu Gv
        (max 0 M_unif) 2 hctx.s₀_lt_s₁ continuousOn_const
        (fun _ _ => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
        hGu_m hGv_m fun t ht x hx => by
          have h1 := hM_unif t ht; rw [Real.norm_eq_abs] at h1
          exact (hG_pt t ht x hx).trans (mul_le_mul_of_nonneg_right (((le_abs_self _).trans h1).trans (le_max_right 0 M_unif)) (sq_nonneg (1 + x)))).1
      have heq : α = fun t => (Ss.eig i + as) *
          ((Icc s₀ S).indicator (fun t => if h : βmin ≤ y.β s then (PF.five (y.β s) h).psiFn i (Gu t) (Gv t) else 0) t) := by
        ext t; by_cases ht : t ∈ Icc s₀ S
        · simp only [α, ite_eq_left ht, Set.indicator_of_mem ht, dite_eq_left hβs]; rfl
        · simp only [α, ite_eq_right ht, Set.indicator_of_notMem ht, mul_zero]
      rw [heq]; exact measurable_const.mul hpsi_m
    have heig_bd : |Ss.eig i + as| ≤ Ncr.eval as + as := by
      have h1 := abs_add_le (Ss.eig i) as
      rw [abs_of_pos has0] at h1
      have h2 := (hcr_s i hi).2.1.trans (div_le_self (Ncr.eval_nonneg has0.le) hPs1)
      linarith only [h1, h2]
    set Anear : ℝ := N_near.eval as * (y.state s).speedE ν ρ * Ps ^ (3 / 2 : ℝ) * Δs
    have hAn_nn : 0 ≤ Anear := by
      have := N_near.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity
    have hnear_α : ∀ t ∈ Icc s₀ S, |refA ν (y.β t) - as| ≤ 1 → |α t| ≤ Anear * |s - t| ^ 1 := fun t ht hnear => by
      have hβt := hβ_min t ht
      set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt0 : 0 < Pt := by linarith only [hFt.2.2.2.1]
      have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))]
      have hΔt0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβt0 _)
      have hnear_sp := hsp0_all.2.2.2.2.1 s hs t ht hnear
      have hPt_le : Pt ≤ Cnear * Ps := by
        have h1 := hnear_sp.1
        rw [le_div_iff₀ hPt0] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hCnear1] : 0 ≤ Cnear)
        rw [← mul_assoc, mul_inv_cancel₀ (by linarith only [hCnear1]), one_mul] at h2
        linarith only [h2]
      have hΔt_le : Δt ≤ Cnear * Δs := hnear_sp.2.2.2.1
      have hlog_le : |Real.log (y.β t) - Real.log (y.β s)| ≤ Cnear * (y.state s).speedE ν ρ * |s - t| := by
        have := hnear_sp.2.2.2.2; rwa [abs_sub_comm t s] at this
      have hat_le : at' ≤ as + 1 := by linarith only [(abs_le.mp hnear).2]
      -- Measurability & `MemLp` of `Ru_t, Rv_t` and `FaUt - FaUs, FaVt - FaVs` at `at'` and `as`
      have hRu_m : Measurable ((y.state t).remRu PF ρ χ F T hβt) := by
        have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T h x else 0 else 0) =
            (y.state t).remRu PF ρ χ F T hβt := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
        exact heq ▸ (hreg_all.hm_Ru.comp (measurable_const.prodMk measurable_id))
      have hRv_m : Measurable ((y.state t).remRv PF ρ χ F T hβt) := by
        have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T h x else 0 else 0) =
            (y.state t).remRv PF ρ χ F T hβt := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
        exact heq ▸ (hreg_all.hm_Rv.comp (measurable_const.prodMk measurable_id))
      have hFaUt_m : Measurable (refFaU ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then refFaU ν (y.β t) x else 0) = refFaU ν (y.β t) := by funext x; rw [ite_eq_left ht]
        exact heq ▸ (hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id))
      have hFaVt_m : Measurable (refFaV ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then refFaV ν (y.β t) x else 0) = refFaV ν (y.β t) := by funext x; rw [ite_eq_left ht]
        exact heq ▸ (hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id))
      have hR_pt : ∀ x ≥ 0, |(y.state t).remRu PF ρ χ F T hβt x| + |(y.state t).remRv PF ρ χ F T hβt x| ≤
          tp.CP.eval at' * Pt * Δt * (1 + x) ^ 2 := fun x hx => by
        have hT3 := (hTube t ht hβt).2.2.2.1 x hx; simp only [state_a_eq, state_P_eq] at hT3
        linarith only [hT3, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x), abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)]
      have hRu_mem_t := memLp_ouMeasure_of_poly_bound (M := tp.CP.eval at' * Pt * Δt) hat0 2 hRu_m
        fun x hx => by linarith only [hR_pt x hx, abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
      have hRv_mem_t := memLp_ouMeasure_of_poly_bound (M := tp.CP.eval at' * Pt * Δt) hat0 2 hRv_m
        fun x hx => by linarith only [hR_pt x hx, abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x)]
      have hRu_mem_s := memLp_ouMeasure_of_poly_bound (M := tp.CP.eval at' * Pt * Δt) has0 2 hRu_m
        fun x hx => by linarith only [hR_pt x hx, abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
      have hRv_mem_s := memLp_ouMeasure_of_poly_bound (M := tp.CP.eval at' * Pt * Δt) has0 2 hRv_m
        fun x hx => by linarith only [hR_pt x hx, abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x)]
      have hcol_t := (hcol (y.β t) hβt ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))).2.1
      have hFdiff_memU : MemLp (fun x => ((refFaU ν (y.β t) x - refFaU ν (y.β s) x : ℝ) : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval at' * Pt + Ncol.eval as * Ps) has0 1 (hFaUt_m.sub hFaUs_m) fun x hx => by
          have h1 := abs_sub (refFaU ν (y.β t) x) (refFaU ν (y.β s) x)
          have h2 := hcol_t x hx; have h3 := hcol_s x hx; rw [pow_one]
          linarith only [h1, h2, h3, abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refFaV ν (y.β s) x)]
      have hFdiff_memV : MemLp (fun x => ((refFaV ν (y.β t) x - refFaV ν (y.β s) x : ℝ) : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval at' * Pt + Ncol.eval as * Ps) has0 1 (hFaVt_m.sub hFaVs_m) fun x hx => by
          have h1 := abs_sub (refFaV ν (y.β t) x) (refFaV ν (y.β s) x)
          have h2 := hcol_t x hx; have h3 := hcol_s x hx; rw [pow_one]
          linarith only [h1, h2, h3, abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaU ν (y.β s) x)]
      -- Linearity of `Ss.psiFn i`: `Ss.psiFn i (Gu t) (Gv t) = Ss.psiFn i Ru_t Rv_t - y.k t * Ss.psiFn i (Fa_t - Fa_s)`
      have hpsi_sp : Ss.psiFn i (Gu t) (Gv t) =
          Ss.psiFn i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) +
          (-(y.k t)) * Ss.psiFn i (fun z => refFaU ν (y.β t) z - refFaU ν (y.β s) z)
            (fun z => refFaV ν (y.β t) z - refFaV ν (y.β s) z) := by
        have hGu_eq : Gu t = fun z => (y.state t).remRu PF ρ χ F T hβt z + (-(y.k t)) * (refFaU ν (y.β t) z - refFaU ν (y.β s) z) := by
          funext z; dsimp only [Gu]; rw [ite_eq_left ht, dite_eq_left hβt]; ring
        have hGv_eq : Gv t = fun z => (y.state t).remRv PF ρ χ F T hβt z + (-(y.k t)) * (refFaV ν (y.β t) z - refFaV ν (y.β s) z) := by
          funext z; dsimp only [Gv]; rw [ite_eq_left ht, dite_eq_left hβt]; ring
        rw [hGu_eq, hGv_eq, psiFn_add_of_memLp Ss i hRu_mem_s hRv_mem_s (by
            have h1 : (fun x => (((-(y.k t)) * (refFaU ν (y.β t) x - refFaU ν (y.β s) x) : ℝ) : ℂ)) =
                fun x => ((-(y.k t) : ℝ) : ℂ) * ((refFaU ν (y.β t) x - refFaU ν (y.β s) x : ℝ) : ℂ) := by funext x; push_cast; rfl
            rw [h1]; exact hFdiff_memU.const_mul _) (by
            have h1 : (fun x => (((-(y.k t)) * (refFaV ν (y.β t) x - refFaV ν (y.β s) x) : ℝ) : ℂ)) =
                fun x => ((-(y.k t) : ℝ) : ℂ) * ((refFaV ν (y.β t) x - refFaV ν (y.β s) x : ℝ) : ℂ) := by funext x; push_cast; rfl
            rw [h1]; exact hFdiff_memV.const_mul _),
          psiFn_smul_of_memLp Ss i (-(y.k t)) hFdiff_memU hFdiff_memV]
      -- Term 1: `|Ss.psiFn i Ru_t Rv_t| ≤ N_near1(as) * es * Ps * Δs * |s - t|` via `h34_gauss` + `psiFn_remR_eq_zero`
      have hterm1 : |Ss.psiFn i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt)| ≤
          N_near1.eval as * (y.state s).speedE ν ρ * Ps ^ (3 / 2 : ℝ) * Δs * |s - t| := by
        have hpsi_zero : (PF.five (y.β t) hβt).psiFn i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) = 0 := by
          have hU_m : Measurable ((y.state t).augUu ν ρ χ F) := by
            have heq : (fun x => if t ∈ Icc s₀ S then (y.state t).augUu ν ρ χ F x else 0) = (y.state t).augUu ν ρ χ F := by funext x; rw [ite_eq_left ht]
            exact heq ▸ (hreg_all.hm_Uu.comp (measurable_const.prodMk measurable_id))
          have hV_m : Measurable ((y.state t).augUv ν ρ χ T) := by
            have heq : (fun x => if t ∈ Icc s₀ S then (y.state t).augUv ν ρ χ T x else 0) = (y.state t).augUv ν ρ χ T := by funext x; rw [ite_eq_left ht]
            exact heq ▸ (hreg_all.hm_Uv.comp (measurable_const.prodMk measurable_id))
          have hRu_eq : (y.state t).augUu ν ρ χ F = fun x => (y.state t).remRu PF ρ χ F T hβt x +
              (y.state t).modeQ PF ρ χ F T hβt .weak * (PF.five (y.β t) hβt).phiU .weak x +
              (y.state t).modeQ PF ρ χ F T hβt .amp * (PF.five (y.β t) hβt).phiU .amp x := by
            funext x; dsimp only [ChartState.remRu, ChartTraj.state]; ring
          have hRv_eq : (y.state t).augUv ν ρ χ T = fun x => (y.state t).remRv PF ρ χ F T hβt x +
              (y.state t).modeQ PF ρ χ F T hβt .weak * (PF.five (y.β t) hβt).phiV .weak x +
              (y.state t).modeQ PF ρ χ F T hβt .amp * (PF.five (y.β t) hβt).phiV .amp x := by
            funext x; dsimp only [ChartState.remRv, ChartTraj.state]; ring
          have hU_mem : MemLp (fun x => ((y.state t).augUu ν ρ χ F x : ℂ)) 2 (ouMeasure at') := by
            rw [hRu_eq]
            have h1 : (fun x => ((((y.state t).remRu PF ρ χ F T hβt x +
                (y.state t).modeQ PF ρ χ F T hβt .weak * (PF.five (y.β t) hβt).phiU .weak x +
                (y.state t).modeQ PF ρ χ F T hβt .amp * (PF.five (y.β t) hβt).phiU .amp x) : ℝ) : ℂ)) =
                fun x => ((y.state t).remRu PF ρ χ F T hβt x : ℂ) +
                  (((y.state t).modeQ PF ρ χ F T hβt .weak : ℝ) : ℂ) * ((PF.five (y.β t) hβt).phiU .weak x : ℂ) +
                  (((y.state t).modeQ PF ρ χ F T hβt .amp : ℝ) : ℂ) * ((PF.five (y.β t) hβt).phiU .amp x : ℂ) := by funext x; push_cast; ring
            rw [h1]
            exact (hRu_mem_t.add ((toLpOU_phi_eq (PF.five (y.β t) hβt) .weak).2.1.const_mul _)).add
              ((toLpOU_phi_eq (PF.five (y.β t) hβt) .amp).2.1.const_mul _)
          have hV_mem : MemLp (fun x => ((y.state t).augUv ν ρ χ T x : ℂ)) 2 (ouMeasure at') := by
            rw [hRv_eq]
            have h1 : (fun x => ((((y.state t).remRv PF ρ χ F T hβt x +
                (y.state t).modeQ PF ρ χ F T hβt .weak * (PF.five (y.β t) hβt).phiV .weak x +
                (y.state t).modeQ PF ρ χ F T hβt .amp * (PF.five (y.β t) hβt).phiV .amp x) : ℝ) : ℂ)) =
                fun x => ((y.state t).remRv PF ρ χ F T hβt x : ℂ) +
                  (((y.state t).modeQ PF ρ χ F T hβt .weak : ℝ) : ℂ) * ((PF.five (y.β t) hβt).phiV .weak x : ℂ) +
                  (((y.state t).modeQ PF ρ χ F T hβt .amp : ℝ) : ℂ) * ((PF.five (y.β t) hβt).phiV .amp x : ℂ) := by funext x; push_cast; ring
            rw [h1]
            exact (hRv_mem_t.add ((toLpOU_phi_eq (PF.five (y.β t) hβt) .weak).2.2.const_mul _)).add
              ((toLpOU_phi_eq (PF.five (y.β t) hβt) .amp).2.2.const_mul _)
          exact psiFn_remR_eq_zero PF hβt hU_mem hV_mem hi
        have hT6 : x2Norm at' ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) ≤
            tp.Xstar.eval at' * Pt * Δt := (hTube t ht hβt).2.2.2.2.2.2.2
        have hg := h34_gauss (y.β s) hβs (y.β t) hβt
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
          hnear i hi ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt)
          (tp.Xstar.eval at' * Pt * Δt) (tp.CP.eval at' * Pt * Δt)
          (by have := tp.Xstar.eval_nonneg hat0.le; positivity) (by have := tp.CP.eval_nonneg hat0.le; positivity)
          hRu_mem_t hRv_mem_t hRu_mem_s hRv_mem_s hpsi_zero hT6 hR_pt
        have hX_le : tp.Xstar.eval at' ≤ (2 : ℝ) ^ max tp.Xstar.deg tp.CP.deg * tp.Xstar.eval as :=
          ((tp.Xstar.eval_mono hat0.le hat_le).trans (posPoly_eval_add_one_le tp.Xstar has1)).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (le_max_left _ _)) (tp.Xstar.eval_nonneg has0.le))
        have hCP_le : tp.CP.eval at' ≤ (2 : ℝ) ^ max tp.Xstar.deg tp.CP.deg * tp.CP.eval as :=
          ((tp.CP.eval_mono hat0.le hat_le).trans (posPoly_eval_add_one_le tp.CP has1)).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (le_max_right _ _)) (tp.CP.eval_nonneg has0.le))
        have hsum_le : tp.Xstar.eval at' * Pt * Δt + tp.CP.eval at' * Pt * Δt ≤
            Cnear ^ 2 * (2 : ℝ) ^ max tp.Xstar.deg tp.CP.deg * (tp.Xstar.eval as + tp.CP.eval as) * Ps * Δs := by
          have hPΔ : Pt * Δt ≤ Cnear ^ 2 * (Ps * Δs) := by
            have := mul_le_mul hPt_le hΔt_le hΔt0.le (by positivity : 0 ≤ Cnear * Ps); linarith only [this]
          have h1 := mul_le_mul (add_le_add hX_le hCP_le) hPΔ (mul_nonneg hPt0.le hΔt0.le)
            (by have := tp.Xstar.eval_nonneg has0.le; have := tp.CP.eval_nonneg has0.le; positivity)
          linarith only [h1]
        have hPs_le32 : Ps ≤ Ps ^ (3 / 2 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one Ps]
          exact Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
        have hN1_eq : N_near1.eval as = Cnear ^ 3 * (2 : ℝ) ^ max tp.Xstar.deg tp.CP.deg *
            (N34.eval as * (tp.Xstar.eval as + tp.CP.eval as)) := by
          dsimp only [N_near1]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
        have h1 := hg.trans (mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (N34.eval_nonneg has0.le)) hsum_le
          (by have := tp.Xstar.eval_nonneg hat0.le; have := tp.CP.eval_nonneg hat0.le; positivity)
          (by have := N34.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity))
        have h2 := mul_le_mul_of_nonneg_left hPs_le32 (show 0 ≤ N_near1.eval as * (y.state s).speedE ν ρ * Δs * |s - t| by
          have := N_near1.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
        rw [hN1_eq] at h2 ⊢; linarith only [h1, h2]
      -- Term 2: `|y.k t * Ss.psiFn i (Fa_t - Fa_s)| ≤ N_near2(as) * es * Ps^(3/2) * Δs * |s - t|`
      have hterm2 : |(-(y.k t)) * Ss.psiFn i (fun z => refFaU ν (y.β t) z - refFaU ν (y.β s) z)
          (fun z => refFaV ν (y.β t) z - refFaV ν (y.β s) z)| ≤
          N_near2.eval as * (y.state s).speedE ν ρ * Ps ^ (3 / 2 : ℝ) * Δs * |s - t| := by
        rw [abs_mul, abs_neg]
        have hk_le : |y.k t| ≤ (2 : ℝ) ^ tp.K.deg * tp.K.eval as * (Cnear * Δs) := by
          have h1 : |y.k t| ≤ tp.K.eval at' * Δt := (hTube t ht hβt).2.2.2.2.1
          have h2 : tp.K.eval at' ≤ (2 : ℝ) ^ tp.K.deg * tp.K.eval as :=
            (tp.K.eval_mono hat0.le hat_le).trans (posPoly_eval_add_one_le tp.K has1)
          exact h1.trans (mul_le_mul h2 hΔt_le hΔt0.le (by have := tp.K.eval_nonneg has0.le; positivity))
        have hpsi_F : |Ss.psiFn i (fun z => refFaU ν (y.β t) z - refFaU ν (y.β s) z)
            (fun z => refFaV ν (y.β t) z - refFaV ν (y.β s) z)| ≤
            Ncr.eval as * (N34.eval as * (Cnear * (y.state s).speedE ν ρ * |s - t|) * Ps ^ (3 / 2 : ℝ)) := by
          have h1 := abs_psiFn_le_opNorm_mul_x2Norm Ss i hFdiff_memU hFdiff_memV
          have hx2 := (h34_c2 (y.β s) (y.β t)
            ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
            ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
            hnear).2
          have h2 := hx2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (N34.eval_nonneg has0.le)) (Real.rpow_nonneg hPs0.le _))
          exact h1.trans (mul_le_mul (hcr_s i hi).2.2.1 h2 (x2Norm_nonneg _ _ _) (Ncr.eval_nonneg has0.le))
        have hN2_eq : N_near2.eval as = Cnear ^ 2 * (2 : ℝ) ^ tp.K.deg * (tp.K.eval as * Ncr.eval as * N34.eval as) := by
          dsimp only [N_near2]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
        have hmul := mul_le_mul hk_le hpsi_F (abs_nonneg _) (by have := tp.K.eval_nonneg has0.le; positivity)
        rw [hN2_eq]; linarith only [hmul]
      -- Combine with `|Ss.eig i + as| ≤ Ncr.eval as + as ≤ (Ncr + posOneAdd).eval as`
      dsimp only [α]; rw [ite_eq_left ht, abs_mul, pow_one, hpsi_sp]
      have htri := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      have heig2 : |Ss.eig i + as| ≤ (Ncr.add posOneAdd).eval as := by
        rw [PosPoly.eval_add, eval_posOneAdd]; linarith only [heig_bd]
      have hN_eq : N_near.eval as = (Ncr.add posOneAdd).eval as * (N_near1.eval as + N_near2.eval as) := by
        dsimp only [N_near]; simp only [PosPoly.eval_mul, PosPoly.eval_add]
      have hmul := mul_le_mul heig2 htri (abs_nonneg _) ((Ncr.add posOneAdd).eval_nonneg has0.le)
      dsimp only [Anear]; rw [hN_eq]; linarith only [hmul]
    -- Global bound `|α t| ≤ Cglob * (1 + M)^d_C3 * exp (1 * M)`
    have hglob_α : ∀ t ∈ Icc s₀ S,
        let M := max as (refA ν (y.β t))
        |α t| ≤ Cglob * (1 + M) ^ d_C3 * Real.exp (1 * M) := fun t ht => by
      set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set M := max as at'
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hM0 : 0 < M := lt_of_lt_of_le has0 (le_max_left as at')
      have h1M : 1 ≤ 1 + M := by linarith only [hM0]
      have hGu_tm : Measurable (Gu t) := hGu_m.comp (measurable_const.prodMk measurable_id)
      have hGv_tm : Measurable (Gv t) := hGv_m.comp (measurable_const.prodMk measurable_id)
      have hG_memU : MemLp (fun x => (Gu t x : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound (M := tp.CP.eval at' * Pt + tp.K.eval at' * (Ncol.eval at' * Pt + Ncol.eval as * Ps)) has0 2 hGu_tm
          fun x hx => by linarith only [hG_pt t ht x hx, abs_nonneg (Gv t x)]
      have hG_memV : MemLp (fun x => (Gv t x : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound (M := tp.CP.eval at' * Pt + tp.K.eval at' * (Ncol.eval at' * Pt + Ncol.eval as * Ps)) has0 2 hGv_tm
          fun x hx => by linarith only [hG_pt t ht x hx, abs_nonneg (Gu t x)]
      have hx2_G : x2Norm as (Gu t) (Gv t) ≤
          (tp.CP.eval at' * Pt + tp.K.eval at' * (Ncol.eval at' * Pt + Ncol.eval as * Ps)) * Cgw := by
        have hB_nn : 0 ≤ tp.CP.eval at' * Pt + tp.K.eval at' * (Ncol.eval at' * Pt + Ncol.eval as * Ps) := by
          have := tp.CP.eval_nonneg hat0.le; have := tp.K.eval_nonneg hat0.le
          have := Ncol.eval_nonneg hat0.le; have := Ncol.eval_nonneg has0.le
          have hPt0 : 0 < Pt := by linarith only [hFt.2.2.2.1]
          positivity
        have h1 := x2Norm_le_of_poly_bound has1 hB_nn 2 hGu_tm hGv_tm (hG_pt t ht)
        have h2 : √(∫ x in Ioi (0 : ℝ), (1 + x) ^ ((2 * 2 : ℕ) : ℝ) * gw 1 x) ≤ Cgw := by
          dsimp only [Cgw]; norm_num
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hB_nn)
      have hPt_exp : Pt ≤ 2 * Real.exp 7 * (1 + M) ^ 2 * Real.exp (1 * M) := by
        have h1 := (hexp_cmp (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))).2.2.2.1
        have h2 : at' ^ 2 ≤ (1 + M) ^ 2 := pow_le_pow_left₀ hat0.le (by linarith only [le_max_right as at']) 2
        have h3 : Real.exp (at' / 2) ≤ Real.exp (1 * M) := Real.exp_le_exp.mpr (by linarith only [hat0, le_max_right as at'])
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 (Real.exp_pos _).le (by positivity))
      have hPs_exp : Ps ≤ 2 * Real.exp 7 * (1 + M) ^ 2 * Real.exp (1 * M) := by
        have h1 := (hexp_cmp (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))).2.2.2.1
        have h2 : as ^ 2 ≤ (1 + M) ^ 2 := pow_le_pow_left₀ has0.le (by linarith only [le_max_left as at']) 2
        have h3 : Real.exp (as / 2) ≤ Real.exp (1 * M) := Real.exp_le_exp.mpr (by linarith only [has0, le_max_left as at'])
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 (Real.exp_pos _).le (by positivity))
      have heig_M : |Ss.eig i + as| ≤ (polySum Ncr + 1) * (1 + M) ^ d_eig := by
        have h1 := hps_bd Ncr has0.le (le_max_left as at')
        have h2 : (1 + M) ^ Ncr.deg ≤ (1 + M) ^ d_eig := pow_le_pow_right₀ h1M (le_max_left _ _)
        have h3 : as ≤ (1 + M) ^ d_eig := by
          refine (by linarith only [le_max_left as at'] : as ≤ 1 + M).trans ?_
          conv_lhs => rw [← pow_one (1 + M)]
          exact pow_le_pow_right₀ h1M (le_max_right _ _)
        have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (hps_pos Ncr).le)
        linarith only [heig_bd, h4, h3]
      have hcr_M : ‖Ss.psi i‖ ≤ polySum Ncr * (1 + M) ^ Ncr.deg :=
        (hcr_s i hi).2.2.1.trans (hps_bd Ncr has0.le (le_max_left as at'))
      have hB_M : tp.CP.eval at' * Pt + tp.K.eval at' * (Ncol.eval at' * Pt + Ncol.eval as * Ps) ≤
          (polySum tp.CP + 2 * polySum tp.K * polySum Ncol) * (1 + M) ^ d_env * (2 * Real.exp 7 * (1 + M) ^ 2 * Real.exp (1 * M)) := by
        have hCP_M : tp.CP.eval at' ≤ polySum tp.CP * (1 + M) ^ d_env :=
          (hps_bd tp.CP hat0.le (le_max_right as at')).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1M (le_max_left _ _)) (hps_pos tp.CP).le)
        have hKN_M : tp.K.eval at' * (Ncol.eval at' + Ncol.eval as) ≤ 2 * polySum tp.K * polySum Ncol * (1 + M) ^ d_env := by
          have hK := hps_bd tp.K hat0.le (le_max_right as at')
          have hNt := hps_bd Ncol hat0.le (le_max_right as at')
          have hNs := hps_bd Ncol has0.le (le_max_left as at')
          have h1 := mul_le_mul hK (add_le_add hNt hNs) (add_nonneg (Ncol.eval_nonneg hat0.le) (Ncol.eval_nonneg has0.le))
            (by have := hps_pos tp.K; positivity)
          have hpow : (1 + M) ^ tp.K.deg * (1 + M) ^ Ncol.deg ≤ (1 + M) ^ d_env := by
            rw [← pow_add]; exact pow_le_pow_right₀ h1M (le_max_right _ _)
          have h2 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * polySum tp.K * polySum Ncol by have := hps_pos tp.K; have := hps_pos Ncol; positivity)
          linarith only [h1, h2]
        have h1 : tp.CP.eval at' * Pt + tp.K.eval at' * (Ncol.eval at' * Pt + Ncol.eval as * Ps) ≤
            (tp.CP.eval at' + tp.K.eval at' * (Ncol.eval at' + Ncol.eval as)) * (2 * Real.exp 7 * (1 + M) ^ 2 * Real.exp (1 * M)) := by
          have hA := mul_le_mul_of_nonneg_left hPt_exp (tp.CP.eval_nonneg hat0.le)
          have hB := mul_le_mul_of_nonneg_left hPt_exp (mul_nonneg (tp.K.eval_nonneg hat0.le) (Ncol.eval_nonneg hat0.le))
          have hC := mul_le_mul_of_nonneg_left hPs_exp (mul_nonneg (tp.K.eval_nonneg hat0.le) (Ncol.eval_nonneg has0.le))
          linarith only [hA, hB, hC]
        have h2 := mul_le_mul_of_nonneg_right (add_le_add hCP_M hKN_M) (show 0 ≤ 2 * Real.exp 7 * (1 + M) ^ 2 * Real.exp (1 * M) by positivity)
        linarith only [h1, h2]
      dsimp only [α]; rw [ite_eq_left ht, abs_mul]
      have hpsi_bd := (abs_psiFn_le_opNorm_mul_x2Norm Ss i hG_memU hG_memV).trans
        (mul_le_mul hcr_M (hx2_G.trans (mul_le_mul_of_nonneg_right hB_M hCgw_pos.le)) (x2Norm_nonneg _ _ _)
          (by have := hps_pos Ncr; positivity))
      have hmul := mul_le_mul heig_M hpsi_bd (abs_nonneg _) (by have := hps_pos Ncr; positivity)
      refine hmul.trans_eq ?_
      dsimp only [Cglob, d_C3]
      rw [pow_add, pow_add, pow_add]; ring
    have himp_i := himp y s₀ S s hs hβs i hi α Anear Cglob hctx.toChartPathCtx
      ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)) hH1 hα_m hAn_nn hCglob_pos.le hnear_α hglob_α
    have hP6_le : Cglob / Ps ^ (6 : ℝ) ≤ Cglob * (M₀.coeff 0)⁻¹ * Ps ^ (-pExp ρ) * Δs := by
      have hP4 := (hsc_all s hs).2.2.2.2.2.2.2.2
      have h64 : Ps ^ (-6 : ℝ) ≤ Ps ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
      rw [div_eq_mul_inv, ← Real.rpow_neg hPs0.le]
      have h1 := mul_le_mul_of_nonneg_left (h64.trans hP4) hCglob_pos.le
      linarith only [h1]
    have hθ_eP : (y.state s).speedE ν ρ * Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
      thetaCore_ge_e_P (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
    have hθ_Pp : Ps ^ (-pExp ρ) ≤ thetaCore ν ρ M₀ H' (y.state s) :=
      thetaCore_ge_P_neg_p (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
    refine ⟨himp_i.1, himp_i.2.1, himp_i.2.2.1, ?_, ?_⟩
    · have hA1 : Anear / (Ps * as ^ 1) ≤ N_near.eval as * ((y.state s).speedE ν ρ * Ps) * Δs := by
        dsimp only [Anear]; rw [pow_one]
        have hP_rat : Ps ^ (3 / 2 : ℝ) / (Ps * as) ≤ Ps := by
          rw [div_le_iff₀ (mul_pos hPs0 has0)]
          have h1 : Ps ^ (3 / 2 : ℝ) ≤ Ps ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
          rw [show Ps ^ (2 : ℝ) = Ps * Ps by rw [← sq]; norm_cast] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hPs0.le has1) hPs0.le)
        have h1 := mul_le_mul_of_nonneg_left hP_rat
          (show 0 ≤ N_near.eval as * (y.state s).speedE ν ρ * Δs by have := N_near.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
        have hrew : N_near.eval as * (y.state s).speedE ν ρ * Ps ^ (3 / 2 : ℝ) * Δs / (Ps * as) =
            N_near.eval as * (y.state s).speedE ν ρ * Δs * (Ps ^ (3 / 2 : ℝ) / (Ps * as)) := by ring
        rw [hrew]; linarith only [h1]
      have hsum : Anear / (Ps * as ^ 1) + Cglob / Ps ^ (6 : ℝ) ≤
          (N_near.eval as + Cglob * (M₀.coeff 0)⁻¹) * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_eP (N_near.eval_nonneg has0.le)) hΔs0.le
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_Pp (show 0 ≤ Cglob * (M₀.coeff 0)⁻¹ by have := M₀.pos_zero; positivity)) hΔs0.le
        linarith only [hA1, hP6_le, h1, h2]
      exact himp_i.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hsum (Nimp_out.eval_nonneg has0.le)).trans_eq (by ring))
    · have hA1 : Anear / as ^ 1 ≤ N_near.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs := by
        dsimp only [Anear]; rw [pow_one]
        have hP_rat : Ps ^ (3 / 2 : ℝ) / as ≤ Ps * Ps := by
          have h1 : Ps ^ (3 / 2 : ℝ) ≤ Ps ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
          rw [show Ps ^ (2 : ℝ) = Ps * Ps by rw [← sq]; norm_cast] at h1
          exact (div_le_self (Real.rpow_nonneg hPs0.le _) has1).trans h1
        have h1 := mul_le_mul_of_nonneg_left hP_rat
          (show 0 ≤ N_near.eval as * (y.state s).speedE ν ρ * Δs by have := N_near.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
        have hrew : N_near.eval as * (y.state s).speedE ν ρ * Ps ^ (3 / 2 : ℝ) * Δs / as =
            N_near.eval as * (y.state s).speedE ν ρ * Δs * (Ps ^ (3 / 2 : ℝ) / as) := by ring
        rw [hrew]; linarith only [h1]
      have hP6_X : Cglob / Ps ^ (6 : ℝ) ≤ Cglob * (M₀.coeff 0)⁻¹ * Ps ^ (-pExp ρ) * Ps * Δs :=
        hP6_le.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
          (by have := M₀.pos_zero; exact mul_nonneg (by positivity) (Real.rpow_nonneg hPs0.le _)) hPs1) hΔs0.le)
      have hsum : Anear / as ^ 1 + Cglob / Ps ^ (6 : ℝ) ≤
          (N_near.eval as + Cglob * (M₀.coeff 0)⁻¹) * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_eP (N_near.eval_nonneg has0.le)) hPs0.le) hΔs0.le
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_Pp
          (show 0 ≤ Cglob * (M₀.coeff 0)⁻¹ by have := M₀.pos_zero; positivity)) hPs0.le) hΔs0.le
        linarith only [hA1, hP6_X, h1, h2]
      exact himp_i.2.2.2.2.trans ((mul_le_mul_of_nonneg_left hsum (Nimp_out.eval_nonneg has0.le)).trans_eq (by ring))
  -- Combine `i = .weak` and `i = .amp` into `fC3`!
  have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
  have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
  have hbw := hmode_bd .weak hw_mem
  have hba := hmode_bd .amp ha_mem
  let fw : ℝ → AugSpace as := fun t =>
    (((Js / y.factorJ ν ρ s₀ t * (if t ∈ Icc s₀ S then (Ss.eig .weak + as) * Ss.psiFn .weak (Gu t) (Gv t) else 0) : ℝ)) : ℂ) •
      Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)
  let fa : ℝ → AugSpace as := fun t =>
    (((Js / y.factorJ ν ρ s₀ t * (if t ∈ Icc s₀ S then (Ss.eig .amp + as) * Ss.psiFn .amp (Gu t) (Gv t) else 0) : ℝ)) : ℂ) •
      Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)
  let fC3 := rawRowKernel PF ρ y s₀ s hβs
    (fun t x => if ht : βmin ≤ y.β t then
      ∑ i ∈ centralModes, (Ss.eig i + as) *
        Ss.psiFn i
          (fun z => (y.state t).remRu PF ρ χ F T ht z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
          (fun z => (y.state t).remRv PF ρ χ F T ht z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
        Ss.phiU i x else 0)
    (fun t x => if ht : βmin ≤ y.β t then
      ∑ i ∈ centralModes, (Ss.eig i + as) *
        Ss.psiFn i
          (fun z => (y.state t).remRu PF ρ χ F T ht z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
          (fun z => (y.state t).remRv PF ρ χ F T ht z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
        Ss.phiV i x else 0)
  have hfC3_eq : ∀ t ∈ Icc s₀ S, fC3 t = fw t + fa t := fun t ht => by
    have hβt := hβ_min t ht
    set cw : ℝ := (Ss.eig .weak + as) * Ss.psiFn .weak (Gu t) (Gv t)
    set ca : ℝ := (Ss.eig .amp + as) * Ss.psiFn .amp (Gu t) (Gv t)
    have hGu_eq : (fun z => (y.state t).remRu PF ρ χ F T hβt z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z)) = Gu t := by
      funext z; dsimp only [Gu]; rw [ite_eq_left ht, dite_eq_left hβt]
    have hGv_eq : (fun z => (y.state t).remRv PF ρ χ F T hβt z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) = Gv t := by
      funext z; dsimp only [Gv]; rw [ite_eq_left ht, dite_eq_left hβt]
    have hphi_w := toLpOU_phi_eq Ss .weak
    have hphi_a := toLpOU_phi_eq Ss .amp
    have hU : (fun x => (((if h : βmin ≤ y.β t then
        ∑ i ∈ centralModes, (Ss.eig i + as) *
          Ss.psiFn i
            (fun z => (y.state t).remRu PF ρ χ F T h z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
            (fun z => (y.state t).remRv PF ρ χ F T h z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
          Ss.phiU i x else 0) : ℝ) : ℂ)) =
        fun x => ((cw : ℝ) : ℂ) * (Ss.phiU .weak x : ℂ) + ((ca : ℝ) : ℂ) * (Ss.phiU .amp x : ℂ) := by
      funext x; rw [dite_eq_left hβt, hGu_eq, hGv_eq]
      simp only [centralModes, Finset.sum_insert, Finset.mem_singleton, reduceCtorEq, not_false_eq_true, Finset.sum_singleton]
      dsimp only [cw, ca]; push_cast; ring
    have hV : (fun x => (((if h : βmin ≤ y.β t then
        ∑ i ∈ centralModes, (Ss.eig i + as) *
          Ss.psiFn i
            (fun z => (y.state t).remRu PF ρ χ F T h z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
            (fun z => (y.state t).remRv PF ρ χ F T h z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
          Ss.phiV i x else 0) : ℝ) : ℂ)) =
        fun x => ((cw : ℝ) : ℂ) * (Ss.phiV .weak x : ℂ) + ((ca : ℝ) : ℂ) * (Ss.phiV .amp x : ℂ) := by
      funext x; rw [dite_eq_left hβt, hGu_eq, hGv_eq]
      simp only [centralModes, Finset.sum_insert, Finset.mem_singleton, reduceCtorEq, not_false_eq_true, Finset.sum_singleton]
      dsimp only [cw, ca]; push_cast; ring
    have hsrc : ((R10.toLpOU as (fun x => (((if h : βmin ≤ y.β t then
          ∑ i ∈ centralModes, (Ss.eig i + as) *
            Ss.psiFn i
              (fun z => (y.state t).remRu PF ρ χ F T h z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
              (fun z => (y.state t).remRv PF ρ χ F T h z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
            Ss.phiU i x else 0) : ℝ) : ℂ)),
        R10.toLpOU as (fun x => (((if h : βmin ≤ y.β t then
          ∑ i ∈ centralModes, (Ss.eig i + as) *
            Ss.psiFn i
              (fun z => (y.state t).remRu PF ρ χ F T h z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
              (fun z => (y.state t).remRv PF ρ χ F T h z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
            Ss.phiV i x else 0) : ℝ) : ℂ))) : H2Space as) =
        ((cw : ℝ) : ℂ) • (Ss.phi .weak : H2Space as) + ((ca : ℝ) : ℂ) • (Ss.phi .amp : H2Space as) := by
      rw [hU, hV]
      refine Prod.ext ?_ ?_
      · show R10.toLpOU as _ = ((cw : ℝ) : ℂ) • (Ss.phi .weak : H2Space as).1 + ((ca : ℝ) : ℂ) • (Ss.phi .amp : H2Space as).1
        rw [toLpOU_add_of_memLp (hphi_w.2.1.const_mul _) (hphi_a.2.1.const_mul _),
          toLpOU_smul_of_memLp _ hphi_w.2.1, toLpOU_smul_of_memLp _ hphi_a.2.1,
          ← congrArg Prod.fst hphi_w.1, ← congrArg Prod.fst hphi_a.1]
      · show R10.toLpOU as _ = ((cw : ℝ) : ℂ) • (Ss.phi .weak : H2Space as).2 + ((ca : ℝ) : ℂ) • (Ss.phi .amp : H2Space as).2
        rw [toLpOU_add_of_memLp (hphi_w.2.2.const_mul _) (hphi_a.2.2.const_mul _),
          toLpOU_smul_of_memLp _ hphi_w.2.2, toLpOU_smul_of_memLp _ hphi_a.2.2,
          ← congrArg Prod.snd hphi_w.1, ← congrArg Prod.snd hphi_a.1]
    have hpair : (((cw : ℝ) : ℂ) • (Ss.phi .weak : H2Space as) + ((ca : ℝ) : ℂ) • (Ss.phi .amp : H2Space as), (0 : ℂ)) =
        ((cw : ℝ) : ℂ) • ((Ss.phi .weak : H2Space as), (0 : ℂ)) + ((ca : ℝ) : ℂ) • ((Ss.phi .amp : H2Space as), (0 : ℂ)) := by
      ext <;> simp
    dsimp only [fC3, rawRowKernel, fw, fa]
    rw [ite_eq_left ht, ite_eq_left ht]
    change ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (_, (0 : ℂ)) = _
    rw [hsrc, hpair, splitKernel_add, splitKernel_smul, splitKernel_smul, smul_add, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hfC3_int : IntegrableOn fC3 (Icc s₀ S) :=
    (hbw.1.add hba.1).congr_fun (fun t ht => (hfC3_eq t ht).symm) measurableSet_Icc
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
  have hfC3_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (fC3 t).1 := by
    filter_upwards [hne_ae] with t hne; exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
  have hfC3_Y_m := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
    (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hfC3_int.aestronglyMeasurable hfC3_dom_ae
  have hfC3_X_m : AEStronglyMeasurable (fun t => ‖(fC3 t).1‖) (volume.restrict (Icc s₀ S)) :=
    (continuous_fst.comp_aestronglyMeasurable hfC3_int.aestronglyMeasurable).norm
  have htri_Y : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), Ss.augYNorm C.M (fC3 t) ≤ Ss.augYNorm C.M (fw t) + Ss.augYNorm C.M (fa t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
    rw [hfC3_eq t ht]
    set ut : AugSpace as := fw t; set vt : AugSpace as := fa t
    exact augYNorm_add_le Ss C.M (x := ut) (y := vt)
      ((splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _)
      ((splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _)
  have htri_X : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), ‖(fC3 t).1‖ ≤ ‖(fw t).1‖ + ‖(fa t).1‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hfC3_eq t ht]; exact norm_add_le (fw t).1 (fa t).1
  have hfC3_Y_int : IntegrableOn (fun t => Ss.augYNorm C.M (fC3 t)) (Icc s₀ S) :=
    (hbw.2.1.add hba.2.1).mono' hfC3_Y_m (htri_Y.mono fun t ht => by rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact ht)
  have hfC3_X_int : IntegrableOn (fun t => ‖(fC3 t).1‖) (Icc s₀ S) :=
    (hbw.2.2.1.add hba.2.2.1).mono' hfC3_X_m (htri_X.mono fun t ht => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ht)
  have hNfin_eq : Nfin.eval as = 2 * (Nimp_out.eval as * (N_near.eval as + Cglob * (M₀.coeff 0)⁻¹)) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
  have hfc1 : 1 ≤ tp.frakC as := (frakC_bounds tp has0.le).1
  refine ⟨hfC3_int, hfC3_Y_int, hfC3_X_int, ?_, ?_⟩
  · have h1 := (integral_mono_ae hfC3_Y_int (hbw.2.1.add hba.2.1) htri_Y).trans_eq (integral_add hbw.2.1 hba.2.1)
    have h2 : (∫ t in Icc s₀ S, Ss.augYNorm C.M (fC3 t)) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
      have hsum := add_le_add hbw.2.2.2.1 hba.2.2.2.1
      rw [hNfin_eq]; linarith only [h1, hsum]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1) hΔs0.le)
  · have h1 := (integral_mono_ae hfC3_X_int (hbw.2.2.1.add hba.2.2.1) htri_X).trans_eq (integral_add hbw.2.2.1 hba.2.2.1)
    have h2 : (∫ t in Icc s₀ S, ‖(fC3 t).1‖) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := by
      have hsum := add_le_add hbw.2.2.2.2 hba.2.2.2.2
      rw [hNfin_eq]; linarith only [h1, hsum]
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1) hPs0.le) hΔs0.le)

/-! ### 5. Rows C4 (`-k̄_t e_t Ḟ_{a,t}`) and C5 (`-(F_{a,t} - F_{a,s}) k̄_t'`) -/

set_option maxHeartbeats 1600000 in
/-- **Rows C4 (`-k̄_t e_t Ḟ_{a,t}`) and C5 (`-(F_{a,t} - F_{a,s}) k̄_t'`)**:
- C4 via `prepared_row_with_proj_bound` raw `.1` (`c = 3/2 - p`) + `(T4a)` + `interior_scale_dominance`,
- C5 via `Need.artificialv4_opnorm_kernel` (`q = 1`) + `Need.geomprepv4_Fa_diff` on `nearSet`,
  and split `t`-part (`prepared_row_with_proj_bound` raw `.1`, `c = 1, J' = 6`) + `s`-part
  (`Need.artificialv4_opnorm_kernel` `q = 0` + `slowPath_far_absorption_const`) on `farSet`. -/
theorem interior_rows_C4_C5 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hFaDiff : Need.geomprepv4_Fa_diff ν C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let fC4 := rawRowKernel PF ρ y s₀ s hβs
            (fun t x => -(y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x))
            (fun t x => -(y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x))
          let fC5 := rawRowKernel PF ρ y s₀ s hβs
            (fun t x => -((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) *
              (refFaU ν (y.β t) x - refFaU ν (y.β s) x)))
            (fun t x => -((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) *
              (refFaV ν (y.β t) x - refFaV ν (y.β s) x)))
          (IntegrableOn fC4 (Icc s₀ S) ∧
            IntegrableOn (fun t => Ss.augYNorm C.M (fC4 t)) (Icc s₀ S) ∧
            IntegrableOn (fun t => ‖(fC4 t).1‖) (Icc s₀ S) ∧
            (∫ t in Icc s₀ S, Ss.augYNorm C.M (fC4 t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
            (∫ t in Icc s₀ S, ‖(fC4 t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs) ∧
          (IntegrableOn fC5 (Icc s₀ S) ∧
            IntegrableOn (fun t => Ss.augYNorm C.M (fC5 t)) (Icc s₀ S) ∧
            IntegrableOn (fun t => ‖(fC5 t).1‖) (Icc s₀ S) ∧
            (∫ t in Icc s₀ S, Ss.augYNorm C.M (fC5 t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
            (∫ t in Icc s₀ S, ‖(fC5 t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  obtain ⟨σop, βop, NqOp, hσop_pos, hβop_min, hop⟩ := hOp
  have hcols' := hcols; obtain ⟨Ncol, βcol, _, hcol⟩ := hcols'
  obtain ⟨NFaD, βFaD, _, hFaD⟩ := hFaDiff
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, _, _, h34_g, _, _, _, _⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨C_e, βsc, hCe_pos, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨Cnear, _, βsp0, hCnear1, _, _, hsp0⟩ := chart_speed_two_sided_of_gauge (ρ := ρ) PF.hν1 PF.hν2 C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨Cv, βsp, hCv_pos, _, hsp⟩ := isSlowPathOnPow_exp PF.hν1 PF.hν2 hρ C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βJ, _, hJ⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng (show 0 < σop / 2 by positivity)
  obtain ⟨NrpP2, βrpP2, _, hrpP2⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 2
  obtain ⟨NrpB, βrpB, _, hrpB⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (1 - 2 * pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  -- C4 master call (`c_C4 = 3/2 - p`)
  set c_C4 : ℝ := 3 / 2 - pExp ρ
  let N_C4in : PosPoly := ((tp.K.mul Ng).mul (M₀.mul N34)).mul (NrpP2.mul NrpB)
  obtain ⟨Nout4, βpr4, _, hpr4⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_C4in
    c_C4 0 1 2 le_rfl one_pos
  let NC4 : PosPoly := (PosPoly.const (C_e * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity)).mul
    (Nout4.mul (NrpP2.mul NrpB))
  -- C5 master call (`t`-part `c = 1, J' = 6`) & far absorption for `s`-part (`d = deg (tp.K1 + tp.K)`)
  let NKtot : PosPoly := tp.K1.add tp.K
  let N_C5t : PosPoly := (NKtot.mul (N34.add Ncol)).mul NrpP2
  obtain ⟨Nout5, βpr5, _, hpr5⟩ := prepared_row_with_proj_bound PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_C5t
    1 0 6 1 le_rfl (by norm_num)
  obtain ⟨C_J, hCJ_pos, hAbs_J⟩ := Dyn.V.slowPath_far_absorption_const (p := pExp ρ)
    (k := (Ng.deg : ℝ) + 4) (Cv := Cv) (η := σop / 2) (D := 0) (d := (NKtot.deg : ℝ)) (J' := 6)
    (by linarith only [hp1]) (by positivity) hCv_pos (by positivity) le_rfl (Nat.cast_nonneg _) (by norm_num)
  set CKtot : ℝ := (∑ j ∈ Finset.range (NKtot.deg + 1), NKtot.coeff j) + 1
  have hCKtot_pos : 0 < CKtot := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (NKtot.deg + 1), NKtot.coeff j := Finset.sum_nonneg fun j _ => NKtot.nonneg j
    linarith only [hnn]
  let NKtot_near : PosPoly := (PosPoly.const (Cnear * (2 : ℝ) ^ NKtot.deg) (by positivity)).mul NKtot
  let NC5_near : PosPoly := ((PosPoly.const (8 * Cnear) (by positivity)).mul (NKtot_near.mul NFaD)).mul (NqOp 1)
  let NC5_fart : PosPoly := (Nout5.mul NrpP2).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero))
  let NC5_fars : PosPoly := (PosPoly.const (CKtot * C_J * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity)).mul (N34.mul (NqOp 0))
  let NC5 : PosPoly := NC5_near.add (NC5_fart.add NC5_fars)
  let Nfin : PosPoly := NC4.add NC5
  set βstar : ℝ := max (max (max (max βop βcol) (max βFaD β34)) (max (max βreg βsc) (max βsp0 βsp)))
    (max (max (max βJ βrpP2) (max βrpB βF)) (max (max βC (max βpr4 βpr5)) 16))
  have hβstar_min : βmin ≤ βstar :=
    hβop_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  set as := refA ν (y.β s); set Ps := refP ν (y.β s)
  set Δs := deltaScale M₀ ρ as (y.β s); set Js := y.factorJ ν ρ s₀ s
  set Ds := PF.coupled (y.β s) hβs; set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has1 : 1 ≤ as := by linarith only [has50]
  have has0 : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
    hH1 hH2 hH3 hTube
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hsp0_all := hsp0 y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hpath1 := hsp 0 y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hJ_s := hJ y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 s hs
  obtain ⟨kY, kX, hk_nn, hk_mom, hk_op⟩ := hop (y.β s) hβs
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
  have hcut_nn : ∀ t ∈ Icc s₀ S, 0 ≤ cutPoint C.Kin (refP ν (y.β t)) ∧ 0 ≤ cutPoint C.Kout (refP ν (y.β t)) := fun t ht => by
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hPt8 : 10 ^ 8 ≤ refP ν (y.β t) := hFt.2.2.2.1
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [hPt8]
    have hlogP8 : 8 ≤ Real.log (refP ν (y.β t)) := by
      have h1' : Real.exp 8 ≤ refP ν (y.β t) := by
        have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
        have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
      have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
    have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
    have hKout1 : 1 ≤ C.Kout := hKin1.trans C.Kin_le_Kout
    constructor
    · unfold cutPoint
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log (refP ν (y.β t)) - innerC0) hPt0.le]
    · unfold cutPoint
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKout1, hlogP8] : 0 ≤ C.Kout * Real.log (refP ν (y.β t)) - innerC0) hPt0.le]
  have hθ_eP : (y.state s).speedE ν ρ * Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_e_P (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hθ_Pp : Ps ^ (-pExp ρ) ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_P_neg_p (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hfc1 : 1 ≤ tp.frakC as := (frakC_bounds tp has0.le).1
  have hNC4_le : NC4.eval as ≤ Nfin.eval as :=
    (le_add_of_nonneg_right (NC5.eval_nonneg has0.le)).trans_eq (PosPoly.eval_add NC4 NC5 as).symm
  have hNC5_le : NC5.eval as ≤ Nfin.eval as :=
    (le_add_of_nonneg_left (NC4.eval_nonneg has0.le)).trans_eq (PosPoly.eval_add NC4 NC5 as).symm
  constructor
  · -- **Row C4 (`-k̄_t e_t Ḟ_{a,t}`)**: clone of A7 using `(T4a)` and `prepared_row_with_proj_bound` raw `.1`
    let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then -(y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x) else 0
    let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then -(y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x) else 0
    have hGu_m : Measurable (Function.uncurry Gu) := by
      have heq : Function.uncurry Gu = fun p => -(((if p.1 ∈ Icc s₀ S then y.k p.1 else 0) *
          (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0)) * (if p.1 ∈ Icc s₀ S then refFaDotU ν (y.β p.1) p.2 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Gu, ite_eq_left ht]
        · simp only [Function.uncurry, Gu, ite_eq_right ht, mul_zero, neg_zero]
      rw [heq]; exact (((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_e.comp measurable_fst)).mul hreg_all.hm_FaDotU).neg
    have hGv_m : Measurable (Function.uncurry Gv) := by
      have heq : Function.uncurry Gv = fun p => -(((if p.1 ∈ Icc s₀ S then y.k p.1 else 0) *
          (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0)) * (if p.1 ∈ Icc s₀ S then refFaDotV ν (y.β p.1) p.2 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Gv, ite_eq_left ht]
        · simp only [Function.uncurry, Gv, ite_eq_right ht, mul_zero, neg_zero]
      rw [heq]; exact (((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_e.comp measurable_fst)).mul hreg_all.hm_FaDotV).neg
    have hG_bds : ∀ t ∈ Icc s₀ S,
        let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_C4in.eval at' * Real.exp (c_C4 * at') ∧
        ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_C4in.eval at' * Real.exp (c_C4 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun t ht => by
      have hβt := hβ_min t ht
      set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt0 : 0 < Pt := by linarith only [hFt.2.2.2.1]
      have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
      have hg_t := h34_g (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
      have hk_hi : |y.k t| ≤ tp.K.eval at' * deltaScale M₀ ρ at' (y.β t) := (hTube t ht hβt).2.2.2.2.1
      have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
      have he_hi : (y.state t).speedE ν ρ ≤ Ng.eval at' * (y.β t) ^ (-pExp ρ) := (hH1 t ht).2.2.2.1
      have hpow_exp : Pt ^ 2 * (y.β t) ^ (1 - 2 * pExp ρ) ≤ NrpP2.eval at' * NrpB.eval at' * Real.exp (c_C4 * at') := by
        have h1 := (hrpP2 (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).2.2.1
        rw [show Pt ^ (2 : ℝ) = Pt ^ 2 by norm_cast] at h1
        have h2 := (hrpB (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).1
        have hexp : Real.exp ((2 / 2 : ℝ) * at') * Real.exp (((1 - 2 * pExp ρ) / 2) * at') = Real.exp (c_C4 * at') := by
          rw [← Real.exp_add]; congr 1; dsimp only [c_C4]; ring
        exact (mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP2.eval_nonneg hat0.le) (Real.exp_pos _).le)).trans_eq
          (by rw [← hexp]; ring)
      have hke_bd : |-(y.k t * (y.state t).speedE ν ρ * Pt ^ 2)| ≤
          (tp.K.eval at' * Ng.eval at' * M₀.eval at') * (NrpP2.eval at' * NrpB.eval at') * Real.exp (c_C4 * at') := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg he_nn, abs_of_pos (sq_pos_of_pos hPt0)]
        have hΔ_nn : 0 ≤ deltaScale M₀ ρ at' (y.β t) := by unfold deltaScale; have := M₀.eval_nonneg hat0.le; positivity
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hk_hi he_hi he_nn (mul_nonneg (tp.K.eval_nonneg hat0.le) hΔ_nn)) (sq_nonneg Pt)
        have hrew : tp.K.eval at' * deltaScale M₀ ρ at' (y.β t) * (Ng.eval at' * (y.β t) ^ (-pExp ρ)) * Pt ^ 2 =
            (tp.K.eval at' * Ng.eval at' * M₀.eval at') * (Pt ^ 2 * (y.β t) ^ (1 - 2 * pExp ρ)) := by
          unfold deltaScale
          have hp : (y.β t) ^ (1 - pExp ρ) * (y.β t) ^ (-pExp ρ) = (y.β t) ^ (1 - 2 * pExp ρ) := by
            rw [← Real.rpow_add hβt0]; congr 1; ring
          calc tp.K.eval at' * (M₀.eval at' * (y.β t) ^ (1 - pExp ρ)) * (Ng.eval at' * (y.β t) ^ (-pExp ρ)) * Pt ^ 2
              = (tp.K.eval at' * Ng.eval at' * M₀.eval at') * (Pt ^ 2 * ((y.β t) ^ (1 - pExp ρ) * (y.β t) ^ (-pExp ρ))) := by ring
            _ = _ := by rw [hp]
        rw [hrew] at h1
        exact h1.trans (by
          have hA := mul_le_mul_of_nonneg_left hpow_exp (show 0 ≤ tp.K.eval at' * Ng.eval at' * M₀.eval at' by
            have := tp.K.eval_nonneg hat0.le; have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; positivity)
          linarith only [hA])
      have hNin_eq : N_C4in.eval at' = tp.K.eval at' * Ng.eval at' * (M₀.eval at' * N34.eval at') * (NrpP2.eval at' * NrpB.eval at') := by
        dsimp only [N_C4in]; simp only [PosPoly.eval_mul]
      have hGu_eq : Gu t = fun x => -(y.k t * (y.state t).speedE ν ρ * Pt ^ 2) * (refFaDotU ν (y.β t) x / Pt ^ 2) := by
        funext x; dsimp only [Gu]; rw [ite_eq_left ht]; field_simp [hPt0.ne']
      have hGv_eq : Gv t = fun x => -(y.k t * (y.state t).speedE ν ρ * Pt ^ 2) * (refFaDotV ν (y.β t) x / Pt ^ 2) := by
        funext x; dsimp only [Gv]; rw [ite_eq_left ht]; field_simp [hPt0.ne']
      have hfin : IsPrepFinite Pt C.Jsp C.Kin (fun x => refFaDotU ν (y.β t) x / Pt ^ 2) (fun x => refFaDotV ν (y.β t) x / Pt ^ 2) :=
        isPrepFinite_of_poly_bound (k := 2) (N34.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) (hcut_nn t ht).1
          fun x hx => by
            rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hPt0), ← add_div]
            exact (div_le_div_of_nonneg_right (hg_t.2.2 x hx) (sq_nonneg Pt)).trans_eq (by field_simp [hPt0.ne']; ring)
      constructor
      · rw [hGu_eq, hGv_eq]
        have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := -(y.k t * (y.state t).speedE ν ρ * Pt ^ 2)) hPt0.le (hcut_nn t ht).1 hfin
        have h1 := hsm.trans (mul_le_mul hke_bd hg_t.2.1 (prepFnNorm_nonneg hPt0.le (hcut_nn t ht).1 _ _)
          (by have := tp.K.eval_nonneg hat0.le; have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le
              have := NrpP2.eval_nonneg hat0.le; have := NrpB.eval_nonneg hat0.le; positivity))
        rw [hNin_eq]; linarith only [h1]
      · intro x hx
        rw [hGu_eq, hGv_eq, Real.rpow_zero, mul_one, abs_mul, abs_mul, ← mul_add, abs_div, abs_div,
          abs_of_pos (sq_pos_of_pos hPt0), ← add_div]
        have hpt : (|refFaDotU ν (y.β t) x| + |refFaDotV ν (y.β t) x|) / Pt ^ 2 ≤ N34.eval at' * (1 + x) ^ 2 :=
          (div_le_div_of_nonneg_right (hg_t.2.2 x hx) (sq_nonneg Pt)).trans_eq (by field_simp [hPt0.ne']; ring)
        have h1 := mul_le_mul hke_bd hpt (by positivity)
          (by have := tp.K.eval_nonneg hat0.le; have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le
              have := NrpP2.eval_nonneg hat0.le; have := NrpB.eval_nonneg hat0.le; positivity)
        rw [hNin_eq]; linarith only [h1]
    have hpr_res := (hpr4 y s₀ S Gu Gv hctx.toChartPathCtx
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))))
      hH1 hGu_m hGv_m hG_bds s hs hβs).1
    let fC4 := rawRowKernel PF ρ y s₀ s hβs
      (fun t x => -(y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x))
      (fun t x => -(y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x))
    have hcongr : Set.EqOn (fun t =>
        ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)) fC4 (Icc s₀ S) := fun t ht => by
      have h1 : Gu t = fun x => -(y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x) := by
        funext x; dsimp only [Gu]; rw [ite_eq_left ht]
      have h2 : Gv t = fun x => -(y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x) := by
        funext x; dsimp only [Gv]; rw [ite_eq_left ht]
      dsimp only [fC4, rawRowKernel]; rw [h1, h2]
    have hexp_s : Real.exp (c_C4 * as) ≤ NrpP2.eval as * NrpB.eval as * (Ps ^ 2 * (y.β s) ^ (1 - 2 * pExp ρ)) := by
      have h1 := (hrpP2 (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.2.2
      rw [show Ps ^ (2 : ℝ) = Ps ^ 2 by norm_cast] at h1
      have h2 := (hrpB (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.1
      have hmul := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (NrpP2.eval_nonneg has0.le) (sq_nonneg Ps))
      rw [← Real.exp_add] at hmul
      have hexp_eq : (2 / 2 : ℝ) * as + ((1 - 2 * pExp ρ) / 2) * as = c_C4 * as := by dsimp only [c_C4]; ring
      rw [hexp_eq] at hmul; linarith only [hmul]
    have hM0_lo : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    have hscale_s : Ps * (y.β s) ^ (1 - 2 * pExp ρ) ≤ C_e * (M₀.coeff 0)⁻¹ * ((y.state s).speedE ν ρ * Ps) * Δs := by
      have hsp : (y.β s) ^ (1 - 2 * pExp ρ) = (y.β s) ^ (-pExp ρ) * (y.β s) ^ (1 - pExp ρ) := by
        rw [← Real.rpow_add hβs0]; congr 1; ring
      have hbp_e : (y.β s) ^ (-pExp ρ) ≤ C_e * (y.state s).speedE ν ρ := (hsc_all s hs).2.2.2.2.2.2.2.1
      have hβ_Δ : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
        unfold Δs deltaScale; rw [← mul_assoc]
        refine le_mul_of_one_le_left (Real.rpow_nonneg hβs0.le _) ?_
        rw [← div_eq_inv_mul, one_le_div M₀.pos_zero]; exact hM0_lo
      rw [hsp]
      have h1 := mul_le_mul hbp_e hβ_Δ (Real.rpow_nonneg hβs0.le _) (mul_nonneg hCe_pos.le (hH1 s hs).2.2.1)
      have h2 := mul_le_mul_of_nonneg_left h1 hPs0.le
      linarith only [h2]
    have hNC4_eq : NC4.eval as = C_e * (M₀.coeff 0)⁻¹ * (Nout4.eval as * (NrpP2.eval as * NrpB.eval as)) := by
      dsimp only [NC4]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    have hbound_Y : Nout4.eval as * Real.exp (c_C4 * as) / Ps ≤ NC4.eval as * ((y.state s).speedE ν ρ * Ps) * Δs := by
      have h1 : Nout4.eval as * Real.exp (c_C4 * as) / Ps ≤
          Nout4.eval as * (NrpP2.eval as * NrpB.eval as) * (Ps * (y.β s) ^ (1 - 2 * pExp ρ)) := by
        have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout4.eval_nonneg has0.le)) hPs0.le
        refine hA.trans_eq ?_; field_simp [hPs0.ne']
      have h2 := mul_le_mul_of_nonneg_left hscale_s
        (show 0 ≤ Nout4.eval as * (NrpP2.eval as * NrpB.eval as) by
          have := Nout4.eval_nonneg has0.le; have := NrpP2.eval_nonneg has0.le; have := NrpB.eval_nonneg has0.le; positivity)
      rw [hNC4_eq]; linarith only [h1, h2]
    have hbound_X : Nout4.eval as * Real.exp (c_C4 * as) ≤ NC4.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs := by
      have h1 := mul_le_mul_of_nonneg_right hbound_Y hPs0.le
      rw [div_mul_cancel₀ _ hPs0.ne'] at h1; linarith only [h1]
    refine ⟨hpr_res.1.congr_fun hcongr measurableSet_Icc,
      hpr_res.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
      hpr_res.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc,
      ?_, ?_⟩
    · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
      refine (hpr_res.2.2.2.1.trans hbound_Y).trans ?_
      have h1 := mul_le_mul hNC4_le hθ_eP (mul_nonneg (hH1 s hs).2.2.1 hPs0.le) (Nfin.eval_nonneg has0.le)
      have h2 := le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1
      exact mul_le_mul_of_nonneg_right (h1.trans h2) hΔs0.le
    · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
      refine (hpr_res.2.2.2.2.1.trans hbound_X).trans ?_
      have h1 := mul_le_mul hNC4_le hθ_eP (mul_nonneg (hH1 s hs).2.2.1 hPs0.le) (Nfin.eval_nonneg has0.le)
      have h2 := le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1.trans h2) hPs0.le) hΔs0.le
  · -- **Row C5 (`-(F_{a,t} - F_{a,s}) k̄_t'`)**: `nearSet` via `Need.geomprepv4_Fa_diff`, `farSet` split `t`-part / `s`-part
    let κ' : ℝ → ℝ := fun t => derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t
    have hκ'_m : Measurable (fun t => if t ∈ Icc s₀ S then κ' t else 0) := by
      have heq : (fun t => if t ∈ Icc s₀ S then κ' t else 0) = fun t =>
          (if t ∈ Icc s₀ S then derivWithin y.k (Icc s₀ S) t else 0) -
          (if t ∈ Icc s₀ S then (y.state t).eps ν ρ else 0) * (if t ∈ Icc s₀ S then y.k t else 0) := by
        ext t; by_cases ht : t ∈ Icc s₀ S
        · simp only [κ', ite_eq_left ht]
        · simp only [κ', ite_eq_right ht, mul_zero, sub_self]
      rw [heq]; exact hreg_all.hm_k'.sub (hreg_all.hm_ε.mul hreg_all.hm_k)
    have hκ'_bd : ∀ t ∈ Icc s₀ S, |κ' t| ≤ NKtot.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := fun t ht => by
      have hβt := hβ_min t ht
      set at' := refA ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      have hε_nn : 0 ≤ (y.state t).eps ν ρ := add_nonneg (hH1 t ht).2.2.1 (mul_nonneg (Real.exp_pos _).le hFt.2.2.2.2.2.2.2.1.le)
      have hε_1 : (y.state t).eps ν ρ ≤ 1 := (hsc_all t ht).2.2.2.2.2.2.1
      have hk1 : |derivWithin y.k (Icc s₀ S) t| ≤ tp.K1.eval at' * Δt := (hTube t ht hβt).2.2.2.2.2.1
      have hk0 : |y.k t| ≤ tp.K.eval at' * Δt := (hTube t ht hβt).2.2.2.2.1
      have htri := abs_sub (derivWithin y.k (Icc s₀ S) t) ((y.state t).eps ν ρ * y.k t)
      rw [abs_mul, abs_of_nonneg hε_nn] at htri
      have h2 := (mul_le_of_le_one_left (abs_nonneg (y.k t)) hε_1).trans hk0
      dsimp only [κ', NKtot]; rw [PosPoly.eval_add]; linarith only [htri, hk1, h2]
    have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
      obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ :=
        hC (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
    have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
      refine chartPathCtx_continuousOn_eps hctx.toChartPathCtx (fun β hβ' => ?_) (fun t ht =>
        (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
      obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
      exact ⟨da.continuousAt, dμ.continuousAt⟩
    have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
      (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
    -- 1. `t`-part `f_t` (`-(κ' t * Fa_t)`) via `prepared_row_with_proj_bound` raw `.1`
    let Gu_t : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then -(κ' t * refFaU ν (y.β t) x) else 0
    let Gv_t : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then -(κ' t * refFaV ν (y.β t) x) else 0
    have hGu_t_m : Measurable (Function.uncurry Gu_t) := by
      have heq : Function.uncurry Gu_t = fun p => -((if p.1 ∈ Icc s₀ S then κ' p.1 else 0) *
          (if p.1 ∈ Icc s₀ S then refFaU ν (y.β p.1) p.2 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Gu_t, ite_eq_left ht]
        · simp only [Function.uncurry, Gu_t, ite_eq_right ht, zero_mul, neg_zero]
      rw [heq]; exact ((hκ'_m.comp measurable_fst).mul hreg_all.hm_FaU).neg
    have hGv_t_m : Measurable (Function.uncurry Gv_t) := by
      have heq : Function.uncurry Gv_t = fun p => -((if p.1 ∈ Icc s₀ S then κ' p.1 else 0) *
          (if p.1 ∈ Icc s₀ S then refFaV ν (y.β p.1) p.2 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Gv_t, ite_eq_left ht]
        · simp only [Function.uncurry, Gv_t, ite_eq_right ht, zero_mul, neg_zero]
      rw [heq]; exact ((hκ'_m.comp measurable_fst).mul hreg_all.hm_FaV).neg
    have hGt_bds : ∀ t ∈ Icc s₀ S,
        let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu_t t) (Gv_t t) ≤ N_C5t.eval at' * Real.exp (1 * at') ∧
        ∀ x ≥ 0, |Gu_t t x| + |Gv_t t x| ≤ N_C5t.eval at' * Real.exp (1 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 1 := fun t ht => by
      have hβt := hβ_min t ht
      set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
      have hPt1 : 1 ≤ Pt := by linarith only [hPt8]
      have hPt0 : 0 < Pt := by linarith only [hPt8]
      have hκ_le : |κ' t| ≤ NKtot.eval at' := (hκ'_bd t ht).trans (mul_le_of_le_one_right (NKtot.eval_nonneg hat0.le) (hsc_all t ht).2.2.2.2.1)
      have hP2_exp : Pt ^ 2 ≤ NrpP2.eval at' * Real.exp (1 * at') := by
        have h1 := (hrpP2 (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).2.2.1
        rw [show Pt ^ (2 : ℝ) = Pt ^ 2 by norm_cast, show (2 / 2 : ℝ) = 1 by norm_num] at h1; exact h1
      have hcol_t := (hcol (y.β t) hβt ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))).2.1
      have hg_t := h34_g (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
      have hfin_Fa : IsPrepFinite Pt C.Jsp C.Kin (fun x => refFaU ν (y.β t) x / Pt ^ 2) (fun x => refFaV ν (y.β t) x / Pt ^ 2) :=
        isPrepFinite_of_poly_bound (k := 1) (Ncol.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) (hcut_nn t ht).1
          fun x hx => by
            rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hPt0), ← add_div, pow_one]
            refine (div_le_div_of_nonneg_right (hcol_t x hx) (sq_nonneg Pt)).trans ?_
            have hP12 : Pt ≤ Pt ^ 2 := by nlinarith only [hPt1]
            rw [div_le_iff₀ (sq_pos_of_pos hPt0)]
            have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP12 (Ncol.eval_nonneg hat0.le)) (by linarith only [hx] : 0 ≤ 1 + x)
            linarith only [hA]
      have hGu_eq : Gu_t t = fun x => (-(κ' t * Pt ^ 2)) * (refFaU ν (y.β t) x / Pt ^ 2) := by
        funext x; dsimp only [Gu_t]; rw [ite_eq_left ht]; field_simp [hPt0.ne']
      have hGv_eq : Gv_t t = fun x => (-(κ' t * Pt ^ 2)) * (refFaV ν (y.β t) x / Pt ^ 2) := by
        funext x; dsimp only [Gv_t]; rw [ite_eq_left ht]; field_simp [hPt0.ne']
      have hN5_eq : N_C5t.eval at' = NKtot.eval at' * (N34.eval at' + Ncol.eval at') * NrpP2.eval at' := by
        dsimp only [N_C5t]; simp only [PosPoly.eval_mul, PosPoly.eval_add]
      have hN34_nn := N34.eval_nonneg hat0.le; have hNc_nn := Ncol.eval_nonneg hat0.le
      have hNK_nn := NKtot.eval_nonneg hat0.le; have hNrp_nn := NrpP2.eval_nonneg hat0.le
      constructor
      · rw [hGu_eq, hGv_eq]
        have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := -(κ' t * Pt ^ 2)) hPt0.le (hcut_nn t ht).1 hfin_Fa
        rw [abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos hPt0)] at hsm
        have h1 := mul_le_mul hκ_le hP2_exp (sq_nonneg Pt) hNK_nn
        have h2 := hsm.trans (mul_le_mul h1 hg_t.1 (prepFnNorm_nonneg hPt0.le (hcut_nn t ht).1 _ _) (by positivity))
        rw [hN5_eq]
        have hnn : 0 ≤ NKtot.eval at' * Ncol.eval at' * NrpP2.eval at' * Real.exp (1 * at') := by positivity
        linarith only [h2, hnn]
      · intro x hx
        rw [Real.rpow_zero, mul_one, pow_one]
        dsimp only [Gu_t, Gv_t]; rw [ite_eq_left ht, ite_eq_left ht, abs_neg, abs_neg, abs_mul, abs_mul, ← mul_add]
        have hP12 : Pt ≤ Pt ^ 2 := by nlinarith only [hPt1]
        have h1 := mul_le_mul hκ_le ((hcol_t x hx).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hP12.trans hP2_exp) hNc_nn) (by linarith only [hx])))
          (add_nonneg (abs_nonneg _) (abs_nonneg _)) hNK_nn
        rw [hN5_eq]
        have hnn : 0 ≤ NKtot.eval at' * N34.eval at' * NrpP2.eval at' * Real.exp (1 * at') * (1 + x) := by positivity
        linarith only [h1, hnn]
    have hpr_t := (hpr5 y s₀ S Gu_t Gv_t hctx.toChartPathCtx
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))))
      hH1 hGu_t_m hGv_t_m hGt_bds s hs hβs).1
    -- 2. `s`-part `f_s` (`κ' t * Fa_s`) via `Need.artificialv4_opnorm_kernel` (`q = 0`)
    have hFaUs_m : Measurable (refFaU ν (y.β s)) := by
      have heq : (fun x => if s ∈ Icc s₀ S then refFaU ν (y.β s) x else 0) = refFaU ν (y.β s) := by funext x; rw [ite_eq_left hs]
      exact heq ▸ (hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id))
    have hFaVs_m : Measurable (refFaV ν (y.β s)) := by
      have heq : (fun x => if s ∈ Icc s₀ S then refFaV ν (y.β s) x else 0) = refFaV ν (y.β s) := by funext x; rw [ite_eq_left hs]
      exact heq ▸ (hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id))
    have hcol_s := (hcol (y.β s) hβs ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))).2.1
    have hg_s := h34_g (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
    have hFas_memU : MemLp (fun x => (refFaU ν (y.β s) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) has0 1 hFaUs_m
        fun x hx => by rw [pow_one]; linarith only [hcol_s x hx, abs_nonneg (refFaV ν (y.β s) x)]
    have hFas_memV : MemLp (fun x => (refFaV ν (y.β s) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) has0 1 hFaVs_m
        fun x hx => by rw [pow_one]; linarith only [hcol_s x hx, abs_nonneg (refFaU ν (y.β s) x)]
    have hFas_fin_in : IsPrepFinite Ps C.Jsp C.Kin (refFaU ν (y.β s)) (refFaV ν (y.β s)) :=
      isPrepFinite_of_poly_bound (k := 1) (mul_nonneg (Ncol.eval_nonneg has0.le) hPs0.le)
        (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).1 fun x hx => by rw [pow_one]; exact hcol_s x hx
    have hFas_fin_out : IsPrepFinite Ps C.Jsp C.Kout (refFaU ν (y.β s)) (refFaV ν (y.β s)) :=
      isPrepFinite_of_poly_bound (k := 1) (mul_nonneg (Ncol.eval_nonneg has0.le) hPs0.le)
        (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).2 fun x hx => by rw [pow_one]; exact hcol_s x hx
    have hFas_prep_out : prepFnNorm as Ps C.H C.Jsp C.Kout (refFaU ν (y.β s)) (refFaV ν (y.β s)) ≤ N34.eval as * Ps ^ 2 := by
      have hfin_d : IsPrepFinite Ps C.Jsp C.Kin (fun x => refFaU ν (y.β s) x / Ps ^ 2) (fun x => refFaV ν (y.β s) x / Ps ^ 2) :=
        isPrepFinite_of_poly_bound (k := 1) (Ncol.eval_nonneg has0.le) (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).1
          fun x hx => by
            rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hPs0), ← add_div, pow_one]
            refine (div_le_div_of_nonneg_right (hcol_s x hx) (sq_nonneg Ps)).trans ?_
            have hP12 : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
            rw [div_le_iff₀ (sq_pos_of_pos hPs0)]
            have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP12 (Ncol.eval_nonneg has0.le)) (by linarith only [hx] : 0 ≤ 1 + x)
            linarith only [hA]
      have hrewU : refFaU ν (y.β s) = fun x => Ps ^ 2 * (refFaU ν (y.β s) x / Ps ^ 2) := by funext x; field_simp [hPs0.ne']
      have hrewV : refFaV ν (y.β s) = fun x => Ps ^ 2 * (refFaV ν (y.β s) x / Ps ^ 2) := by funext x; field_simp [hPs0.ne']
      have hin : prepFnNorm as Ps C.H C.Jsp C.Kin (refFaU ν (y.β s)) (refFaV ν (y.β s)) ≤ N34.eval as * Ps ^ 2 := by
        conv_lhs => rw [hrewU, hrewV]
        have hsm := prepFnNorm_smul_le (a := as) (H := C.H) (c := Ps ^ 2) hPs0.le (hcut_nn s hs).1 hfin_d
        rw [abs_of_pos (sq_pos_of_pos hPs0)] at hsm
        exact hsm.trans ((mul_le_mul_of_nonneg_left hg_s.1 (sq_nonneg Ps)).trans_eq (by ring))
      exact (prepFnNorm_mono_cut hPs1 C.Kin_le_Kout (isPrepFinite_bddAbove_2 hFas_fin_in)).trans hin
    set FaH : H2Space as := (R10.toLpOU as (fun x => (refFaU ν (y.β s) x : ℂ)), R10.toLpOU as (fun x => (refFaV ν (y.β s) x : ℂ)))
    have hFas_op : ∀ τ : ℝ, Ss.augYNorm C.M (Ss.splitKernel τ (FaH, 0)) ≤ kY τ * (N34.eval as * Ps ^ 2) ∧
        ‖(Ss.splitKernel τ (FaH, 0)).1‖ ≤ kX τ * (N34.eval as * Ps ^ 2) := fun τ => by
      have h1 := hk_op τ FaH (refFaU ν (y.β s)) (refFaV ν (y.β s)) hFaUs_m hFaVs_m hFas_fin_out
        (by dsimp only [FaH]; rw [R10.toLpOU_eq_of_memLp hFas_memU]; exact hFas_memU.coeFn_toLp)
        (by dsimp only [FaH]; rw [R10.toLpOU_eq_of_memLp hFas_memV]; exact hFas_memV.coeFn_toLp)
      exact ⟨h1.1.trans (mul_le_mul_of_nonneg_left hFas_prep_out (hk_nn τ).1),
        h1.2.trans (mul_le_mul_of_nonneg_left hFas_prep_out (hk_nn τ).2)⟩
    let f_s : ℝ → AugSpace as := fun t => (((Js / y.factorJ ν ρ s₀ t * κ' t : ℝ)) : ℂ) • Ss.splitKernel (s - t) (FaH, 0)
    have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
      Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
    have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), s - t ≠ 0 := by
      have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
      have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
      filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
    have hfs_m : AEStronglyMeasurable f_s (volume.restrict (Icc s₀ S)) := by
      have hsc : AEStronglyMeasurable (fun t => (((Js / y.factorJ ν ρ s₀ t * κ' t : ℝ)) : ℂ)) (volume.restrict (Icc s₀ S)) := by
        have hkm : AEStronglyMeasurable κ' (volume.restrict (Icc s₀ S)) :=
          hκ'_m.aestronglyMeasurable.congr (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; rw [ite_eq_left ht])
        exact Complex.continuous_ofReal.comp_aestronglyMeasurable
          (((continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne').aestronglyMeasurable measurableSet_Icc).mul hkm)
      exact hsc.smul (aestronglyMeasurable_splitKernel_of Ss s measurableSet_Icc aestronglyMeasurable_const)
    have hfs_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (f_s t).1 := by
      filter_upwards [hne_ae] with t hne; exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
    have hfs_Y_m := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
      (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hfs_m hfs_dom_ae
    have hfs_X_m : AEStronglyMeasurable (fun t => ‖(f_s t).1‖) (volume.restrict (Icc s₀ S)) :=
      (continuous_fst.comp_aestronglyMeasurable hfs_m).norm
    have hκ'_near : ∀ t ∈ Icc s₀ S, |refA ν (y.β t) - as| ≤ 1 → |κ' t| ≤ NKtot_near.eval as * Δs := fun t ht hnear => by
      set at' := refA ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
      have hΔt0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβt0 _)
      have h1 : NKtot.eval at' ≤ (2 : ℝ) ^ NKtot.deg * NKtot.eval as :=
        (NKtot.eval_mono hat0.le (by linarith only [(abs_le.mp hnear).2])).trans (posPoly_eval_add_one_le NKtot has1)
      have h2 : Δt ≤ Cnear * Δs := (hsp0_all.2.2.2.2.1 s hs t ht hnear).2.2.2.1
      have hN_eq : NKtot_near.eval as = Cnear * (2 : ℝ) ^ NKtot.deg * NKtot.eval as := by
        dsimp only [NKtot_near]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      rw [hN_eq]
      have hmul := mul_le_mul h1 h2 hΔt0.le (by have := NKtot.eval_nonneg has0.le; positivity)
      exact (hκ'_bd t ht).trans (by linarith only [hmul])
    have hκ'_far_sc : ∀ t ∈ Icc s₀ S, 1 < |refA ν (y.β t) - as| →
        Js / y.factorJ ν ρ s₀ t * |κ' t| ≤ (CKtot * C_J * Ps ^ (-6 : ℝ)) * Real.exp (σop * as * |s - t|) := fun t ht hfar => by
      set at' := refA ν (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      have hat50 : 50000 ≤ at' := hFt.1
      have hat0 : 0 < at' := by linarith only [hat50]
      have hκ_le : |κ' t| ≤ CKtot * (1 + max as at') ^ NKtot.deg := by
        have h1 : |κ' t| ≤ NKtot.eval at' := (hκ'_bd t ht).trans (mul_le_of_le_one_right (NKtot.eval_nonneg hat0.le) (hsc_all t ht).2.2.2.2.1)
        have h2 : NKtot.eval at' ≤ (∑ j ∈ Finset.range (NKtot.deg + 1), NKtot.coeff j) * (1 + at') ^ NKtot.deg := by
          unfold PosPoly.eval; rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjd : j ≤ NKtot.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpow : at' ^ j ≤ (1 + at') ^ NKtot.deg :=
            (pow_le_pow_left₀ hat0.le (by linarith only [hat0]) j).trans (pow_le_pow_right₀ (by linarith only [hat0]) hjd)
          exact mul_le_mul_of_nonneg_left hpow (NKtot.nonneg j)
        have h3 : (1 + at') ^ NKtot.deg ≤ (1 + max as at') ^ NKtot.deg :=
          pow_le_pow_left₀ (by linarith only [hat0]) (by linarith only [le_max_right as at']) _
        have hsum_le : ∑ j ∈ Finset.range (NKtot.deg + 1), NKtot.coeff j ≤ CKtot := by dsimp only [CKtot]; linarith
        exact h1.trans (h2.trans (mul_le_mul hsum_le h3 (pow_nonneg (by linarith only [hat0]) _) hCKtot_pos.le))
      have habs := hAbs_J hρ rfl hpath1 hs ht (by linarith only [has50]) (by linarith only [hat50]) hfar
      rw [Real.rpow_natCast, zero_mul, Real.exp_zero, mul_one] at habs
      have hexp_sp : Real.exp (σop / 2 * as * |s - t|) = Real.exp (σop * as * |s - t|) * Real.exp (-(σop / 2 * as * |s - t|)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 := mul_le_mul (hJ_s t ht).2.1 hκ_le (abs_nonneg _) (Real.exp_pos _).le
      rw [hexp_sp] at h1
      calc Js / y.factorJ ν ρ s₀ t * |κ' t|
          ≤ CKtot * (Real.exp (-(σop / 2 * as * |s - t|)) * (1 + max as at') ^ NKtot.deg) * Real.exp (σop * as * |s - t|) := by
            linarith only [h1]
        _ ≤ CKtot * (C_J * Ps ^ (-6 : ℝ)) * Real.exp (σop * as * |s - t|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hCKtot_pos.le) (Real.exp_pos _).le
        _ = (CKtot * C_J * Ps ^ (-6 : ℝ)) * Real.exp (σop * as * |s - t|) := by ring
    have hκ'_glob_sc : ∀ t ∈ Icc s₀ S,
        Js / y.factorJ ν ρ s₀ t * |κ' t| ≤ (8 * NKtot_near.eval as * Δs + CKtot * C_J * Ps ^ (-6 : ℝ)) * Real.exp (σop * as * |s - t|) := fun t ht => by
      rcases le_or_gt |refA ν (y.β t) - as| 1 with hnear | hfar
      · have h1 := mul_le_mul ((hJ_s t ht).2.2.1 hnear) (hκ'_near t ht hnear) (abs_nonneg _) (by norm_num)
        have h2 := le_mul_of_one_le_right (show 0 ≤ 8 * NKtot_near.eval as * Δs by have := NKtot_near.eval_nonneg has0.le; positivity)
          (Real.one_le_exp (show 0 ≤ σop * as * |s - t| by positivity))
        have hnn : 0 ≤ CKtot * C_J * Ps ^ (-6 : ℝ) * Real.exp (σop * as * |s - t|) := by positivity
        linarith only [h1, h2, hnn]
      · have h1 := hκ'_far_sc t ht hfar
        have hnn : 0 ≤ 8 * NKtot_near.eval as * Δs * Real.exp (σop * as * |s - t|) := by have := NKtot_near.eval_nonneg has0.le; positivity
        linarith only [h1, hnn]
    have hk0_Y : Integrable (fun τ => Real.exp (σop * as * |τ|) * kY τ) := by simpa [pow_zero, one_mul] using (hk_mom 0).1
    have hk0_X : Integrable (fun τ => Real.exp (σop * as * |τ|) * kX τ) := by simpa [pow_zero, one_mul] using (hk_mom 0).2.1
    have hfs_Y_int : IntegrableOn (fun t => Ss.augYNorm C.M (f_s t)) (Icc s₀ S) := by
      refine (((hk0_Y.comp_sub_left s).integrableOn (s := Icc s₀ S)).const_mul
        ((8 * NKtot_near.eval as * Δs + CKtot * C_J * Ps ^ (-6 : ℝ)) * (N34.eval as * Ps ^ 2))).mono' hfs_Y_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
      rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]
      have hsc := augYNorm_smul_le_of Ss C.M (((Js / y.factorJ ν ρ s₀ t * κ' t : ℝ)) : ℂ)
        (splitKernel_mem_pairFormDomain Ss hPhi_dom hne (FaH, 0))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hJ_s t ht).1] at hsc
      have h1 := hsc.trans (mul_le_mul (hκ'_glob_sc t ht) (hFas_op (s - t)).1 (augYNorm_nonneg_of Ss C.M _) (by have := NKtot_near.eval_nonneg has0.le; positivity))
      linarith only [h1]
    have hfs_X_int : IntegrableOn (fun t => ‖(f_s t).1‖) (Icc s₀ S) := by
      refine (((hk0_X.comp_sub_left s).integrableOn (s := Icc s₀ S)).const_mul
        ((8 * NKtot_near.eval as * Δs + CKtot * C_J * Ps ^ (-6 : ℝ)) * (N34.eval as * Ps ^ 2))).mono' hfs_X_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _), Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (hJ_s t ht).1]
      have h1 := mul_le_mul (hκ'_glob_sc t ht) (hFas_op (s - t)).2 (norm_nonneg _) (by have := NKtot_near.eval_nonneg has0.le; positivity)
      linarith only [h1]
    have hfs_int := integrableOn_augSpace_of_augYNorm_and_fst Ss C.M hfs_m hfs_Y_int hfs_X_int
    -- 3. Combine `fC5 = f_t + f_s` on `Icc s₀ S`
    let fC5 := rawRowKernel PF ρ y s₀ s hβs
      (fun t x => -(κ' t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x)))
      (fun t x => -(κ' t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x)))
    let f_t : ℝ → AugSpace as := fun t =>
      ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
        ((R10.toLpOU as (fun x => (Gu_t t x : ℂ)), R10.toLpOU as (fun x => (Gv_t t x : ℂ))), 0)
    have hfC5_eq_add : ∀ t ∈ Icc s₀ S, fC5 t = f_t t + f_s t := fun t ht => by
      have hGu_mem : MemLp (fun x => (Gu_t t x : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound (M := N_C5t.eval (refA ν (y.β t)) * Real.exp (1 * refA ν (y.β t))) has0 1
          (hGu_t_m.comp (measurable_const.prodMk measurable_id))
          fun x hx => by have := (hGt_bds t ht).2 x hx; rw [Real.rpow_zero, mul_one] at this; linarith only [this, abs_nonneg (Gv_t t x)]
      have hGv_mem : MemLp (fun x => (Gv_t t x : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound (M := N_C5t.eval (refA ν (y.β t)) * Real.exp (1 * refA ν (y.β t))) has0 1
          (hGv_t_m.comp (measurable_const.prodMk measurable_id))
          fun x hx => by have := (hGt_bds t ht).2 x hx; rw [Real.rpow_zero, mul_one] at this; linarith only [this, abs_nonneg (Gu_t t x)]
      have hU_add : (fun x => ((-(κ' t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x)) : ℝ) : ℂ)) =
          fun x => (Gu_t t x : ℂ) + ((κ' t : ℝ) : ℂ) * (refFaU ν (y.β s) x : ℂ) := by
        funext x; dsimp only [Gu_t]; rw [ite_eq_left ht]; push_cast; ring
      have hV_add : (fun x => ((-(κ' t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x)) : ℝ) : ℂ)) =
          fun x => (Gv_t t x : ℂ) + ((κ' t : ℝ) : ℂ) * (refFaV ν (y.β s) x : ℂ) := by
        funext x; dsimp only [Gv_t]; rw [ite_eq_left ht]; push_cast; ring
      set src_t : H2Space as := (R10.toLpOU as (fun x => (Gu_t t x : ℂ)), R10.toLpOU as (fun x => (Gv_t t x : ℂ)))
      have hsrc : ((R10.toLpOU as (fun x => ((-(κ' t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x)) : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((-(κ' t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x)) : ℝ) : ℂ))) : H2Space as) =
          src_t + ((κ' t : ℝ) : ℂ) • FaH := by
        refine Prod.ext ?_ ?_
        · show R10.toLpOU as _ = src_t.1 + ((κ' t : ℝ) : ℂ) • FaH.1
          rw [hU_add, toLpOU_add_of_memLp hGu_mem (hFas_memU.const_mul _), toLpOU_smul_of_memLp _ hFas_memU]
        · show R10.toLpOU as _ = src_t.2 + ((κ' t : ℝ) : ℂ) • FaH.2
          rw [hV_add, toLpOU_add_of_memLp hGv_mem (hFas_memV.const_mul _), toLpOU_smul_of_memLp _ hFas_memV]
      have hpair : (src_t + ((κ' t : ℝ) : ℂ) • FaH, (0 : ℂ)) = (src_t, (0 : ℂ)) + ((κ' t : ℝ) : ℂ) • (FaH, (0 : ℂ)) := by
        ext <;> simp
      dsimp only [fC5, rawRowKernel, f_t, f_s]
      change ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (_, (0 : ℂ)) =
        ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (src_t, (0 : ℂ)) +
        (((Js / y.factorJ ν ρ s₀ t * κ' t : ℝ)) : ℂ) • Ss.splitKernel (s - t) (FaH, (0 : ℂ))
      rw [hsrc, hpair, splitKernel_add, splitKernel_smul, smul_add, smul_smul, ← Complex.ofReal_mul]
    have hfC5_int : IntegrableOn fC5 (Icc s₀ S) :=
      (hpr_t.1.add hfs_int).congr_fun (fun t ht => (hfC5_eq_add t ht).symm) measurableSet_Icc
    have hfC5_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (fC5 t).1 := by
      filter_upwards [hne_ae] with t hne; exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
    have hfC5_Y_m := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
      (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hfC5_int.aestronglyMeasurable hfC5_dom_ae
    have hfC5_X_m : AEStronglyMeasurable (fun t => ‖(fC5 t).1‖) (volume.restrict (Icc s₀ S)) :=
      (continuous_fst.comp_aestronglyMeasurable hfC5_int.aestronglyMeasurable).norm
    have htri_Y_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), Ss.augYNorm C.M (fC5 t) ≤ Ss.augYNorm C.M (f_t t) + Ss.augYNorm C.M (f_s t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
      rw [hfC5_eq_add t ht]
      set ut : AugSpace as := f_t t; set vt : AugSpace as := f_s t
      exact augYNorm_add_le Ss C.M (x := ut) (y := vt)
        ((splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _)
        ((splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _)
    have htri_X_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), ‖(fC5 t).1‖ ≤ ‖(f_t t).1‖ + ‖(f_s t).1‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [hfC5_eq_add t ht]; exact norm_add_le (f_t t).1 (f_s t).1
    have hfC5_Y_int : IntegrableOn (fun t => Ss.augYNorm C.M (fC5 t)) (Icc s₀ S) :=
      (hpr_t.2.1.add hfs_Y_int).mono' hfC5_Y_m (htri_Y_ae.mono fun t ht => by rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact ht)
    have hfC5_X_int : IntegrableOn (fun t => ‖(fC5 t).1‖) (Icc s₀ S) :=
      (hpr_t.2.2.1.add hfs_X_int).mono' hfC5_X_m (htri_X_ae.mono fun t ht => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ht)
    -- 4. Split `Icc s₀ S = nearSet ∪ farSet`
    set nearSet : Set ℝ := Icc s₀ S ∩ {t | |refA ν (y.β t) - as| ≤ 1}
    set farSet : Set ℝ := Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|}
    have hnear_m : MeasurableSet nearSet := by
      let g : ℝ → ℝ := (Icc s₀ S).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 2)
      have hg_m : Measurable g := ((hca.sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
      have heq : nearSet = Icc s₀ S ∩ g ⁻¹' Iic 1 := by
        ext t; simp only [nearSet, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, g]
        exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩, fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩⟩
      rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Iic)
    have hfar_m : MeasurableSet farSet := by
      let g : ℝ → ℝ := (Icc s₀ S).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 0)
      have hg_m : Measurable g := ((hca.sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
      have heq : farSet = Icc s₀ S ∩ g ⁻¹' Ioi 1 := by
        ext t; simp only [farSet, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, g]
        exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩, fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩⟩
      rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Ioi)
    have hunion : Icc s₀ S = nearSet ∪ farSet := by
      ext t; simp only [nearSet, farSet, mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ht => (le_or_gt _ 1).imp (And.intro ht) (And.intro ht), fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint nearSet farSet := Set.disjoint_left.mpr fun t h1 h2 =>
      not_lt_of_ge (show |refA ν (y.β t) - as| ≤ 1 from h1.2) h2.2
    -- 4a. `nearSet` via `Need.geomprepv4_Fa_diff` + `Need.artificialv4_opnorm_kernel` (`q = 1`)
    have hnear_pt : ∀ᵐ t ∂(volume.restrict nearSet),
        Ss.augYNorm C.M (fC5 t) ≤ (8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs) *
          (|s - t| * Real.exp (σop * as * |s - t|) * kY (s - t)) ∧
        ‖(fC5 t).1‖ ≤ (8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs) *
          (|s - t| * Real.exp (σop * as * |s - t|) * kX (s - t)) := by
      filter_upwards [ae_restrict_mem hnear_m, ae_restrict_of_ae_restrict_of_subset inter_subset_left hne_ae] with t ht hne
      have hβt := hβ_min t ht.1
      set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht.1))))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt0 : 0 < Pt := by linarith only [hFt.2.2.2.1]
      have hlog_le : |Real.log (y.β t) - Real.log (y.β s)| ≤ Cnear * (y.state s).speedE ν ρ * |s - t| := by
        have h1 := (hsp0_all.2.2.2.2.1 s hs t ht.1 ht.2).2.2.2.2; rwa [abs_sub_comm t s] at h1
      have hFaUt_m : Measurable (refFaU ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then refFaU ν (y.β t) x else 0) = refFaU ν (y.β t) := by funext x; rw [ite_eq_left ht.1]
        exact heq ▸ (hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id))
      have hFaVt_m : Measurable (refFaV ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then refFaV ν (y.β t) x else 0) = refFaV ν (y.β t) := by funext x; rw [ite_eq_left ht.1]
        exact heq ▸ (hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id))
      have hcol_t := (hcol (y.β t) hβt ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht.1)))))).2.1
      let dU : ℝ → ℝ := fun x => refFaU ν (y.β t) x - refFaU ν (y.β s) x
      let dV : ℝ → ℝ := fun x => refFaV ν (y.β t) x - refFaV ν (y.β s) x
      have hd_pt : ∀ x ≥ 0, |dU x| + |dV x| ≤ (Ncol.eval at' * Pt + Ncol.eval as * Ps) * (1 + x) ^ 1 := fun x hx => by
        rw [pow_one]
        have h1 := abs_sub (refFaU ν (y.β t) x) (refFaU ν (y.β s) x)
        have h2 := abs_sub (refFaV ν (y.β t) x) (refFaV ν (y.β s) x)
        linarith only [h1, h2, hcol_t x hx, hcol_s x hx]
      have hd_fin : IsPrepFinite Ps C.Jsp C.Kout dU dV :=
        isPrepFinite_of_poly_bound (k := 1) (add_nonneg (mul_nonneg (Ncol.eval_nonneg hat0.le) hPt0.le) (mul_nonneg (Ncol.eval_nonneg has0.le) hPs0.le))
          (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).2 hd_pt
      have hkd_pt : ∀ x ≥ 0, |(-(κ' t)) * dU x| + |(-(κ' t)) * dV x| ≤
          (|κ' t| * (Ncol.eval at' * Pt + Ncol.eval as * Ps)) * (1 + x) ^ 1 := fun x hx => by
        rw [abs_mul, abs_mul, abs_neg, ← mul_add]
        have := mul_le_mul_of_nonneg_left (hd_pt x hx) (abs_nonneg (κ' t)); linarith only [this]
      have hkd_fin : IsPrepFinite Ps C.Jsp C.Kout (fun x => (-(κ' t)) * dU x) (fun x => (-(κ' t)) * dV x) :=
        isPrepFinite_of_poly_bound (k := 1) (mul_nonneg (abs_nonneg _)
          (add_nonneg (mul_nonneg (Ncol.eval_nonneg hat0.le) hPt0.le) (mul_nonneg (Ncol.eval_nonneg has0.le) hPs0.le)))
          (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).2 hkd_pt
      have hU_m : Measurable (fun x => (-(κ' t)) * dU x) := measurable_const.mul (hFaUt_m.sub hFaUs_m)
      have hV_m : Measurable (fun x => (-(κ' t)) * dV x) := measurable_const.mul (hFaVt_m.sub hFaVs_m)
      have hmemU : MemLp (fun x => (((-(κ' t)) * dU x : ℝ) : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound (M := |κ' t| * (Ncol.eval at' * Pt + Ncol.eval as * Ps)) has0 1 hU_m
          fun x hx => by linarith only [hkd_pt x hx, abs_nonneg ((-(κ' t)) * dV x)]
      have hmemV : MemLp (fun x => (((-(κ' t)) * dV x : ℝ) : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound (M := |κ' t| * (Ncol.eval at' * Pt + Ncol.eval as * Ps)) has0 1 hV_m
          fun x hx => by linarith only [hkd_pt x hx, abs_nonneg ((-(κ' t)) * dU x)]
      have hFaD_t := hFaD (y.β s) (y.β s) (y.β t)
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht.1)))))
        (by simp) (by rw [abs_sub_comm]; exact ht.2)
      have hprep_kd : prepFnNorm as Ps C.H C.Jsp C.Kout (fun x => (-(κ' t)) * dU x) (fun x => (-(κ' t)) * dV x) ≤
          NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs * |s - t| := by
        have hsm := prepFnNorm_smul_le (a := as) (H := C.H) (c := -(κ' t)) hPs0.le (hcut_nn s hs).2 hd_fin
        rw [abs_neg] at hsm
        have h1 : NFaD.eval as * |Real.log (y.β t) - Real.log (y.β s)| * Ps ^ 2 ≤
            NFaD.eval as * (Cnear * (y.state s).speedE ν ρ * |s - t|) * Ps ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (NFaD.eval_nonneg has0.le)) (sq_nonneg Ps)
        have h2 := mul_le_mul (hκ'_near t ht.1 ht.2) (hFaD_t.trans h1) (prepFnNorm_nonneg hPs0.le (hcut_nn s hs).2 _ _)
          (mul_nonneg (NKtot_near.eval_nonneg has0.le) hΔs0.le)
        exact (hsm.trans h2).trans_eq (by ring)
      set src_t : H2Space as := (R10.toLpOU as (fun x => (((-(κ' t)) * dU x : ℝ) : ℂ)), R10.toLpOU as (fun x => (((-(κ' t)) * dV x : ℝ) : ℂ)))
      have hop_t := hk_op (s - t) src_t (fun x => (-(κ' t)) * dU x) (fun x => (-(κ' t)) * dV x) hU_m hV_m hkd_fin
        (by dsimp only [src_t]; rw [R10.toLpOU_eq_of_memLp hmemU]; exact hmemU.coeFn_toLp)
        (by dsimp only [src_t]; rw [R10.toLpOU_eq_of_memLp hmemV]; exact hmemV.coeFn_toLp)
      have hfC5_t : fC5 t = ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (src_t, 0) := by
        have hU_e : (fun x => ((-(κ' t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x)) : ℝ) : ℂ)) =
            fun x => (((-(κ' t)) * dU x : ℝ) : ℂ) := by funext x; dsimp only [dU]; push_cast; ring
        have hV_e : (fun x => ((-(κ' t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x)) : ℝ) : ℂ)) =
            fun x => (((-(κ' t)) * dV x : ℝ) : ℂ) := by funext x; dsimp only [dV]; push_cast; ring
        dsimp only [fC5, rawRowKernel, src_t]; rw [hU_e, hV_e]
      have hexp1 : 1 ≤ Real.exp (σop * as * |s - t|) := Real.one_le_exp (by positivity)
      have hJ8 := (hJ_s t ht.1).2.2.1 ht.2
      rw [hfC5_t]
      constructor
      · have hsc := augYNorm_smul_le_of Ss C.M ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ)
          (splitKernel_mem_pairFormDomain Ss hPhi_dom hne (src_t, 0))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hJ_s t ht.1).1] at hsc
        have h1 := hsc.trans (mul_le_mul hJ8 (hop_t.1.trans (mul_le_mul_of_nonneg_left hprep_kd (hk_nn (s - t)).1))
          (augYNorm_nonneg_of Ss C.M _) (by norm_num))
        have h2 := le_mul_of_one_le_right (show 0 ≤ 8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ *
            Ps ^ 2 * Δs * |s - t| * kY (s - t) by
          have := NKtot_near.eval_nonneg has0.le; have := NFaD.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; have := (hk_nn (s - t)).1; positivity) hexp1
        linarith only [h1, h2]
      · rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hJ_s t ht.1).1]
        have h1 := mul_le_mul hJ8 (hop_t.2.trans (mul_le_mul_of_nonneg_left hprep_kd (hk_nn (s - t)).2))
          (norm_nonneg _) (by norm_num)
        have h2 := le_mul_of_one_le_right (show 0 ≤ 8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ *
            Ps ^ 2 * Δs * |s - t| * kX (s - t) by
          have := NKtot_near.eval_nonneg has0.le; have := NFaD.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; have := (hk_nn (s - t)).2; positivity) hexp1
        linarith only [h1, h2]
    have hk1_Y : Integrable (fun τ => |τ| * Real.exp (σop * as * |τ|) * kY τ) := by simpa [pow_one] using (hk_mom 1).1
    have hk1_X : Integrable (fun τ => |τ| * Real.exp (σop * as * |τ|) * kX τ) := by simpa [pow_one] using (hk_mom 1).2.1
    have hnear_Y_le : (∫ t in nearSet, Ss.augYNorm C.M (fC5 t)) ≤
        NC5_near.eval as * ((y.state s).speedE ν ρ * Ps) * Δs := by
      have hdom_int : IntegrableOn (fun t => (8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs) *
          (|s - t| * Real.exp (σop * as * |s - t|) * kY (s - t))) nearSet :=
        ((hk1_Y.comp_sub_left s).integrableOn (s := nearSet)).const_mul _
      have h1 := integral_mono_ae (hfC5_Y_int.mono_set inter_subset_left) hdom_int (hnear_pt.mono fun _ h => h.1)
      rw [integral_const_mul] at h1
      have h2 : (∫ t in nearSet, |s - t| * Real.exp (σop * as * |s - t|) * kY (s - t)) ≤ (NqOp 1).eval as / (Ps * as) := by
        have hle1 := setIntegral_le_integral (hk1_Y.comp_sub_left s) (Eventually.of_forall fun t => by have := (hk_nn (s - t)).1; positivity) (s := nearSet)
        rw [MeasureTheory.integral_sub_left_eq_self (f := fun τ => |τ| * Real.exp (σop * as * |τ|) * kY τ) volume s] at hle1
        have hm1 := (hk_mom 1).2.2.1; simp only [pow_one] at hm1; exact hle1.trans hm1
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by have := NKtot_near.eval_nonneg has0.le; have := NFaD.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity))
      have hP_div : Ps ^ 2 * ((NqOp 1).eval as / (Ps * as)) ≤ (NqOp 1).eval as * Ps := by
        have hEq : Ps ^ 2 * ((NqOp 1).eval as / (Ps * as)) = (NqOp 1).eval as * Ps / as := by field_simp [hPs0.ne', has0.ne']
        rw [hEq]; exact div_le_self (mul_nonneg ((NqOp 1).eval_nonneg has0.le) hPs0.le) has1
      have hNn_eq : NC5_near.eval as = 8 * Cnear * (NKtot_near.eval as * NFaD.eval as) * (NqOp 1).eval as := by
        dsimp only [NC5_near]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      rw [hNn_eq]
      have h4 := mul_le_mul_of_nonneg_left hP_div (show 0 ≤ 8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Δs by
        have := NKtot_near.eval_nonneg has0.le; have := NFaD.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
      linarith only [h3, h4]
    have hnear_X_le : (∫ t in nearSet, ‖(fC5 t).1‖) ≤
        NC5_near.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs := by
      have hdom_int : IntegrableOn (fun t => (8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs) *
          (|s - t| * Real.exp (σop * as * |s - t|) * kX (s - t))) nearSet :=
        ((hk1_X.comp_sub_left s).integrableOn (s := nearSet)).const_mul _
      have h1 := integral_mono_ae (hfC5_X_int.mono_set inter_subset_left) hdom_int (hnear_pt.mono fun _ h => h.2)
      rw [integral_const_mul] at h1
      have h2 : (∫ t in nearSet, |s - t| * Real.exp (σop * as * |s - t|) * kX (s - t)) ≤ (NqOp 1).eval as / (√Ps * as) := by
        have hle1 := setIntegral_le_integral (hk1_X.comp_sub_left s) (Eventually.of_forall fun t => by have := (hk_nn (s - t)).2; positivity) (s := nearSet)
        rw [MeasureTheory.integral_sub_left_eq_self (f := fun τ => |τ| * Real.exp (σop * as * |τ|) * kX τ) volume s] at hle1
        have hm1 := (hk_mom 1).2.2.2; simp only [pow_one] at hm1; exact hle1.trans hm1
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by have := NKtot_near.eval_nonneg has0.le; have := NFaD.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity))
      have hP_div : Ps ^ 2 * ((NqOp 1).eval as / (√Ps * as)) ≤ (NqOp 1).eval as * Ps ^ 2 := by
        have h1_le : 1 ≤ √Ps * as := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hPs1) has1
        have hEq : Ps ^ 2 * ((NqOp 1).eval as / (√Ps * as)) = (NqOp 1).eval as * Ps ^ 2 / (√Ps * as) := by ring
        rw [hEq]; exact div_le_self (mul_nonneg ((NqOp 1).eval_nonneg has0.le) (sq_nonneg Ps)) h1_le
      have hNn_eq : NC5_near.eval as = 8 * Cnear * (NKtot_near.eval as * NFaD.eval as) * (NqOp 1).eval as := by
        dsimp only [NC5_near]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      rw [hNn_eq]
      have h4 := mul_le_mul_of_nonneg_left hP_div (show 0 ≤ 8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Δs by
        have := NKtot_near.eval_nonneg has0.le; have := NFaD.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
      linarith only [h3, h4]
    -- 4b. `farSet` bounds
    have hP4_le : Ps ^ (-4 : ℝ) ≤ (M₀.coeff 0)⁻¹ * Ps ^ (-pExp ρ) * Δs := (hsc_all s hs).2.2.2.2.2.2.2.2
    have hfar_t_le : (∫ t in farSet, Ss.augYNorm C.M (f_t t) + ‖(f_t t).1‖) ≤ NC5_fart.eval as * Ps ^ (-pExp ρ) * Δs := by
      have hexp_le : Real.exp (1 * as) ≤ NrpP2.eval as * Ps ^ 2 := by
        have h' := (hrpP2 (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.2.2
        rw [show Ps ^ (2 : ℝ) = Ps ^ 2 by norm_cast, show (2 / 2 : ℝ) = 1 by norm_num] at h'; exact h'
      have h2 : Nout5.eval as * Real.exp (1 * as) / Ps ^ (6 : ℝ) ≤ Nout5.eval as * NrpP2.eval as * Ps ^ (-4 : ℝ) := by
        have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Nout5.eval_nonneg has0.le)) (Real.rpow_nonneg hPs0.le (6 : ℝ))
        refine hA.trans_eq ?_
        have hpow : Ps ^ 2 / Ps ^ (6 : ℝ) = Ps ^ (-4 : ℝ) := by rw [show Ps ^ 2 = Ps ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hPs0]; norm_num
        rw [← hpow]; ring
      have hNt_eq : NC5_fart.eval as = Nout5.eval as * NrpP2.eval as * (M₀.coeff 0)⁻¹ := by
        dsimp only [NC5_fart]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      have h3 : Nout5.eval as * NrpP2.eval as * Ps ^ (-4 : ℝ) ≤ NC5_fart.eval as * Ps ^ (-pExp ρ) * Δs := by
        rw [hNt_eq]
        have hA := mul_le_mul_of_nonneg_left hP4_le (mul_nonneg (Nout5.eval_nonneg has0.le) (NrpP2.eval_nonneg has0.le))
        linarith only [hA]
      exact hpr_t.2.2.2.2.2.trans (h2.trans h3)
    have hfar_s_Y_le : (∫ t in farSet, Ss.augYNorm C.M (f_s t)) ≤ NC5_fars.eval as * Ps ^ (-pExp ρ) * Δs := by
      have hpt : ∀ᵐ t ∂(volume.restrict farSet), Ss.augYNorm C.M (f_s t) ≤
          (CKtot * C_J * Ps ^ (-6 : ℝ) * (N34.eval as * Ps ^ 2)) * (Real.exp (σop * as * |s - t|) * kY (s - t)) := by
        filter_upwards [ae_restrict_mem hfar_m, ae_restrict_of_ae_restrict_of_subset inter_subset_left hne_ae] with t ht hne
        have hsc := augYNorm_smul_le_of Ss C.M (((Js / y.factorJ ν ρ s₀ t * κ' t : ℝ)) : ℂ)
          (splitKernel_mem_pairFormDomain Ss hPhi_dom hne (FaH, 0))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hJ_s t ht.1).1] at hsc
        have h1 := hsc.trans (mul_le_mul (hκ'_far_sc t ht.1 ht.2) (hFas_op (s - t)).1 (augYNorm_nonneg_of Ss C.M _) (by positivity))
        linarith only [h1]
      have hdom_int : IntegrableOn (fun t => (CKtot * C_J * Ps ^ (-6 : ℝ) * (N34.eval as * Ps ^ 2)) *
          (Real.exp (σop * as * |s - t|) * kY (s - t))) farSet := ((hk0_Y.comp_sub_left s).integrableOn (s := farSet)).const_mul _
      have h1 := integral_mono_ae (hfs_Y_int.mono_set inter_subset_left) hdom_int hpt
      rw [integral_const_mul] at h1
      have h2 : (∫ t in farSet, Real.exp (σop * as * |s - t|) * kY (s - t)) ≤ (NqOp 0).eval as / Ps := by
        have hle1 := setIntegral_le_integral (hk0_Y.comp_sub_left s) (Eventually.of_forall fun t => by have := (hk_nn (s - t)).1; positivity) (s := farSet)
        rw [MeasureTheory.integral_sub_left_eq_self (f := fun τ => Real.exp (σop * as * |τ|) * kY τ) volume s] at hle1
        have hm0 := (hk_mom 0).2.2.1; simp only [pow_zero, one_mul, mul_one] at hm0; exact hle1.trans hm0
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by have := N34.eval_nonneg has0.le; positivity))
      have hP_comb : Ps ^ (-6 : ℝ) * Ps ^ 2 * Ps⁻¹ ≤ Ps ^ (-4 : ℝ) := by
        have h1' : Ps ^ (-6 : ℝ) * Ps ^ 2 = Ps ^ (-4 : ℝ) := by rw [show Ps ^ 2 = Ps ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hPs0]; norm_num
        rw [h1']; exact mul_le_of_le_one_right (Real.rpow_nonneg hPs0.le _) (inv_le_one_of_one_le₀ hPs1)
      have hNs_eq : NC5_fars.eval as = CKtot * C_J * (M₀.coeff 0)⁻¹ * (N34.eval as * (NqOp 0).eval as) := by
        dsimp only [NC5_fars]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      rw [hNs_eq]
      have h4 : CKtot * C_J * Ps ^ (-6 : ℝ) * (N34.eval as * Ps ^ 2) * ((NqOp 0).eval as / Ps) ≤
          CKtot * C_J * (N34.eval as * (NqOp 0).eval as) * Ps ^ (-4 : ℝ) := by
        rw [div_eq_mul_inv]
        have hA := mul_le_mul_of_nonneg_left hP_comb (show 0 ≤ CKtot * C_J * (N34.eval as * (NqOp 0).eval as) by
          have := N34.eval_nonneg has0.le; have := (NqOp 0).eval_nonneg has0.le; positivity)
        linarith only [hA]
      have h5 := mul_le_mul_of_nonneg_left hP4_le (show 0 ≤ CKtot * C_J * (N34.eval as * (NqOp 0).eval as) by
        have := N34.eval_nonneg has0.le; have := (NqOp 0).eval_nonneg has0.le; positivity)
      linarith only [h3, h4, h5]
    have hfar_s_X_le : (∫ t in farSet, ‖(f_s t).1‖) ≤ NC5_fars.eval as * Ps ^ (-pExp ρ) * Δs := by
      have hpt : ∀ᵐ t ∂(volume.restrict farSet), ‖(f_s t).1‖ ≤
          (CKtot * C_J * Ps ^ (-6 : ℝ) * (N34.eval as * Ps ^ 2)) * (Real.exp (σop * as * |s - t|) * kX (s - t)) := by
        filter_upwards [ae_restrict_mem hfar_m] with t ht
        rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hJ_s t ht.1).1]
        have h1 := mul_le_mul (hκ'_far_sc t ht.1 ht.2) (hFas_op (s - t)).2 (norm_nonneg _) (by positivity)
        linarith only [h1]
      have hdom_int : IntegrableOn (fun t => (CKtot * C_J * Ps ^ (-6 : ℝ) * (N34.eval as * Ps ^ 2)) *
          (Real.exp (σop * as * |s - t|) * kX (s - t))) farSet := ((hk0_X.comp_sub_left s).integrableOn (s := farSet)).const_mul _
      have h1 := integral_mono_ae (hfs_X_int.mono_set inter_subset_left) hdom_int hpt
      rw [integral_const_mul] at h1
      have h2 : (∫ t in farSet, Real.exp (σop * as * |s - t|) * kX (s - t)) ≤ (NqOp 0).eval as / √Ps := by
        have hle1 := setIntegral_le_integral (hk0_X.comp_sub_left s) (Eventually.of_forall fun t => by have := (hk_nn (s - t)).2; positivity) (s := farSet)
        rw [MeasureTheory.integral_sub_left_eq_self (f := fun τ => Real.exp (σop * as * |τ|) * kX τ) volume s] at hle1
        have hm0 := (hk_mom 0).2.2.2; simp only [pow_zero, one_mul, mul_one] at hm0; exact hle1.trans hm0
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by have := N34.eval_nonneg has0.le; positivity))
      have hP_comb : Ps ^ (-6 : ℝ) * Ps ^ 2 * (√Ps)⁻¹ ≤ Ps ^ (-4 : ℝ) := by
        have h1' : Ps ^ (-6 : ℝ) * Ps ^ 2 = Ps ^ (-4 : ℝ) := by rw [show Ps ^ 2 = Ps ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hPs0]; norm_num
        rw [h1']; exact mul_le_of_le_one_right (Real.rpow_nonneg hPs0.le _) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hPs1))
      have hNs_eq : NC5_fars.eval as = CKtot * C_J * (M₀.coeff 0)⁻¹ * (N34.eval as * (NqOp 0).eval as) := by
        dsimp only [NC5_fars]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      rw [hNs_eq]
      have h4 : CKtot * C_J * Ps ^ (-6 : ℝ) * (N34.eval as * Ps ^ 2) * ((NqOp 0).eval as / √Ps) ≤
          CKtot * C_J * (N34.eval as * (NqOp 0).eval as) * Ps ^ (-4 : ℝ) := by
        rw [div_eq_mul_inv]
        have hA := mul_le_mul_of_nonneg_left hP_comb (show 0 ≤ CKtot * C_J * (N34.eval as * (NqOp 0).eval as) by
          have := N34.eval_nonneg has0.le; have := (NqOp 0).eval_nonneg has0.le; positivity)
        linarith only [hA]
      have h5 := mul_le_mul_of_nonneg_left hP4_le (show 0 ≤ CKtot * C_J * (N34.eval as * (NqOp 0).eval as) by
        have := N34.eval_nonneg has0.le; have := (NqOp 0).eval_nonneg has0.le; positivity)
      linarith only [h3, h4, h5]
    -- 5. Assemble C5 total
    have hNC5_eq : NC5.eval as = NC5_near.eval as + (NC5_fart.eval as + NC5_fars.eval as) := by
      dsimp only [NC5]; simp only [PosPoly.eval_add]
    have hfar_sub : farSet ⊆ Icc s₀ S := inter_subset_left
    refine ⟨hfC5_int, hfC5_Y_int, hfC5_X_int, ?_, ?_⟩
    · have hsp_int : (∫ t in Icc s₀ S, Ss.augYNorm C.M (fC5 t)) =
          (∫ t in nearSet, Ss.augYNorm C.M (fC5 t)) + (∫ t in farSet, Ss.augYNorm C.M (fC5 t)) := by
        rw [hunion]; exact setIntegral_union hdisj hfar_m (hfC5_Y_int.mono_set inter_subset_left) (hfC5_Y_int.mono_set hfar_sub)
      have hfar_Y : (∫ t in farSet, Ss.augYNorm C.M (fC5 t)) ≤ (NC5_fart.eval as + NC5_fars.eval as) * Ps ^ (-pExp ρ) * Δs := by
        have h1 := integral_mono_ae (hfC5_Y_int.mono_set hfar_sub)
          ((hpr_t.2.1.mono_set hfar_sub).add (hfs_Y_int.mono_set hfar_sub))
          (ae_restrict_of_ae_restrict_of_subset hfar_sub htri_Y_ae)
        have h2 : (∫ t in farSet, Ss.augYNorm C.M (f_t t) + Ss.augYNorm C.M (f_s t)) =
            (∫ t in farSet, Ss.augYNorm C.M (f_t t)) + (∫ t in farSet, Ss.augYNorm C.M (f_s t)) :=
          integral_add (hpr_t.2.1.mono_set hfar_sub) (hfs_Y_int.mono_set hfar_sub)
        have h3 : (∫ t in farSet, Ss.augYNorm C.M (f_t t)) ≤ ∫ t in farSet, Ss.augYNorm C.M (f_t t) + ‖(f_t t).1‖ :=
          integral_mono_ae (hpr_t.2.1.mono_set hfar_sub)
            ((hpr_t.2.1.mono_set hfar_sub).add (hpr_t.2.2.1.mono_set hfar_sub))
            (Eventually.of_forall fun _ => le_add_of_nonneg_right (norm_nonneg _))
        exact (h1.trans (h2.le.trans (add_le_add (h3.trans hfar_t_le) hfar_s_Y_le))).trans_eq (by ring)
      have htot := hsp_int.le.trans (add_le_add hnear_Y_le hfar_Y)
      have hA : NC5_near.eval as * ((y.state s).speedE ν ρ * Ps) * Δs + (NC5_fart.eval as + NC5_fars.eval as) * Ps ^ (-pExp ρ) * Δs ≤
          NC5.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
        rw [hNC5_eq]
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_eP (NC5_near.eval_nonneg has0.le)) hΔs0.le
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_Pp
          (add_nonneg (NC5_fart.eval_nonneg has0.le) (NC5_fars.eval_nonneg has0.le))) hΔs0.le
        linarith only [h1, h2]
      have hB : NC5.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
        have h1 := mul_le_mul_of_nonneg_right hNC5_le htc.2.2.2.2.2.2.2.2
        exact mul_le_mul_of_nonneg_right (h1.trans (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1)) hΔs0.le
      exact htot.trans (hA.trans hB)
    · have hsp_int : (∫ t in Icc s₀ S, ‖(fC5 t).1‖) =
          (∫ t in nearSet, ‖(fC5 t).1‖) + (∫ t in farSet, ‖(fC5 t).1‖) := by
        rw [hunion]; exact setIntegral_union hdisj hfar_m (hfC5_X_int.mono_set inter_subset_left) (hfC5_X_int.mono_set hfar_sub)
      have hfar_X : (∫ t in farSet, ‖(fC5 t).1‖) ≤ (NC5_fart.eval as + NC5_fars.eval as) * Ps ^ (-pExp ρ) * Ps * Δs := by
        have h1 := integral_mono_ae (hfC5_X_int.mono_set hfar_sub)
          ((hpr_t.2.2.1.mono_set hfar_sub).add (hfs_X_int.mono_set hfar_sub))
          (ae_restrict_of_ae_restrict_of_subset hfar_sub htri_X_ae)
        have h2 : (∫ t in farSet, ‖(f_t t).1‖ + ‖(f_s t).1‖) =
            (∫ t in farSet, ‖(f_t t).1‖) + (∫ t in farSet, ‖(f_s t).1‖) :=
          integral_add (hpr_t.2.2.1.mono_set hfar_sub) (hfs_X_int.mono_set hfar_sub)
        have h3 : (∫ t in farSet, ‖(f_t t).1‖) ≤ ∫ t in farSet, Ss.augYNorm C.M (f_t t) + ‖(f_t t).1‖ :=
          integral_mono_ae (hpr_t.2.2.1.mono_set hfar_sub)
            ((hpr_t.2.1.mono_set hfar_sub).add (hpr_t.2.2.1.mono_set hfar_sub))
            (Eventually.of_forall fun _ => le_add_of_nonneg_left (augYNorm_nonneg_of Ss C.M _))
        have h4 : (NC5_fart.eval as + NC5_fars.eval as) * Ps ^ (-pExp ρ) * Δs ≤
            (NC5_fart.eval as + NC5_fars.eval as) * Ps ^ (-pExp ρ) * Ps * Δs :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
            (mul_nonneg (add_nonneg (NC5_fart.eval_nonneg has0.le) (NC5_fars.eval_nonneg has0.le)) (Real.rpow_nonneg hPs0.le _)) hPs1) hΔs0.le
        have h12 : (∫ t in farSet, ‖(fC5 t).1‖) ≤
            NC5_fart.eval as * Ps ^ (-pExp ρ) * Δs + NC5_fars.eval as * Ps ^ (-pExp ρ) * Δs :=
          h1.trans (h2.le.trans (add_le_add (h3.trans hfar_t_le) hfar_s_X_le))
        exact (h12.trans_eq (by ring)).trans h4
      have htot := hsp_int.le.trans (add_le_add hnear_X_le hfar_X)
      have hA : NC5_near.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs +
          (NC5_fart.eval as + NC5_fars.eval as) * Ps ^ (-pExp ρ) * Ps * Δs ≤
          NC5.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := by
        rw [hNC5_eq]
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_eP (NC5_near.eval_nonneg has0.le)) hPs0.le) hΔs0.le
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_Pp
          (add_nonneg (NC5_fart.eval_nonneg has0.le) (NC5_fars.eval_nonneg has0.le))) hPs0.le) hΔs0.le
        linarith only [h1, h2]
      have hB : NC5.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs ≤
          Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
        have h1 := mul_le_mul_of_nonneg_right hNC5_le htc.2.2.2.2.2.2.2.2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (h1.trans (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1)) hPs0.le) hΔs0.le
      exact htot.trans (hA.trans hB)

/-! ### 6. Group D: Pair-defect row `fD` + `kDeriv` atom `Est s` -/

set_option maxHeartbeats 1600000 in
/-- **Row D (`Ss.splitKernel (s - t) (-E_{st} F_{a,s}, E_{st})` + `kDeriv` atom `E_{ss}`)**:
uses `splitKernel_pairVec_eq`, `refColAt_ouRep_and_ell_eq_one`, `fimiv7_pair_of` (both on `[s₀, S]`
for integrability/atom and restricted to `[r, S]` for unscaled `nearSet` bounds!), `factorJ_ratio_bounds`
part (4), `pinFnAt_differentiableAt_and_bound`, `slowPath_far_absorption_const`, and
`setIntegral_exp_neg_mul_le` / `setIntegral_sub_mul_exp_neg_le`. -/
theorem interior_row_D {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hcols : filteredprepv6_columns_statement' PF C)
    (hC1 : Need.mode_classical_C1 PF)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng : PosPoly) (H' : ℝ) (tp : CoarseTubeParams) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let fD : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              let Est := pairDefectE PF ρ χ F T y s₀ s t ht
              Ss.splitKernel (s - t) (-((Est : ℝ) : ℂ) • refColAt ν (y.β s) as, (Est : ℂ))
            else 0
          let intD : AugSpace as := ∫ t in Icc s₀ S, fD t
          let atomK' : ℂ := ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)
          let kDerivD : ℂ := (Ps : ℂ) * Ss.ellCLM intD.1 + atomK'
          IntegrableOn fD (Icc s₀ S) ∧
          R10.pairFormDomain (PF.coupled (y.β s) hβs).ha intD.1 ∧
          Js * Ss.augYNormWithDeriv C.M intD kDerivD ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          Js * ‖intD.1‖ ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hcols' := hcols; obtain ⟨Ncol, βcol, hβcol_min, hcol⟩ := hcols'
  obtain ⟨Npair, _, βpair, _, hβpair_min, _, hpair_dyn⟩ := fimiv7_pair_of PF ρ C χ hcols hC1 hχ 0 M₀ Ng tp 6 (Or.inl rfl) (by norm_num)
  obtain ⟨βpv, _, hpv⟩ := splitKernel_pairVec_eq PF
  obtain ⟨βFa_rep, _, hFa_rep⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨βFa_m, _, hFa_meas⟩ := refFa_measurable_eventually PF.hν1 PF.hν2
  obtain ⟨Cpin, βpin, hCpin_pos, _, hpin⟩ := pinFnAt_differentiableAt_and_bound PF.hν1 PF.hν2 PF.hwPin
  obtain ⟨βfw, _, hfw⟩ := filtWv_continuousOn_x PF
  obtain ⟨C_e, βsc, hCe_pos, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨Cnear, _, βsp0, hCnear1, _, _, hsp0⟩ := chart_speed_two_sided_of_gauge (ρ := ρ) PF.hν1 PF.hν2 C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨Cv, βsp, hCv_pos, _, hsp⟩ := isSlowPathOnPow_exp PF.hν1 PF.hν2 hρ C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βJ, _, hJ⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng one_pos
  obtain ⟨βexp, _, hexp_cmp⟩ := exp_a_comparable_beta_P_mu PF.hν1 PF.hν2
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  -- Far absorption constant for `|E_unscaled r| ≤ Cfar_E * (1 + M)^d_E * exp (1 * M)`
  let polySum : PosPoly → ℝ := fun P => (∑ j ∈ Finset.range (P.deg + 1), P.coeff j) + 1
  have hps_pos : ∀ P : PosPoly, 0 < polySum P := fun P => by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (P.deg + 1), P.coeff j := Finset.sum_nonneg fun j _ => P.nonneg j
    dsimp only [polySum]; linarith only [hnn]
  have hps_bd : ∀ (P : PosPoly) {a M : ℝ}, 0 ≤ a → a ≤ M → P.eval a ≤ polySum P * (1 + M) ^ P.deg := fun P {a M} ha haM => by
    have h1 : P.eval a ≤ (∑ j ∈ Finset.range (P.deg + 1), P.coeff j) * (1 + M) ^ P.deg := by
      unfold PosPoly.eval; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjd : j ≤ P.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : a ^ j ≤ (1 + M) ^ P.deg :=
        (pow_le_pow_left₀ ha (by linarith only [haM]) j).trans (pow_le_pow_right₀ (by linarith only [ha, haM]) hjd)
      exact mul_le_mul_of_nonneg_left hpow (P.nonneg j)
    have hle : ∑ j ∈ Finset.range (P.deg + 1), P.coeff j ≤ polySum P := by dsimp only [polySum]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg (by linarith only [ha, haM]) _))
  set d_E : ℕ := max (tp.CP.deg + 2) tp.K.deg
  set Cfar_E : ℝ := 36 * Cpin * polySum tp.CP * Real.exp 7 + polySum tp.K
  have hCfar_pos : 0 < Cfar_E := by have := hps_pos tp.CP; have := hps_pos tp.K; positivity
  obtain ⟨C_J, hCJ_pos, hAbs_J⟩ := Dyn.V.slowPath_far_absorption_const (p := pExp ρ)
    (k := (Ng.deg : ℝ) + 4) (Cv := Cv) (η := 1) (D := 1) (d := (d_E : ℝ)) (J' := 6)
    (by linarith only [hp1]) (by positivity) hCv_pos one_pos zero_le_one (Nat.cast_nonneg _) (by norm_num)
  -- Final polynomial `Nfin`
  let N_near_D : PosPoly := ((PosPoly.const 16 (by norm_num)).mul (Npair.mul tp.CZ)).add
    ((PosPoly.const (2 * Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e) (by positivity)).mul
      ((Ng.add (PosPoly.const 2 two_pos)).mul tp.K))
  let N_far_D : PosPoly := PosPoly.const (4 * Cfar_E * C_J * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity)
  let N_atom : PosPoly := (PosPoly.const C_e hCe_pos).mul ((Ng.add (PosPoly.const 2 two_pos)).mul tp.K)
  let Nfin : PosPoly := ((Ncol.add (PosPoly.const 2 two_pos)).mul (N_near_D.add N_far_D)).add N_atom
  set βstar : ℝ := max (max (max (max βcol βpair) (max βpv βFa_rep)) (max (max βFa_m βpin) (max βfw βsc)))
    (max (max (max βsp0 βsp) (max βJ βexp)) (max βF 16))
  have hβstar_min : βmin ≤ βstar :=
    hβcol_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hβ₀ hH1 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  set as := refA ν (y.β s); set Ps := refP ν (y.β s)
  set Δs := deltaScale M₀ ρ as (y.β s); set Js := y.factorJ ν ρ s₀ s
  set Ds := PF.coupled (y.β s) hβs; set Ss := PF.five (y.β s) hβs
  set Fa := refColAt ν (y.β s) as
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has1 : 1 ≤ as := by linarith only [has50]
  have has0 : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have hJs0 : 0 < Js := Real.exp_pos _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hk_cont : ContinuousOn y.k (Icc s₀ S) := fun t ht => (hH3.2.2.1 t ht (hβ_min t ht)).continuousWithinAt
  have hpair_s := hpair_dyn F₀ T₀ F T τmax y s₀ S hctx hk_cont
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))))
    hβ_min hH1 hTube s hs hβs
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hsp0_all := hsp0 y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1
  have hpath1 := hsp 0 y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1
  have hJ_s := hJ y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 s hs
  have hpv_s := hpv (y.β s) hβs ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
  have hFa_ell_s := hFa_rep Ss ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
  -- 1. Exact evaluation of `fD t` and `intD = (kpair : ℂ) • (-Fa, 1)`
  let Est : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then pairDefectE PF ρ χ F T y s₀ s t ht else 0
  let fD : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      Ss.splitKernel (s - t) (-((pairDefectE PF ρ χ F T y s₀ s t ht : ℝ) : ℂ) • Fa, (pairDefectE PF ρ χ F T y s₀ s t ht : ℂ))
    else 0
  set kpair : ℝ := ∫ r in Icc s₀ s, Real.exp (-(Ps * (s - r))) * Est r
  have hfD_eq : ∀ t ∈ Icc s₀ S, fD t =
      if t < s then (((Real.exp (-(Ps * (s - t))) * Est t : ℝ)) : ℂ) • (-Fa, (1 : ℂ)) else 0 := fun t ht => by
    have hβt := hβ_min t ht
    dsimp only [fD, Est]; rw [dite_eq_left hβt, dite_eq_left hβt]
    have hpair : (-((pairDefectE PF ρ χ F T y s₀ s t hβt : ℝ) : ℂ) • Fa, (pairDefectE PF ρ χ F T y s₀ s t hβt : ℂ)) =
        ((pairDefectE PF ρ χ F T y s₀ s t hβt : ℝ) : ℂ) • (-Fa, (1 : ℂ)) := by
      ext <;> simp [smul_neg]
    rw [hpair, splitKernel_smul, hpv_s (s - t)]
    by_cases hlt : t < s
    · have hpos : 0 < s - t := sub_pos.mpr hlt
      rw [ite_eq_left hlt, ite_eq_left hpos]
      change ((pairDefectE PF ρ χ F T y s₀ s t hβt : ℝ) : ℂ) • (Real.exp (-(Ps * (s - t))) • (-Fa, (1 : ℂ))) = _
      have hsm : Real.exp (-(Ps * (s - t))) • (-Fa, (1 : ℂ)) =
          ((Real.exp (-(Ps * (s - t))) : ℝ) : ℂ) • (-Fa, (1 : ℂ)) :=
        (algebraMap_smul ℂ (Real.exp (-(Ps * (s - t)))) (-Fa, (1 : ℂ))).symm
      rw [hsm, smul_smul, ← Complex.ofReal_mul, mul_comm]
    · have hnpos : ¬ (0 < s - t) := fun h => hlt (sub_pos.mp h)
      rw [ite_eq_right hlt, ite_eq_right hnpos, smul_zero]
  have hsc_int_Icc : IntegrableOn (fun r => Real.exp (-(Ps * (s - r))) * Est r) (Icc s₀ s) := hpair_s.1
  have hind_int : IntegrableOn (fun r => if r < s then Real.exp (-(Ps * (s - r))) * Est r else 0) (Icc s₀ S) := by
    have h1 : IntegrableOn (fun r => Real.exp (-(Ps * (s - r))) * Est r) (Ico s₀ s) := hsc_int_Icc.mono_set Ico_subset_Icc_self
    have heq : (Ico s₀ s).indicator (fun r => Real.exp (-(Ps * (s - r))) * Est r) =
        (Icc s₀ S).indicator (fun r => if r < s then Real.exp (-(Ps * (s - r))) * Est r else 0) := by
      ext r; by_cases hr : r ∈ Icc s₀ S
      · by_cases hlt : r < s
        · have hco : r ∈ Ico s₀ s := ⟨hr.1, hlt⟩
          simp only [Set.indicator_of_mem hco, Set.indicator_of_mem hr, ite_eq_left hlt]
        · have hnco : r ∉ Ico s₀ s := fun h => hlt h.2
          simp only [Set.indicator_of_notMem hnco, Set.indicator_of_mem hr, ite_eq_right hlt]
      · have hnco : r ∉ Ico s₀ s := fun h => hr ⟨h.1, h.2.le.trans hs.2⟩
        simp only [Set.indicator_of_notMem hnco, Set.indicator_of_notMem hr]
    rw [← integrable_indicator_iff measurableSet_Icc, ← heq, integrable_indicator_iff measurableSet_Ico]
    exact h1
  have hfD_int : IntegrableOn fD (Icc s₀ S) := by
    have h1 : IntegrableOn (fun t => (((if t < s then Real.exp (-(Ps * (s - t))) * Est t else 0 : ℝ)) : ℂ) • (-Fa, (1 : ℂ))) (Icc s₀ S) :=
      (Complex.ofRealCLM.integrable_comp hind_int).smul_const (-Fa, (1 : ℂ))
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Icc
    rw [hfD_eq t ht]; by_cases hlt : t < s <;> simp [hlt]
  have hintD_eq : (∫ t in Icc s₀ S, fD t) = ((kpair : ℝ) : ℂ) • (-Fa, (1 : ℂ)) := by
    have h1 : (∫ t in Icc s₀ S, fD t) =
        ∫ t in Icc s₀ S, (((if t < s then Real.exp (-(Ps * (s - t))) * Est t else 0 : ℝ)) : ℂ) • (-Fa, (1 : ℂ)) :=
      setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hfD_eq t ht]; by_cases hlt : t < s <;> simp [hlt]
    rw [h1, integral_smul_const]
    have h2 : (∫ t in Icc s₀ S, (((if t < s then Real.exp (-(Ps * (s - t))) * Est t else 0 : ℝ)) : ℂ)) =
        (((∫ t in Icc s₀ S, if t < s then Real.exp (-(Ps * (s - t))) * Est t else 0 : ℝ)) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hind_int
    rw [h2]; congr 2
    have heq : (Ico s₀ s).indicator (fun r => Real.exp (-(Ps * (s - r))) * Est r) =
        (Icc s₀ S).indicator (fun r => if r < s then Real.exp (-(Ps * (s - r))) * Est r else 0) := by
      ext r; by_cases hr : r ∈ Icc s₀ S
      · by_cases hlt : r < s
        · have hco : r ∈ Ico s₀ s := ⟨hr.1, hlt⟩
          simp only [Set.indicator_of_mem hco, Set.indicator_of_mem hr, ite_eq_left hlt]
        · have hnco : r ∉ Ico s₀ s := fun h => hlt h.2
          simp only [Set.indicator_of_notMem hnco, Set.indicator_of_mem hr, ite_eq_right hlt]
      · have hnco : r ∉ Ico s₀ s := fun h => hr ⟨h.1, h.2.le.trans hs.2⟩
        simp only [Set.indicator_of_notMem hnco, Set.indicator_of_notMem hr]
    rw [← integral_indicator measurableSet_Icc, ← heq, integral_indicator measurableSet_Ico,
      setIntegral_congr_set Ico_ae_eq_Icc]
  have hintD_dom : R10.pairFormDomain Ds.ha (∫ t in Icc s₀ S, fD t).1 := by
    rw [hintD_eq]; exact ((R10.pairFormDomain.of_ouDomain Ss.hFa_dom).neg).smul _
  -- 2. Norms of `(-Fa, 1)` (`y0Norm`, `‖Fa‖`)
  obtain ⟨_, hFa_pt, hFa_xt, hFa_y0fn⟩ := hcol (y.β s) hβs
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
  have hFa_y0 : R10.y0Norm Ds.ha Ds.prof Ps C.M (-Fa) ≤ Ncol.eval as * Ps := by
    have hsm := R10.y0Norm_smul_le (ha := Ds.ha) (Pr := Ds.prof) (P := Ps) (M := C.M) hPs0 (-1 : ℂ)
      (R10.pairFormDomain.of_ouDomain Ss.hFa_dom)
    rw [neg_one_smul, norm_neg, norm_one, one_mul] at hsm
    exact hsm.trans (refColAt_y0Norm_le_of Ss C hFa_y0fn hFa_ell_s.1)
  have hFa_X2 : ‖Fa‖ ≤ Ncol.eval as * Ps := by
    have hmu := hFa_meas (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
    have hmem1 := memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) has0 1 hmu.1 fun x hx => by rw [pow_one]; linarith only [hFa_pt x hx, abs_nonneg (refFaV ν (y.β s) x)]
    have hmem2 := memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) has0 1 hmu.2 fun x hx => by rw [pow_one]; linarith only [hFa_pt x hx, abs_nonneg (refFaU ν (y.β s) x)]
    have hmem1h := memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) (half_pos has0) 1 hmu.1 fun x hx => by rw [pow_one]; linarith only [hFa_pt x hx, abs_nonneg (refFaV ν (y.β s) x)]
    have hmem2h := memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) (half_pos has0) 1 hmu.2 fun x hx => by rw [pow_one]; linarith only [hFa_pt x hx, abs_nonneg (refFaU ν (y.β s) x)]
    have hle_x2 : ‖Fa‖ ≤ x2Norm as (refFaU ν (y.β s)) (refFaV ν (y.β s)) := by
      rw [Prod.norm_def, max_le_iff]
      have hsq : ∀ (f : ℝ → ℝ) (hm : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as)),
          ‖R10.toLpOU as (fun x => (f x : ℂ))‖ ^ 2 = ∫ x in Ioi (0 : ℝ), f x ^ 2 * gw as x := fun f hm => by
        rw [norm_sq_eq_integral, integral_ouMeasure as]
        have hae : (R10.toLpOU as (fun x => (f x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (f x : ℂ)) := by
          rw [R10.toLpOU_eq_of_memLp hm]; exact hm.coeFn_toLp
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac as hae)] with x hx hxi
        have hgw : ouW as x = gw as x := by unfold ouW gw; ring_nf
        rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
      have h1i := integrableOn_sq_mul_gw_of_memLp hmem1; have h2i := integrableOn_sq_mul_gw_of_memLp hmem2
      unfold x2Norm; refine ⟨?_, ?_⟩
      · change ‖R10.toLpOU as (fun x => (refFaU ν (y.β s) x : ℂ))‖ ≤ _
        rw [← Real.sqrt_sq (norm_nonneg _), hsq _ hmem1]
        exact Real.sqrt_le_sqrt (setIntegral_mono_on h1i (by
          have hadd : (fun x => (refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw as x) =
              fun x => refFaU ν (y.β s) x ^ 2 * gw as x + refFaV ν (y.β s) x ^ 2 * gw as x := by funext x; ring
          rw [hadd]; exact h1i.add h2i) measurableSet_Ioi fun x _ => by have := gw_pos as x; nlinarith only [sq_nonneg (refFaV ν (y.β s) x), this])
      · change ‖R10.toLpOU as (fun x => (refFaV ν (y.β s) x : ℂ))‖ ≤ _
        rw [← Real.sqrt_sq (norm_nonneg _), hsq _ hmem2]
        exact Real.sqrt_le_sqrt (setIntegral_mono_on h2i (by
          have hadd : (fun x => (refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw as x) =
              fun x => refFaU ν (y.β s) x ^ 2 * gw as x + refFaV ν (y.β s) x ^ 2 * gw as x := by funext x; ring
          rw [hadd]; exact h1i.add h2i) measurableSet_Ioi fun x _ => by have := gw_pos as x; nlinarith only [sq_nonneg (refFaU ν (y.β s) x), this])
    exact hle_x2.trans ((x2Norm_le_xTildeNorm_pair has0 (integrableOn_sq_mul_gwHalf_of_memLp hmem1h)
      (integrableOn_sq_mul_gwHalf_of_memLp hmem2h)).trans hFa_xt)
  -- 3. Bound `Js * |kpair| * Ps ≤ (N_near_D(as) + N_far_D(as)) * thetaCore * Δs`!
  -- Key identity: `Js * Est r = (Js / Jr) * E_unscaled r`, where `E_unscaled r = pairDefectE ... y r s r`!
  have hE_scale : ∀ r ∈ Icc s₀ s, ∀ hβr : βmin ≤ y.β r,
      Js * Est r = (Js / y.factorJ ν ρ s₀ r) * pairDefectE PF ρ χ F T y r s r hβr := fun r hr hβr => by
    dsimp only [Est]; rw [dite_eq_left hβr]
    have hJr0 : 0 < y.factorJ ν ρ s₀ r := Real.exp_pos _
    have hJrr : y.factorJ ν ρ r r = 1 := by unfold ChartTraj.factorJ; simp
    have hdiv : pairDefectE PF ρ χ F T y s₀ s r hβr = pairDefectE PF ρ χ F T y r s r hβr / y.factorJ ν ρ s₀ r := by
      unfold pairDefectE
      rw [hJrr]
      simp only [div_one]
      rw [pinFnAt_div, pinFnAt_div]
      ring
    rw [hdiv]; ring
  have hE_pt : ∀ r ∈ Ico s₀ s,
      Real.exp (-(Ps * (s - r))) * |Js * Est r| ≤
        (Npair.eval as * (y.state s).speedE ν ρ * tp.CZ.eval as * Δs) * ((s - r) * Real.exp (-((Ps / 2) * (s - r)))) +
        (Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e * (Ng.eval as + 2) * tp.K.eval as * (y.state s).speedE ν ρ * Δs) *
          Real.exp (-((Ps / 2) * (s - r))) +
        (Cfar_E * C_J * Ps ^ (-6 : ℝ)) * Real.exp (-((Ps / 4) * (s - r))) := fun r hr => by
    have hrS : r ∈ Icc s₀ S := ⟨hr.1, hr.2.le.trans hs.2⟩
    have hβr := hβ_min r hrS
    set ar := refA ν (y.β r); set Pr := refP ν (y.β r); set Δr := deltaScale M₀ ρ ar (y.β r)
    have hFr := hF (y.β r) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge r hrS)))) ν hν
    have har50 : 50000 ≤ ar := hFr.1
    have har0 : 0 < ar := by linarith only [har50]
    have hPr0 : 0 < Pr := by linarith only [hFr.2.2.2.1]
    have hβr0 : 0 < y.β r := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge r hrS)))]
    have hΔr0 : 0 < Δr := mul_pos (PosPoly.eval_pos M₀ har0.le) (Real.rpow_pos_of_pos hβr0 _)
    rw [hE_scale r ⟨hr.1, hr.2.le⟩ hβr, abs_mul, abs_of_pos (hJ_s r hrS).1, ← mul_assoc]
    have hexp_J : Real.exp (-(Ps * (s - r))) * (Js / y.factorJ ν ρ s₀ r) ≤ Real.exp (-((Ps / 2) * (s - r))) := by
      have h1 := (hJ_s r hrS).2.2.2 hr.2.le
      have hrew : -(Ps / 2) * (s - r) = -((Ps / 2) * (s - r)) := by ring
      change Real.exp (-(Ps * (s - r))) * (Js / y.factorJ ν ρ s₀ r) ≤ Real.exp (-(Ps / 2) * (s - r)) at h1
      rwa [hrew] at h1
    rcases le_or_gt |ar - as| 1 with hnear | hfar
    · -- `nearSet`: apply `fimiv7_pair_of` on the restricted subinterval `[r, S]`!
      have hrS_lt : r < S := lt_of_lt_of_le hr.2 hs.2
      have hctx_r := hctx.mono hr.1 hrS_lt le_rfl
      have hsub_r : Icc r S ⊆ Icc s₀ S := Icc_subset_Icc hr.1 le_rfl
      have hH1_r : ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y r S := fun t ht => by
        have h1 := hH1 t (hsub_r ht)
        have hcvel : y.cVelOn ν (Icc r S) t = y.cVelOn ν (Icc s₀ S) t := hctx.cVelWithin_eq_of_subset hr.1 hrS_lt le_rfl ht
        exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, by rw [hcvel]; exact h1.2.2.2.2⟩
      have hTube_r : CoarseTube' PF ρ C χ M₀ tp F T y r S := fun t ht hβt => by
        have h1 := hTube t (hsub_r ht) hβt
        have hk'_eq : derivWithin y.k (Icc r S) t = derivWithin y.k (Icc s₀ S) t :=
          ChartTraj.derivWithin_eq_of_subset (hH3.2.2.1 t (hsub_r ht) hβt) hsub_r
            (uniqueDiffOn_Icc hrS_lt t ht) (hctx.uniqueDiffOn t (hsub_r ht))
        exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, by rw [hk'_eq]; exact h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩
      have hpair_r := hpair_dyn F₀ T₀ F T τmax y r S hctx_r (hk_cont.mono hsub_r)
        ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge r hrS)))))
        (fun t ht => hβ_min t (hsub_r ht)) hH1_r hTube_r s ⟨hr.2.le, hs.2⟩ hβs
      have hbd_r := hpair_r.2.2.1 r ⟨le_rfl, hrS_lt.le⟩ hnear
      dsimp only at hbd_r
      simp only [state_a_eq] at hbd_r
      rw [dite_eq_left hβr, pow_zero, mul_one, abs_sub_comm r s, abs_of_pos (sub_pos.mpr hr.2)] at hbd_r
      change |pairDefectE PF ρ χ F T y r s r hβr| ≤
          Npair.eval as * (y.state s).speedE ν ρ * (s - r) * tp.CZ.eval as * Δs +
          (y.state r).eps ν ρ * tp.K.eval ar * Δr at hbd_r
      -- Bound `(y.state r).eps * tp.K ar * Δr` in terms of `as, es, Δs`
      have hεr_le : (y.state r).eps ν ρ ≤ (Ng.eval ar + 2) * (y.β r) ^ (-pExp ρ) := (hsc_all r hrS).2.2.2.2.2.1
      have hbp_er : (y.β r) ^ (-pExp ρ) ≤ C_e * (y.state r).speedE ν ρ := (hsc_all r hrS).2.2.2.2.2.2.2.1
      have hsp_r := hsp0_all.2.2.2.2.1 s hs r hrS hnear
      have her_le : (y.state r).speedE ν ρ ≤ Cnear * (y.state s).speedE ν ρ := hsp_r.2.2.1
      have hΔr_le : Δr ≤ Cnear * Δs := hsp_r.2.2.2.1
      have har_le : ar ≤ as + 1 := by linarith only [(abs_le.mp hnear).2]
      have hNg_le : Ng.eval ar + 2 ≤ (2 : ℝ) ^ Ng.deg * (Ng.eval as + 2) := by
        have h1 := (Ng.eval_mono har0.le har_le).trans (posPoly_eval_add_one_le Ng has1)
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ Ng.deg := one_le_pow₀ one_le_two
        linarith only [h1, h2]
      have hK_le : tp.K.eval ar ≤ (2 : ℝ) ^ tp.K.deg * tp.K.eval as :=
        (tp.K.eval_mono har0.le har_le).trans (posPoly_eval_add_one_le tp.K has1)
      have hε_term : (y.state r).eps ν ρ * tp.K.eval ar * Δr ≤
          Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e * (Ng.eval as + 2) * tp.K.eval as * (y.state s).speedE ν ρ * Δs := by
        have hε_es : (y.state r).eps ν ρ ≤ (2 : ℝ) ^ Ng.deg * (Ng.eval as + 2) * (C_e * (Cnear * (y.state s).speedE ν ρ)) :=
          hεr_le.trans (mul_le_mul hNg_le (hbp_er.trans (mul_le_mul_of_nonneg_left her_le hCe_pos.le))
            (Real.rpow_nonneg hβr0.le _) (by have := Ng.eval_nonneg has0.le; positivity))
        have hε_nn : 0 ≤ (y.state r).eps ν ρ := add_nonneg (hH1 r hrS).2.2.1 (mul_nonneg (Real.exp_pos _).le hFr.2.2.2.2.2.2.2.1.le)
        have h1 := mul_le_mul (mul_le_mul hε_es hK_le (tp.K.eval_nonneg har0.le) (by have := Ng.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity))
          hΔr_le hΔr0.le (by have := Ng.eval_nonneg has0.le; have := tp.K.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
        rw [pow_add]; linarith only [h1]
      have hmul := mul_le_mul hexp_J (hbd_r.trans (add_le_add le_rfl hε_term)) (abs_nonneg _) (Real.exp_pos _).le
      have hnn : 0 ≤ Cfar_E * C_J * Ps ^ (-6 : ℝ) * Real.exp (-((Ps / 4) * (s - r))) := by positivity
      change Real.exp (-(Ps * (s - r))) * (Js / y.factorJ ν ρ s₀ r) * |pairDefectE PF ρ χ F T y r s r hβr| ≤ _
      linarith only [hmul, hnn]
    · -- `farSet`: bound `|pairDefectE ... y r s r|` globally via `pinFnAt_differentiableAt_and_bound` + `hAbs_J`!
      set M : ℝ := max as ar
      have hM0 : 0 < M := lt_of_lt_of_le has0 (le_max_left as ar)
      have h1M : 1 ≤ 1 + M := by linarith only [hM0]
      have hWv_cont : ContinuousOn ((y.state r).filtWv PF ρ χ F T hβr) (Icc (1 / 4 : ℝ) 2) :=
        (hfw hχ hctx r hrS hβr ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge r hrS)))))).mono
          fun x hx => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
      have hWv_bd : ∀ x ∈ Icc (1 / 4 : ℝ) 2, |(y.state r).filtWv PF ρ χ F T hβr x| ≤ 9 * tp.CP.eval ar * Pr := fun x hx => by
        have hT3 := (hTube r hrS hβr).2.2.2.1 x (by linarith only [hx.1])
        simp only [state_a_eq, state_P_eq] at hT3
        have h1x : (1 + x) ^ 2 ≤ 9 := by nlinarith only [hx.1, hx.2]
        have hΔ1 : Δr ≤ 1 := (hsc_all r hrS).2.2.2.2.1
        have h1 : tp.CP.eval ar * Pr * Δr * (1 + x) ^ 2 ≤ 9 * tp.CP.eval ar * Pr := by
          have hA := mul_le_of_le_one_right (mul_nonneg (tp.CP.eval_nonneg har0.le) hPr0.le) hΔ1
          have hB := mul_le_mul hA h1x (sq_nonneg (1 + x)) (mul_nonneg (tp.CP.eval_nonneg har0.le) hPr0.le)
          linarith only [hB]
        linarith only [hT3, h1, abs_nonneg ((y.state r).filtWu PF ρ χ F T hβr x),
          abs_nonneg ((y.state r).remRu PF ρ χ F T hβr x), abs_nonneg ((y.state r).remRv PF ρ χ F T hβr x)]
      have hpin_r := ((hpin (y.β r) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge r hrS)))))).2.2.2
        ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr) (9 * tp.CP.eval ar * Pr) hWv_cont hWv_bd).2
      have hpin_s := ((hpin (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))).2.2.2
        ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr) (9 * tp.CP.eval ar * Pr) hWv_cont hWv_bd).2
      have hεk_le : |(y.state r).eps ν ρ * y.k r| ≤ tp.K.eval ar := by
        rw [abs_mul]
        have hε_nn : 0 ≤ (y.state r).eps ν ρ := add_nonneg (hH1 r hrS).2.2.1 (mul_nonneg (Real.exp_pos _).le hFr.2.2.2.2.2.2.2.1.le)
        rw [abs_of_nonneg hε_nn]
        have hk1 : |y.k r| ≤ tp.K.eval ar :=
          ((hTube r hrS hβr).2.2.2.2.1).trans (mul_le_of_le_one_right (tp.K.eval_nonneg har0.le) (hsc_all r hrS).2.2.2.2.1)
        exact (mul_le_of_le_one_left (abs_nonneg (y.k r)) (hsc_all r hrS).2.2.2.2.2.2.1).trans hk1
      have hE_unsc : |pairDefectE PF ρ χ F T y r s r hβr| ≤ Cfar_E * (1 + M) ^ d_E * Real.exp (1 * M) := by
        have hJrr : y.factorJ ν ρ r r = 1 := by unfold ChartTraj.factorJ; simp
        have htri : |pairDefectE PF ρ χ F T y r s r hβr| ≤
            |Pr * pinFnAt wPin ν (y.β r) ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr)| +
            |Ps * pinFnAt wPin ν (y.β s) ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr)| +
            |(y.state r).eps ν ρ * y.k r| := by
          unfold pairDefectE; rw [hJrr]; simp only [div_one, state_P_eq]
          have h1 := abs_sub (Pr * pinFnAt wPin ν (y.β r) ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr) -
              Ps * pinFnAt wPin ν (y.β s) ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr))
            ((y.state r).eps ν ρ * y.k r)
          have h2 := abs_sub (Pr * pinFnAt wPin ν (y.β r) ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr))
            (Ps * pinFnAt wPin ν (y.β s) ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr))
          linarith only [h1, h2]
        have hPr_exp : Pr ≤ 2 * Real.exp 7 * (1 + M) ^ 2 * Real.exp (1 * M) := by
          have h1 := (hexp_cmp (y.β r) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge r hrS)))))).2.2.2.1
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ har0.le (by linarith only [le_max_right as ar]) 2) (by positivity))
            (Real.exp_le_exp.mpr (by linarith only [har0, le_max_right as ar])) (Real.exp_pos _).le (by positivity))
        have hCP_M : tp.CP.eval ar * Pr ≤ polySum tp.CP * (2 * Real.exp 7) * (1 + M) ^ d_E * Real.exp (1 * M) := by
          have h1 := mul_le_mul (hps_bd tp.CP har0.le (le_max_right as ar)) hPr_exp hPr0.le (by have := hps_pos tp.CP; positivity)
          have hpow : (1 + M) ^ tp.CP.deg * (1 + M) ^ 2 ≤ (1 + M) ^ d_E := by rw [← pow_add]; exact pow_le_pow_right₀ h1M (le_max_left _ _)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
            (show 0 ≤ polySum tp.CP * (2 * Real.exp 7) by have := hps_pos tp.CP; positivity)) (Real.exp_pos (1 * M)).le
          linarith only [h1, h2]
        have hK_M : tp.K.eval ar ≤ polySum tp.K * (1 + M) ^ d_E * Real.exp (1 * M) := by
          have h1 : tp.K.eval ar ≤ polySum tp.K * (1 + M) ^ d_E :=
            (hps_bd tp.K har0.le (le_max_right as ar)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1M (le_max_right (tp.CP.deg + 2) tp.K.deg)) (hps_pos tp.K).le)
          exact h1.trans (le_mul_of_one_le_right (by have := hps_pos tp.K; positivity) (Real.one_le_exp (by positivity)))
        have hA := mul_le_mul_of_nonneg_left hCP_M (show 0 ≤ 18 * Cpin by positivity)
        dsimp only [Cfar_E]; linarith only [htri, hpin_r, hpin_s, hεk_le, hA, hK_M]
      -- Split `exp (-(Ps/2) * (s - r)) = exp (-(Ps/4) * (s - r)) * exp (-(Ps/4) * (s - r))` with `as ≤ Ps/4`!
      have has_le_P4 : as ≤ Ps / 4 := by
        have hP_exp : Real.exp (as / 2) ≤ Ps := hFs.2.2.2.2.2.2.1
        have h1 : (as / 2 + 1) ^ 2 ≤ Real.exp (as / 2) ^ 2 := pow_le_pow_left₀ (by linarith only [has0]) (Real.add_one_le_exp (as / 2)) 2
        have h2 : 4 * as ≤ Real.exp (as / 2) := by
          have := Real.add_one_le_exp (as / 4)
          have hsq : (as / 4 + 1) ^ 2 ≤ Real.exp (as / 4) ^ 2 := pow_le_pow_left₀ (by linarith only [has0]) this 2
          rw [← Real.exp_nat_mul] at hsq
          have heq : (2 : ℕ) * (as / 4) = as / 2 := by push_cast; ring
          rw [heq] at hsq; nlinarith only [hsq, has50]
        linarith only [h2, hP_exp]
      have hexp_sp : Real.exp (-((Ps / 2) * (s - r))) ≤ Real.exp (-(1 * as * |s - r|)) * Real.exp (-((Ps / 4) * (s - r))) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        rw [abs_of_pos (sub_pos.mpr hr.2)]; nlinarith only [has_le_P4, hr.2]
      have habs := hAbs_J hρ rfl hpath1 hs hrS (by linarith only [has50]) (by linarith only [har50]) hfar
      rw [Real.rpow_natCast] at habs
      have h1 := mul_le_mul (hexp_J.trans hexp_sp) hE_unsc (abs_nonneg _) (by positivity)
      have h2 : Real.exp (-(1 * as * |s - r|)) * Real.exp (-((Ps / 4) * (s - r))) * (Cfar_E * (1 + M) ^ d_E * Real.exp (1 * M)) ≤
          Cfar_E * C_J * Ps ^ (-6 : ℝ) * Real.exp (-((Ps / 4) * (s - r))) := by
        have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hCfar_pos.le) (Real.exp_pos (-((Ps / 4) * (s - r)))).le
        linarith only [hA]
      have hnn1 : 0 ≤ Npair.eval as * (y.state s).speedE ν ρ * tp.CZ.eval as * Δs * ((s - r) * Real.exp (-((Ps / 2) * (s - r)))) := by
        have := Npair.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; have := tp.CZ.eval_nonneg has0.le
        have := sub_pos.mpr hr.2; positivity
      have hnn2 : 0 ≤ Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e * (Ng.eval as + 2) * tp.K.eval as *
          (y.state s).speedE ν ρ * Δs * Real.exp (-((Ps / 2) * (s - r))) := by
        have := Ng.eval_nonneg has0.le; have := tp.K.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity
      linarith only [h1, h2, hnn1, hnn2]
  have hJkpair_bd : |Js * kpair| * Ps ≤ (N_near_D.eval as + N_far_D.eval as) * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
    have heq_J : Js * kpair = ∫ r in Icc s₀ s, Real.exp (-(Ps * (s - r))) * (Js * Est r) := by
      dsimp only [kpair]; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun r _ => by ring
    have hint_J : IntegrableOn (fun r => Real.exp (-(Ps * (s - r))) * (Js * Est r)) (Icc s₀ s) := by
      have h1 : IntegrableOn (fun r => Js * (Real.exp (-(Ps * (s - r))) * Est r)) (Icc s₀ s) := hsc_int_Icc.const_mul Js
      refine h1.congr_fun (fun r _ => by ring) measurableSet_Icc
    set A1 : ℝ := Npair.eval as * (y.state s).speedE ν ρ * tp.CZ.eval as * Δs
    set A2 : ℝ := Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e * (Ng.eval as + 2) * tp.K.eval as * (y.state s).speedE ν ρ * Δs
    set A3 : ℝ := Cfar_E * C_J * Ps ^ (-6 : ℝ)
    have hA1_nn : 0 ≤ A1 := by have := Npair.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; have := tp.CZ.eval_nonneg has0.le; positivity
    have hA2_nn : 0 ≤ A2 := by have := Ng.eval_nonneg has0.le; have := tp.K.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity
    have hA3_nn : 0 ≤ A3 := by positivity
    have hint1 : IntegrableOn (fun r => A1 * ((s - r) * Real.exp (-((Ps / 2) * (s - r))))) (Icc s₀ s) :=
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul
        (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).neg)))).integrableOn_Icc
    have hint2 : IntegrableOn (fun r => A2 * Real.exp (-((Ps / 2) * (s - r)))) (Icc s₀ s) :=
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).neg))).integrableOn_Icc
    have hint3 : IntegrableOn (fun r => A3 * Real.exp (-((Ps / 4) * (s - r)))) (Icc s₀ s) :=
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).neg))).integrableOn_Icc
    have hint12 : IntegrableOn (fun r => A1 * ((s - r) * Real.exp (-((Ps / 2) * (s - r)))) + A2 * Real.exp (-((Ps / 2) * (s - r)))) (Icc s₀ s) :=
      hint1.add hint2
    have hdom_int : IntegrableOn (fun r => A1 * ((s - r) * Real.exp (-((Ps / 2) * (s - r)))) +
        A2 * Real.exp (-((Ps / 2) * (s - r))) + A3 * Real.exp (-((Ps / 4) * (s - r)))) (Icc s₀ s) :=
      hint12.add hint3
    have hae_lt : ∀ᵐ r ∂(volume.restrict (Icc s₀ s)), r ∈ Ico s₀ s := by
      have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
      have h1 : ∀ᵐ r ∂volume, r ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h1] with r hr hne
      exact ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    have hnorm_le : |Js * kpair| ≤ ∫ r in Icc s₀ s, (A1 * ((s - r) * Real.exp (-((Ps / 2) * (s - r)))) +
        A2 * Real.exp (-((Ps / 2) * (s - r))) + A3 * Real.exp (-((Ps / 4) * (s - r)))) := by
      rw [heq_J, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint_J.norm hdom_int ?_)
      filter_upwards [hae_lt] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact hE_pt r hr
    have hsp_dom : (∫ r in Icc s₀ s, (A1 * ((s - r) * Real.exp (-((Ps / 2) * (s - r)))) +
        A2 * Real.exp (-((Ps / 2) * (s - r))) + A3 * Real.exp (-((Ps / 4) * (s - r))))) =
        A1 * (∫ r in Icc s₀ s, (s - r) * Real.exp (-((Ps / 2) * (s - r)))) +
        A2 * (∫ r in Icc s₀ s, Real.exp (-((Ps / 2) * (s - r)))) +
        A3 * (∫ r in Icc s₀ s, Real.exp (-((Ps / 4) * (s - r)))) := by
      rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const_mul, integral_const_mul, integral_const_mul]
    have hI1 := setIntegral_sub_mul_exp_neg_le hs.1 (half_pos hPs0)
    have hI2 := setIntegral_exp_neg_mul_le hs.1 (half_pos hPs0)
    have hI3 := setIntegral_exp_neg_mul_le hs.1 (show 0 < Ps / 4 by positivity)
    rw [hsp_dom] at hnorm_le
    have hcomb : |Js * kpair| * Ps ≤ A1 * (16 / Ps) + A2 * 2 + A3 * 4 := by
      have h1 := mul_le_mul_of_nonneg_left hI1 hA1_nn
      have h2 := mul_le_mul_of_nonneg_left hI2 hA2_nn
      have h3 := mul_le_mul_of_nonneg_left hI3 hA3_nn
      have hsum : |Js * kpair| ≤ A1 * (16 / Ps ^ 2) + A2 * (2 / Ps) + A3 * (4 / Ps) := by
        have e1 : 4 / (Ps / 2) ^ 2 = 16 / Ps ^ 2 := by field_simp [hPs0.ne']; ring
        have e2 : (Ps / 2)⁻¹ = 2 / Ps := by field_simp [hPs0.ne']
        have e3 : (Ps / 4)⁻¹ = 4 / Ps := by field_simp [hPs0.ne']
        rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; linarith only [hnorm_le, h1, h2, h3]
      have hmul := mul_le_mul_of_nonneg_right hsum hPs0.le
      refine hmul.trans_eq ?_; field_simp [hPs0.ne']
    have hθ_eP : (y.state s).speedE ν ρ * Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
      thetaCore_ge_e_P (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
    have hθ_Pp : Ps ^ (-pExp ρ) ≤ thetaCore ν ρ M₀ H' (y.state s) :=
      thetaCore_ge_P_neg_p (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
    have hT1 : A1 * (16 / Ps) ≤ 16 * Npair.eval as * tp.CZ.eval as * ((y.state s).speedE ν ρ * Ps) * Δs := by
      dsimp only [A1]
      have hPinv : 16 / Ps ≤ 16 * Ps := by
        rw [div_le_iff₀ hPs0]; nlinarith only [hPs1]
      have h1 := mul_le_mul_of_nonneg_left hPinv (show 0 ≤ Npair.eval as * (y.state s).speedE ν ρ * tp.CZ.eval as * Δs by
        have := Npair.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; have := tp.CZ.eval_nonneg has0.le; positivity)
      linarith only [h1]
    have hT2 : A2 * 2 ≤ 2 * Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e * (Ng.eval as + 2) * tp.K.eval as *
        ((y.state s).speedE ν ρ * Ps) * Δs := by
      dsimp only [A2]
      have h1 := le_mul_of_one_le_right (show 0 ≤ 2 * Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e *
        (Ng.eval as + 2) * tp.K.eval as * (y.state s).speedE ν ρ * Δs by
        have := Ng.eval_nonneg has0.le; have := tp.K.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity) hPs1
      linarith only [h1]
    have hT3 : A3 * 4 ≤ N_far_D.eval as * Ps ^ (-pExp ρ) * Δs := by
      dsimp only [A3, N_far_D]; rw [PosPoly.eval_const]
      have hP4 := (hsc_all s hs).2.2.2.2.2.2.2.2
      have h64 : Ps ^ (-6 : ℝ) ≤ Ps ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left (h64.trans hP4) (show 0 ≤ 4 * Cfar_E * C_J by positivity)
      linarith only [h1]
    have hNn_eq : N_near_D.eval as = 16 * (Npair.eval as * tp.CZ.eval as) +
        2 * Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e * ((Ng.eval as + 2) * tp.K.eval as) := by
      dsimp only [N_near_D]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_eP (N_near_D.eval_nonneg has0.le)) hΔs0.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_Pp (N_far_D.eval_nonneg has0.le)) hΔs0.le
    rw [hNn_eq] at h1 ⊢
    linarith only [hcomb, hT1, hT2, hT3, h1, h2]
  -- 4. Atom bound `|Js * Est s| ≤ N_atom(as) * thetaCore * Δs`
  have hAtom_bd : |Js * pairDefectE PF ρ χ F T y s₀ s s hβs| ≤ N_atom.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
    have hEs : pairDefectE PF ρ χ F T y s₀ s s hβs = -((y.state s).eps ν ρ * (y.k s / Js)) := by
      have := hpair_s.2.1; dsimp only at this; rwa [dite_eq_left hβs] at this
    rw [hEs, show Js * -((y.state s).eps ν ρ * (y.k s / Js)) = -((y.state s).eps ν ρ * y.k s) by field_simp [hJs0.ne'],
      abs_neg, abs_mul]
    have hε_nn : 0 ≤ (y.state s).eps ν ρ := add_nonneg (hH1 s hs).2.2.1 (mul_nonneg (Real.exp_pos _).le hFs.2.2.2.2.2.2.2.1.le)
    rw [abs_of_nonneg hε_nn]
    have hε_le : (y.state s).eps ν ρ ≤ (Ng.eval as + 2) * (C_e * (y.state s).speedE ν ρ) :=
      (hsc_all s hs).2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (hsc_all s hs).2.2.2.2.2.2.2.1 (by have := Ng.eval_nonneg has0.le; positivity))
    have hk_le : |y.k s| ≤ tp.K.eval as * Δs := (hTube s hs hβs).2.2.2.2.1
    have h1 := mul_le_mul hε_le hk_le (abs_nonneg _) (by have := Ng.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
    have h2 := le_mul_of_one_le_right (show 0 ≤ C_e * ((Ng.eval as + 2) * tp.K.eval as) * (y.state s).speedE ν ρ * Δs by
      have := Ng.eval_nonneg has0.le; have := tp.K.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity) hPs1
    have hθ_eP : (y.state s).speedE ν ρ * Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
      thetaCore_ge_e_P (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
    have hNa_eq : N_atom.eval as = C_e * ((Ng.eval as + 2) * tp.K.eval as) := by
      dsimp only [N_atom]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_eP (N_atom.eval_nonneg has0.le)) hΔs0.le
    rw [hNa_eq] at h3 ⊢; linarith only [h1, h2, h3]
  -- 5. Combine `augYNormWithDeriv` and `X²` bounds!
  have hfc1 : 1 ≤ tp.frakC as := (frakC_bounds tp has0.le).1
  have hNfin_eq : Nfin.eval as = (Ncol.eval as + 2) * (N_near_D.eval as + N_far_D.eval as) + N_atom.eval as := by
    dsimp only [Nfin]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
  refine ⟨hfD_int, hintD_dom, ?_, ?_⟩
  · set intD : AugSpace as := ∫ t in Icc s₀ S, fD t
    have hintD1 : intD.1 = ((kpair : ℝ) : ℂ) • (-Fa) := congrArg Prod.fst hintD_eq
    have hintD2 : intD.2 = (kpair : ℂ) := by simpa using congrArg Prod.snd hintD_eq
    have hell_eq : Ss.ellCLM intD.1 = -(kpair : ℂ) := by
      rw [hintD1, map_smul, map_neg, hFa_ell_s.2.2.2]; simp
    have hkD_eq : ((Js : ℝ) : ℂ) * ((Ps : ℂ) * Ss.ellCLM intD.1 + ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)) =
        (((Js * pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ)) : ℂ) - (((Js * kpair * Ps : ℝ)) : ℂ) := by
      rw [hell_eq]; push_cast; ring
    have hy0_D : R10.y0Norm Ds.ha Ds.prof Ps C.M intD.1 ≤ |kpair| * (Ncol.eval as * Ps) := by
      rw [hintD1]
      have hsm := R10.y0Norm_smul_le (ha := Ds.ha) (Pr := Ds.prof) (P := Ps) (M := C.M) hPs0 ((kpair : ℝ) : ℂ)
        ((R10.pairFormDomain.of_ouDomain Ss.hFa_dom).neg)
      rw [Complex.norm_real, Real.norm_eq_abs] at hsm
      exact hsm.trans (mul_le_mul_of_nonneg_left hFa_y0 (abs_nonneg kpair))
    have hY_exp : Js * Ss.augYNormWithDeriv C.M intD ((Ps : ℂ) * Ss.ellCLM intD.1 + ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)) ≤
        (Ncol.eval as + 2) * (|Js * kpair| * Ps) + |Js * pairDefectE PF ρ χ F T y s₀ s s hβs| := by
      unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
      rw [hintD2, Complex.norm_real, Real.norm_eq_abs]
      have h1 : Js * ‖(Ps : ℂ) * Ss.ellCLM intD.1 + ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)‖ =
          ‖((Js : ℝ) : ℂ) * ((Ps : ℂ) * Ss.ellCLM intD.1 + ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ))‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJs0]
      have h2 : ‖((Js : ℝ) : ℂ) * ((Ps : ℂ) * Ss.ellCLM intD.1 + ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ))‖ ≤
          |Js * pairDefectE PF ρ χ F T y s₀ s s hβs| + |Js * kpair| * Ps := by
        rw [hkD_eq]
        have htri := norm_sub_le (((Js * pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ)) : ℂ) (((Js * kpair * Ps : ℝ)) : ℂ)
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (Js * kpair) Ps, abs_of_pos hPs0] at htri
        exact htri
      have h3 : Js * R10.y0Norm Ds.ha Ds.prof Ps C.M intD.1 ≤ Ncol.eval as * (|Js * kpair| * Ps) := by
        have hA := mul_le_mul_of_nonneg_left hy0_D hJs0.le
        have hB : Js * (|kpair| * (Ncol.eval as * Ps)) = Ncol.eval as * (|Js * kpair| * Ps) := by
          rw [abs_mul, abs_of_pos hJs0]; ring
        linarith only [hA, hB]
      have h4 : Js * |kpair| ≤ |Js * kpair| * Ps := by
        rw [show Js * |kpair| = |Js * kpair| by rw [abs_mul, abs_of_pos hJs0]]
        exact le_mul_of_one_le_right (abs_nonneg _) hPs1
      linarith only [h1, h2, h3, h4]
    have htot : (Ncol.eval as + 2) * (|Js * kpair| * Ps) + |Js * pairDefectE PF ρ χ F T y s₀ s s hβs| ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
      have h1 := mul_le_mul_of_nonneg_left hJkpair_bd (show 0 ≤ Ncol.eval as + 2 by have := Ncol.eval_nonneg has0.le; positivity)
      rw [hNfin_eq]; linarith only [h1, hAtom_bd]
    exact (hY_exp.trans htot).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1) hΔs0.le)
  · set intD : AugSpace as := ∫ t in Icc s₀ S, fD t
    have hintD1 : intD.1 = ((kpair : ℝ) : ℂ) • (-Fa) := congrArg Prod.fst hintD_eq
    have hX_le : Js * ‖intD.1‖ ≤ Ncol.eval as * (|Js * kpair| * Ps) := by
      rw [hintD1, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFa_X2 (abs_nonneg kpair)) hJs0.le
      have h2 : Js * (|kpair| * (Ncol.eval as * Ps)) = Ncol.eval as * (|Js * kpair| * Ps) := by
        rw [abs_mul, abs_of_pos hJs0]; ring
      linarith only [h1, h2]
    have h1 := hX_le.trans (mul_le_mul_of_nonneg_left hJkpair_bd (Ncol.eval_nonneg has0.le))
    have h2 : Ncol.eval as * ((N_near_D.eval as + N_far_D.eval as) * thetaCore ν ρ M₀ H' (y.state s) * Δs) ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := by
      have hN_le : Ncol.eval as * (N_near_D.eval as + N_far_D.eval as) ≤ Nfin.eval as := by
        rw [hNfin_eq]
        have hnn1 : 0 ≤ 2 * (N_near_D.eval as + N_far_D.eval as) := by
          have := N_near_D.eval_nonneg has0.le; have := N_far_D.eval_nonneg has0.le; positivity
        have hnn2 := N_atom.eval_nonneg has0.le
        linarith only [hnn1, hnn2]
      have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_le htc.2.2.2.2.2.2.2.2) hΔs0.le
      have hB := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hPs1) hΔs0.le
      linarith only [hA, hB]
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1) hPs0.le) hΔs0.le)

end ThermoBlowup.Dyn.VIIA
