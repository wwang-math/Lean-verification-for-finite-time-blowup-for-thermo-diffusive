/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track F (File 2): Pointwise `C²` Bounds on `ϱ`, `V_base`, and `familyB0` (F1 Core + F2 Shared)

Provides the sharp pointwise `C²` and `PolyC3Neumann` bounds for the four-parameter family
(`rc9:negl` and `rc9:admissible`):
1. Global derivative bounds on `smoothTransition` and any `IsPhysCutoff R χ`
   (`smoothTransition_deriv12_bounds`, `physCutoff_deriv12_bounds`).
2. Global profile heat-source cap `profEvalE ≤ 73 P²` and `profEvalE * profF ≤ 73 P²`
   (`profE_profEF_le_73_Psq`).
3. Amplitude and fast pin-coefficient bounds (`amp_pinCoeff_bound_final`, `fast_pinCoeff_bound_final`),
   and smallness `|familyB0| ≤ 1/8`, `|familyH0| ≤ 1` on `InAlphaRange` (`familyB0_small_final`,
   also reused in `FinF4` for F2 smoothness of `familyF0`/`familyT0`).
4. Sharp `C²` and `PolyC3Neumann` bounds on `ϱ = sum - z` (`varrho_C2_bounds_of_cutsK2`) and on
   `V_base` (`vbase_C2_bounds_final`).
-/
import ThermoBlowup.FinF1
import ThermoBlowup.FastColumnNorms
import ThermoBlowup.HighCoeffFamily

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.F

open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.Final
open ThermoBlowup.Dyn.Final.S
open ThermoBlowup.Modes
open ThermoBlowup.CentralCol
open ThermoBlowup.FrameCol
open ThermoBlowup.FastCol

/-! ### 1. Uniform `C²` derivative bounds on `smoothTransition` and `χ`, and global `E, Ef ≤ 73 P²` -/

/-- Uniform global bounds on the first and second derivatives of `smoothTransition`. -/
lemma smoothTransition_deriv12_bounds :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ t, |deriv smoothTransition t| ≤ M₁) ∧
      (∀ t, |deriv (deriv smoothTransition) t| ≤ M₂) := by
  obtain ⟨M₁, hM₁, h1⟩ := smoothTransition_deriv_bound
  have h2 : ContDiff ℝ 2 smoothTransition := smoothTransition.contDiff (n := 2)
  have h2' : ContDiff ℝ ((1 : ℕ) + 1) smoothTransition := by exact_mod_cast h2
  have hd1 : ContDiff ℝ 1 (deriv smoothTransition) := (contDiff_succ_iff_deriv.mp h2').2.2
  have hc2 : Continuous (deriv (deriv smoothTransition)) := hd1.continuous_deriv le_rfl
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc2.continuousOn
  refine ⟨M₁, max M₂ 0, hM₁, le_max_right _ _, h1, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have h := hM₂ t ht; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  · have h0 : deriv (deriv smoothTransition) t = 0 := by
      rcases not_and_or.mp ht with h | h <;> push Not at h
      · have hev : smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy => smoothTransition.zero_of_nonpos hy.le
        have hev1 : deriv smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          hev.deriv.mono fun y hy => by rw [hy, deriv_const]
        rw [hev1.deriv_eq, deriv_const]
      · have hev : smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy => smoothTransition.one_of_one_le hy.le
        have hev1 : deriv smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          hev.deriv.mono fun y hy => by rw [hy, deriv_const]
        rw [hev1.deriv_eq, deriv_const]
    rw [h0, abs_zero]; exact le_max_right _ _

/-- Uniform global bounds on the first and second derivatives of any physical cutoff `χ`. -/
lemma physCutoff_deriv12_bounds {R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hχ : IsPhysCutoff R χ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ X, |deriv χ X| ≤ M₁) ∧ (∀ X, |deriv (deriv χ) X| ≤ M₂) := by
  have hd1 : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ.1).2
  have hd2 : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.mp hd1).2
  have hK := isCompact_Icc (a := -(2 * R)) (b := 2 * R)
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hd1.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hd2.continuous.continuousOn
  refine ⟨max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _, fun X => ?_, fun X => ?_⟩
  · by_cases hX : X ∈ Icc (-(2 * R)) (2 * R)
    · have h := hM₁ X hX; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    · have hgt : 2 * R < |X| := by
        rcases not_and_or.mp hX with h | h <;> push Not at h
        · rw [abs_of_neg (by linarith only [h, hR])]; linarith only [h]
        · rw [abs_of_pos (by linarith only [h, hR])]; exact h
      have hev : χ =ᶠ[𝓝 X] fun _ => (0 : ℝ) := by
        filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)] with Y hY
        exact hχ.2.2.2.2 Y (le_of_lt hY)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  · by_cases hX : X ∈ Icc (-(2 * R)) (2 * R)
    · have h := hM₂ X hX; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    · have hgt : 2 * R < |X| := by
        rcases not_and_or.mp hX with h | h <;> push Not at h
        · rw [abs_of_neg (by linarith only [h, hR])]; linarith only [h]
        · rw [abs_of_pos (by linarith only [h, hR])]; exact h
      have hev : χ =ᶠ[𝓝 X] fun _ => (0 : ℝ) := by
        filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)] with Y hY
        exact hχ.2.2.2.2 Y (le_of_lt hY)
      have hev1 : deriv χ =ᶠ[𝓝 X] fun _ => (0 : ℝ) :=
        hev.deriv.mono fun Y hY => by rw [hY, deriv_const]
      rw [hev1.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _

/-- Global upper bounds `0 < profEvalE ν β x ≤ 73 * refP ν β ^ 2` and
`0 ≤ profEvalE ν β x * profF ν β x ≤ 73 * refP ν β ^ 2` for all `x ≥ 0` and large `β`. -/
theorem profE_profEF_le_73_Psq :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x ≥ 0,
      0 < profEvalE ν β x ∧ profEvalE ν β x ≤ 73 * refP ν β ^ 2 ∧
      0 ≤ profEvalE ν β x * profF ν β x ∧ profEvalE ν β x * profF ν β x ≤ 73 * refP ν β ^ 2 := by
  obtain ⟨βH, hH⟩ := high_coefficients_family canonColdFamily
  obtain ⟨βF, hF⟩ := F0_pointwise_bounds canonColdFamily
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max (max βH βF) βC, fun β hβ ν hν x hx => ?_⟩
  have hβH : βH ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hβF : βF ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hβC : βC ≤ β := (le_max_right _ _).trans hβ
  have hco := (hH β hβH ν hν).1 x hx
  have hfpos : 0 < profF ν β x := by
    have h1 := ((hF β hβF ν hν).2 x hx).1
    unfold profF; rw [abs_of_nonneg hx]; exact h1
  have hEpos : 0 < profEvalE ν β x := Real.exp_pos _
  have hμpos : 0 < refMu ν β := (hC β hβC ν hν).hmu
  have hEeq : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
    unfold profEvalE profW; rw [abs_of_nonneg hx]
  have hFeq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold profF; rw [abs_of_nonneg hx]
  have hsum : profEvalE ν β x + profEvalE ν β x * profF ν β x + refMu ν β ≤ 73 * refP ν β ^ 2 := by
    rw [hEeq, hFeq]; exact hco
  have hEFpos : 0 ≤ profEvalE ν β x * profF ν β x := mul_nonneg hEpos.le hfpos.le
  exact ⟨hEpos, by linarith only [hsum, hEFpos, hμpos], hEFpos, by linarith only [hsum, hEpos, hμpos]⟩

/-! ### 2. Pin bounds for `.amp` and `.fast`, and smallness of `familyB0` / `familyH0` -/

/-- `|S.pinCoeff .amp| ≤ Namp.eval a / P` for `Φ : FinalData ν wPin`. -/
theorem amp_pinCoeff_bound_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (Namp : PosPoly) (βstar : ℝ), Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        |(Φ.PF.five β hβ).pinCoeff .amp| ≤ Namp.eval (refA ν β) / refP ν β := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  obtain ⟨K₀, _, hcore⟩ := CentralCol.central_core_family hν1 hν2 Φ.isNamed.named.central
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (H := 0) le_rfl
  obtain ⟨_, _, Cc, nc, _, _, hCc, β_c, hc⟩ := hcore K₀ le_rfl
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  let Namp : PosPoly := PosPoly.oneAddPow Cc (by linarith only [hCc]) nc
  refine ⟨Namp, max Φ.β₁ (max β_c β_cf), le_max_left _ _, fun β hβ hβs => ?_⟩
  have hβc : β_c ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβs
  have hβcf : β_cf ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβs
  obtain ⟨_, _, _, _, _, hall⟩ := hc β hβc
  set D := Φ.PF.coupled β hβ
  set S := Φ.PF.five β hβ
  have hS0 : ouRep D.ha (S.phi .amp : H2Space (refA ν β)).1 0 = 1 :=
    Complex.ext S.hnorm_amp (S.hphi_real .amp 0 le_rfl).1
  have heig : S.eig .amp = Φ.lam .amp β := Φ.isNamed.eig_eq β hβ .amp
  have hCB := (hall D (S.eig .amp) (S.phi .amp) (S.hphi_eig .amp) (Or.inr ⟨heig, hS0⟩)
    (R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .amp : H2Space (refA ν β))) rfl).2.2.2
  have ha0 : 0 ≤ refA ν β := by
    have h50 : (50000 : ℝ) ≤ refA ν β := (hcf β hβcf ν ⟨hν1, hν2.le⟩).ha
    linarith only [h50]
  have hP0 : 0 < refP ν β := by
    have hP8 : (10 : ℝ) ^ 8 ≤ refP ν β := (hcf β hβcf ν ⟨hν1, hν2.le⟩).hPb
    linarith only [hP8]
  have hNle : Cc * refA ν β ^ nc ≤ Namp.eval (refA ν β) := by
    rw [PosPoly.eval_oneAddPow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 (by linarith only [ha0]) nc) (by linarith only [hCc])
  have hpin_abs : |S.pinCoeff .amp| ≤
      ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .amp : H2Space (refA ν β))‖ :=
    Complex.abs_re_le_norm _
  exact hpin_abs.trans (hCB.hc.trans (div_le_div_of_nonneg_right hNle hP0.le))

/-- Uniform bound `|S.pinCoeff .fast| ≤ C_f` for `Φ : FinalData ν wPin`. -/
theorem fast_pinCoeff_bound_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (Cf : ℝ) (βstar : ℝ), 1 ≤ Cf ∧ Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        |(Φ.PF.five β hβ).pinCoeff .fast| ≤ Cf := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨Ω₁, hfast⟩ := Φ.isNamed.named.fast
  obtain ⟨hcL0, β_fl, hfl⟩ := hfast.bounds hνI
  obtain ⟨Cf, hCf1, hfn⟩ := fastcol_norms_family hcL0 (min_le_right _ _)
    (le_max_right (2 * Ω₁) 100) Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2
  obtain ⟨K₀, _, hfnK⟩ := hfn 0 2 0 le_rfl le_rfl le_rfl
  obtain ⟨β_fn, hfnβ⟩ := hfnK K₀ le_rfl
  refine ⟨Cf, max Φ.β₁ (max β_fl β_fn), hCf1, le_max_left _ _, fun β hβ hβs => ?_⟩
  have hβ_fl' : β_fl ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβs
  have hβ_fn' : β_fn ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβs
  set D := Φ.PF.coupled β hβ
  set S := Φ.PF.five β hβ
  have heig : S.eig .fast = Φ.lam .fast β := Φ.isNamed.eig_eq β hβ .fast
  have hfb := hfl β hβ_fl'
  have hlo : min (Ω₁ / 2) 1 * refP ν β ^ 2 ≤ S.eig .fast := by
    rw [heig]; exact hfb.1
  have hhi : S.eig .fast ≤ max (2 * Ω₁) 100 * refP ν β ^ 2 := by
    rw [heig]; exact hfb.2
  have hn1 : ‖(S.phi .fast : H2Space (refA ν β)).1‖ ≤ 1 := by
    have h := S.hnorm_fast; rw [Prod.norm_def] at h; exact le_trans (le_max_left _ _) h.le
  have hn2 : ‖(S.phi .fast : H2Space (refA ν β)).2‖ ≤ 1 := by
    have h := S.hnorm_fast; rw [Prod.norm_def] at h; exact le_trans (le_max_right _ _) h.le
  have hres := hfnβ β hβ_fn' ν hν1 hν2 D (S.phi .fast) (S.eig .fast) (S.hphi_eig .fast)
    hlo hhi hn1 hn2 (refP ν β) _ _ rfl rfl rfl
  exact (Complex.abs_re_le_norm _).trans hres.2.2.2.2.1

/-- On `InAlphaRange`, `|familyB0 Φ.PF β₀ hβ₀ α| ≤ 1 / 8` and `|familyH0 Φ.PF β₀ hβ₀ α| ≤ 1`
for all sufficiently large `β₀` (depending on `M₀, Pf, Pamp`). Also gives `1 / 2 ≤ 1 + 2 * familyB0`. -/
theorem familyB0_small_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (M₀ Pf Pamp : PosPoly)
    (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β₀ (hβ₀ : Φ.β₁ ≤ β₀), βstar ≤ β₀ →
        ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          |familyB0 Φ.PF β₀ hβ₀ α| ≤ 1 / 8 ∧
          1 / 2 ≤ 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α ∧
          |familyH0 Φ.PF β₀ hβ₀ α| ≤ 1 := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hω0 : 0 < omega0 ρ := by unfold omega0; linarith only [hp1]
  have hδp : 0 < pExp ρ - 1 := by linarith only [hp1]
  obtain ⟨Namp, β_amp, hβ_amp_min, hamp⟩ := amp_pinCoeff_bound_final Φ
  obtain ⟨Cf, β_f, hCf1, _, hfast⟩ := fast_pinCoeff_bound_final Φ
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  let Ntot : PosPoly := (M₀.mul ((PosPoly.const (4 + 2 * Cf) (by positivity)).add (Namp.smulPos 2 two_pos)))
  -- Since `a₀ ≤ 3 log β₀`, `Ntot.eval a₀ ≤ C_N * (log β₀)^d`, while `β₀^(1 - p) → 0`
  have hlim : Tendsto (fun t : ℝ => Ntot.eval (3 * Real.log t) * t ^ (1 - pExp ρ)) atTop (𝓝 0) := by
    have hdeg : Tendsto (fun t : ℝ => (1 + 3 * Real.log t) ^ Ntot.deg / t ^ (pExp ρ - 1)) atTop (𝓝 0) := by
      have hδd : 0 < (pExp ρ - 1) / (Ntot.deg + 1 : ℝ) := by positivity
      have hbase : Tendsto (fun t : ℝ => (1 + 3 * Real.log t) / t ^ ((pExp ρ - 1) / (Ntot.deg + 1 : ℝ)))
          atTop (𝓝 0) := by
        have hhalf : 0 < ((pExp ρ - 1) / (Ntot.deg + 1 : ℝ)) / 2 := by positivity
        set q : ℝ := (pExp ρ - 1) / (Ntot.deg + 1 : ℝ)
        have hq0 : 0 < q := hδd
        have hdom : Tendsto (fun t : ℝ => (1 + 6 / q) * t ^ (-(q / 2))) atTop (𝓝 0) := by
          simpa using (tendsto_rpow_neg_atTop hhalf).const_mul (1 + 6 / q)
        refine squeeze_zero' ?_ ?_ hdom
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          exact div_nonneg (by linarith only [Real.log_nonneg ht]) (Real.rpow_nonneg (by linarith only [ht]) _)
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          have ht0 : 0 < t := by linarith only [ht]
          have htq0 : 0 < t ^ q := Real.rpow_pos_of_pos ht0 q
          have hlog_eq : Real.log t = Real.log (t ^ q) / q := by rw [Real.log_rpow ht0]; field_simp [hq0.ne']
          have hlog_le : Real.log (t ^ q) ≤ 2 * √(t ^ q) := log_le_two_sqrt htq0
          have hsq : √(t ^ q) = t ^ (q / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; congr 1; ring
          have h1le : (1 : ℝ) ≤ t ^ (q / 2) := Real.one_le_rpow ht (by positivity)
          have hmul : t ^ (-(q / 2)) * t ^ q = t ^ (q / 2) := by
            rw [← Real.rpow_add ht0]; congr 1; ring
          rw [div_le_iff₀ htq0, mul_assoc, hmul]
          have h3log : 3 * Real.log t ≤ (6 / q) * t ^ (q / 2) := by
            rw [hlog_eq, ← hsq]; rw [show 3 * (Real.log (t ^ q) / q) = (3 / q) * Real.log (t ^ q) by ring]
            calc (3 / q) * Real.log (t ^ q) ≤ (3 / q) * (2 * √(t ^ q)) :=
                  mul_le_mul_of_nonneg_left hlog_le (by positivity)
              _ = (6 / q) * √(t ^ q) := by ring
          linarith only [h1le, h3log]
      have hrem : Tendsto (fun t : ℝ => t ^ (-((pExp ρ - 1) / (Ntot.deg + 1 : ℝ)))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hδd
      have hprod : Tendsto (fun t : ℝ =>
          ((1 + 3 * Real.log t) / t ^ ((pExp ρ - 1) / (Ntot.deg + 1 : ℝ))) ^ Ntot.deg *
          t ^ (-((pExp ρ - 1) / (Ntot.deg + 1 : ℝ)))) atTop (𝓝 (0 ^ Ntot.deg * 0)) :=
        (hbase.pow Ntot.deg).mul hrem
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [div_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht.le, div_mul_eq_mul_div,
        div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_assoc, ← Real.rpow_add ht]
      conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg ht.le]
      congr 2
      have hne : (Ntot.deg : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    have hCsum := DynCold.posPoly_sum_nonneg Ntot
    have hdom : Tendsto (fun t : ℝ => (∑ k ∈ Finset.range (Ntot.deg + 1), Ntot.coeff k) *
        ((1 + 3 * Real.log t) ^ Ntot.deg / t ^ (pExp ρ - 1))) atTop (𝓝 0) := by
      simpa using hdeg.const_mul (∑ k ∈ Finset.range (Ntot.deg + 1), Ntot.coeff k)
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact mul_nonneg (Ntot.eval_nonneg (by linarith only [Real.log_nonneg ht]))
        (Real.rpow_nonneg (by linarith only [ht]) _)
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with t ht
      have ht1 : 1 ≤ t := le_trans (by linarith [Real.exp_one_gt_d9]) ht
      have ht0 : 0 < t := by linarith only [ht1]
      have hlog1 : 1 ≤ Real.log t := by
        have := Real.log_le_log (Real.exp_pos 1) ht; rwa [Real.log_exp] at this
      have h3log1 : 1 ≤ 3 * Real.log t := by linarith only [hlog1]
      have hev := DynCold.posPoly_eval_le Ntot h3log1
      have hpow_le : (3 * Real.log t) ^ Ntot.deg ≤ (1 + 3 * Real.log t) ^ Ntot.deg :=
        pow_le_pow_left₀ (by linarith only [h3log1]) (by linarith only) Ntot.deg
      have hev2 : Ntot.eval (3 * Real.log t) ≤
          (∑ k ∈ Finset.range (Ntot.deg + 1), Ntot.coeff k) * (1 + 3 * Real.log t) ^ Ntot.deg :=
        hev.trans (mul_le_mul_of_nonneg_left hpow_le hCsum)
      rw [show (1 - pExp ρ) = -(pExp ρ - 1) by ring, Real.rpow_neg ht0.le, ← div_eq_mul_inv,
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hev2 (Real.rpow_nonneg ht0.le _)
  obtain ⟨β_lim, hβ_lim⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  refine ⟨max (max β_amp β_f) (max β_cf (max β_lim (Real.exp 1))),
    hβ_amp_min.trans ((le_max_left _ _).trans (le_max_left _ _)), fun β₀ hβ₀ hβs α hα => ?_⟩
  have hβ_amp' : β_amp ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβs
  have hβ_f' : β_f ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβs
  have hβ_cf' : β_cf ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hβs
  have hβ_lim' : β_lim ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs
  have hβ_e : Real.exp 1 ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs
  have hCF := hcf β₀ hβ_cf' ν hνI
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set S₀ := Φ.PF.five β₀ hβ₀
  have ha50 : (50000 : ℝ) ≤ a₀ := hCF.ha
  have ha0 : 0 < a₀ := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF.hPb
  have hP0 : 0 < P₀ := by linarith only [hP8]
  have hP1 : 1 ≤ P₀ := by linarith only [hP8]
  have hβ0_pos : 0 < β₀ := lt_of_lt_of_le (Real.exp_pos 1) hβ_e
  set Δ₀ := deltaScale M₀ ρ a₀ β₀
  have hΔ0_nn : 0 ≤ Δ₀ := mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0_pos.le _)
  have hΔb_le : deltaFlat ρ P₀ Δ₀ ≤ Δ₀ := by
    unfold deltaFlat
    have h1 : P₀ ^ (-omega0 ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hω0])
    exact mul_le_of_le_one_right hΔ0_nn h1
  have hPf_r : Pf.recip a₀ ≤ 1 := by
    unfold PosPoly.recip; exact inv_le_one_of_one_le₀ (hPf.trans (Pf.eval_ge_const ha0.le))
  have hPamp_r : Pamp.recip a₀ ≤ 1 := by
    unfold PosPoly.recip; exact inv_le_one_of_one_le₀ (hPamp.trans (Pamp.eval_ge_const ha0.le))
  have hc1 : S₀.pinCoeff .frame1 = 1 := S₀.hnorm_frame1
  have hc2 : S₀.pinCoeff .frame2 = 1 := S₀.hnorm_frame2
  have hcf_bd : |S₀.pinCoeff .fast| ≤ Cf := hfast β₀ hβ₀ hβ_f'
  have hca_bd : |S₀.pinCoeff .amp| ≤ Namp.eval a₀ / P₀ := hamp β₀ hβ₀ hβ_amp'
  have ht0 : |α 0 * S₀.pinCoeff .frame1| ≤ 2 * Δ₀ := by
    rw [abs_mul, hc1, abs_one, mul_one]; exact hα.1.trans (by linarith only [hΔb_le])
  have ht1 : |α 1 * S₀.pinCoeff .frame2| ≤ 2 * Δ₀ := by
    rw [abs_mul, hc2, abs_one, mul_one]; exact hα.2.1.trans (by linarith only [hΔb_le])
  have ht2 : |α 2 * S₀.pinCoeff .fast| ≤ 2 * Cf * Δ₀ := by
    rw [abs_mul]
    have hα2 : |α 2| ≤ 2 * Δ₀ := by
      have h1 : 2 * Pf.recip a₀ * Δ₀ / P₀ ≤ 2 * 1 * Δ₀ / 1 :=
        div_le_div₀ (by positivity) (by nlinarith only [hPf_r, hΔ0_nn]) one_pos hP1
      linarith only [hα.2.2.1, h1]
    calc |α 2| * |S₀.pinCoeff .fast| ≤ (2 * Δ₀) * Cf :=
          mul_le_mul hα2 hcf_bd (abs_nonneg _) (by positivity)
      _ = 2 * Cf * Δ₀ := by ring
  have ht3 : |α 3 * S₀.pinCoeff .amp| ≤ 2 * Namp.eval a₀ * Δ₀ := by
    rw [abs_mul]
    have hα3 : |α 3| ≤ 2 * P₀ * Δ₀ := by
      have hα3' : |α 3| ≤ 2 * Pamp.recip a₀ * P₀ * Δ₀ := hα.2.2.2
      have hPD : 0 ≤ P₀ * Δ₀ := mul_nonneg hP0.le hΔ0_nn
      have h1 : 2 * Pamp.recip a₀ * P₀ * Δ₀ ≤ 2 * P₀ * Δ₀ := by
        have := mul_le_mul_of_nonneg_right hPamp_r hPD
        linarith only [this]
      exact hα3'.trans h1
    calc |α 3| * |S₀.pinCoeff .amp| ≤ (2 * P₀ * Δ₀) * (Namp.eval a₀ / P₀) :=
          mul_le_mul hα3 hca_bd (abs_nonneg _) (by positivity)
      _ = 2 * Namp.eval a₀ * Δ₀ := by field_simp [hP0.ne']
  have hb0_le : |familyB0 Φ.PF β₀ hβ₀ α| ≤ 1 / 8 := by
    have htri : |familyB0 Φ.PF β₀ hβ₀ α| ≤
        |α 0 * S₀.pinCoeff .frame1| + |α 1 * S₀.pinCoeff .frame2| +
        |α 2 * S₀.pinCoeff .fast| + |α 3 * S₀.pinCoeff .amp| := by
      unfold familyB0
      calc |α 0 * S₀.pinCoeff .frame1 + α 1 * S₀.pinCoeff .frame2 +
              α 2 * S₀.pinCoeff .fast + α 3 * S₀.pinCoeff .amp|
          ≤ |α 0 * S₀.pinCoeff .frame1 + α 1 * S₀.pinCoeff .frame2 + α 2 * S₀.pinCoeff .fast| +
              |α 3 * S₀.pinCoeff .amp| := abs_add_le _ _
        _ ≤ |α 0 * S₀.pinCoeff .frame1 + α 1 * S₀.pinCoeff .frame2| + |α 2 * S₀.pinCoeff .fast| +
              |α 3 * S₀.pinCoeff .amp| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    have hN_eq : Ntot.eval a₀ * β₀ ^ (1 - pExp ρ) =
        (4 + 2 * Cf + 2 * Namp.eval a₀) * Δ₀ := by
      simp only [Ntot, Δ₀, deltaScale, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const,
        PosPoly.eval_smulPos]; ring
    have ha_le : a₀ ≤ 3 * Real.log β₀ := hCF.halog
    have hmono : Ntot.eval a₀ ≤ Ntot.eval (3 * Real.log β₀) := Ntot.eval_mono ha0.le ha_le
    have hlim' : Ntot.eval (3 * Real.log β₀) * β₀ ^ (1 - pExp ρ) < 1 / 8 := hβ_lim β₀ hβ_lim'
    have hmul : Ntot.eval a₀ * β₀ ^ (1 - pExp ρ) ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg hβ0_pos.le _)).trans hlim'.le
    linarith only [htri, ht0, ht1, ht2, ht3, hN_eq, hmul]
  have h12b : 1 / 2 ≤ 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α := by
    have := (abs_le.mp hb0_le).1; linarith only [this]
  have hh0_le : |familyH0 Φ.PF β₀ hβ₀ α| ≤ 1 := by
    unfold familyH0
    have hpos : 0 < 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α := by linarith only [h12b]
    have hhi : 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α ≤ 2 := by
      have := (abs_le.mp hb0_le).2; linarith only [this]
    rw [abs_div, abs_two, div_le_one two_pos, abs_le]
    have hlog_hi : Real.log (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α) ≤ 2 := by
      have h1 := Real.log_le_sub_one_of_pos hpos; linarith only [h1, hhi]
    have hlog_lo : -2 ≤ Real.log (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α) := by
      have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α) :=
        Real.log_le_log (by norm_num) h12b
      have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have h3 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos two_pos; linarith only [this]
      linarith only [h1, h2, h3]
    exact ⟨hlog_lo, hlog_hi⟩
  exact ⟨hb0_le, h12b, hh0_le⟩

/-! ### 4. Sharp `C²` and `PolyC3Neumann` bounds on `V_base` -/

set_option maxHeartbeats 1600000 in
/-- Sharp `C²` and `PolyC3Neumann` bounds on `V_base = (VbaseU, VbaseV)` supported on `[Ξ₀, 2Ξ₀]`. -/
theorem vbase_C2_bounds_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹) (C : CutsData) {χ : ℝ → ℝ}
    (hχ : IsPhysCutoff C.R χ) (M₀ Pf Pamp : PosPoly)
    (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) :
    ∃ (Cv : ℝ) (βstar : ℝ), 1 ≤ Cv ∧ Φ.β₁ ≤ βstar ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀),
        βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          let P₀ := refP ν β₀
          let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
          let lam0 := y₀.lam ρ
          let VbaseU := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * profF ν β₀ x
          let VbaseV := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x)
          PolyC3Neumann VbaseU ∧ PolyC3Neumann VbaseV ∧
          (∀ x ∈ Icc (0 : ℝ) (C.Xc + 1), VbaseU x = 0 ∧ VbaseV x = 0) ∧
          (∀ x ≥ 0,
            |VbaseU x| ≤ P₀ ^ (-(C.H0 + C.H + 14)) * (1 + x) ∧
            |deriv VbaseU x| + |x * deriv VbaseU x| ≤ Cv * P₀ ^ (1 - (C.H0 + C.H + 14)) * (1 + x) ^ 2 ∧
            |deriv (deriv VbaseU) x| ≤ Cv * P₀ ^ (2 - (C.H0 + C.H + 14)) * (1 + x) ∧
            |VbaseV x| + |deriv VbaseV x| + |deriv (deriv VbaseV) x| ≤ Cv * P₀ ^ 2 * (1 + x)) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hR0 : 0 < C.R := C.hR_pos
  set B_hot : ℝ := C.H0 + C.H + 14
  have hB_hot_pos : 0 < B_hot := by dsimp only [B_hot]; linarith only [C.hH0, C.hH]
  obtain ⟨Mχ₁, Mχ₂, hMχ₁, hMχ₂, hχ1, hχ2⟩ := physCutoff_deriv12_bounds hR0 hχ
  obtain ⟨β_b0, hβ_b0_min, hb0⟩ := familyB0_small_final Φ hρ M₀ Pf Pamp hPf hPamp
  obtain ⟨β_ann, _, hann⟩ := base_annulus_and_yh_bounds_final Φ hρ hp C
  obtain ⟨β_sm, _, hsm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := B_hot) hB_hot_pos
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_R, hR_rel⟩ := rel_facts canonColdFamily
  obtain ⟨β_E, hE73⟩ := profE_profEF_le_73_Psq
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_f0, hf0⟩ := F0_pointwise_bounds canonColdFamily
  obtain ⟨β_log, hβ_log⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (40 * B_hot + 10))
  set G1 : ℝ := C.R * Mχ₁
  set G2 : ℝ := 2 * C.R ^ 2 * Mχ₁ ^ 2 + C.R ^ 2 * Mχ₂
  set Cv : ℝ := (1 + G1 + G2) * (400 + 4 * ((ρ : ℝ) + 70))
  have hG1_nn : 0 ≤ G1 := by dsimp only [G1]; positivity
  have hG2_nn : 0 ≤ G2 := by dsimp only [G2]; positivity
  have hCv1 : 1 ≤ Cv := by dsimp only [Cv]; nlinarith only [hG1_nn, hG2_nn, (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]
  set βstar : ℝ :=
    max (max (max β_b0 β_ann) (max β_sm β_hp))
      (max (max β_Z β_R) (max (max β_E β_cf) (max β_f0 β_log)))
  refine ⟨Cv, βstar, hCv1, hβ_b0_min.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β₀ K₀ hβ₀ hβs hKm hKp α hα => ?_⟩
  have h1 := (le_max_left _ _).trans hβs
  have h2 := (le_max_right _ _).trans hβs
  have hβ_b0' : β_b0 ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1
  have hβ_ann' : β_ann ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h1
  have hβ_sm' : β_sm ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h1
  have hβ_hp' : β_hp ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h1
  have hβ_Z' : β_Z ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2
  have hβ_R' : β_R ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2
  have hβ_E' : β_E ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans h2
  have hβ_cf' : β_cf ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans h2
  have hβ_f0' : β_f0 ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h2
  have hβ_log' : β_log ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h2
  have hCF := hcf β₀ hβ_cf' ν hνI
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  have ha50 : (50000 : ℝ) ≤ a₀ := hCF.ha
  have ha0 : 0 < a₀ := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF.hPb
  have hP0 : 0 < P₀ := by linarith only [hP8]
  have hP1 : 1 ≤ P₀ := by linarith only [hP8]
  have ha_le_P : a₀ ≤ P₀ := by
    have h1 : Real.exp (a₀ / 2) ≤ P₀ := hCF.hexpP
    have h3 : 1 + a₀ / 2 + (a₀ / 2) ^ 2 / 2 ≤ Real.exp (a₀ / 2) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a₀ / 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
    nlinarith only [h1, h3, ha50]
  have hh0_le : |familyH0 Φ.PF β₀ hβ₀ α| ≤ 1 := (hb0 β₀ hβ₀ hβ_b0' α hα).2.2
  let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
  let lam0 := y₀.lam ρ
  have hlam0_pos : 0 < lam0 := Real.exp_pos _
  obtain ⟨hXi_ge, hP_le_B, hB_le_P2, hyh_bd, hann_env⟩ :=
    hann β₀ hβ_ann' K₀ ⟨hKm, hKp⟩ (familyH0 Φ.PF β₀ hβ₀ α) hh0_le
  change C.Xc + 1 ≤ y₀.Xi ρ C.R at hXi_ge
  change P₀ ≤ y₀.B ρ at hP_le_B
  change y₀.B ρ ≤ P₀ ^ 2 at hB_le_P2
  change ∀ x ∈ Icc (y₀.Xi ρ C.R) (2 * y₀.Xi ρ C.R),
    |profF ν β₀ x| + |(ρ : ℝ) * y₀.B ρ + y₀.yh ν x| ≤ ((ρ : ℝ) + 70) * (y₀.B ρ + 1) * (1 + x) at hann_env
  have hXi_pos : 0 < y₀.Xi ρ C.R := by linarith only [hXi_ge, C.hXc_pos]
  have hlam0_le_R : lam0 ≤ C.R := by
    have h1 : C.Xc + 1 ≤ C.R / lam0 := hXi_ge
    have h2 : (C.Xc + 1) * lam0 ≤ C.R := (le_div_iff₀ hlam0_pos).mp h1
    have h3 : 1 ≤ C.Xc + 1 := by linarith only [C.hXc_pos]
    nlinarith only [h2, h3, hlam0_pos]
  obtain ⟨hode, hF_sm, hW_sm⟩ := hsm ν hνI β₀ hβ_sm'
  let g : ℝ → ℝ := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1)
  have hg_cd : ContDiff ℝ ∞ g :=
    (hχ.1.comp (contDiff_const.mul contDiff_id)).mul ((hχ.1.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)
  have hg_zero_in : ∀ x, |x| ≤ y₀.Xi ρ C.R → g x = 0 := fun x hx => by
    have h1 : |lam0 * x| ≤ C.R := by
      rw [abs_mul, abs_of_pos hlam0_pos]
      have h2 := mul_le_mul_of_nonneg_left hx hlam0_pos.le
      have h3 : lam0 * y₀.Xi ρ C.R = C.R := by unfold ChartState.Xi; exact mul_div_cancel₀ _ hlam0_pos.ne'
      linarith only [h2, h3]
    simp only [g, hχ.2.2.2.1 _ h1]; ring
  have hg_zero_out : ∀ x, 2 * y₀.Xi ρ C.R ≤ |x| → g x = 0 := fun x hx => by
    have h1 : 2 * C.R ≤ |lam0 * x| := by
      rw [abs_mul, abs_of_pos hlam0_pos]
      have h2 := mul_le_mul_of_nonneg_left hx hlam0_pos.le
      have h3 : lam0 * (2 * y₀.Xi ρ C.R) = 2 * C.R := by
        unfold ChartState.Xi; rw [mul_left_comm, mul_div_cancel₀ _ hlam0_pos.ne']
      linarith only [h2, h3]
    simp only [g, hχ.2.2.2.2 _ h1]; ring
  let VbaseU := fun x => g x * profF ν β₀ x
  let VbaseV := fun x => g x * ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x)
  have hVbU_zero0 : ∀ x, |x| < y₀.Xi ρ C.R → VbaseU x = 0 := fun x hx => by
    simp only [VbaseU, hg_zero_in x hx.le, zero_mul]
  have hVbV_zero0 : ∀ x, |x| < y₀.Xi ρ C.R → VbaseV x = 0 := fun x hx => by
    simp only [VbaseV, hg_zero_in x hx.le, zero_mul]
  have hVbU_poly : PolyC3Neumann VbaseU :=
    PolyC3Neumann.mul_of_support_left (hg_cd.of_le (by simp)) (by positivity : 0 ≤ 2 * y₀.Xi ρ C.R)
      (fun x hx => hg_zero_out x (by rw [abs_of_pos (by linarith only [hXi_pos, hx])]; exact hx.le))
      (deriv_zero_of_zero_near_zero hXi_pos hVbU_zero0) (hF_sm.of_le (by simp))
  have hyh_cd : ContDiff ℝ ∞ (fun x => (ρ : ℝ) * y₀.B ρ + y₀.yh ν x) :=
    contDiff_const.add (hW_sm.sub contDiff_const)
  have hVbV_poly : PolyC3Neumann VbaseV :=
    PolyC3Neumann.mul_of_support_left (hg_cd.of_le (by simp)) (by positivity : 0 ≤ 2 * y₀.Xi ρ C.R)
      (fun x hx => hg_zero_out x (by rw [abs_of_pos (by linarith only [hXi_pos, hx])]; exact hx.le))
      (deriv_zero_of_zero_near_zero hXi_pos hVbV_zero0) (hyh_cd.of_le (by simp))
  -- Derivatives of `g`
  have hg_d0 : ∀ x, |g x| ≤ 1 := fun x => by
    have h01 := hχ.2.2.1 (lam0 * x)
    dsimp only [g]; rw [abs_le]; constructor <;> nlinarith only [h01.1, h01.2]
  have hg_d1_eq : ∀ x, deriv g x = (2 * χ (lam0 * x) - 1) * (lam0 * deriv χ (lam0 * x)) := fun x => by
    have hχc : HasDerivAt (fun t => χ (lam0 * t)) (deriv χ (lam0 * x) * lam0) x := by
      have := (hχ.1.differentiable (by simp) (lam0 * x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul lam0)
      exact this.congr_deriv (by ring)
    have h := (hχc.fun_mul (hχc.sub_const 1)).deriv
    change deriv g x = _; linarith only [h]
  have hg_d1 : ∀ x, |deriv g x| ≤ G1 := fun x => by
    rw [hg_d1_eq x, abs_mul, abs_mul, abs_of_pos hlam0_pos]
    have h01 := hχ.2.2.1 (lam0 * x)
    have h21 : |2 * χ (lam0 * x) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h01.1, h01.2]
    calc |2 * χ (lam0 * x) - 1| * (lam0 * |deriv χ (lam0 * x)|)
        ≤ 1 * (C.R * Mχ₁) := mul_le_mul h21 (mul_le_mul hlam0_le_R (hχ1 _) (abs_nonneg _) hR0.le) (by positivity) zero_le_one
      _ = G1 := by dsimp only [G1]; ring
  have hg_d2 : ∀ x, |deriv (deriv g) x| ≤ G2 := fun x => by
    have hχ1_cd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ.1).2
    have hχc : HasDerivAt (fun t => χ (lam0 * t)) (lam0 * deriv χ (lam0 * x)) x := by
      have := (hχ.1.differentiable (by simp) (lam0 * x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul lam0)
      refine this.congr_deriv ?_; ring
    have hχc' : HasDerivAt (fun t => deriv χ (lam0 * t)) (lam0 * deriv (deriv χ) (lam0 * x)) x := by
      have := (hχ1_cd.differentiable (by simp) (lam0 * x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul lam0)
      refine this.congr_deriv ?_; ring
    have hd2_eq : deriv (deriv g) x =
        2 * (lam0 * deriv χ (lam0 * x)) ^ 2 + (2 * χ (lam0 * x) - 1) * (lam0 ^ 2 * deriv (deriv χ) (lam0 * x)) := by
      conv_lhs => rw [show deriv g = _ from funext hg_d1_eq]
      have h := (((hχc.const_mul 2).sub_const 1).fun_mul (hχc'.const_mul lam0)).deriv
      linarith only [h]
    rw [hd2_eq]
    have h01 := hχ.2.2.1 (lam0 * x)
    have h21 : |2 * χ (lam0 * x) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h01.1, h01.2]
    have ht1 : |2 * (lam0 * deriv χ (lam0 * x)) ^ 2| ≤ 2 * C.R ^ 2 * Mχ₁ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : |lam0 * deriv χ (lam0 * x)| ≤ C.R * Mχ₁ := by
        rw [abs_mul, abs_of_pos hlam0_pos]; exact mul_le_mul hlam0_le_R (hχ1 _) (abs_nonneg _) hR0.le
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow] at h2; linarith only [h2]
    have ht2 : |(2 * χ (lam0 * x) - 1) * (lam0 ^ 2 * deriv (deriv χ) (lam0 * x))| ≤ C.R ^ 2 * Mχ₂ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam0)]
      have hl2 : lam0 ^ 2 ≤ C.R ^ 2 := pow_le_pow_left₀ hlam0_pos.le hlam0_le_R 2
      calc |2 * χ (lam0 * x) - 1| * (lam0 ^ 2 * |deriv (deriv χ) (lam0 * x)|)
          ≤ 1 * (C.R ^ 2 * Mχ₂) := mul_le_mul h21 (mul_le_mul hl2 (hχ2 _) (abs_nonneg _) (sq_nonneg C.R)) (by positivity) zero_le_one
        _ = C.R ^ 2 * Mχ₂ := one_mul _
    exact (abs_add_le _ _).trans (by dsimp only [G2]; linarith only [ht1, ht2])
  -- Pointwise bounds on `x ≥ 0`
  refine ⟨hVbU_poly, hVbV_poly, fun x hx => ?_, fun x hx => ?_⟩
  · have hlt : |x| ≤ y₀.Xi ρ C.R := by rw [abs_of_nonneg hx.1]; exact hx.2.trans hXi_ge
    change VbaseU x = 0 ∧ VbaseV x = 0
    exact ⟨by simp only [VbaseU, hg_zero_in x hlt, zero_mul], by simp only [VbaseV, hg_zero_in x hlt, zero_mul]⟩
  · -- Case split: `x ∉ [Ξ₀, 2Ξ₀]` vs `x ∈ [Ξ₀, 2Ξ₀]`
    change |VbaseU x| ≤ P₀ ^ (-B_hot) * (1 + x) ∧
      |deriv VbaseU x| + |x * deriv VbaseU x| ≤ Cv * P₀ ^ (1 - B_hot) * (1 + x) ^ 2 ∧
      |deriv (deriv VbaseU) x| ≤ Cv * P₀ ^ (2 - B_hot) * (1 + x) ∧
      |VbaseV x| + |deriv VbaseV x| + |deriv (deriv VbaseV) x| ≤ Cv * P₀ ^ 2 * (1 + x)
    by_cases hmem : x ∈ Icc (y₀.Xi ρ C.R) (2 * y₀.Xi ρ C.R)
    · have hx1 : 1 ≤ x := by linarith only [hmem.1, hXi_ge, C.five_lt_Xc]
      have hx5 : 5 < x := by linarith only [hmem.1, hXi_ge, C.five_lt_Xc]
      obtain ⟨hyZ, hyZ0⟩ := hZ β₀ hβ_Z' ν hνI
      obtain ⟨F_rel, _⟩ := hR_rel β₀ hβ_R' ν hνI _ hyZ hyZ0
      obtain ⟨hμa, hhot⟩ := hhp β₀ hβ_hp' ν hνI
      have hE_bd := hE73 β₀ hβ_E' ν hνI x hx
      have hlog_le : 20 * B_hot * Real.log P₀ / P₀ ≤ 1 := by
        have h1 := log_le_two_sqrt hP0
        have h2 : 40 * B_hot + 10 ≤ √P₀ := by
          have h3 := hβ_log β₀ hβ_log'; rw [← Real.sqrt_eq_rpow] at h3
          exact h3.trans (Real.sqrt_le_sqrt hCF.hPβ)
        rw [div_le_one hP0]; nlinarith only [h1, h2, Real.mul_self_sqrt hP0.le, hB_hot_pos]
      have hx_hot : aR β₀ (mZero canonK canonK' β₀ ν) + 20 * B_hot * Real.log P₀ / P₀ ≤ x := by
        linarith only [F_rel.hR2, hlog_le, hx5]
      obtain ⟨hf_h, hxf'_h, hxw'_h, _⟩ := hhot x hx_hot
      have hfeq : profF ν β₀ x = asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
        unfold profF; rw [abs_of_nonneg hx]
      have hf'eq : profF' ν β₀ x = asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
        unfold profF'; simp only [hx, ↓reduceIte]
      have hw'eq : profW' ν β₀ x = asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
        unfold profW'; simp only [hx, ↓reduceIte]
      have hf_pos : 0 < profF ν β₀ x := by rw [hfeq]; exact ((hf0 β₀ hβ_f0' ν hνI).2 x hx).1
      have hf_le : profF ν β₀ x ≤ P₀ ^ (-B_hot) * (1 + x) := by
        rw [hfeq]
        have h1x : (1 + x) ^ (mMu canonK ν (mZero canonK canonK' β₀ ν).2.2.2.1
            (mZero canonK canonK' β₀ ν).2.2.1 / (mZero canonK canonK' β₀ ν).2.2.2.1) ≤ 1 + x := by
          have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx] : (1 : ℝ) ≤ 1 + x)
            (hμa.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
          rwa [Real.rpow_one] at h
        exact hf_h.trans (mul_le_mul_of_nonneg_left h1x (Real.rpow_nonneg hP0.le _))
      have hxf'_le : |x * profF' ν β₀ x| ≤ 5 * P₀ ^ (1 - B_hot) * (1 + x) := by
        rw [hf'eq]
        have h1 : 5 * P₀ * asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x ≤
            5 * P₀ * (P₀ ^ (-B_hot) * (1 + x)) := mul_le_mul_of_nonneg_left (by rwa [← hfeq]) (by positivity)
        have hpow : P₀ * P₀ ^ (-B_hot) = P₀ ^ (1 - B_hot) := by
          rw [show (1 - B_hot) = 1 + (-B_hot) by ring, Real.rpow_add hP0, Real.rpow_one]
        calc |x * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x|
            ≤ 5 * P₀ * (P₀ ^ (-B_hot) * (1 + x)) := hxf'_h.trans h1
          _ = 5 * (P₀ * P₀ ^ (-B_hot)) * (1 + x) := by ring
          _ = 5 * P₀ ^ (1 - B_hot) * (1 + x) := by rw [hpow]
      have hf'_le : |profF' ν β₀ x| ≤ 5 * P₀ ^ (1 - B_hot) * (1 + x) := by
        have h1 : |profF' ν β₀ x| ≤ |x * profF' ν β₀ x| := by
          rw [abs_mul, abs_of_nonneg hx]; exact le_mul_of_one_le_left (abs_nonneg _) hx1
        exact h1.trans hxf'_le
      have hf''_le : |deriv (deriv (profF ν β₀)) x| ≤ 160 * P₀ ^ (2 - B_hot) * (1 + x) := by
        have hd1 : deriv (profF ν β₀) = profF' ν β₀ := funext fun t => (hode t).1.deriv
        rw [hd1, (hode x).2.1.deriv, div_eq_inv_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
        have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
        have hμ_le : refMu ν β₀ ≤ P₀ := by
          have hμa' : refMu ν β₀ / a₀ ≤ 1 / 4 := hμa
          have : refMu ν β₀ ≤ a₀ / 4 := by
            have := (div_le_iff₀ ha0).mp hμa'; linarith only [this]
          linarith only [this, ha_le_P, ha0]
        have ht1 : |a₀ * x * profF' ν β₀ x| ≤ 5 * P₀ ^ (2 - B_hot) * (1 + x) := by
          rw [mul_assoc, abs_mul, abs_of_pos ha0]
          have hpow : P₀ * P₀ ^ (1 - B_hot) = P₀ ^ (2 - B_hot) := by
            rw [show (2 - B_hot) = 1 + (1 - B_hot) by ring, Real.rpow_add hP0, Real.rpow_one]
          calc a₀ * |x * profF' ν β₀ x| ≤ P₀ * (5 * P₀ ^ (1 - B_hot) * (1 + x)) :=
                mul_le_mul ha_le_P hxf'_le (abs_nonneg _) hP0.le
            _ = 5 * (P₀ * P₀ ^ (1 - B_hot)) * (1 + x) := by ring
            _ = 5 * P₀ ^ (2 - B_hot) * (1 + x) := by rw [hpow]
        have ht2 : |(refMu ν β₀ - Real.exp (profW ν β₀ x)) * profF ν β₀ x| ≤ 74 * P₀ ^ (2 - B_hot) * (1 + x) := by
          rw [abs_mul, abs_of_pos hf_pos]
          have h1 : |refMu ν β₀ - profEvalE ν β₀ x| ≤ 74 * P₀ ^ 2 := by
            have htri := abs_sub (refMu ν β₀) (profEvalE ν β₀ x)
            have hμpos : 0 < refMu ν β₀ := hCF.hmu
            rw [abs_of_pos hμpos, abs_of_pos hE_bd.1] at htri
            have hP12 : P₀ ≤ P₀ ^ 2 := le_self_pow₀ hP1 (by norm_num)
            linarith only [htri, hμ_le, hE_bd.2.1, hP12]
          have hpow : P₀ ^ 2 * P₀ ^ (-B_hot) = P₀ ^ (2 - B_hot) := by
            rw [show (2 - B_hot) = 2 + (-B_hot) by ring, Real.rpow_add hP0, Real.rpow_two]
          calc |refMu ν β₀ - Real.exp (profW ν β₀ x)| * profF ν β₀ x
              ≤ (74 * P₀ ^ 2) * (P₀ ^ (-B_hot) * (1 + x)) := mul_le_mul h1 hf_le hf_pos.le (by positivity)
            _ = 74 * (P₀ ^ 2 * P₀ ^ (-B_hot)) * (1 + x) := by ring
            _ = 74 * P₀ ^ (2 - B_hot) * (1 + x) := by rw [hpow]
        have htri := abs_sub (a₀ * x * profF' ν β₀ x) ((refMu ν β₀ - Real.exp (profW ν β₀ x)) * profF ν β₀ x)
        calc ν⁻¹ * |a₀ * x * profF' ν β₀ x - (refMu ν β₀ - Real.exp (profW ν β₀ x)) * profF ν β₀ x|
            ≤ 2 * (5 * P₀ ^ (2 - B_hot) * (1 + x) + 74 * P₀ ^ (2 - B_hot) * (1 + x)) :=
              mul_le_mul hL2 (by linarith only [htri, ht1, ht2]) (abs_nonneg _) zero_le_two
          _ ≤ 160 * P₀ ^ (2 - B_hot) * (1 + x) := by
              have : 0 ≤ P₀ ^ (2 - B_hot) * (1 + x) := by positivity
              linarith only [this]
      -- `VbaseU` bounds
      have hVU0 : |VbaseU x| ≤ P₀ ^ (-B_hot) * (1 + x) := by
        dsimp only [VbaseU]; rw [abs_mul, abs_of_pos hf_pos]
        calc |g x| * profF ν β₀ x ≤ 1 * (P₀ ^ (-B_hot) * (1 + x)) := mul_le_mul (hg_d0 x) hf_le hf_pos.le zero_le_one
          _ = P₀ ^ (-B_hot) * (1 + x) := one_mul _
      have hd1_VU : ∀ t, deriv VbaseU t = deriv g t * profF ν β₀ t + g t * profF' ν β₀ t := fun t => by
        have h := (hg_cd.differentiable (by simp) t).hasDerivAt.fun_mul (hode t).1
        exact h.deriv
      have hP01 : P₀ ^ (-B_hot) ≤ P₀ ^ (1 - B_hot) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      have hP12 : P₀ ^ (1 - B_hot) ≤ P₀ ^ (2 - B_hot) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      have hP02 : P₀ ^ (-B_hot) ≤ P₀ ^ (2 - B_hot) := hP01.trans hP12
      have hVU1 : |deriv VbaseU x| + |x * deriv VbaseU x| ≤ Cv * P₀ ^ (1 - B_hot) * (1 + x) ^ 2 := by
        have hd_b : |deriv VbaseU x| ≤ (G1 + 5) * P₀ ^ (1 - B_hot) * (1 + x) := by
          rw [hd1_VU x]
          have htri := abs_add_le (deriv g x * profF ν β₀ x) (g x * profF' ν β₀ x)
          rw [abs_mul, abs_mul, abs_of_pos hf_pos] at htri
          have ha := mul_le_mul (hg_d1 x) (hf_le.trans (mul_le_mul_of_nonneg_right hP01 (by linarith only [hx]))) hf_pos.le hG1_nn
          have hb := mul_le_mul (hg_d0 x) hf'_le (abs_nonneg _) zero_le_one
          linarith only [htri, ha, hb]
        have hxd_b : |x * deriv VbaseU x| ≤ (G1 + 5) * P₀ ^ (1 - B_hot) * (1 + x) ^ 2 := by
          rw [abs_mul, abs_of_nonneg hx]
          have h1 := mul_le_mul_of_nonneg_left hd_b hx
          have h2 : x * (1 + x) ≤ (1 + x) ^ 2 := by nlinarith only [hx]
          have hnn : 0 ≤ (G1 + 5) * P₀ ^ (1 - B_hot) := by positivity
          nlinarith only [h1, h2, hnn]
        have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
        have hd_b2 : |deriv VbaseU x| ≤ (G1 + 5) * P₀ ^ (1 - B_hot) * (1 + x) ^ 2 :=
          hd_b.trans (mul_le_mul_of_nonneg_left h1x (by positivity))
        have hC : 2 * (G1 + 5) ≤ Cv := by dsimp only [Cv]; nlinarith only [hG1_nn, hG2_nn, (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]
        have hnn : 0 ≤ P₀ ^ (1 - B_hot) * (1 + x) ^ 2 := by positivity
        nlinarith only [hd_b2, hxd_b, hC, hnn]
      have hVU2 : |deriv (deriv VbaseU) x| ≤ Cv * P₀ ^ (2 - B_hot) * (1 + x) := by
        have hd2_VU : deriv (deriv VbaseU) x =
            deriv (deriv g) x * profF ν β₀ x + 2 * deriv g x * profF' ν β₀ x + g x * deriv (deriv (profF ν β₀)) x := by
          conv_lhs => rw [show deriv VbaseU = _ from funext hd1_VU]
          have hg'_cd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg_cd).2
          have hF'_cd : ContDiff ℝ ∞ (profF' ν β₀) := by
            rw [show profF' ν β₀ = deriv (profF ν β₀) from funext fun t => (hode t).1.deriv.symm]
            exact (contDiff_infty_iff_deriv.mp hF_sm).2
          have ha := (hg'_cd.differentiable (by simp) x).hasDerivAt.fun_mul (hode x).1
          have hb := (hg_cd.differentiable (by simp) x).hasDerivAt.fun_mul
            (hF'_cd.differentiable (by simp) x).hasDerivAt
          have hd1_eq : deriv (profF' ν β₀) x = deriv (deriv (profF ν β₀)) x := by
            congr 1; funext t; exact (hode t).1.deriv.symm
          have h := (ha.fun_add hb).deriv; rw [hd1_eq] at h; linarith only [h]
        rw [hd2_VU]
        have htri := (abs_add_le (deriv (deriv g) x * profF ν β₀ x + 2 * deriv g x * profF' ν β₀ x)
          (g x * deriv (deriv (profF ν β₀)) x)).trans (add_le_add (abs_add_le _ _) le_rfl)
        have ha : |deriv (deriv g) x * profF ν β₀ x| ≤ G2 * P₀ ^ (2 - B_hot) * (1 + x) := by
          rw [abs_mul, abs_of_pos hf_pos]
          have := mul_le_mul (hg_d2 x) (hf_le.trans (mul_le_mul_of_nonneg_right hP02 (by linarith only [hx]))) hf_pos.le hG2_nn
          linarith only [this]
        have hb : |2 * deriv g x * profF' ν β₀ x| ≤ 10 * G1 * P₀ ^ (2 - B_hot) * (1 + x) := by
          rw [abs_mul, abs_mul, abs_two]
          have := mul_le_mul (mul_le_mul_of_nonneg_left (hg_d1 x) zero_le_two)
            (hf'_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP12 (by norm_num)) (by linarith only [hx])))
            (abs_nonneg _) (by positivity)
          linarith only [this]
        have hc : |g x * deriv (deriv (profF ν β₀)) x| ≤ 160 * P₀ ^ (2 - B_hot) * (1 + x) := by
          rw [abs_mul]
          have := mul_le_mul (hg_d0 x) hf''_le (abs_nonneg _) zero_le_one
          linarith only [this]
        have hC : G2 + 10 * G1 + 160 ≤ Cv := by
          dsimp only [Cv]; nlinarith only [hG1_nn, hG2_nn, (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]
        have hnn : 0 ≤ P₀ ^ (2 - B_hot) * (1 + x) := by positivity
        nlinarith only [htri, ha, hb, hc, hC, hnn]
      -- `VbaseV` bounds
      set φv : ℝ → ℝ := fun t => (ρ : ℝ) * y₀.B ρ + y₀.yh ν t
      have hφv0 : |φv x| ≤ 2 * ((ρ : ℝ) + 70) * P₀ ^ 2 * (1 + x) := by
        have h1 := hann_env x hmem
        have h2 : |φv x| ≤ ((ρ : ℝ) + 70) * (y₀.B ρ + 1) * (1 + x) := by
          dsimp only [φv]; linarith only [h1, abs_nonneg (profF ν β₀ x)]
        have hB1 : y₀.B ρ + 1 ≤ 2 * P₀ ^ 2 := by nlinarith only [hB_le_P2, hP1]
        have h3 : ((ρ : ℝ) + 70) * (y₀.B ρ + 1) * (1 + x) ≤ 2 * ((ρ : ℝ) + 70) * P₀ ^ 2 * (1 + x) := by
          have : 0 ≤ ((ρ : ℝ) + 70) * (1 + x) := by positivity
          nlinarith only [hB1, this]
        exact h2.trans h3
      have hφv_d1_eq : ∀ t, deriv φv t = profW' ν β₀ t := fun t => by
        have h := (((hode t).2.2.1.sub_const y₀.Wh).const_add ((ρ : ℝ) * y₀.B ρ)).deriv
        exact h
      have hφv1 : |deriv φv x| ≤ 3 := by
        rw [hφv_d1_eq x, hw'eq]
        have h1 : |asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x| ≤
            |x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x| := by
          rw [abs_mul, abs_of_nonneg hx]; exact le_mul_of_one_le_left (abs_nonneg _) hx1
        exact h1.trans hxw'_h
      have hφv2 : |deriv (deriv φv) x| ≤ 160 * P₀ ^ 2 := by
        rw [show deriv φv = profW' ν β₀ from funext hφv_d1_eq, (hode x).2.2.2.deriv]
        have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
        have ht1 : |a₀ * x * profW' ν β₀ x| ≤ 3 * P₀ := by
          rw [mul_assoc, abs_mul, abs_of_pos ha0, hw'eq]
          calc a₀ * |x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x|
              ≤ P₀ * 3 := mul_le_mul ha_le_P hxw'_h (abs_nonneg _) hP0.le
            _ = 3 * P₀ := by ring
        have ht2 : |1 / ν * Real.exp (profW ν β₀ x) * profF ν β₀ x| ≤ 146 * P₀ ^ 2 := by
          change |1 / ν * profEvalE ν β₀ x * profF ν β₀ x| ≤ 146 * P₀ ^ 2
          rw [one_div, mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hE_bd.2.2.1]
          nlinarith only [hL2, hE_bd.2.2.2, hE_bd.2.2.1]
        have htri := (abs_add_le (a₀ * x * profW' ν β₀ x - 1 / ν * Real.exp (profW ν β₀ x) * profF ν β₀ x)
            (2 * a₀)).trans (add_le_add (abs_sub _ _) le_rfl)
        rw [abs_of_pos (by positivity : 0 < 2 * a₀)] at htri
        have hP12 : P₀ ≤ P₀ ^ 2 := le_self_pow₀ hP1 (by norm_num)
        change |a₀ * x * profW' ν β₀ x - 1 / ν * Real.exp (profW ν β₀ x) * profF ν β₀ x + 2 * a₀| ≤ 160 * P₀ ^ 2
        linarith only [htri, ht1, ht2, ha_le_P, hP12, sq_nonneg P₀]
      have hVV_tot : |VbaseV x| + |deriv VbaseV x| + |deriv (deriv VbaseV) x| ≤ Cv * P₀ ^ 2 * (1 + x) := by
        have hVV0 : |VbaseV x| ≤ 2 * ((ρ : ℝ) + 70) * P₀ ^ 2 * (1 + x) := by
          dsimp only [VbaseV]; rw [abs_mul]
          exact (mul_le_mul (hg_d0 x) hφv0 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
        have hd1_VV : ∀ t, deriv VbaseV t = deriv g t * φv t + g t * deriv φv t := fun t =>
          ((hg_cd.differentiable (by simp) t).hasDerivAt.fun_mul
            (hyh_cd.differentiable (by simp) t).hasDerivAt).deriv
        have hVV1 : |deriv VbaseV x| ≤ (2 * G1 * ((ρ : ℝ) + 70) + 3) * P₀ ^ 2 * (1 + x) := by
          rw [hd1_VV x]
          have htri := abs_add_le (deriv g x * φv x) (g x * deriv φv x)
          rw [abs_mul, abs_mul] at htri
          have ha := mul_le_mul (hg_d1 x) hφv0 (abs_nonneg _) hG1_nn
          have hb : |g x| * |deriv φv x| ≤ 3 * P₀ ^ 2 * (1 + x) := by
            have h1 := mul_le_mul (hg_d0 x) hφv1 (abs_nonneg _) zero_le_one
            have h2 : (1 : ℝ) ≤ P₀ ^ 2 * (1 + x) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (by linarith only [hx])
            nlinarith only [h1, h2]
          linarith only [htri, ha, hb]
        have hd2_VV : deriv (deriv VbaseV) x =
            deriv (deriv g) x * φv x + 2 * deriv g x * deriv φv x + g x * deriv (deriv φv) x := by
          conv_lhs => rw [show deriv VbaseV = _ from funext hd1_VV]
          have hg'_cd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg_cd).2
          have hφ'_cd : ContDiff ℝ ∞ (deriv φv) := (contDiff_infty_iff_deriv.mp hyh_cd).2
          have ha := (hg'_cd.differentiable (by simp) x).hasDerivAt.fun_mul
            (hyh_cd.differentiable (by simp) x).hasDerivAt
          have hb := (hg_cd.differentiable (by simp) x).hasDerivAt.fun_mul
            (hφ'_cd.differentiable (by simp) x).hasDerivAt
          have h := (ha.fun_add hb).deriv; linarith only [h]
        have hVV2 : |deriv (deriv VbaseV) x| ≤ (2 * G2 * ((ρ : ℝ) + 70) + 6 * G1 + 160) * P₀ ^ 2 * (1 + x) := by
          rw [hd2_VV]
          have htri := (abs_add_le (deriv (deriv g) x * φv x + 2 * deriv g x * deriv φv x)
            (g x * deriv (deriv φv) x)).trans (add_le_add (abs_add_le _ _) le_rfl)
          have ha : |deriv (deriv g) x * φv x| ≤ 2 * G2 * ((ρ : ℝ) + 70) * P₀ ^ 2 * (1 + x) := by
            rw [abs_mul]; have := mul_le_mul (hg_d2 x) hφv0 (abs_nonneg _) hG2_nn; linarith only [this]
          have hb : |2 * deriv g x * deriv φv x| ≤ 6 * G1 * P₀ ^ 2 * (1 + x) := by
            rw [abs_mul, abs_mul, abs_two]
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hg_d1 x) zero_le_two) hφv1 (abs_nonneg _) (by positivity)
            have h2 : (1 : ℝ) ≤ P₀ ^ 2 * (1 + x) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (by linarith only [hx])
            nlinarith only [h1, h2, hG1_nn]
          have hc : |g x * deriv (deriv φv) x| ≤ 160 * P₀ ^ 2 * (1 + x) := by
            rw [abs_mul]
            have h1 := mul_le_mul (hg_d0 x) hφv2 (abs_nonneg _) zero_le_one
            have h2 : (1 : ℝ) ≤ 1 + x := by linarith only [hx]
            nlinarith only [h1, h2, sq_nonneg P₀]
          linarith only [htri, ha, hb, hc]
        have hC : 2 * ((ρ : ℝ) + 70) + (2 * G1 * ((ρ : ℝ) + 70) + 3) +
            (2 * G2 * ((ρ : ℝ) + 70) + 6 * G1 + 160) ≤ Cv := by
          dsimp only [Cv]; nlinarith only [hG1_nn, hG2_nn, (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]
        have hnn : 0 ≤ P₀ ^ 2 * (1 + x) := by positivity
        nlinarith only [hVV0, hVV1, hVV2, hC, hnn]
      exact ⟨hVU0, hVU1, hVU2, hVV_tot⟩
    · -- Outside `[Ξ₀, 2Ξ₀]`: `g`, `VbaseU`, `VbaseV` vanish on a neighborhood of `x`!
      have hg_ev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        rcases not_and_or.mp hmem with hlt | hgt
        · push Not at hlt
          filter_upwards [isOpen_Iio.mem_nhds hlt, isOpen_Ioi.mem_nhds (show -y₀.Xi ρ C.R < x by linarith only [hx, hXi_pos])] with t ht1 ht2
          exact hg_zero_in t (abs_le.mpr ⟨ht2.le, ht1.le⟩)
        · push Not at hgt
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
          have ht' : 2 * y₀.Xi ρ C.R < t := ht
          exact hg_zero_out t (by rw [abs_of_pos (by linarith only [hXi_pos, ht'])]; exact ht'.le)
      have hU_ev : VbaseU =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hg_ev.mono fun t ht => by simp only [VbaseU, ht, zero_mul]
      have hV_ev : VbaseV =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hg_ev.mono fun t ht => by simp only [VbaseV, ht, zero_mul]
      have hU1 : deriv VbaseU =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hU_ev.deriv.mono fun t ht => by rw [ht, deriv_const]
      have hV1 : deriv VbaseV =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hV_ev.deriv.mono fun t ht => by rw [ht, deriv_const]
      rw [hU_ev.self_of_nhds, hV_ev.self_of_nhds, hU1.self_of_nhds, hV1.self_of_nhds,
        hU1.deriv_eq, hV1.deriv_eq, deriv_const]
      dsimp only
      simp only [mul_zero, abs_zero, add_zero]
      exact ⟨by positivity, by positivity, by positivity, by positivity⟩

end ThermoBlowup.Dyn.Final.F
