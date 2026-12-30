/-
Copyright (c) 2026. All rights reserved.

# The core of the family column `G` (Lemma `ampv4:family`, `‖G‖_{X²} ≥ cβa^{-1/4}`)

On the core `0 ≤ x ≤ 1/√a` the fuel component `G_u = β₀∂_βf - (β₀a'/(2a))xf'` of the family column
stays within `β₀ν/2` of its value `G_u(0) = β₀ν`:
* the flux identity `m_ν f' = ∫_0^x m_ν(r - μf/ν)` gives `|f'| ≤ e²x(R + 2μF)` on the core
  (`core_fprime_le`);
* the parameter derivative of the flux (`flux_f_param_deriv`) gives `|∂_βf'| ≤ xK` with `K`
  built from the cold reaction, the shift `μ` and their parameter derivatives
  (`core_dfprime_le`);
* integrating in `x` and the mean value theorem in `β` give `|∂_βf(x) - ν| ≤ xK*`.
Hence `‖G‖ ≥ (β₀ν/2)e^{-1/4}a^{-1/4}`.
-/
import ThermoBlowup.AmpFamilyG
import ThermoBlowup.RedPocketFamily

open MeasureTheory Set Filter Topology Metric Real

namespace ThermoBlowup

section CoreAbstract

/-- On the core `at² ≤ 2` with `ν ≥ 1/2`: `e^{at²/(2ν)} ≤ e²`. -/
lemma core_exp_le {a ν t : ℝ} (hν1 : 1 / 2 ≤ ν) (ha : 0 ≤ a) (hat : a * t ^ 2 ≤ 2) :
    Real.exp (a / ν * t ^ 2 / 2) ≤ Real.exp 2 := by
  apply Real.exp_le_exp.mpr
  have hν0 : 0 < ν := by linarith
  rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **The fuel gradient on the core** from the flux identity:
`|f'(t)| ≤ e²t(R + mF/ν)`. -/
lemma core_fprime_le {a ν μ R F m t : ℝ} {f f' r : ℝ → ℝ} (hν1 : 1 / 2 ≤ ν) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hat : a * t ^ 2 ≤ 2)
    (hflux : gw (a / ν) t * f' t = ∫ s in (0 : ℝ)..t, gw (a / ν) s * (r s - μ * f s / ν))
    (hr : ∀ s ∈ Icc 0 t, |r s| ≤ R) (hf : ∀ s ∈ Icc 0 t, |f s| ≤ F) (hμ : |μ| ≤ m)
    (hR : 0 ≤ R) (hF : 0 ≤ F) (hm : 0 ≤ m) :
    |f' t| ≤ Real.exp 2 * t * (R + m * F / ν) := by
  have hν0 : 0 < ν := by linarith
  have haν : 0 ≤ a / ν := div_nonneg ha hν0.le
  have hint : |∫ s in (0 : ℝ)..t, gw (a / ν) s * (r s - μ * f s / ν)| ≤ (R + m * F / ν) * t := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := R + m * F / ν) (f := fun s => gw (a / ν) s * (r s - μ * f s / ν)) (fun s hs => by
        rw [uIoc_of_le ht] at hs
        have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _)]
        have h1 : |r s - μ * f s / ν| ≤ R + m * F / ν := by
          refine (abs_sub _ _).trans (add_le_add (hr s hs') ?_)
          rw [abs_div, abs_mul, abs_of_pos hν0]
          exact div_le_div_of_nonneg_right (mul_le_mul hμ (hf s hs') (abs_nonneg _) hm) hν0.le
        calc gw (a / ν) s * |r s - μ * f s / ν| ≤ 1 * (R + m * F / ν) :=
              mul_le_mul (gw_le_one' haν s) h1 (abs_nonneg _) zero_le_one
          _ = R + m * F / ν := one_mul _)
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at h
  have hg := gw_pos (a / ν) t
  have hinv : gw (a / ν) t * Real.exp (a / ν * t ^ 2 / 2) = 1 := by
    unfold gw; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hf't : f' t = Real.exp (a / ν * t ^ 2 / 2) *
      ∫ s in (0 : ℝ)..t, gw (a / ν) s * (r s - μ * f s / ν) := by
    rw [← hflux, ← mul_assoc, mul_comm (Real.exp _), hinv, one_mul]
  rw [hf't, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he := core_exp_le hν1 ha hat
  have hpos : 0 ≤ R + m * F / ν := by positivity
  calc Real.exp (a / ν * t ^ 2 / 2) * |∫ s in (0 : ℝ)..t, gw (a / ν) s * (r s - μ * f s / ν)|
      ≤ Real.exp 2 * ((R + m * F / ν) * t) := mul_le_mul he hint (abs_nonneg _) (by positivity)
    _ = Real.exp 2 * t * (R + m * F / ν) := by ring

/-- **The parameter derivative of the fuel gradient on the core**: the formula of
`flux_f_param_deriv` is at most `t·K` with `K = e²((R + 2mF) + (R + 2mF + R' + 2(m'F + mF')))`. -/
lemma core_dfprime_le {a ν μ a' μ' R R' F F' m m' t : ℝ} {f f' r rd fd : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 ≤ a) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hat : a * t ^ 2 ≤ 2) (hf't : |f' t| ≤ Real.exp 2 * t * (R + m * F / ν))
    (hr : ∀ s ∈ Icc 0 t, |r s| ≤ R) (hrd : ∀ s ∈ Icc 0 t, |rd s| ≤ R')
    (hf : ∀ s ∈ Icc 0 t, |f s| ≤ F) (hfd : ∀ s ∈ Icc 0 t, |fd s| ≤ F')
    (hμ : |μ| ≤ m) (hμ' : |μ'| ≤ m') (ha' : |a'| ≤ 1)
    (hR : 0 ≤ R) (hR' : 0 ≤ R') (hF : 0 ≤ F) (hF' : 0 ≤ F') (hm : 0 ≤ m) (hm' : 0 ≤ m') :
    |a' / ν * t ^ 2 / 2 * f' t + Real.exp (a / ν * t ^ 2 / 2) *
        ∫ s in (0 : ℝ)..t, gw (a / ν) s * (-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) +
          (rd s - (μ' * f s + μ * fd s) / ν))| ≤
      t * (Real.exp 2 * (R + 2 * m * F) + Real.exp 2 * (R + 2 * m * F + R' +
        2 * (m' * F + m * F'))) := by
  have hν0 : 0 < ν := by linarith
  have hνi : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have haν : 0 ≤ a / ν := div_nonneg ha hν0.le
  have hmF : m * F / ν ≤ 2 * m * F := by
    rw [div_le_iff₀ hν0]; nlinarith [mul_nonneg hm hF]
  -- the first term
  have h1 : |a' / ν * t ^ 2 / 2 * f' t| ≤ t * (Real.exp 2 * (R + 2 * m * F)) := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have e1 : |a' / ν * t ^ 2 / 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_div, abs_of_pos hν0, abs_of_nonneg (sq_nonneg t),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |a'| / ν ≤ 2 := by
        rw [div_le_iff₀ hν0]; linarith
      have : |a'| / ν * t ^ 2 ≤ 2 := by
        calc |a'| / ν * t ^ 2 ≤ 2 * 1 := mul_le_mul this ht2 (sq_nonneg _) (by norm_num)
          _ = 2 := by ring
      linarith
    rw [abs_mul]
    have hfb : |f' t| ≤ Real.exp 2 * t * (R + 2 * m * F) :=
      hf't.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    calc |a' / ν * t ^ 2 / 2| * |f' t| ≤ 1 * (Real.exp 2 * t * (R + 2 * m * F)) :=
          mul_le_mul e1 hfb (abs_nonneg _) zero_le_one
      _ = t * (Real.exp 2 * (R + 2 * m * F)) := by ring
  -- the integrand
  have hI : ∀ s ∈ Icc 0 t, |gw (a / ν) s * (-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) +
      (rd s - (μ' * f s + μ * fd s) / ν))| ≤ R + 2 * m * F + R' + 2 * (m' * F + m * F') := by
    intro s hs
    rw [abs_mul, abs_of_pos (gw_pos _ _)]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have e1 : |a' / ν * s ^ 2 / 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_div, abs_of_pos hν0, abs_of_nonneg (sq_nonneg s),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |a'| / ν ≤ 2 := by
        rw [div_le_iff₀ hν0]; linarith
      have : |a'| / ν * s ^ 2 ≤ 2 := by
        calc |a'| / ν * s ^ 2 ≤ 2 * 1 := mul_le_mul this hs2 (sq_nonneg _) (by norm_num)
          _ = 2 := by ring
      linarith
    have e2 : |r s - μ * f s / ν| ≤ R + 2 * m * F := by
      refine (abs_sub _ _).trans (add_le_add (hr s hs) ?_)
      rw [abs_div, abs_mul, abs_of_pos hν0]
      calc |μ| * |f s| / ν ≤ m * F / ν :=
            div_le_div_of_nonneg_right (mul_le_mul hμ (hf s hs) (abs_nonneg _) hm) hν0.le
        _ ≤ 2 * m * F := hmF
    have e3 : |(μ' * f s + μ * fd s) / ν| ≤ 2 * (m' * F + m * F') := by
      rw [abs_div, abs_of_pos hν0, div_le_iff₀ hν0]
      have : |μ' * f s + μ * fd s| ≤ m' * F + m * F' := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hμ' (hf s hs) (abs_nonneg _) hm')
          (mul_le_mul hμ (hfd s hs) (abs_nonneg _) hm)
      nlinarith [mul_nonneg hm' hF, mul_nonneg hm hF']
    have e4 : |-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) +
        (rd s - (μ' * f s + μ * fd s) / ν)| ≤ R + 2 * m * F + R' + 2 * (m' * F + m * F') := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg]
      have := mul_le_mul e1 e2 (abs_nonneg _) zero_le_one
      have := (abs_sub (rd s) ((μ' * f s + μ * fd s) / ν)).trans (add_le_add (hrd s hs) e3)
      linarith
    calc gw (a / ν) s * |-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) +
          (rd s - (μ' * f s + μ * fd s) / ν)| ≤ 1 * (R + 2 * m * F + R' + 2 * (m' * F + m * F')) :=
          mul_le_mul (gw_le_one' haν s) e4 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (C := R + 2 * m * F + R' + 2 * (m' * F + m * F')) (fun s hs => by
      rw [uIoc_of_le ht] at hs
      rw [Real.norm_eq_abs]; exact hI s ⟨hs.1.le, hs.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hint
  have h2 : |Real.exp (a / ν * t ^ 2 / 2) * ∫ s in (0 : ℝ)..t, gw (a / ν) s *
      (-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) + (rd s - (μ' * f s + μ * fd s) / ν))| ≤
      t * (Real.exp 2 * (R + 2 * m * F + R' + 2 * (m' * F + m * F'))) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (a / ν * t ^ 2 / 2) * |∫ s in (0 : ℝ)..t, gw (a / ν) s *
          (-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) + (rd s - (μ' * f s + μ * fd s) / ν))|
        ≤ Real.exp 2 * ((R + 2 * m * F + R' + 2 * (m' * F + m * F')) * t) :=
          mul_le_mul (core_exp_le hν1 ha hat) hint (abs_nonneg _) (by positivity)
      _ = t * (Real.exp 2 * (R + 2 * m * F + R' + 2 * (m' * F + m * F'))) := by ring
  calc _ ≤ |a' / ν * t ^ 2 / 2 * f' t| + |Real.exp (a / ν * t ^ 2 / 2) *
        ∫ s in (0 : ℝ)..t, gw (a / ν) s * (-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) +
          (rd s - (μ' * f s + μ * fd s) / ν))| := abs_add_le _ _
    _ ≤ _ := by
        have := add_le_add h1 h2
        linarith

end CoreAbstract


section CoreFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **The cold core of the constructed profile** for all large `b`: with `a = a(b)`,
`P = P_*(a)`, `μ = μ(b)`: on `[0, 1/2]` the fuel is `≤ 2P`, the reaction `≤ 8/P`, their parameter
derivatives `≤ 60000P` and `≤ 244800/P`; `b ≤ P`, `μ ≤ 12a^{3/2}e^{-a/(2ν)}`, `|a'| ≤ 1`,
`|μ'| ≤ 5μ`, and `f(b, 0) = bν`. -/
theorem core_facts (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ b ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      400 ≤ famA K K' ν b ∧ Real.log b ≤ famA K K' ν b ∧ b ≤ Pstar (famA K K' ν b) ∧ 1 ≤ b ∧
      Real.sqrt (famA K K' ν b) * Real.exp (famA K K' ν b / 2) ≤ Pstar (famA K K' ν b) ∧
      Pstar (famA K K' ν b) ≤ 4 * Real.sqrt (famA K K' ν b) * Real.exp (famA K K' ν b / 2) ∧
      0 < famMu K K' ν b ∧
      famMu K K' ν b ≤ 12 * famA K K' ν b * Real.sqrt (famA K K' ν b) *
        Real.exp (-(famA K K' ν b / (2 * ν))) ∧
      |deriv (famA K K' ν) b| ≤ 1 ∧ |deriv (famMu K K' ν) b| ≤ 5 * famMu K K' ν b ∧
      asmF K K' b ν (mZero K K' b ν) 0 = b * ν ∧
      ∀ s ∈ Icc (0 : ℝ) (1 / 2),
        |profF K K' ν b s| ≤ 2 * Pstar (famA K K' ν b) ∧
        |profR K K' ν b s| ≤ 8 / Pstar (famA K K' ν b) ∧
        |deriv (fun β => profR K K' ν β s) b| ≤ 244800 / Pstar (famA K K' ν b) ∧
        |deriv (fun β => profF K K' ν β s) b| ≤ 60000 * Pstar (famA K K' ν b) ∧
        Real.exp (asmW K K' b ν (mZero K K' b ν) s) ≤ 4 / Pstar (famA K K' ν b) ^ 2 := by
  obtain ⟨βP, hβP0, hP⟩ := fam_point hF
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 30 (by norm_num)
  obtain ⟨C, -, βD, hdat⟩ := hdata KN le_rfl
  obtain ⟨A₃, hA₃, hshift⟩ := muK_le_nu hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hAf⟩ := assembled_profile hF
  obtain ⟨βU, hU⟩ := input_matching hF
  refine ⟨max (max (max βP βD) (max βZ βA)) (max βU (max (Real.exp A₃) ((4 * KN + 2) ^ 2 + 1))),
    fun b hb ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hb
  obtain ⟨⟨⟨hbP, hbD⟩, hbZ, hbA⟩, hbU, hbe, hbK⟩ := hb
  have hb0 : 0 < b := lt_of_lt_of_le (Real.exp_pos _) hbe
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨ha5, ha3, -, hAl, hAu, -, hMb, hM0, -, hRd, hFd, hFb, hRb, hPs0, hPsle, -, -, -, -⟩ :=
    hP b hbP ν hν
  obtain ⟨ξm, -, -, -, -, Fa, hPs0', hβP', -, hla, -, hPst, -, -, -, -, hcold⟩ := hdat b hbD ν hν
  -- the scales
  have ha1 : 1 ≤ famA K K' ν b := by linarith
  obtain ⟨hPlo, hPhi⟩ := Pstar_bounds ha1
  have hPβ := Fa.hPβ
  have hbPs : b ≤ Pstar (famA K K' ν b) := by
    have := (abs_le.mp hPβ).1
    have hba : b * 5 ≤ b * famA K K' ν b := mul_le_mul_of_nonneg_left (by linarith) hb0.le
    show b ≤ Pstar (mZero K K' b ν).2.2.2.1
    nlinarith
  set P := Pstar (famA K K' ν b) with hPdef
  have hP1 : 1 ≤ P := by
    have h1 : 1 ≤ Real.sqrt (famA K K' ν b) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
    have h2 : 1 ≤ Real.exp (famA K K' ν b / 2) := Real.one_le_exp (by linarith)
    nlinarith
  set Ps := asmP K K' b ν (mZero K K' b ν) ξm with hPsd
  have hPsP : P / 2 ≤ Ps := by rw [hPdef]; show Pstar (mZero K K' b ν).2.2.2.1 / 2 ≤ Ps; linarith
  have hb1' : 1 ≤ b := by nlinarith [sq_nonneg (4 * KN + 2)]
  have hPs1 : 1 ≤ Ps := hb1'.trans hβP'
  -- the cold suppression on `[0, 1/2]`
  have hsqrt : Real.log Ps ≤ 2 * Real.sqrt Ps := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < Ps))
    have h2 : Real.log Ps = 2 * Real.log (Real.sqrt Ps) := by
      rw [← Real.log_rpow (Real.sqrt_pos.mpr (by linarith)), Real.rpow_two,
        Real.sq_sqrt (by linarith)]
    rw [h2]; linarith
  have hKs : 4 * KN + 2 ≤ Real.sqrt Ps := by
    have h1 : (4 * KN + 2) ^ 2 ≤ Ps := by linarith
    calc 4 * KN + 2 = Real.sqrt ((4 * KN + 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt Ps := Real.sqrt_le_sqrt h1
  have hcore : (1 / 2 : ℝ) ≤ 1 + (-(KN * Real.log Ps) - innerC0) / Ps := by
    have hc := innerC0_bounds
    have hsP : Real.sqrt Ps * Real.sqrt Ps = Ps := Real.mul_self_sqrt (by linarith)
    have hlog : KN * Real.log Ps + innerC0 ≤ Ps / 2 := by
      have : KN * Real.log Ps ≤ KN * (2 * Real.sqrt Ps) := mul_le_mul_of_nonneg_left hsqrt hKN0.le
      nlinarith [Real.sqrt_nonneg Ps]
    have hPs0'' : 0 < Ps := by linarith
    rw [show (-(KN * Real.log Ps) - innerC0) / Ps = -((KN * Real.log Ps + innerC0) / Ps) by ring]
    have : (KN * Real.log Ps + innerC0) / Ps ≤ 1 / 2 := by
      rw [div_le_iff₀ hPs0'']; linarith
    linarith
  have hE : ∀ s ∈ Icc (0 : ℝ) (1 / 2), Real.exp (asmW K K' b ν (mZero K K' b ν) s) ≤ 4 / P ^ 2 := by
    intro s hs
    have h1 := hcold s ⟨hs.1, hs.2.trans hcore⟩
    have h2 : Ps ^ (-(30 : ℝ)) ≤ Ps ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
    have h3 : Ps ^ (-(2 : ℝ)) = 1 / Ps ^ 2 := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two, one_div]
    have h4 : 1 / Ps ^ 2 ≤ 4 / P ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  -- the cold region
  have hcoldF : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 < profF K K' ν b s ∧ profF K K' ν b s ≤ 2 * b * ν := by
    intro s hs
    obtain ⟨e1, -, hc0, hc2, -⟩ := Fa.cold s ⟨hs.1, hs.2.trans Fa.hℓ0⟩
    show 0 < asmF K K' b ν (mZero K K' b ν) s ∧ asmF K K' b ν (mZero K K' b ν) s ≤ 2 * b * ν
    rw [e1]
    constructor
    · positivity
    · have := mul_le_mul_of_nonneg_left hc2 (by positivity : (0 : ℝ) ≤ b * ν)
      linarith
  -- the shift
  have hzbox : |(mZero K K' b ν).2.2.1 - innerC0| ≤ 1 := by
    have h1 := Fa.hz
    have hsm := Fa.hsmall
    have hε0 := Fa.hε0
    have hcz : 1 ≤ cutZ b := by unfold cutZ; have := Fa.hlog; linarith
    have h3 : 10 ^ 25 * asmEps K K' b ν * cutZ b ≤ 10 ^ 25 * asmEps K K' b ν * cutZ b ^ 5 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc cutZ b = cutZ b ^ 1 := (pow_one _).symm
        _ ≤ cutZ b ^ 5 := pow_le_pow_right₀ hcz (by norm_num)
    linarith
  have hA₃a : A₃ ≤ famA K K' ν b := by
    have : Real.log (Real.exp A₃) ≤ Real.log b := Real.log_le_log (Real.exp_pos _) hbe
    rw [Real.log_exp] at this
    show A₃ ≤ (mZero K K' b ν).2.2.2.1
    linarith
  have hμ := hshift ν hν innerC0 (famA K K' ν b) hA₃a _ hzbox
  -- the parameter derivatives
  have hA'b : |deriv (famA K K' ν) b| ≤ 1 := by
    have hpos : 0 < deriv (famA K K' ν) b := by
      by_contra h; push_neg at h; nlinarith
    rw [abs_of_pos hpos]
    have : b * deriv (famA K K' ν) b ≤ b := by nlinarith
    nlinarith
  have hM'b : |deriv (famMu K K' ν) b| ≤ 5 * famMu K K' ν b := by
    rw [abs_mul, abs_of_pos hb0] at hMb
    nlinarith [abs_nonneg (deriv (famMu K K' ν) b)]
  -- `f(b, 0) = bν`
  have hf0 : asmF K K' b ν (mZero K K' b ν) 0 = b * ν := by
    obtain ⟨y', hy', hG', -, hfp0, -, -, -⟩ := hAf b hbA ν hν
    obtain ⟨huq, -, -, -⟩ := hU b hbU ν hν
    obtain ⟨hy, hy0⟩ := hZ b hbZ ν hν
    have hyy : y' = mZero K K' b ν := huq.unique ⟨hy', hG'⟩ ⟨hy, hy0⟩
    rw [← hyy]; exact hfp0
  refine ⟨by linarith, hla, hbPs, hb1', hPlo, hPhi, hM0, hμ, hA'b, hM'b, hf0, fun s hs => ?_⟩
  obtain ⟨hF0, hF2⟩ := hcoldF s hs
  have hs0 : 0 ≤ s := hs.1
  have hP5 : 5 ≤ P := by
    have : (4 : ℝ) ≤ (4 * KN + 2) ^ 2 := by nlinarith
    linarith
  have hζ : 1 + |innerC0 + P * (s - 1)| ≤ 3 * P := by
    have hc := innerC0_bounds
    have h1 : |s - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have h2 : |innerC0 + P * (s - 1)| ≤ 5 / 4 + P := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < P)]
        nlinarith [abs_nonneg (s - 1)]
    linarith
  have hfP : profF K K' ν b s ≤ 2 * P := by
    have : 2 * b * ν ≤ 2 * P := by nlinarith [hν.2]
    linarith
  have hr : profR K K' ν b s ≤ 8 * b / P ^ 2 := by
    show 1 / ν * Real.exp (asmW K K' b ν (mZero K K' b ν) s) * asmF K K' b ν (mZero K K' b ν) s ≤
      8 * b / P ^ 2
    have h1 := hE s hs
    have h2 : asmF K K' b ν (mZero K K' b ν) s ≤ 2 * b * ν := hF2
    have h3 : 0 < asmF K K' b ν (mZero K K' b ν) s := hF0
    calc 1 / ν * Real.exp (asmW K K' b ν (mZero K K' b ν) s) * asmF K K' b ν (mZero K K' b ν) s
        ≤ 1 / ν * (4 / P ^ 2) * (2 * b * ν) := by gcongr
      _ = 8 * b / P ^ 2 := by field_simp; ring
  have hr0 : 0 ≤ profR K K' ν b s := (hRb s hs0).1
  have hrP : profR K K' ν b s ≤ 8 / P := by
    refine hr.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨by rw [abs_of_pos hF0]; exact hfP, by rw [abs_of_nonneg hr0]; exact hrP, ?_, ?_, hE s hs⟩
  · -- the reaction derivative
    have h1 := (hRd s hs0).2
    rw [abs_mul, abs_of_pos hb0] at h1
    have h2 : 10200 * (1 + |innerC0 + Pstar (famA K K' ν b) * (s - 1)|) * profR K K' ν b s ≤
        10200 * (3 * P) * (8 * b / P ^ 2) := by
      apply mul_le_mul (by linarith) hr hr0 (by positivity)
    have h3 : 10200 * (3 * P) * (8 * b / P ^ 2) = b * (244800 / P) := by
      field_simp; ring
    rw [h3] at h2
    have := h1.trans h2
    exact le_of_mul_le_mul_left this hb0
  · -- the fuel derivative
    have h1 := (hFd s hs0).2
    rw [abs_mul, abs_of_pos hb0] at h1
    have h2 : 10000 * (1 + |innerC0 + Pstar (famA K K' ν b) * (s - 1)|) * profF K K' ν b s ≤
        10000 * (3 * P) * (2 * b * ν) := by
      apply mul_le_mul (by linarith) hF2 hF0.le (by positivity)
    have h3 : 10000 * (3 * P) * (2 * b * ν) ≤ b * (60000 * P) := by
      have hPb : 0 ≤ 60000 * P * b := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hν.2 hPb]
    have := h1.trans (h2.trans h3)
    exact le_of_mul_le_mul_left this hb0

end CoreFamily


section CoreSmall

/-- **The smallness on the core**: for fixed `ν < 1` and large `a`,
`e²·250000(1/P + μP) ≤ 1/16` whenever `√a e^{a/2} ≤ P ≤ 4√a e^{a/2}` and
`0 ≤ μ ≤ 12a^{3/2}e^{-a/(2ν)}` (`μP ≤ 48a²e^{-(1/(2ν) - 1/2)a}`). -/
lemma core_small {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ a ≥ A, ∀ P μ : ℝ, Real.sqrt a * Real.exp (a / 2) ≤ P →
      P ≤ 4 * Real.sqrt a * Real.exp (a / 2) → 0 ≤ μ →
      μ ≤ 12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν))) →
      Real.exp 2 * 250000 * (1 / P + μ * P) ≤ 1 / 16 := by
  have hν0 : 0 < ν := by linarith
  set κ := 1 / (2 * ν) - 1 / 2 with hκ
  have hκ0 : 0 < κ := by
    rw [hκ, sub_pos, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  set δ₀ := 1 / (32 * (Real.exp 2 * 250000)) with hδ₀
  have hδ0 : 0 < δ₀ := by positivity
  refine ⟨max 1 (max (2 / δ₀) (288 / (κ ^ 3 * δ₀))), le_max_left _ _, fun a ha P μ hPl hPu hμ0 hμ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ha
  obtain ⟨ha1, ha2, ha3⟩ := ha
  have ha0 : 0 < a := by linarith
  have hsa : 1 ≤ Real.sqrt a := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPl
  -- `1/P ≤ δ₀`
  have h1 : 1 / P ≤ δ₀ := by
    have he : a / 2 + 1 ≤ Real.exp (a / 2) := by linarith [Real.add_one_le_exp (a / 2)]
    have hPa : a / 2 + 1 ≤ P := by nlinarith
    rw [div_le_iff₀ hP0]
    have : 2 / δ₀ ≤ a := ha2
    rw [div_le_iff₀ hδ0] at this
    nlinarith
  -- `μP ≤ δ₀`
  have h2 : μ * P ≤ δ₀ := by
    have hμP : μ * P ≤ 48 * a ^ 2 * Real.exp (-(κ * a)) := by
      calc μ * P ≤ (12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν)))) *
            (4 * Real.sqrt a * Real.exp (a / 2)) := mul_le_mul hμ hPu hP0.le (by positivity)
        _ = 48 * a * (Real.sqrt a * Real.sqrt a) * (Real.exp (-(a / (2 * ν))) *
            Real.exp (a / 2)) := by ring
        _ = 48 * a ^ 2 * Real.exp (-(κ * a)) := by
            rw [hsq, ← Real.exp_add, hκ]; congr 1 <;> ring
    have hexp : (κ * a) ^ 3 / 6 ≤ Real.exp (κ * a) := by
      have := Real.pow_div_factorial_le_exp (κ * a) (by positivity) 3
      simpa [Nat.factorial] using this
    have hE : Real.exp (-(κ * a)) ≤ 6 / (κ * a) ^ 3 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h3 : 48 * a ^ 2 * Real.exp (-(κ * a)) ≤ 288 / (κ ^ 3 * a) := by
      calc 48 * a ^ 2 * Real.exp (-(κ * a)) ≤ 48 * a ^ 2 * (6 / (κ * a) ^ 3) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ = 288 / (κ ^ 3 * a) := by field_simp; ring
    have h4 : 288 / (κ ^ 3 * a) ≤ δ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have : 288 / (κ ^ 3 * δ₀) ≤ a := ha3
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    linarith
  have : Real.exp 2 * 250000 * (1 / P + μ * P) ≤ Real.exp 2 * 250000 * (2 * δ₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e : Real.exp 2 * 250000 * (2 * δ₀) = 1 / 16 := by rw [hδ₀]; field_simp; ring
  linarith

end CoreSmall


section CoreTheorem

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **The parameter derivative of the fuel gradient on the core** for the constructed family:
for all large `b` and `0 ≤ t ≤ 1/2` with `a(b)t² ≤ 2`, `|∂_βf'(b, t)| ≤ t/16`. -/
theorem core_dfprime_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ b ≥ β₁, ∀ t, 0 ≤ t → t ≤ 1 / 2 → famA K K' ν b * t ^ 2 ≤ 2 →
      |deriv (fun β => asmF' K K' β ν (mZero K K' β ν) t) b| ≤ t / 16 ∧
      |asmF' K K' b ν (mZero K K' b ν) t| ≤ t / 16 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨βC, hC⟩ := core_facts hF
  obtain ⟨βP, -, hP⟩ := fam_point hF
  obtain ⟨βf, -, hf'd⟩ := flux_f_param_deriv hF
  obtain ⟨A, hA1, hsmall⟩ := core_small hν1 hν2
  refine ⟨max (max βC βP) (max βf (Real.exp A)), fun b hb t ht0 ht1 hat => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hb
  obtain ⟨⟨hbC, hbP⟩, hbf, hbA⟩ := hb
  obtain ⟨ha400, hlog, -, hb1, hPlo, hPhi, hM0, hμ, hA', hM', -, hcore⟩ := hC b hbC ν hνI
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hflux⟩ := hP b hbP ν hνI
  set a := famA K K' ν b with hadef
  set P := Pstar a with hPdef
  set μ := famMu K K' ν b with hμdef
  have ha0 : 0 ≤ a := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPlo
  have haA : A ≤ a := by
    have : Real.log (Real.exp A) ≤ Real.log b := Real.log_le_log (Real.exp_pos _) hbA
    rw [Real.log_exp] at this; linarith
  have hK := hsmall a haA P μ hPlo hPhi hM0.le hμ
  -- the core bounds on `[0, t]`
  have hsub : ∀ s ∈ Icc (0 : ℝ) t, s ∈ Icc (0 : ℝ) (1 / 2) := fun s hs => ⟨hs.1, hs.2.trans ht1⟩
  have hr : ∀ s ∈ Icc (0 : ℝ) t, |profR K K' ν b s| ≤ 8 / P := fun s hs => (hcore s (hsub s hs)).2.1
  have hf : ∀ s ∈ Icc (0 : ℝ) t, |profF K K' ν b s| ≤ 2 * P := fun s hs => (hcore s (hsub s hs)).1
  have hrd : ∀ s ∈ Icc (0 : ℝ) t, |deriv (fun β => profR K K' ν β s) b| ≤ 244800 / P :=
    fun s hs => (hcore s (hsub s hs)).2.2.1
  have hfd : ∀ s ∈ Icc (0 : ℝ) t, |deriv (fun β => profF K K' ν β s) b| ≤ 60000 * P :=
    fun s hs => (hcore s (hsub s hs)).2.2.2.1
  have hμa : |μ| ≤ μ := le_of_eq (abs_of_pos hM0)
  have hf't := core_fprime_le (f' := fun s => asmF' K K' b ν (mZero K K' b ν) s)
    (r := profR K K' ν b) (f := profF K K' ν b) hν1 ha0 ht0 hat (hflux t ht0) hr hf hμa
    (by positivity) (by positivity) hM0.le
  have hderiv := (hf'd b hbf ν hνI t ht0).deriv
  have hd := core_dfprime_le (f' := fun s => asmF' K K' b ν (mZero K K' b ν) s)
    (r := profR K K' ν b) (f := profF K K' ν b) (rd := fun s => deriv (fun β => profR K K' ν β s) b)
    (fd := fun s => deriv (fun β => profF K K' ν β s) b) (a' := deriv (famA K K' ν) b)
    (μ' := deriv (famMu K K' ν) b) (m' := 5 * μ) (R' := 244800 / P) (F' := 60000 * P)
    hν1 hν2.le ha0 ht0 (by linarith) hat hf't hr hrd hf hfd hμa hM' hA'
    (by positivity) (by positivity) (by positivity) (by positivity) hM0.le (by positivity)
  have hKb : Real.exp 2 * (8 / P + 2 * μ * (2 * P)) + Real.exp 2 * (8 / P + 2 * μ * (2 * P) +
      244800 / P + 2 * (5 * μ * (2 * P) + μ * (60000 * P))) ≤ 1 / 16 := by
    have e : Real.exp 2 * (8 / P + 2 * μ * (2 * P)) + Real.exp 2 * (8 / P + 2 * μ * (2 * P) +
        244800 / P + 2 * (5 * μ * (2 * P) + μ * (60000 * P))) =
        Real.exp 2 * (244816 * (1 / P) + 120028 * (μ * P)) := by ring
    rw [e]
    have h1 : Real.exp 2 * (244816 * (1 / P) + 120028 * (μ * P)) ≤
        Real.exp 2 * 250000 * (1 / P + μ * P) := by
      have : 0 ≤ 1 / P := by positivity
      have : 0 ≤ μ * P := by positivity
      nlinarith [Real.exp_pos 2]
    linarith
  constructor
  · rw [hderiv]
    refine hd.trans ?_
    have := mul_le_mul_of_nonneg_left hKb ht0
    linarith
  · refine hf't.trans ?_
    have h1 : 8 / P + μ * (2 * P) / ν ≤ 8 / P + 2 * μ * (2 * P) := by
      have : μ * (2 * P) / ν ≤ 2 * μ * (2 * P) := by
        rw [div_le_iff₀ hν0]; nlinarith [mul_pos hM0 hP0]
      linarith
    have h2 : Real.exp 2 * (8 / P + μ * (2 * P) / ν) ≤ 1 / 16 := by
      have : 0 ≤ Real.exp 2 * (8 / P + 2 * μ * (2 * P) +
          244800 / P + 2 * (5 * μ * (2 * P) + μ * (60000 * P))) := by positivity
      nlinarith [Real.exp_pos 2]
    have := mul_le_mul_of_nonneg_left h2 ht0
    nlinarith

set_option maxHeartbeats 16000000 in
/-- **The fuel component of `G` on the core**: for all large `β₀` and `0 ≤ x ≤ 1/√a`,
`|G_u(x) - β₀ν| ≤ β₀ν/2`, where `G_u = β₀∂_βf - (β₀a'/(2a))xf'`. -/
theorem ampv4_G_core (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ x ∈ Icc (0 : ℝ) (1 / Real.sqrt (famA K K' ν β₀)),
      |β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
          β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
            -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) - β₀ * ν| ≤ (β₀ + 1) * x ^ 2 / 16 ∧
      |β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
          β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
            -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) - β₀ * ν| ≤ β₀ * ν / 2 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨βC, hC⟩ := core_facts hF
  obtain ⟨βP, -, hP⟩ := fam_point hF
  obtain ⟨βS, hSt⟩ := steady_profile_family hF
  obtain ⟨βD, hD⟩ := core_dfprime_family hF hν1 hν2
  obtain ⟨βf, -, hf'd⟩ := flux_f_param_deriv hF
  set βs := max (max βC βP) (max βS (max βD βf)) with hβs
  refine ⟨βs + 2, fun β₀ hβ₀ x hx => ?_⟩
  have hge : ∀ b, βs ≤ b → βC ≤ b ∧ βP ≤ b ∧ βS ≤ b ∧ βD ≤ b ∧ βf ≤ b := by
    intro b hb
    simp only [hβs, max_le_iff] at hb
    exact ⟨hb.1.1, hb.1.2, hb.2.1, hb.2.2.1, hb.2.2.2⟩
  have hball : ∀ b ∈ ball β₀ 1, βs ≤ b := by
    intro b hb
    rw [mem_ball, Real.dist_eq, abs_lt] at hb
    linarith
  have hb₀ : β₀ ∈ ball β₀ 1 := mem_ball_self one_pos
  obtain ⟨hgC, hgP, hgS, hgD, hgf⟩ := hge β₀ (hball β₀ hb₀)
  obtain ⟨ha400, -, -, hβ1, -, -, -, -, -, -, -, -⟩ := hC β₀ hgC ν hνI
  obtain ⟨-, -, -, hAl, hAu, -, -, -, -, -, hFd, -⟩ := hP β₀ hgP ν hνI
  set a₀ := famA K K' ν β₀ with ha₀def
  have ha₀0 : 0 < a₀ := by linarith
  have hsa : 20 ≤ Real.sqrt a₀ := by
    rw [show (20 : ℝ) = Real.sqrt (20 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hx0 : 0 ≤ x := hx.1
  have hxX : x ≤ 1 / Real.sqrt a₀ := hx.2
  have hx1 : x ≤ 1 / 20 := hxX.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hax : a₀ * x ^ 2 ≤ 1 := by
    have h1 : x * Real.sqrt a₀ ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hxX; linarith
    have h2 : (x * Real.sqrt a₀) ^ 2 ≤ 1 := by
      have : 0 ≤ x * Real.sqrt a₀ := by positivity
      nlinarith
    rw [mul_pow, Real.sq_sqrt ha₀0.le] at h2
    linarith
  -- `a(b) ≤ a₀ + 1` on the ball
  have haball : ∀ b ∈ ball β₀ 1, famA K K' ν b ≤ a₀ + 1 := by
    intro b hb
    have h := sub_le_of_deriv_le (g := famA K K' ν) (gd := deriv (famA K K' ν)) (B := 1) one_pos
      (fun b' hb' => (hP b' (hge b' (hball b' hb')).2.1 ν hνI).2.2.1)
      (fun b' hb' => by
        obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hC b' (hge b' (hball b' hb')).1 ν hνI
        exact h9) hb
    rw [mem_ball, Real.dist_eq] at hb
    have := (abs_le.mp h).2
    nlinarith
  have hfam0 : ∀ b ∈ ball β₀ 1, 0 ≤ famA K K' ν b := fun b hb => by
    obtain ⟨h1, -⟩ := hC b (hge b (hball b hb)).1 ν hνI
    linarith
  have hcoreb : ∀ b ∈ ball β₀ 1, ∀ t ∈ Icc (0 : ℝ) x, famA K K' ν b * t ^ 2 ≤ 2 := by
    intro b hb t ht
    have h1 := haball b hb
    have h2 : t ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    have h3 := hfam0 b hb
    have h4 : famA K K' ν b * t ^ 2 ≤ (a₀ + 1) * x ^ 2 :=
      mul_le_mul h1 h2 (sq_nonneg _) (by linarith)
    have h5 : x ^ 2 ≤ 1 := by nlinarith
    nlinarith
  -- the gradient difference on the ball
  have hgrad : ∀ b ∈ ball β₀ 1, ∀ t ∈ Icc (0 : ℝ) x,
      |asmF' K K' b ν (mZero K K' b ν) t - asmF' K K' β₀ ν (mZero K K' β₀ ν) t| ≤
        x / 16 * |b - β₀| := by
    intro b hb t ht
    have hbound : ∀ b' ∈ ball β₀ 1,
        |deriv (fun β => asmF' K K' β ν (mZero K K' β ν) t) b'| ≤ x / 16 := by
      intro b' hb'
      have := (hD b' (hge b' (hball b' hb')).2.2.2.1 t ht.1 (by linarith [ht.2])
        (hcoreb b' hb' t ht)).1
      linarith [ht.2]
    have hderiv : ∀ b' ∈ ball β₀ 1, HasDerivAt (fun β => asmF' K K' β ν (mZero K K' β ν) t)
        (deriv (fun β => asmF' K K' β ν (mZero K K' β ν) t) b') b' := fun b' hb' =>
      (hf'd b' (hge b' (hball b' hb')).2.2.2.2 ν hνI t ht.1).differentiableAt.hasDerivAt
    exact sub_le_of_deriv_le (g := fun β => asmF' K K' β ν (mZero K K' β ν) t) one_pos hderiv
      hbound hb
  -- `f(b, x) - f(b, 0) = ∫_0^x f'(b, t)dt`
  have hint : ∀ b ∈ ball β₀ 1, IntervalIntegrable (fun t => asmF' K K' b ν (mZero K K' b ν) t)
      volume 0 x := by
    intro b hb
    have hSb := hSt b (hge b (hball b hb)).2.2.1 ν hνI
    exact (hSb.continuousOn_f'.mono (by rw [uIcc_of_le hx0]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hftc : ∀ b ∈ ball β₀ 1, asmF K K' b ν (mZero K K' b ν) x -
      asmF K K' b ν (mZero K K' b ν) 0 = ∫ t in (0 : ℝ)..x, asmF' K K' b ν (mZero K K' b ν) t := by
    intro b hb
    have hSb := hSt b (hge b (hball b hb)).2.2.1 ν hνI
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hSb.hasDerivAt_f ?_)
      (hint b hb)).symm
    rw [uIcc_of_le hx0] at ht; exact ht.1
  have hlip : ∀ b ∈ ball β₀ 1, ‖(asmF K K' b ν (mZero K K' b ν) x - asmF K K' b ν (mZero K K' b ν) 0) -
      (asmF K K' β₀ ν (mZero K K' β₀ ν) x - asmF K K' β₀ ν (mZero K K' β₀ ν) 0)‖ ≤
      x ^ 2 / 16 * ‖b - β₀‖ := by
    intro b hb
    rw [hftc b hb, hftc β₀ hb₀, ← intervalIntegral.integral_sub (hint b hb) (hint β₀ hb₀)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
      (C := x / 16 * |b - β₀|) (f := fun t => asmF' K K' b ν (mZero K K' b ν) t -
        asmF' K K' β₀ ν (mZero K K' β₀ ν) t) (fun t ht => by
        rw [uIoc_of_le hx0] at ht
        rw [Real.norm_eq_abs]; exact hgrad b hb t ⟨ht.1.le, ht.2⟩)
    rw [sub_zero, abs_of_nonneg hx0] at h
    rw [Real.norm_eq_abs (b - β₀)]
    calc _ ≤ x / 16 * |b - β₀| * x := h
      _ = x ^ 2 / 16 * |b - β₀| := by ring
  -- the derivative at `β₀`
  have hdx := (hFd x hx0).1
  have hd0 := (hFd 0 le_rfl).1
  have hh : HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) x - asmF K K' β ν (mZero K K' β ν) 0)
      (deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ -
        deriv (fun β => asmF K K' β ν (mZero K K' β ν) 0) β₀) β₀ := hdx.sub hd0
  have hle := hh.le_of_lip' (by positivity)
    (Filter.mem_of_superset (Metric.ball_mem_nhds β₀ one_pos) fun b hb => hlip b hb)
  have h0 : deriv (fun β => asmF K K' β ν (mZero K K' β ν) 0) β₀ = ν := by
    have heq : (fun β => asmF K K' β ν (mZero K K' β ν) 0) =ᶠ[𝓝 β₀] fun β => β * ν := by
      filter_upwards [Metric.ball_mem_nhds β₀ one_pos] with b hb
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hf0, -⟩ := hC b (hge b (hball b hb)).1 ν hνI
      exact hf0
    rw [heq.deriv_eq]
    have : HasDerivAt (fun β : ℝ => β * ν) (1 * ν) β₀ := (hasDerivAt_id β₀).mul_const ν
    rw [this.deriv, one_mul]
  rw [h0, Real.norm_eq_abs] at hle
  -- the gradient at `β₀`
  have hf'x := (hD β₀ hgD x hx0 (by linarith) (by nlinarith)).2
  -- the coefficient `c = β₀a'/(2a)`
  have hc0 : 0 ≤ β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) := by
    apply div_nonneg (by linarith) (by positivity)
  have hc1 : β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hβν : 1 / 2 ≤ β₀ * ν := by nlinarith
  have hmain : |β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
      β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) * -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) -
      β₀ * ν| ≤ β₀ * (x ^ 2 / 16) + 1 * (x * (x / 16)) := by
    calc |β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
          β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) * -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) -
          β₀ * ν|
        = |β₀ * (deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ - ν) +
            β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) * -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)| := by
          congr 1; ring
      _ ≤ β₀ * (x ^ 2 / 16) + 1 * (x * (x / 16)) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < β₀)]
            exact mul_le_mul_of_nonneg_left hle (by linarith)
          · rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hx0]
            exact mul_le_mul hc1 (mul_le_mul_of_nonneg_left hf'x hx0) (by positivity) zero_le_one
  refine ⟨hmain.trans (le_of_eq (by ring)), hmain.trans ?_⟩
  have hx2 : x ^ 2 ≤ 1 / 400 := by nlinarith
  nlinarith

end CoreTheorem


section GLower

variable {K K' : ℝ → ℝ → ℝ}

/-- **An `L²(m)` lower bound from a lower bound on `[0, X]`**: if `|g| ≥ L` on `(0, X]` with
`aX² ≤ 1`, then `‖g‖ ≥ L√(Xe^{-1/2})`. -/
lemma lp_norm_ge_of_core {a X L : ℝ} (ha : 0 < a) (hX : 0 ≤ X) (haX : a * X ^ 2 ≤ 1) (hL : 0 ≤ L)
    {g : ℝ → ℝ} (hg : MemLp (fun x => ((g x : ℝ) : ℂ)) 2 (ouMeasure a))
    (hgL : ∀ x ∈ Ioc (0 : ℝ) X, L ≤ |g x|) :
    L * Real.sqrt (X * Real.exp (-(1 / 2))) ≤ ‖hg.toLp _‖ := by
  rw [norm_toLp_eq_sqrt]
  have hint : Integrable (fun x => ‖((g x : ℝ) : ℂ)‖ ^ 2) (ouMeasure a) := by
    have := hg.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.rpow_two] using this
  have hI : IntegrableOn (fun x => ouW a x * ‖((g x : ℝ) : ℂ)‖ ^ 2) (Ioi 0) :=
    integrableOn_ouW_mul ha hint
  rw [integral_ouMeasure_real a (fun x => ‖((g x : ℝ) : ℂ)‖ ^ 2)]
  have h1 : ∫ x in Ioc (0 : ℝ) X, ouW a x * ‖((g x : ℝ) : ℂ)‖ ^ 2 ≤
      ∫ x in Ioi (0 : ℝ), ouW a x * ‖((g x : ℝ) : ℂ)‖ ^ 2 :=
    setIntegral_mono_set hI (ae_of_all _ fun x => mul_nonneg (ouW_pos _ _).le (sq_nonneg _))
      (ae_of_all _ fun x hx => hx.1)
  have h2 : ∫ x in Ioc (0 : ℝ) X, Real.exp (-(1 / 2)) * L ^ 2 ≤
      ∫ x in Ioc (0 : ℝ) X, ouW a x * ‖((g x : ℝ) : ℂ)‖ ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hI.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc (fun x hx => ?_)
    have hw : Real.exp (-(1 / 2)) ≤ ouW a x := by
      unfold ouW
      apply Real.exp_le_exp.mpr
      have : a * x ^ 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx.1.le hx.2 2) ha.le) haX
      linarith
    have hn : L ^ 2 ≤ ‖((g x : ℝ) : ℂ)‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ hL (hgL x hx) 2
    exact mul_le_mul hw hn (by positivity) (ouW_pos _ _).le
  have h3 : ∫ x in Ioc (0 : ℝ) X, Real.exp (-(1 / 2)) * L ^ 2 = X * Real.exp (-(1 / 2)) * L ^ 2 := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hX, sub_zero, smul_eq_mul]; ring
  have h4 : X * Real.exp (-(1 / 2)) * L ^ 2 ≤ ∫ x in Ioi (0 : ℝ), ouW a x * ‖((g x : ℝ) : ℂ)‖ ^ 2 := by
    linarith
  calc L * Real.sqrt (X * Real.exp (-(1 / 2))) = Real.sqrt (L ^ 2 * (X * Real.exp (-(1 / 2)))) := by
        rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith)

set_option maxHeartbeats 8000000 in
/-- **Lemma `ampv4:family`, the lower bound** `‖G‖_{X²} ≥ cβa^{-1/4}` for the constructed family:
for all large `β₀`, the family column `G` of `ampv4_family_G` has
`‖G‖ ≥ (β₀ν/2)√(e^{-1/2}/√a)`. -/
theorem ampv4_family_G_lower (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁,
      ∃ (ha : 0 < famA K K' ν β₀)
        (hS : SteadyProfile (famA K K' ν β₀) (famMu K K' ν β₀) ν
          (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν))
          (asmW K K' β₀ ν (mZero K K' β₀ ν)) (asmW' K K' β₀ ν (mZero K K' β₀ ν))),
        3 ≤ famA K K' ν β₀ ∧ 0 < famMu K K' ν β₀ ∧
        |β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / famA K K' ν β₀ -
          deriv (famMu K K' ν) β₀)| ≤ 6 * famMu K K' ν β₀ ∧
        ∀ P : CoupledProfile, P.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
          (∀ x, P.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
            asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
          P.μ = famMu K K' ν β₀ →
          ∃ (hfd : MemLp (fun x => ((deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ : ℝ) :
              ℂ)) 2 (ouMeasure (famA K K' ν β₀)))
            (hwd : MemLp (fun x => ((deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ : ℝ) :
              ℂ)) 2 (ouMeasure (famA K K' ν β₀)))
            (G : (ouDomain ha).prod (ouDomain ha)),
            (G : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) × Lp ℂ 2 (ouMeasure (famA K K' ν β₀))) =
              (β₀ : ℂ) • (hfd.toLp _, hwd.toLp _) +
                ((β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) : ℝ) : ℂ) •
                  (hS.cnFaU.toH ha, hS.cnFaV.toH ha) ∧
            coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                (P.Rm (ν := ν) (by linarith)) G =
              ((β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / famA K K' ν β₀ -
                deriv (famMu K K' ν) β₀) : ℝ) : ℂ) • (hS.cnF.toH ha, 0) ∧
            β₀ * ν / 2 * Real.sqrt (1 / Real.sqrt (famA K K' ν β₀) * Real.exp (-(1 / 2))) ≤
              ‖(G : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) × Lp ℂ 2 (ouMeasure (famA K K' ν β₀)))‖ := by
  obtain ⟨β₁, h1⟩ := ampv4_family_G hF hν1 hν2
  obtain ⟨β₂, h2⟩ := ampv4_G_core hF hν1 hν2
  refine ⟨max (max β₁ β₂) 1, fun β₀ hβ₀ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨hβ₁, hβ₂⟩, hβ1⟩ := hβ₀
  obtain ⟨ha, hS, ha3, hM0, hγ, hcol⟩ := h1 β₀ hβ₁
  refine ⟨ha, hS, ha3, hM0, hγ, fun P hPE hPF hPμ => ?_⟩
  obtain ⟨hfd, hwd, G, hGeq, hLG⟩ := hcol P hPE hPF hPμ
  refine ⟨hfd, hwd, G, hGeq, hLG, ?_⟩
  set a := famA K K' ν β₀ with hadef
  set c := β₀ * deriv (famA K K' ν) β₀ / (2 * a) with hcdef
  -- the fuel component as a function
  set g : ℝ → ℝ := fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
    c * -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) with hgdef
  have hg : MemLp (fun x => ((g x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have := (hfd.const_mul (β₀ : ℂ)).add ((memLp_complex (hS.cnFaU.memLp0 ha)).const_mul (c : ℂ))
    refine this.congr_norm ?_ (ae_of_all _ fun x => ?_)
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((hfd.aestronglyMeasurable.re.const_mul β₀).add
          ((aestronglyMeasurable_ouMeasure_of_continuousOn hS.cnFaU.cont0).const_mul c)
          |>.congr (ae_of_all _ fun x => by simp [hgdef]))
    · simp only [Pi.add_apply, hgdef]
      push_cast; ring_nf
  have hG1 : (G : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 = hg.toLp _ := by
    rw [hGeq]
    simp only [Prod.fst_add, Prod.smul_fst]
    apply Lp.ext
    filter_upwards [hg.coeFn_toLp,
      Lp.coeFn_add ((β₀ : ℂ) • hfd.toLp _) ((c : ℂ) • hS.cnFaU.toH ha),
      Lp.coeFn_smul (β₀ : ℂ) (hfd.toLp _), Lp.coeFn_smul (c : ℂ) (hS.cnFaU.toH ha),
      hfd.coeFn_toLp, (memLp_complex (hS.cnFaU.memLp0 ha)).coeFn_toLp] with x e1 e2 e3 e4 e5 e6
    rw [e1, e2, Pi.add_apply, e3, e4, Pi.smul_apply, Pi.smul_apply, e5]
    have e6' : ((hS.cnFaU.toH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
        ((-(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) : ℝ) : ℂ) := e6
    rw [e6', smul_eq_mul, smul_eq_mul]
    simp only [hgdef]
    push_cast; ring
  have hX : 0 ≤ 1 / Real.sqrt a := by positivity
  have haX : a * (1 / Real.sqrt a) ^ 2 ≤ 1 := by
    rw [div_pow, Real.sq_sqrt ha.le, one_pow, mul_one_div, div_self ha.ne']
  have hν0 : 0 < ν := by linarith
  have hlow := lp_norm_ge_of_core ha hX haX (L := β₀ * ν / 2) (by positivity) hg (fun x hx => by
    have h := (h2 β₀ hβ₂ x ⟨hx.1.le, hx.2⟩).2
    have : β₀ * ν / 2 ≤ g x := by
      simp only [hgdef]
      have := (abs_le.mp h).1
      linarith
    exact this.trans (le_abs_self _))
  calc β₀ * ν / 2 * Real.sqrt (1 / Real.sqrt a * Real.exp (-(1 / 2))) ≤ ‖hg.toLp _‖ := hlow
    _ = ‖(G : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1‖ := by rw [hG1]
    _ ≤ ‖(G : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ := norm_fst_le _

end GLower

end ThermoBlowup
