/-
Copyright (c) 2026. All rights reserved.

# Lemma `centralprojv4:profile`, the "in particular" assertions, for the constructed family

`gauss_close_family` and `reaction_mass_family` (`GaussCloseFamily.lean`) prove the two displays of
Lemma `centralprojv4:profile`. Here the "in particular" assertions are added: with `F = f/(βν)`,
`‖F‖²_X ≍ a^{-1/2}` (between half and twice `∫_0^∞ e^{-ax²/2} = √(π/(2a))`), and the residue
factors as `P_f = Fℓ_f` with `‖ℓ_f‖_{X*} ≤ C(1 + a)`.

The lower bound uses `2|F - 1| ≤ 4(F - 1)² + 1/4` and `‖F - 1‖²_X ≤ C²a¹⁶/P_* ≤ √(π/(2a))/16`
for large `β` (`P_* ≥ e^{a/2}`, `a ≥ log β`); the factorization uses `‖ℓ_f‖ ≤ ‖P_f‖/‖F‖` and the
uniform residue bound `‖P_f‖ ≤ √(12N)`.
-/
import ThermoBlowup.GaussCloseFamily
import ThermoBlowup.FuelResidue
import ThermoBlowup.ExtTails
import ThermoBlowup.PocketOuter

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `∫_0^∞ e^{-ax²/2} = √(π/(2a))`. -/
lemma integral_gw_Ioi {a : ℝ} (ha : 0 < a) : ∫ x in Ioi (0 : ℝ), gw a x = √(π / (2 * a)) := by
  have h := integral_gaussian_Ioi (a / 2)
  have e : (fun x => gw a x) = fun x => exp (-(a / 2) * x ^ 2) := by
    funext x; unfold gw; ring_nf
  rw [e, h]
  have hx : π / (a / 2) = π / (2 * a) * 2 ^ 2 := by field_simp
  rw [hx, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring

/-- `I/2 ≤ ∫F²m ≤ 2I` from `∫(F - 1)²m ≤ I/16` (`I = ∫m`, `m ≥ 0`). -/
lemma sq_integral_bounds {m F : ℝ → ℝ} (hm0 : ∀ x, 0 ≤ m x) (hmi : IntegrableOn m (Ioi 0))
    (hFm : AEStronglyMeasurable F (volume.restrict (Ioi 0)))
    (hD : IntegrableOn (fun x => (F x - 1) ^ 2 * m x) (Ioi 0))
    (hsmall : ∫ x in Ioi 0, (F x - 1) ^ 2 * m x ≤ (∫ x in Ioi 0, m x) / 16) :
    IntegrableOn (fun x => F x ^ 2 * m x) (Ioi 0) ∧
    (∫ x in Ioi 0, m x) / 2 ≤ ∫ x in Ioi 0, F x ^ 2 * m x ∧
    ∫ x in Ioi 0, F x ^ 2 * m x ≤ 2 * ∫ x in Ioi 0, m x := by
  set I := ∫ x in Ioi 0, m x with hI
  set D := ∫ x in Ioi 0, (F x - 1) ^ 2 * m x with hDdef
  have hD0 : 0 ≤ D := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (sq_nonneg _) (hm0 x)
  have hpt : ∀ x, |F x - 1| * m x ≤ 2 * ((F x - 1) ^ 2 * m x) + 1 / 8 * m x := by
    intro x
    have h := hm0 x
    have h2 : |F x - 1| ≤ 2 * (F x - 1) ^ 2 + 1 / 8 := by
      nlinarith [abs_nonneg (F x - 1), sq_abs (F x - 1), sq_nonneg (|F x - 1| - 1 / 4)]
    nlinarith
  have hlinm : AEStronglyMeasurable (fun x => (F x - 1) * m x) (volume.restrict (Ioi 0)) :=
    (hFm.sub aestronglyMeasurable_const).mul hmi.aestronglyMeasurable
  have hbd : IntegrableOn (fun x => 2 * ((F x - 1) ^ 2 * m x) + 1 / 8 * m x) (Ioi 0) :=
    (hD.const_mul 2).add (hmi.const_mul (1 / 8))
  have hlin : IntegrableOn (fun x => (F x - 1) * m x) (Ioi 0) := by
    refine Integrable.mono' hbd hlinm (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm0 x)]
    exact hpt x
  have habs : IntegrableOn (fun x => |F x - 1| * m x) (Ioi 0) := by
    refine hlin.abs.congr (ae_of_all _ fun x => ?_)
    show |(F x - 1) * m x| = |F x - 1| * m x
    rw [abs_mul, abs_of_nonneg (hm0 x)]
  have e : (fun x => F x ^ 2 * m x) =
      fun x => (F x - 1) ^ 2 * m x + 2 * ((F x - 1) * m x) + m x := by
    funext x; ring
  have hsq : IntegrableOn (fun x => F x ^ 2 * m x) (Ioi 0) := by
    rw [e]; exact (hD.add (hlin.const_mul 2)).add hmi
  have hsplit : ∫ x in Ioi 0, F x ^ 2 * m x = D + 2 * (∫ x in Ioi 0, (F x - 1) * m x) + I := by
    have h1 : IntegrableOn (fun x => (F x - 1) ^ 2 * m x + 2 * ((F x - 1) * m x)) (Ioi 0) :=
      hD.add (hlin.const_mul 2)
    have h2 := integral_add h1 hmi
    have h3 := integral_add hD (hlin.const_mul 2)
    have h4 := integral_const_mul (μ := volume.restrict (Ioi 0)) (2 : ℝ)
      (fun x => (F x - 1) * m x)
    rw [e, h2, h3, h4]
  have hL : |∫ x in Ioi 0, (F x - 1) * m x| ≤ ∫ x in Ioi 0, |F x - 1| * m x := by
    have h := norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0))
      (fun x => (F x - 1) * m x)
    rw [Real.norm_eq_abs] at h
    refine h.trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    show ‖(F x - 1) * m x‖ = |F x - 1| * m x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm0 x)]
  have hL2 : ∫ x in Ioi 0, |F x - 1| * m x ≤ 2 * D + I / 8 := by
    have h := setIntegral_mono_on habs hbd measurableSet_Ioi fun x _ => hpt x
    have h2 := integral_add (hD.const_mul 2) (hmi.const_mul (1 / 8))
    have h3 := integral_const_mul (μ := volume.restrict (Ioi 0)) (2 : ℝ)
      (fun x => (F x - 1) ^ 2 * m x)
    have h4 := integral_const_mul (μ := volume.restrict (Ioi 0)) (1 / 8 : ℝ) m
    rw [h2, h3, h4] at h
    linarith
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun x _ => hm0 x
  have hab := abs_le.mp (hL.trans hL2)
  refine ⟨hsq, ?_, ?_⟩
  · rw [hsplit]; linarith
  · rw [hsplit]; linarith

/-- `p/√S ≤ c(1 + a)` from `p ≤ c` and `S ≥ 1/(2a)`. -/
lemma div_sqrt_le_of_ge {S a p c : ℝ} (hS0 : 0 < S) (ha0 : 0 < a) (hSa : 1 / (2 * a) ≤ S)
    (hc : 0 ≤ c) (hp : p ≤ c) : p / √S ≤ c * (1 + a) := by
  have hsS : 0 < √S := Real.sqrt_pos.mpr hS0
  have hinv : 1 ≤ √S * (1 + a) := by
    have h1 : 1 ≤ S * (1 + a) ^ 2 := by
      have h2 : 2 * a ≤ (1 + a) ^ 2 := by nlinarith [sq_nonneg a]
      calc (1 : ℝ) = 1 / (2 * a) * (2 * a) := by field_simp
        _ ≤ S * (1 + a) ^ 2 := mul_le_mul hSa h2 (by positivity) hS0.le
    have h3 : S * (1 + a) ^ 2 = (√S * (1 + a)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS0.le]
    rw [h3] at h1
    have h4 : 0 ≤ √S * (1 + a) := by positivity
    have h5 := (one_le_sq_iff_one_le_abs _).mp h1
    rwa [abs_of_nonneg h4] at h5
  rw [div_le_iff₀ hsS]
  calc p ≤ c := hp
    _ ≤ c * (√S * (1 + a)) := le_mul_of_one_le_right hc hinv
    _ = c * (1 + a) * √S := by ring

/-- **Lemma `centralprojv4:profile`, the "in particular" assertions, for the constructed family.**
For all large `β`, uniformly in `ν ∈ [1/2, 1]`, with `F = f/(βν)` at the matching zero:
`√(π/(2a))/2 ≤ ‖F‖²_X ≤ 2√(π/(2a))` (so `‖F‖_X ≍ a^{-1/4}`), and the residue factors as
`P_f = Fℓ_f` with `‖ℓ_f‖_{X*} ≤ C(1 + a)`. -/
theorem centralprojv4_profile_particular (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      √(π / (2 * (mZero K K' β ν).2.2.2.1)) / 2 ≤
        ∫ x in Ioi 0, (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 *
          gw (mZero K K' β ν).2.2.2.1 x ∧
      ∫ x in Ioi 0, (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 *
          gw (mZero K K' β ν).2.2.2.1 x ≤ 2 * √(π / (2 * (mZero K K' β ν).2.2.2.1)) ∧
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1)
        (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν)))
        (ℓ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ] ℂ),
        (∀ g, commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) g =
          ℓ g • (((β * ν : ℝ) : ℂ)⁻¹ • hcn.toH ha)) ∧
        ‖ℓ‖ ≤ C * (1 + (mZero K K' β ν).2.2.2.1) := by
  obtain ⟨Cg, hCg, β₁, -, hG⟩ := gauss_close_family hF
  obtain ⟨β₂, hU⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  have hδ : (0 : ℝ) < 1 / (16 * Cg ^ 2 + 1) := by positivity
  obtain ⟨A, hAev⟩ := eventually_atTop.mp
    (eventually_pow_mul_exp_le 17 (by norm_num : (0 : ℝ) < 1 / 2) hδ)
  refine ⟨√(12 * resN), Real.sqrt_nonneg _,
    max (max (max β₁ β₂) (max βA βZ)) (exp (max A 400)), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ1, hβ2⟩, hβA, hβZ⟩, hβe⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have Fa := hA β hβA ν hν _ hy hy0
  have hβ0 : 0 < β := Fa.hβ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hβν : 0 < β * ν := mul_pos hβ0 hν0
  -- `a ≥ log β ≥ max A 400`
  have hlogβ : max A 400 ≤ log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  have hla : log β ≤ a := by
    have h1 := (abs_le.mp Fa.haβ).1
    have h2 := Fa.loglog_le
    linarith
  have haA : A ≤ a := by linarith [le_max_left A 400]
  have ha400 : 400 ≤ a := by linarith [le_max_right A 400]
  have ha0 : 0 < a := by linarith
  -- `P_* ≥ e^{a/2}`
  obtain ⟨-, -, hPa⟩ := Pstar_large ha400
  have hP0 : 0 < Pstar a := Pstar_pos ha0
  have hea : exp (a / 2) ≤ Pstar a := by
    have e : exp a = exp (a / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e] at hPa
    nlinarith [exp_pos (a / 2)]
  -- the closeness bound
  obtain ⟨hDi, -, hDb⟩ := hG β hβ1 ν hν
  set D := ∫ x in Ioi 0, (asmF K K' β ν (mZero K K' β ν) x / (β * ν) - 1) ^ 2 * gw a x with hDdef
  set D' := ∫ x in Ioi 0, (asmF' K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 * gw a x
  have hD0 : 0 ≤ D := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hsD : √D ≤ Cg * a ^ 8 / √(Pstar a) := by
    have := Real.sqrt_nonneg D'
    linarith
  have hDle : D ≤ Cg ^ 2 * a ^ 16 / Pstar a := by
    have h1 : √D ^ 2 ≤ (Cg * a ^ 8 / √(Pstar a)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsD 2
    rw [Real.sq_sqrt hD0, div_pow, Real.sq_sqrt hP0.le] at h1
    calc D ≤ (Cg * a ^ 8) ^ 2 / Pstar a := h1
      _ = Cg ^ 2 * a ^ 16 / Pstar a := by ring
  -- `C²a¹⁶/P_* ≤ √(π/(2a))/16`
  have hI : ∫ x in Ioi (0 : ℝ), gw a x = √(π / (2 * a)) := integral_gw_Ioi ha0
  have hIa : 1 / a ≤ √(π / (2 * a)) := by
    rw [show 1 / a = √((1 / a) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hexp := hAev a haA
  have hsmall : D ≤ (∫ x in Ioi (0 : ℝ), gw a x) / 16 := by
    rw [hI]
    have h1 : Cg ^ 2 * a ^ 16 / Pstar a ≤ Cg ^ 2 * a ^ 16 * exp (-(1 / 2 * a)) := by
      rw [div_le_iff₀ hP0]
      have h2 : exp (-(1 / 2 * a)) * Pstar a ≥ 1 := by
        have h3 : exp (-(1 / 2 * a)) * exp (a / 2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
        have h4 := mul_le_mul_of_nonneg_left hea (exp_pos (-(1 / 2 * a))).le
        linarith
      have h5 : 0 ≤ Cg ^ 2 * a ^ 16 := by positivity
      nlinarith
    have h6 : a ^ 17 * exp (-(1 / 2 * a)) * (16 * Cg ^ 2 + 1) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hexp
      linarith
    have h7 : Cg ^ 2 * a ^ 16 * exp (-(1 / 2 * a)) ≤ 1 / a / 16 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have h8 : 0 ≤ Cg ^ 2 * a ^ 17 * exp (-(1 / 2 * a)) := by positivity
      have e : Cg ^ 2 * a ^ 16 * exp (-(1 / 2 * a)) * (a * 16) =
          16 * Cg ^ 2 * (a ^ 17 * exp (-(1 / 2 * a))) := by ring
      rw [e]
      have h9 : 0 ≤ a ^ 17 * exp (-(1 / 2 * a)) := by positivity
      nlinarith
    have h10 : 1 / a / 16 ≤ √(π / (2 * a)) / 16 := by linarith
    linarith
  -- the measurability of `F`
  have hFm : AEStronglyMeasurable (fun x => asmF K K' β ν (mZero K K' β ν) x / (β * ν))
      (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (asmF K K' β ν (mZero K K' β ν)) (Ioi 0) := fun x hx =>
      (Fa.ode x (le_of_lt hx)).1.continuousAt.continuousWithinAt
    exact (hc.div_const (β * ν)).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨hFi, hlo, hhi⟩ := sq_integral_bounds (fun x => (gw_pos a x).le) (integrableOn_gw ha0)
    hFm hDi hsmall
  rw [hI] at hlo hhi
  refine ⟨hlo, hhi, ?_⟩
  -- the factorization of the residue
  obtain ⟨ha, -, -, -, hcn, -, -, hP, -⟩ := hU β hβ2 ν hν
  set Fv := hcn.toH ha with hFv
  set h := nullH ha hν.1 hν.2 hcn with hh
  have hpos : ∀ x, 0 < x → 0 < asmF K K' β ν (mZero K K' β ν) x := fun x hx =>
    Fa.fpos x hx.le
  have hJ := integral_f_sq_pos ha hν.1 hcn hpos
  have hin : inner ℂ h Fv = ((∫ x in Ioi 0, ouW (a / ν) x *
      (asmF K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) x) : ℝ) : ℂ) :=
    inner_nullH_toH ha hν.1 hν.2 hcn
  have hin0 : inner ℂ h Fv ≠ 0 := by
    rw [hin]; exact_mod_cast hJ.ne'
  have hh0 : h ≠ 0 := by
    intro h0; apply hin0; rw [h0, inner_zero_left]
  refine ⟨ha, hcn, (((β * ν : ℝ) : ℂ) * (inner ℂ h Fv)⁻¹) • innerSL ℂ h, fun g => ?_, ?_⟩
  · rw [← hh, ← hFv, commonProj_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
      smul_smul]
    congr 1
    have hβν' : ((β * ν : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβν.ne'
    rw [smul_eq_mul]
    field_simp
  · -- `‖ℓ‖ ≤ βν‖h‖/|⟨h, F⟩| = βν‖P_f‖/‖F‖ ≤ ‖P_f‖/√(I/2)`
    set c : ℂ := ((β * ν : ℝ) : ℂ) * (inner ℂ h Fv)⁻¹ with hc
    have hnℓ : ‖c • innerSL ℂ h‖ = β * ν * ‖h‖ / ‖inner ℂ h Fv‖ := by
      rw [norm_smul, innerSL_apply_norm, hc, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hβν]
      ring
    have hPf : ‖commonProj h Fv‖ = ‖h‖ * ‖Fv‖ / ‖inner ℂ h Fv‖ := norm_commonProj h Fv hh0
    have hinp : 0 < ‖inner ℂ h Fv‖ := norm_pos_iff.mpr hin0
    -- `‖F‖² = (βν)²∫F²m`
    have hFn : ‖Fv‖ ^ 2 = (β * ν) ^ 2 * ∫ x in Ioi 0,
        (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 * gw a x := by
      rw [hFv, norm_toH_sq ha hcn, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      have hw : ouW a x = gw a x := by unfold ouW gw; ring_nf
      rw [hw]
      field_simp
    set S := ∫ x in Ioi 0, (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 * gw a x with hS
    have hS0 : 0 < S := by
      have : 0 < √(π / (2 * a)) := Real.sqrt_pos.mpr (by positivity)
      linarith
    have hFval : ‖Fv‖ = β * ν * √S := by
      have h1 : (β * ν * √S) ^ 2 = ‖Fv‖ ^ 2 := by rw [hFn, mul_pow, Real.sq_sqrt hS0.le]
      have h2 : 0 ≤ β * ν * √S := by positivity
      exact (pow_left_inj₀ (norm_nonneg _) h2 two_ne_zero).mp h1.symm
    -- `‖ℓ‖ = ‖P_f‖/√S`
    have hℓ : ‖c • innerSL ℂ h‖ = ‖commonProj h Fv‖ / √S := by
      rw [hnℓ, hPf, hFval]
      have hsS : 0 < √S := Real.sqrt_pos.mpr hS0
      field_simp
    rw [hℓ]
    -- `1/√S ≤ 1 + a`
    have hSa : 1 / (2 * a) ≤ S := by
      have : 1 / a / 2 ≤ √(π / (2 * a)) / 2 := by linarith
      rw [show 1 / (2 * a) = 1 / a / 2 by ring]; linarith
    exact div_sqrt_le_of_ge hS0 ha0 hSa (Real.sqrt_nonneg _) hP

end ThermoBlowup
