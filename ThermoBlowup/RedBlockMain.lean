/-
Copyright (c) 2026. All rights reserved.

# The block estimate of the low-annulus reduction (`lowv4:reduction`, Steps 4–5)

For continuous `f, h` supported in `J = [-Z, Z]`:
`|⟨f, Š_z h⟩ - ⟨f, S₀h⟩ - c_out(z)⟨v, h⟩⟨f, u⟩| ≤ ε_B‖f‖‖h‖` with an explicit `ε_B`
(`red_block`). The proof transfers to the zone identity (`inner_conjU_schur`, `zone_identity`),
compares the fuel term with the limiting kernel (`fuel_block`, `main_term_bound`), identifies the
rank-one term through the cold Robin conditions and the recessive Green identity
(`fuel_cold_robin`, `thermal_rank_data`, `chatC_lipschitz`), and bounds the cold and hot
remainders (`fuel_norm_le`, `therm_sup_rep`, `therm_sup_deriv`, `far_norm_antitone`).
-/
import ThermoBlowup.RedBlockTerms
import ThermoBlowup.RedThermBlock

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

/-- **The hypotheses of the block estimate** (profile, scales and the local outer facts). -/
structure BlockHyp (a ν μ P c₀ Z δ M Qinf ch εE : ℝ) (z : ℂ) (E F : ℝ → ℝ) : Prop where
  ha : 64 ≤ a
  hM : 1 ≤ M
  haM : 8 * M ≤ a
  hν1 : 1 / 2 ≤ ν
  hν2 : ν < 1
  hμ0 : 0 ≤ μ
  hμ1 : μ ≤ 1
  hzre : -(a / 16) ≤ z.re
  hz : ‖z‖ ≤ M * a
  hP : 1 ≤ P
  hZ : 21 ≤ Z
  hc₀ : |c₀| + 1 ≤ Z
  hZP : 4 * Z ≤ P
  hLP : 8 * (M + a) * Z ≤ P
  hτP : 18 * a * Z ≤ P
  hδ0 : 0 ≤ δ
  hδ : δ ≤ 1 / 4
  hEc : Continuous E
  hE0 : ∀ x, 0 ≤ E x
  hQinf : 0 ≤ Qinf
  hEb : ∀ x, E x ≤ ν * P ^ 2 * Qinf
  hFc : Continuous F
  hF0 : ∀ x, 0 ≤ F x
  hq : ∀ η ∈ Icc (-Z) Z, |E (xof P c₀ η) / (ν * P ^ 2) - innerQ η| ≤ δ * innerQ η
  hw : ∀ η ∈ Icc (-Z) Z, |Real.sqrt (ν⁻¹ * F (xof P c₀ η)) / P - uVec η| ≤ δ * uVec η
  hch : 0 < ch
  hmass : ∀ η ∈ Icc 20 (Z + 1), ch ≤ E (xof P c₀ η) / (ν * P ^ 2)
  hεE : 0 ≤ εE
  hεEa : 2 * Real.exp a * εE ≤ 1
  hcold : ∀ x ∈ Icc 0 (xof P c₀ (-Z)),
    E x ≤ εE * Real.exp (-((4 * M + 5) * a + 13)) / (2 * (1 + M + 2 * a) ^ 2)
  hV : ∀ x ∈ Icc (xof P c₀ (-Z)) 1, serSol ν a 0 (z - a - μ) x ≠ 0 ∧ serSol 1 a 0 (z - a) x ≠ 0 ∧
    ‖evenV ν a (z - a - μ) x‖ ≤ M

namespace BlockHyp

variable {a ν μ P c₀ Z δ M Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}
  (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F)
include B

lemma hP0 : 0 < P := lt_of_lt_of_le one_pos B.hP
lemma hν0 : 0 < ν := by linarith [B.hν1]
lemma ha0 : 0 < a := by linarith [B.ha]

/-- The cold smallness in its plain form `E ≤ ε_E`. -/
lemma hcold_le : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), E x ≤ εE := by
  intro x hx
  refine (B.hcold x hx).trans ?_
  have hM := B.hM
  have ha := B.ha
  have h1 : Real.exp (-((4 * M + 5) * a + 13)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : 1 ≤ 2 * (1 + M + 2 * a) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have := B.hεE
  nlinarith [mul_le_mul_of_nonneg_left h1 this]

end BlockHyp

/-- The fuel-comparison constant per unit `‖h‖` (`fuel_block`). -/
noncomputable def fuelD (a P c₀ Z δ M Qinf ch εE : ℝ) : ℝ :=
  ((Real.sqrt ch)⁻¹ + Real.sqrt (2 * Z + 1)) *
    (2 * (((M + 2 * a) / P + a / P + 2 * Real.exp (-(Z / 2)) + 2 * Real.exp a * εE / P) *
        (6 * (1 + Z) * Real.sqrt Crho)) * ((Real.sqrt ch)⁻¹ + Real.sqrt (21 + Z)) +
      Real.sqrt ((4 * δ ^ 2 + 576 * a ^ 2 / P ^ 2) * (2 * Z) * (6 * (1 + Z) * Real.sqrt Crho) ^ 2 +
        (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 *
          ((3 * Qinf + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
            2916 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3)))))

/-- The fixed constant `C_v = ∫(ϑw)²`. -/
noncomputable def Cvv : ℝ := ∫ x, vVec x ^ 2

/-- **The block error with general rank-one data** `ε_B`: `L₁` bounds `|ĉ(x_c) - c_out|` and
`C_c` bounds `|c_out|`. -/
noncomputable def blockErrG (a P c₀ Z δ M Qinf ch εE L₁ Cc : ℝ) : ℝ :=
  let D := fuelD a P c₀ Z δ M Qinf ch εE
  let s := 9 * a * Z / (2 * P) + δ
  let W := 6 * (1 + Z) * Real.sqrt Crho
  -- main term
  (2 * Real.sqrt (2 * Z) * D + 9 * s * Crho) +
  -- rank one
  (L₁ * (W + D) * 3 +
    Cc * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
      Real.sqrt Cvv * (6 * (M + a) * Z / P + δ))) +
  -- the cold Robin defect
  (5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (W + D)) +
  -- the cold integral
  (M * εE * P ^ 3) +
  -- the hot remainder
  (41 * M * a ^ 2 * (39 * Z * (W + D) / Real.sqrt P +
    48 / (a - 3 / 2) * Real.sqrt P * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
      Real.sqrt (2 * Z) + D)))

/-- **The block error** `ε_B`. -/
noncomputable def blockErr (a P c₀ Z δ M Qinf ch εE : ℝ) : ℝ :=
  let D := fuelD a P c₀ Z δ M Qinf ch εE
  let s := 9 * a * Z / (2 * P) + δ
  let W := 6 * (1 + Z) * Real.sqrt Crho
  -- main term
  (2 * Real.sqrt (2 * Z) * D + 9 * s * Crho) +
  -- rank one
  (200 * M ^ 2 * (Z + |c₀|) / P * (W + D) * 3 +
    ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
      Real.sqrt Cvv * (6 * (M + a) * Z / P + δ))) +
  -- the cold Robin defect
  (5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (W + D)) +
  -- the cold integral
  (M * εE * P ^ 3) +
  -- the hot remainder
  (41 * M * a ^ 2 * (39 * Z * (W + D) / Real.sqrt P +
    48 / (a - 3 / 2) * Real.sqrt P * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
      Real.sqrt (2 * Z) + D)))

lemma blockErr_eq (a P c₀ Z δ M Qinf ch εE : ℝ) :
    blockErr a P c₀ Z δ M Qinf ch εE =
      blockErrG a P c₀ Z δ M Qinf ch εE (200 * M ^ 2 * (Z + |c₀|) / P) 1 := by
  simp only [blockErr, blockErrG]; ring

section BlockLemmas

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The real change of variables to the inner variable. -/
lemma setIntegral_Ioi_xof_real {P c₀ Z : ℝ} (hP : 0 < P) (hZ : 0 ≤ Z) {F : ℝ → ℝ}
    (hxc : 0 < xof P c₀ (-Z)) (hFs : ∀ x, x ∉ Icc (xof P c₀ (-Z)) (xof P c₀ Z) → F x = 0) :
    ∫ x in Ioi 0, F x = 1 / P * ∫ η in (-Z)..Z, F (xof P c₀ η) := by
  have h := setIntegral_Ioi_xof (F := fun x => (F x : ℂ)) hP hZ hxc
    (fun x hx => by simp [hFs x hx])
  rw [integral_complex_ofReal, intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

/-- `c₀ + P(x(η) - 1) = η`. -/
lemma eta_xof {P c₀ η : ℝ} (hP : 0 < P) : c₀ + P * (xof P c₀ η - 1) = η := by
  unfold xof; field_simp; ring

/-- **The norm of the transferred source**: `‖√rU⁻¹f‖² = ∫_J r(x(η))|f(η)|²`, so
`‖√rU⁻¹f‖ ≤ (5/4)P‖f‖` when `√r ≤ (5/4)P` on `x(J)`. -/
lemma gauge_src_norm {P c₀ Z : ℝ} (hP : 0 < P) (hZ : 0 ≤ Z) (hxc : 0 < xof P c₀ (-Z))
    {sr : ℝ → ℝ} {f : ℝ → ℂ} {Fv : 𝓗}
    (hFF : (Fv : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (sr x : ℂ) *
      (((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) * f (c₀ + P * (x - 1))))
    (hfv : ∀ x, x ∉ Icc (xof P c₀ (-Z)) (xof P c₀ Z) → f (c₀ + P * (x - 1)) = 0)
    (hf : Continuous f) (hsrc : Continuous sr) (hsr : ∀ η ∈ Icc (-Z) Z, |sr (xof P c₀ η)| ≤ 5 / 4 * P) :
    ‖Fv‖ ≤ 5 / 4 * P * Real.sqrt (∫ η in (-Z)..Z, ‖f η‖ ^ 2) := by
  have hZZ : -Z ≤ Z := by linarith
  have hn := norm_sq_eq_setIntegral Fv hFF
  have hpt : ∀ x, ouW a x * ‖(sr x : ℂ) * (((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) *
      f (c₀ + P * (x - 1)))‖ ^ 2 = P * (sr x ^ 2 * ‖f (c₀ + P * (x - 1))‖ ^ 2) := by
    intro x
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt P * Real.exp (a * x ^ 2 / 4))]
    have h1 : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP.le
    have h2 : ouW a x * Real.exp (a * x ^ 2 / 4) ^ 2 = 1 := by
      unfold ouW; rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
    have : (|sr x| * (Real.sqrt P * Real.exp (a * x ^ 2 / 4) * ‖f (c₀ + P * (x - 1))‖)) ^ 2 =
        sr x ^ 2 * Real.sqrt P ^ 2 * Real.exp (a * x ^ 2 / 4) ^ 2 * ‖f (c₀ + P * (x - 1))‖ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [this, h1]
    calc ouW a x * (sr x ^ 2 * P * Real.exp (a * x ^ 2 / 4) ^ 2 * ‖f (c₀ + P * (x - 1))‖ ^ 2)
        = (ouW a x * Real.exp (a * x ^ 2 / 4) ^ 2) * (P * (sr x ^ 2 * ‖f (c₀ + P * (x - 1))‖ ^ 2)) := by
          ring
      _ = _ := by rw [h2, one_mul]
  simp only [hpt] at hn
  rw [setIntegral_Ioi_xof_real (c₀ := c₀) (Z := Z) hP hZ hxc (fun x hx => by
    rw [hfv x hx, norm_zero]; ring)] at hn
  simp only [eta_xof hP] at hn
  have hle : ∫ η in (-Z)..Z, P * (sr (xof P c₀ η) ^ 2 * ‖f η‖ ^ 2) ≤
      ∫ η in (-Z)..Z, P * ((5 / 4 * P) ^ 2 * ‖f η‖ ^ 2) := by
    have hxc' : Continuous (xof P c₀) := by unfold xof; fun_prop
    refine intervalIntegral.integral_mono_on hZZ ?_ ?_ fun η hη => ?_
    · exact (continuous_const.mul (((hsrc.comp hxc').pow 2).mul
        ((continuous_norm.comp hf).pow 2))).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_const.mul ((continuous_norm.comp hf).pow 2))).intervalIntegrable _ _
    · have h1 := hsr η hη
      have h2 : sr (xof P c₀ η) ^ 2 ≤ (5 / 4 * P) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖f η‖)
      exact mul_le_mul_of_nonneg_left this hP.le
  have hval : ∫ η in (-Z)..Z, P * ((5 / 4 * P) ^ 2 * ‖f η‖ ^ 2) =
      P * (5 / 4 * P) ^ 2 * ∫ η in (-Z)..Z, ‖f η‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun η _ => ?_
    ring
  have hFn0 : 0 ≤ ∫ η in (-Z)..Z, ‖f η‖ ^ 2 :=
    intervalIntegral.integral_nonneg hZZ fun η _ => sq_nonneg _
  have hsq : ‖Fv‖ ^ 2 ≤ (5 / 4 * P * Real.sqrt (∫ η in (-Z)..Z, ‖f η‖ ^ 2)) ^ 2 := by
    rw [hn, mul_pow, Real.sq_sqrt hFn0]
    calc 1 / P * ∫ η in (-Z)..Z, P * (sr (xof P c₀ η) ^ 2 * ‖f η‖ ^ 2)
        ≤ 1 / P * (P * (5 / 4 * P) ^ 2 * ∫ η in (-Z)..Z, ‖f η‖ ^ 2) := by
          rw [← hval]; exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (5 / 4 * P) ^ 2 * ∫ η in (-Z)..Z, ‖f η‖ ^ 2 := by field_simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **The cold integral**: `|∫_0^{x_c} mφ̄Eu| ≤ ε_E‖φ‖‖u‖` when `0 ≤ E ≤ ε_E` on `[0, x_c]`. -/
lemma block_cold (ha : 0 < a) {xc εE : ℝ} (hxc : 0 < xc) {E : ℝ → ℝ} (hEc : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) (hcold : ∀ x ∈ Icc 0 xc, E x ≤ εE) (φ u : ouDomain ha) :
    ‖∫ x in (0 : ℝ)..xc, (ouW a x : ℂ) * (conj (ouRep ha (φ : 𝓗) x) *
      ((E x : ℂ) * ouRep ha (u : 𝓗) x))‖ ≤ εE * ‖(φ : 𝓗)‖ * ‖(u : 𝓗)‖ := by
  have hrepφ := ouRep_spec ha (mem_formDomain_of_ouDomain ha φ)
  have hrepu := ouRep_spec ha (mem_formDomain_of_ouDomain ha u)
  set pφ := ouRep ha (φ : 𝓗) with hpφ
  set pu := ouRep ha (u : 𝓗) with hpu
  have hpφc : ContinuousOn pφ (Icc 0 xc) := hrepφ.1.mono Icc_subset_Ici_self
  have hpuc : ContinuousOn pu (Icc 0 xc) := hrepu.1.mono Icc_subset_Ici_self
  have hsm : Continuous fun x => Real.sqrt (ouW a x) := (continuous_ouW a).sqrt
  have hεE : 0 ≤ εE := le_trans (hE0 0) (hcold 0 ⟨le_rfl, hxc.le⟩)
  -- the pointwise bound
  have hpt : ∀ x ∈ Icc 0 xc, ‖(ouW a x : ℂ) * (conj (pφ x) * ((E x : ℂ) * pu x))‖ ≤
      εE * ((Real.sqrt (ouW a x) * ‖pφ x‖) * (Real.sqrt (ouW a x) * ‖pu x‖)) := by
    intro x hx
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (ouW_pos a x), abs_of_nonneg (hE0 x)]
    have hm : Real.sqrt (ouW a x) * Real.sqrt (ouW a x) = ouW a x := Real.mul_self_sqrt (ouW_pos a x).le
    have h1 := hcold x hx
    calc ouW a x * (‖pφ x‖ * (E x * ‖pu x‖)) ≤ ouW a x * (‖pφ x‖ * (εE * ‖pu x‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)) (ouW_pos a x).le
      _ = εE * ((Real.sqrt (ouW a x) * ‖pφ x‖) * (Real.sqrt (ouW a x) * ‖pu x‖)) := by
          rw [show εE * ((Real.sqrt (ouW a x) * ‖pφ x‖) * (Real.sqrt (ouW a x) * ‖pu x‖)) =
            εE * (Real.sqrt (ouW a x) * Real.sqrt (ouW a x)) * ‖pφ x‖ * ‖pu x‖ by ring, hm]
          ring
  have hk : ContinuousOn (fun x => Real.sqrt (ouW a x) * ‖pφ x‖) (Icc 0 xc) :=
    hsm.continuousOn.mul (continuous_norm.comp_continuousOn hpφc)
  have hF : ContinuousOn (fun x => Real.sqrt (ouW a x) * ‖pu x‖) (Icc 0 xc) :=
    hsm.continuousOn.mul (continuous_norm.comp_continuousOn hpuc)
  have hCS := integral_mul_le_sqrt hxc.le hk hF (fun x _ => by positivity) (fun x _ => by positivity)
  -- the sub-integrals are bounded by the norms
  have hsub : ∀ (p : 𝓗) (pr : ℝ → ℂ), (p : ℝ → ℂ) =ᵐ[ouMeasure a] pr → ContinuousOn pr (Icc 0 xc) →
      ∫ x in (0 : ℝ)..xc, (Real.sqrt (ouW a x) * ‖pr x‖) ^ 2 ≤ ‖p‖ ^ 2 := by
    intro p pr hp hprc
    rw [norm_sq_eq_setIntegral p hp, intervalIntegral.integral_of_le hxc.le]
    have hint := memLp_ouW_sq (a := a) ((Lp.memLp p).ae_eq hp)
    have e : ∀ x, (Real.sqrt (ouW a x) * ‖pr x‖) ^ 2 = ouW a x * ‖pr x‖ ^ 2 := by
      intro x; rw [mul_pow, Real.sq_sqrt (ouW_pos a x).le]
    simp only [e]
    exact setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ =>
      mul_nonneg (ouW_pos a x).le (sq_nonneg _)) (Eventually.of_forall Ioc_subset_Ioi_self)
  have h1 := hsub (φ : 𝓗) pφ hrepφ.2.1 hpφc
  have h2 := hsub (u : 𝓗) pu hrepu.2.1 hpuc
  calc ‖∫ x in (0 : ℝ)..xc, (ouW a x : ℂ) * (conj (pφ x) * ((E x : ℂ) * pu x))‖
      ≤ ∫ x in (0 : ℝ)..xc, εE * ((Real.sqrt (ouW a x) * ‖pφ x‖) * (Real.sqrt (ouW a x) * ‖pu x‖)) := by
        refine (intervalIntegral.norm_integral_le_integral_norm hxc.le).trans ?_
        refine intervalIntegral.integral_mono_on hxc.le ?_ ?_ hpt
        · refine (ContinuousOn.intervalIntegrable_of_Icc hxc.le ?_)
          exact continuous_norm.comp_continuousOn ((Complex.continuous_ofReal.comp
            (continuous_ouW a)).continuousOn.mul ((Complex.continuous_conj.comp_continuousOn hpφc).mul
              ((Complex.continuous_ofReal.comp hEc).continuousOn.mul hpuc)))
        · exact (continuousOn_const.mul (hk.mul hF)).intervalIntegrable_of_Icc hxc.le
    _ = εE * ∫ x in (0 : ℝ)..xc, (Real.sqrt (ouW a x) * ‖pφ x‖) * (Real.sqrt (ouW a x) * ‖pu x‖) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ εE * (Real.sqrt (‖(φ : 𝓗)‖ ^ 2) * Real.sqrt (‖(u : 𝓗)‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left (hCS.trans ?_) hεE
        exact mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = εE * ‖(φ : 𝓗)‖ * ‖(u : 𝓗)‖ := by
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]; ring

/-- **The hot remainder**: with `√m|k| ≤ K(1 + x²)` on `[x_c, ∞)` and `|u|` nonincreasing beyond
`x_Z ≥ 1`, `|∫_{x_c}^∞ m u k| ≤ K(1 + x_Z²)∫_{x_c}^{x_Z}√m|u| + K|u(x_Z)|·4e^{-(a-1)x_Z²/4}/((a-1)x_Z)`. -/
lemma block_hot (ha2 : 2 ≤ a) {xc xZ Kk : ℝ} (hxc : 0 < xc) (hxcZ : xc ≤ xZ) (hxZ1 : 1 ≤ xZ)
    {u kt : ℝ → ℂ} (huc : ContinuousOn u (Ici xc)) (hktc : ContinuousOn kt (Ici xc))
    (hk : ∀ x, xc ≤ x → Real.exp (-(a * x ^ 2) / 4) * ‖kt x‖ ≤ Kk * (1 + x ^ 2))
    (hmono : ∀ x, xZ ≤ x → ‖u x‖ ≤ ‖u xZ‖) :
    ‖∫ x in Ioi xc, (ouW a x : ℂ) * (u x * kt x)‖ ≤
      Kk * (1 + xZ ^ 2) * (∫ x in xc..xZ, Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) +
        Kk * ‖u xZ‖ * (4 / ((a - 1) * xZ) * Real.exp (-((a - 1) / 4) * xZ ^ 2)) := by
  have hK : 0 ≤ Kk := by
    have := hk xc le_rfl
    have h1 : 0 ≤ Real.exp (-(a * xc ^ 2) / 4) * ‖kt xc‖ := by positivity
    have h2 : 0 < 1 + xc ^ 2 := by positivity
    nlinarith
  have hsq : ∀ x, Real.exp (-(a * x ^ 2) / 4) * Real.exp (-(a * x ^ 2) / 4) = ouW a x := by
    intro x; unfold ouW; rw [← Real.exp_add]; ring_nf
  have hn : ∀ x, ‖(ouW a x : ℂ) * (u x * kt x)‖ =
      (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) * (Real.exp (-(a * x ^ 2) / 4) * ‖kt x‖) := by
    intro x
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a x), ← hsq]
    ring
  set N : ℝ → ℝ := fun x => ‖(ouW a x : ℂ) * (u x * kt x)‖ with hN
  have hsplit : Ioi xc = Ioc xc xZ ∪ Ioi xZ := (Ioc_union_Ioi_eq_Ioi hxcZ).symm
  have hdisj : Disjoint (Ioc xc xZ) (Ioi xZ) := Set.disjoint_left.mpr fun x h1 h2 => by
    simp only [mem_Ioc, mem_Ioi] at h1 h2; linarith [h1.2]
  have hNcont : ContinuousOn N (Ici xc) := continuous_norm.comp_continuousOn
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn.mul (huc.mul hktc))
  have hxZ0 : 0 < xZ := by linarith
  obtain ⟨hgi, hgb⟩ := far_gauss_integral (a := a) (X := xZ) (by linarith) hxZ0
  have hbfar : ∀ x ∈ Ioi xZ, N x ≤ Kk * ‖u xZ‖ * ((1 + x ^ 2) * Real.exp (-(a * x ^ 2) / 4)) := by
    intro x hx
    change ‖(ouW a x : ℂ) * (u x * kt x)‖ ≤ _
    rw [hn]
    have h1 := hk x (by linarith [mem_Ioi.mp hx])
    have h2 := hmono x (le_of_lt hx)
    have h3 : Real.exp (-(a * x ^ 2) / 4) * ‖u x‖ ≤ Real.exp (-(a * x ^ 2) / 4) * ‖u xZ‖ :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    calc (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) * (Real.exp (-(a * x ^ 2) / 4) * ‖kt x‖)
        ≤ (Real.exp (-(a * x ^ 2) / 4) * ‖u xZ‖) * (Kk * (1 + x ^ 2)) :=
          mul_le_mul h3 h1 (by positivity) (by positivity)
      _ = _ := by ring
  have hNi1 : IntegrableOn N (Ioc xc xZ) :=
    ((hNcont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hNi2 : IntegrableOn N (Ioi xZ) := by
    refine Integrable.mono' (hgi.const_mul (Kk * ‖u xZ‖)) ?_ ?_
    · exact (hNcont.mono (Ioi_subset_Ici hxcZ)).aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hbfar x hx
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hNi1 hNi2]
  apply add_le_add
  · -- the bounded part
    have hb : ∀ x ∈ Icc xc xZ, N x ≤ Kk * (1 + xZ ^ 2) * (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) := by
      intro x hx
      change ‖(ouW a x : ℂ) * (u x * kt x)‖ ≤ _
      rw [hn]
      have h1 := hk x hx.1
      have h2 : Kk * (1 + x ^ 2) ≤ Kk * (1 + xZ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hK
        have : x ^ 2 ≤ xZ ^ 2 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2
        linarith
      have h3 : 0 ≤ Real.exp (-(a * x ^ 2) / 4) * ‖u x‖ := by positivity
      calc (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) * (Real.exp (-(a * x ^ 2) / 4) * ‖kt x‖)
          ≤ (Real.exp (-(a * x ^ 2) / 4) * ‖u x‖) * (Kk * (1 + xZ ^ 2)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) h3
        _ = _ := by ring
    rw [← intervalIntegral.integral_of_le hxcZ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxcZ ?_ ?_ hb
    · exact (hNcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hxcZ
    · exact (continuousOn_const.mul (((Real.continuous_exp.comp (by fun_prop)).continuousOn).mul
        (continuous_norm.comp_continuousOn (huc.mono Icc_subset_Ici_self)))).intervalIntegrable_of_Icc hxcZ
  · -- the far part
    calc ∫ x in Ioi xZ, N x ≤ ∫ x in Ioi xZ, Kk * ‖u xZ‖ * ((1 + x ^ 2) * Real.exp (-(a * x ^ 2) / 4)) :=
          setIntegral_mono_on hNi2 (hgi.const_mul _) measurableSet_Ioi hbfar
      _ = Kk * ‖u xZ‖ * ∫ x in Ioi xZ, (1 + x ^ 2) * Real.exp (-(a * x ^ 2) / 4) :=
          integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hgb (by positivity)

end BlockLemmas


end ThermoBlowup
