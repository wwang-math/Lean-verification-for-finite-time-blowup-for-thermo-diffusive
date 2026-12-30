/-
Copyright (c) 2026. All rights reserved.

**Lemma `centralspacev4:pinpair` for the constructed family** (the static geometric pairings):
for every row `ψ` of the realized coupled operator with `ψ(𝓛U) = λψ(U)` and `|λ| ≤ a/16`,
`(λ - 2a)ψ(F_a) = 2μψ(F₀)` (from `𝓛F_a = 2aF_a + 2μF₀`, `ampv4_family_column`), hence
`|ψ(F_a)| ≤ 2μ‖ψ‖‖F₀‖/a ≤ 240√M₄ a‖ψ‖μP_*` (`‖F₀‖ ≤ f(0)√M₄`, `f(0) = βν ≤ 120a²P_*`);
for the amplitude row, `ψ_amp(F_a) = -(μf(0)/a)(1 + o(1))` (from `ψ_amp(F₀)/f(0) → 1`,
`amp_F0_family`, and `λ_amp/(2a) → 0`).
-/
import ThermoBlowup.AmpF0
import ThermoBlowup.ActualW12

open MeasureTheory Set Filter Topology Metric ComplexConjugate Real

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `‖F₀‖ ≤ f(0)√M₄` from `0 < f/f(0) ≤ (1 + x)^{1/4}`. -/
lemma norm_F0_le {a f₀ : ℝ} (ha1 : 1 ≤ a) (hf₀ : 0 < f₀) {f f' f'' : ℝ → ℝ}
    (hcn : ClassicalNeumann f f' f'') (ha : 0 < a)
    (hU : ∀ x, 0 ≤ x → 0 < f x / f₀ ∧ f x / f₀ ≤ (1 + x) ^ (1 / 4 : ℝ)) :
    ‖hcn.toH ha‖ ≤ f₀ * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) := by
  have hUb : ∀ x, 0 < x → |f x / f₀| ≤ 1 + x := by
    intro x hx
    obtain ⟨h0, h1⟩ := hU x hx.le
    rw [abs_of_pos h0]
    have hq : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + x)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    linarith
  have hU0m : MemLp (fun x => f x / f₀) 2 (ouMeasure a) := (hcn.memLp0 ha).mul_const f₀⁻¹
  have hU0eq : ((f₀ : ℝ) : ℂ)⁻¹ • hcn.toH ha = (memLp_complex hU0m).toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (((f₀ : ℝ) : ℂ)⁻¹) (hcn.toH ha),
      (memLp_complex (hcn.memLp0 ha)).coeFn_toLp, (memLp_complex hU0m).coeFn_toLp] with
      x e1 e2 e3
    rw [e1, Pi.smul_apply, show hcn.toH ha = (memLp_complex (hcn.memLp0 ha)).toLp _ from rfl,
      e2, e3, smul_eq_mul]
    push_cast
    ring
  have hU0n : ‖((f₀ : ℝ) : ℂ)⁻¹ • hcn.toH ha‖ ≤ √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) := by
    rw [hU0eq]; exact norm_toLp_le_M4 ha1 (memLp_complex hU0m) hUb
  have hf₀c : ((f₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf₀.ne'
  have e : hcn.toH ha = ((f₀ : ℝ) : ℂ) • (((f₀ : ℝ) : ℂ)⁻¹ • hcn.toH ha) := by
    rw [smul_smul, mul_inv_cancel₀ hf₀c, one_smul]
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf₀]
  exact mul_le_mul_of_nonneg_left hU0n hf₀.le

/-- **Lemma `centralspacev4:pinpair` for the constructed family, all rows.** -/
theorem row_Fa_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ hS : SteadyProfile (famA K K' ν β) (famMu K K' ν β) ν
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν))
          (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν)),
        β * ν ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * Pstar (mZero K K' β ν).2.2.2.1 ∧
        ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lam : ℝ)
          (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          P.E = profE K K' β ν (mZero K K' β ν) →
          (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) →
          P.μ = famMu K K' ν β →
          (∀ U : (ouDomain ha).prod (ouDomain ha),
            ψ (coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
              (P.Rm (ν := ν) (by linarith)) U) = (lam : ℂ) * ψ (U : Lp ℂ 2 (ouMeasure
                (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) →
          |lam| ≤ (mZero K K' β ν).2.2.2.1 / 16 →
          ((lam : ℂ) - 2 * (mZero K K' β ν).2.2.2.1) * ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha) =
              2 * famMu K K' ν β * ψ (hS.cnF.toH ha, 0) ∧
            ‖ψ (hS.cnF.toH ha, 0)‖ ≤ ‖ψ‖ * (β * ν * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x)) ∧
            ‖ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha)‖ ≤
              240 * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) * (mZero K K' β ν).2.2.2.1 *
                ‖ψ‖ * (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β₁, hcol⟩ := ampv4_family_column hF hν1 hν2
  obtain ⟨βe, hβe, henv⟩ := core_envelope_family hF
  obtain ⟨Cq, -, βH, hH⟩ := directHyp_family hF
  obtain ⟨βf, hf0⟩ := mZero_f0 hF
  refine ⟨max (max β₁ βe) (max βH βf), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβe'⟩, hβH, hβf⟩ := hβ
  obtain ⟨ha', hS, -, -, -, -, -, hcolP⟩ := hcol β hβ₁
  obtain ⟨Pd, H⟩ := hH β hβH ν hν1 hν2
  have hβ0 : 0 < β := lt_of_lt_of_le hβe hβe'
  have hβν : 0 < β * ν := mul_pos hβ0 hν0
  have ha400 := H.ha
  have ha1 : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  -- `βν ≤ 120a²P_*`
  have hβP : β * ν ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    have h1 : β * ν ≤ Pd := by rw [← hf0 β hβf ν hνI]; exact H.hf0
    have hPd : Pd ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * exp ((mZero K K' β ν).2.2.2.1 / 2) := by
      have h2 := H.hm1.2
      have e : Pd * exp (-((mZero K K' β ν).2.2.2.1 / 2)) *
          exp ((mZero K K' β ν).2.2.2.1 / 2) = Pd := by
        rw [mul_assoc, ← exp_add]; simp
      have := mul_le_mul_of_nonneg_right h2 (exp_pos ((mZero K K' β ν).2.2.2.1 / 2)).le
      linarith
    have hPst : exp ((mZero K K' β ν).2.2.2.1 / 2) ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
      have h1 := (Pstar_bounds ha1).1
      have hsa : 1 ≤ √(mZero K K' β ν).2.2.2.1 := by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
      have := mul_le_mul_of_nonneg_right hsa (exp_pos ((mZero K K' β ν).2.2.2.1 / 2)).le
      linarith
    have := mul_le_mul_of_nonneg_left hPst
      (by positivity : (0 : ℝ) ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2)
    linarith
  refine ⟨hS, hβP, fun ha P lam ψ hPE hPF hPμ heig hlam => ?_⟩
  obtain ⟨-, -, -, -, hFa⟩ := hcolP P hPE hPF hPμ
  -- the identity
  have hid : ((lam : ℂ) - 2 * (mZero K K' β ν).2.2.2.1) * ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha) =
      2 * famMu K K' ν β * ψ (hS.cnF.toH ha, 0) := by
    have h1 := heig ⟨(hS.cnFaU.toH ha, hS.cnFaV.toH ha),
      Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha, hS.cnFaV.mem_ouDomain ha⟩⟩
    have hFa' : coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
        (P.Rm (ν := ν) (by linarith)) ⟨(hS.cnFaU.toH ha, hS.cnFaV.toH ha),
          Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha, hS.cnFaV.mem_ouDomain ha⟩⟩ =
        (2 * famA K K' ν β : ℂ) • (hS.cnFaU.toH ha, hS.cnFaV.toH ha) +
          (2 * famMu K K' ν β : ℂ) • (hS.cnF.toH ha, 0) := hFa
    rw [hFa', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    have h1' : 2 * (((mZero K K' β ν).2.2.2.1 : ℝ) : ℂ) * ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha) +
        2 * ((famMu K K' ν β : ℝ) : ℂ) * ψ (hS.cnF.toH ha, 0) =
        (lam : ℂ) * ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha) := h1
    have h2 : ((lam : ℂ) - 2 * (mZero K K' β ν).2.2.2.1) *
        ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha) =
        (lam : ℂ) * ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha) -
          2 * (mZero K K' β ν).2.2.2.1 * ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha) := by ring
    rw [h2]
    have h3 : (lam : ℂ) * ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha) =
        2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha) +
          2 * (famMu K K' ν β : ℂ) * ψ (hS.cnF.toH ha, 0) := by
      rw [← h1']
    rw [h3]; ring
  -- `‖F₀‖ ≤ f(0)√M₄`
  obtain ⟨-, hU⟩ := henv β hβe' ν hνI
  have hF0n : ‖hS.cnF.toH ha‖ ≤ β * ν * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) :=
    norm_F0_le ha1 hβν hS.cnF ha hU
  have hψF0 : ‖ψ (hS.cnF.toH ha, 0)‖ ≤ ‖ψ‖ * (β * ν * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x)) := by
    refine (ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_prod_le_iff.mpr ⟨hF0n, ?_⟩)
    rw [norm_zero]; exact mul_nonneg hβν.le (Real.sqrt_nonneg _)
  refine ⟨hid, hψF0, ?_⟩
  -- the bound
  have hM0 : 0 ≤ √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) := Real.sqrt_nonneg _
  have ha0 : 0 < (mZero K K' β ν).2.2.2.1 := by linarith
  have hPd0 : 0 < Pd := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hμ0 : 0 ≤ famMu K K' ν β :=
    le_trans (div_nonneg (Real.rpow_nonneg hPd0.le _) (by norm_num)) H.hμ.1
  have hgap : (mZero K K' β ν).2.2.2.1 ≤ ‖(lam : ℂ) - 2 * (mZero K K' β ν).2.2.2.1‖ := by
    have e : (lam : ℂ) - 2 * (mZero K K' β ν).2.2.2.1 =
        ((lam - 2 * (mZero K K' β ν).2.2.2.1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have := (abs_le.mp hlam).2
    rw [abs_of_neg (by linarith)]
    linarith
  have h1 : (mZero K K' β ν).2.2.2.1 * ‖ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha)‖ ≤
      2 * famMu K K' ν β * ‖ψ (hS.cnF.toH ha, 0)‖ := by
    have h2 := congrArg norm hid
    rw [norm_mul, norm_mul, norm_mul] at h2
    have e2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have e3 : ‖(famMu K K' ν β : ℂ)‖ = famMu K K' ν β := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    rw [e2, e3] at h2
    have := mul_le_mul_of_nonneg_right hgap (norm_nonneg (ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha)))
    linarith
  have h3 : 2 * famMu K K' ν β * ‖ψ (hS.cnF.toH ha, 0)‖ ≤
      2 * famMu K K' ν β * (‖ψ‖ * (120 * (mZero K K' β ν).2.2.2.1 ^ 2 *
        Pstar (mZero K K' β ν).2.2.2.1 * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hψF0.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right hβP hM0
  have e4 : 2 * famMu K K' ν β * (‖ψ‖ * (120 * (mZero K K' β ν).2.2.2.1 ^ 2 *
        Pstar (mZero K K' β ν).2.2.2.1 * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x))) =
      (mZero K K' β ν).2.2.2.1 * (240 * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) *
        (mZero K K' β ν).2.2.2.1 * ‖ψ‖ * (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1)) := by
    ring
  rw [e4] at h3
  exact le_of_mul_le_mul_left (h1.trans h3) ha0

/-- The asymptotic arithmetic: from `(λ - 2a)x = 2μy`, `|λ| ≤ a/16`, `‖y/f₀ - 1‖ ≤ δ`:
`‖x + μf₀/a‖ ≤ (μf₀/a)(2δ + |λ|/a)`. -/
lemma pinpair_asym_bound {a μ f₀ lam δ : ℝ} {x y : ℂ} (ha : 0 < a) (hμ : 0 ≤ μ) (hf₀ : 0 < f₀)
    (hlam : |lam| ≤ a / 16) (hid : ((lam : ℂ) - 2 * a) * x = 2 * μ * y)
    (hy : ‖((f₀ : ℝ) : ℂ)⁻¹ * y - 1‖ ≤ δ) :
    ‖x + ((μ * f₀ / a : ℝ) : ℂ)‖ ≤ μ * f₀ / a * (2 * δ + |lam| / a) := by
  have hd : (lam : ℂ) - 2 * a ≠ 0 := by
    intro h
    have h1 : ((lam - 2 * a : ℝ) : ℂ) = 0 := by push_cast; exact h
    have h2 : lam - 2 * a = 0 := by exact_mod_cast h1
    have := (abs_le.mp hlam).2
    linarith
  have hdn : a ≤ ‖(lam : ℂ) - 2 * a‖ := by
    have e : (lam : ℂ) - 2 * a = ((lam - 2 * a : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have := (abs_le.mp hlam).2
    rw [abs_of_neg (by linarith)]
    linarith
  have hf₀c : ((f₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf₀.ne'
  have hac : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  -- `y = f₀(1 + e)`
  set e := ((f₀ : ℝ) : ℂ)⁻¹ * y - 1 with he
  have hy' : y = (f₀ : ℂ) * (1 + e) := by
    rw [he]; field_simp; ring
  -- the key identity `(λ - 2a)(x + μf₀/a) = (μf₀/a)(2a e + λ)`
  have hkey : ((lam : ℂ) - 2 * a) * (x + ((μ * f₀ / a : ℝ) : ℂ)) =
      ((μ * f₀ / a : ℝ) : ℂ) * (2 * a * e + lam) := by
    rw [mul_add, hid, hy']
    push_cast
    field_simp
    ring
  have h1 : ‖(lam : ℂ) - 2 * a‖ * ‖x + ((μ * f₀ / a : ℝ) : ℂ)‖ =
      μ * f₀ / a * ‖2 * a * e + lam‖ := by
    rw [← norm_mul, hkey, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have h2 : ‖2 * (a : ℂ) * e + lam‖ ≤ 2 * a * δ + |lam| := by
    calc ‖2 * (a : ℂ) * e + lam‖ ≤ ‖2 * (a : ℂ) * e‖ + ‖(lam : ℂ)‖ := norm_add_le _ _
      _ = 2 * a * ‖e‖ + |lam| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
            Complex.norm_real, Real.norm_eq_abs]
          norm_num
      _ ≤ 2 * a * δ + |lam| := by
          have := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 2 * a)
          linarith
  have hK0 : 0 ≤ μ * f₀ / a := by positivity
  have h3 : a * ‖x + ((μ * f₀ / a : ℝ) : ℂ)‖ ≤ μ * f₀ / a * (2 * a * δ + |lam|) := by
    have := mul_le_mul_of_nonneg_right hdn (norm_nonneg (x + ((μ * f₀ / a : ℝ) : ℂ)))
    have h4 := mul_le_mul_of_nonneg_left h2 hK0
    linarith
  have e2 : μ * f₀ / a * (2 * a * δ + |lam|) = a * (μ * f₀ / a * (2 * δ + |lam| / a)) := by
    field_simp
  rw [e2] at h3
  exact le_of_mul_le_mul_left h3 ha

/-- **Lemma `centralspacev4:pinpair` for the amplitude row of the constructed family**: for every
`ε > 0` and all large `β`, `|ψ_amp(F_a)| ≤ 240√M₄a‖ψ_amp‖μP_*` and
`|ψ_amp(F_a) + μf(0)/a| ≤ ε·μf(0)/a` (`f(0) = βν`). -/
theorem amp_pinpair_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ KN : ℝ, 0 ≤ KN ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv ∧
        ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ∧ 0 < lamA ∧
        ∃ hS : SteadyProfile (famA K K' ν β) (famMu K K' ν β) ν
            (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν))
            (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν)),
          ‖ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha)‖ ≤
            240 * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) * (mZero K K' β ν).2.2.2.1 *
              ‖ψ‖ * (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1) ∧
          ‖ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha) +
              ((famMu K K' ν β * (β * ν) / (mZero K K' β ν).2.2.2.1 : ℝ) : ℂ)‖ ≤
            ε * (famMu K K' ν β * (β * ν) / (mZero K K' β ν).2.2.2.1) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KN, hKN, β₁, hdat⟩ := amp_F0_family hF hν1 hν2 hN₀ (ε := min (ε / 8) (1 / 8))
    (lt_min (by positivity) (by norm_num))
  obtain ⟨β₂, hrow⟩ := row_Fa_family hF hν1 hν2
  obtain ⟨Cq, -, βH, hH⟩ := directHyp_family hF
  obtain ⟨βe, hβe, -⟩ := core_envelope_family hF
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (10 ^ 5) (1 / 3) 6 (by norm_num))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop (max a₀ (6 / ε)))
  refine ⟨KN, hKN, max (max β₁ β₂) (max (max βH βe) βA), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, ⟨hβH, hβe'⟩, hβA⟩ := hβ
  obtain ⟨ha, P, lamA, φ, ψ, wu, wv, D, hψn, hratio, hpos, hS₁, hF0⟩ := hdat β hβ₁
  obtain ⟨hS, -, hall⟩ := hrow β hβ₂
  obtain ⟨hid, -, hbound⟩ := hall ha P lamA ψ D.hPE D.hPF D.hPμ D.hψe D.hlam
  refine ⟨ha, P, lamA, φ, ψ, wu, wv, D, hψn, hpos, hS, hbound, ?_⟩
  -- `μ ≤ 1` and `a ≥ 6/ε`
  obtain ⟨Pd, H⟩ := hH β hβH ν hν1 hν2
  have hAa : max a₀ (6 / ε) ≤ (mZero K K' β ν).2.2.2.1 := hAβ β hβA
  have ha₀a : a₀ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have haε : 6 / ε ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  have ha400 := H.ha
  have ha0 : 0 < (mZero K K' β ν).2.2.2.1 := by linarith
  have hPd0 : 0 < Pd := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hμ0 : 0 ≤ famMu K K' ν β :=
    le_trans (div_nonneg (Real.rpow_nonneg hPd0.le _) (by norm_num)) H.hμ.1
  have hμ1 : famMu K K' ν β ≤ 1 := by
    have h1 := H.hμ.2
    have hP1 : 1 ≤ Pd := by
      have := Real.add_one_le_exp ((mZero K K' β ν).2.2.2.1 / 3)
      linarith [H.hPa.1]
    have hrp : Pd ^ (-(1 / ν)) ≤ Pd ^ (-1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hP1
      have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith
      linarith
    have hrp1 : Pd ^ (-1 : ℝ) = 1 / Pd := by rw [Real.rpow_neg_one, one_div]
    have h2 : 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 ≤ Pd := by
      have h3 := ha₀ _ ha₀a
      have h4 : (mZero K K' β ν).2.2.2.1 ^ 6 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 :=
        pow_le_pow_left₀ ha0.le (by linarith) 6
      have e : 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 := by ring
      rw [e] at h3
      nlinarith [H.hPa.1]
    have h5 : 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Pd ^ (-(1 / ν)) ≤
        10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * (1 / Pd) := by
      rw [← hrp1]; exact mul_le_mul_of_nonneg_left hrp (by positivity)
    have h6 : 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * (1 / Pd) ≤ 1 := by
      rw [mul_one_div, div_le_one hPd0]; exact h2
    linarith
  -- `|λ|/a ≤ ε/2`
  have hβ0 : 0 < β := lt_of_lt_of_le hβe hβe'
  have hf₀ : 0 < β * ν := mul_pos hβ0 hν0
  have hlam3 : |lamA| ≤ 3 * famMu K K' ν β := by
    have hμpos : 0 < famMu K K' ν β := by
      by_contra h0
      have h0' : famMu K K' ν β = 0 := le_antisymm (not_lt.mp h0) hμ0
      rw [h0', div_zero] at hratio
      have : ν⁻¹ ≤ min (ε / 8) (1 / 8) := by
        have := (abs_le.mp hratio).1
        linarith
      have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith
      have : min (ε / 8) (1 / 8) ≤ 1 / 8 := min_le_right _ _
      linarith
    have h1 := (abs_le.mp hratio).2
    have h2 : min (ε / 8) (1 / 8) ≤ 1 / 8 := min_le_right _ _
    have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
    have h3 : lamA / famMu K K' ν β ≤ 3 := by linarith
    rw [div_le_iff₀ hμpos] at h3
    rw [abs_of_pos hpos]
    linarith
  have hlamε : |lamA| / (mZero K K' β ν).2.2.2.1 ≤ ε / 2 := by
    rw [div_le_iff₀ ha0]
    have h1 : 3 * famMu K K' ν β ≤ 3 := by linarith
    have h2 : 6 ≤ ε * (mZero K K' β ν).2.2.2.1 := by
      rw [div_le_iff₀ hε] at haε; linarith
    nlinarith
  -- the asymptotics
  have hF0' : ‖((β * ν : ℝ) : ℂ)⁻¹ * ψ (hS.cnF.toH ha, 0) - 1‖ ≤ min (ε / 8) (1 / 8) := hF0
  have hasym := pinpair_asym_bound ha0 hμ0 hf₀ D.hlam hid hF0'
  refine hasym.trans ?_
  have hK0 : 0 ≤ famMu K K' ν β * (β * ν) / (mZero K K' β ν).2.2.2.1 := by positivity
  have hmin : min (ε / 8) (1 / 8) ≤ ε / 8 := min_le_left _ _
  have h1 : 2 * min (ε / 8) (1 / 8) + |lamA| / (mZero K K' β ν).2.2.2.1 ≤ ε := by linarith
  have := mul_le_mul_of_nonneg_left h1 hK0
  linarith

end ThermoBlowup
